#!/usr/bin/env python3
"""
Usage:
    python3 a1_crypto_primitive_binding.py --target ubuntu2204-self
"""

import argparse
import base64
import hashlib
import hmac
import json
import os
import random
import struct
import sys
import time
from pathlib import Path

# ------------------------------------------- wgstate modules (flat archive)
HERE = Path(__file__).resolve().parent          # archive root (flat layout)
_LIB = os.environ.get("WGSTATE_HOME") or str(HERE)
sys.path.insert(0, _LIB)

from driver import StateDriver, StateDriverError  # noqa: E402
from target import get_target  # noqa: E402
from bootstrap import ensure_blacknoise  # noqa: E402
from oracle import (  # noqa: E402
    expect_silence,
    precharge,
    settle_stray,
)

ensure_blacknoise()  # also installs the pwnlib/typing shims when needed

from scapy.contrib.wireguard import (  # noqa: E402
    Wireguard,
    WireguardInitiation,
    WireguardResponse,
    WireguardCookieReply,
    WireguardTransport,
)
from scapy.layers.inet import IP, UDP  # noqa: E402
from scapy.packet import Raw  # noqa: E402
from Crypto.Cipher import ChaCha20_Poly1305  # noqa: E402

from black_noise.primitives import (  # noqa: E402
    get_public_key_from_private_key,
    wg_aead_decrypt,
    wg_aead_encrypt,
    wg_construction,
    wg_dh,
    wg_dh_generate,
    wg_hash,
    wg_identifier,
    wg_kdf,
    wg_label_mac1,
    wg_mac,
    wg_timestamp,
)
from black_noise.state_machine import WgSecureSession, calc_mac_1  # noqa: E402

# mac1 input prefix length for an initiation (type+reserved+sender+ephemeral+
# encrypted_static+encrypted_timestamp): mac1/mac2 excluded (wireguard.pdf 5.4.4).
INIT_MAC1_PREFIX_LEN = 1 + 3 + 4 + 32 + (32 + 16) + (12 + 16)  # = 116
SILENCE_DEFAULT = 2.0
CASE_GAP = 0.3  # generous spacing between probes; far above the ~10 ms throttle


# ----------------------------------------------------------- deviant builder

def aead_encrypt(key: bytes, nonce: bytes, plain: bytes, auth: bytes) -> bytes:
    """ChaCha20-Poly1305 (RFC 8439) with an explicit 12-byte nonce (A1-2)."""
    aead = ChaCha20_Poly1305.new(key=key, nonce=nonce)
    aead.update(auth)
    cipher_text, tag = aead.encrypt_and_digest(plaintext=plain)
    return cipher_text + tag


def kdf_hmac_sha256(key: bytes, data: bytes, n: int):
    """HKDF-shaped KDF with HMAC-SHA256 instead of HMAC-BLAKE2s (A1-4/A1-3
    deviation). Same expansion structure as black_noise.wg_kdf."""
    prk = hmac.new(key, data, hashlib.sha256).digest()
    ts, t = [], b""
    for i in range(1, n + 1):
        t = hmac.new(prk, t + bytes([i]), hashlib.sha256).digest()
        ts.append(t)
    return ts[0] if n == 1 else tuple(ts)


def mac1_blake2b(init_pkt, cfg):
    """mac1 with keyed-BLAKE2b instead of keyed-BLAKE2s (A1-5 deviation)."""
    key = wg_hash(wg_label_mac1() + cfg.target_public_key)
    prefix = bytes(Wireguard(message_type=1) / init_pkt)[:INIT_MAC1_PREFIX_LEN]
    return hashlib.blake2b(prefix, key=key, digest_size=16).digest()


def mac1_label_variant(init_pkt, cfg):
    """mac1 keyed with HASH('mac2----' + S_r_pub) instead of LABEL-MAC1
    (A1-9 / D-1 deviation: the label constant must be bound)."""
    key = wg_hash(b"mac2----" + cfg.target_public_key)
    prefix = bytes(Wireguard(message_type=1) / init_pkt)[:INIT_MAC1_PREFIX_LEN]
    return wg_mac(key, prefix)


def build_initiation(cfg, *, construction=None, identifier=None,
                     static_kdf=None, static_key_pick=1, static_counter=0,
                     static_nonce_be=False, static_dh_peer=None,
                     mac1_fn=None):
    """Spec-compliant initiation (wireguard.pdf §5.4.2)
    with exactly one deviation applied per negative case. Every argument
    defaults to the spec value; negative cases override exactly one.

    Chain (spec path, §5.4.2 (1)-(8)):
        c  = HASH(CONSTRUCTION)
        h  = HASH(c ‖ IDENTIFIER)
        h  = HASH(h ‖ S_r_pub)
        c  = KDF_1(c, E_i_pub);              h = HASH(h ‖ E_i_pub)
        (c, k) = KDF_2(c, DH(E_i_priv, S_r_pub))     # t1 chain, t2 key
        static = AEAD(k, 0, S_i_pub, h);     h = HASH(h ‖ static)
        (c, k) = KDF_2(c, DH(S_i_priv, S_r_pub))
        timestamp = AEAD(k, 0, TAI64N, h);   h = HASH(h ‖ timestamp)

    Returns (on_wire_bytes, inner_WireguardInitiation, secrets) where
    secrets = {"e_priv", "c", "h"} carries the post-timestamp chain state —
    only meaningful on the spec path (P0); negative cases ignore it.
    """
    construction = wg_construction() if construction is None else construction
    identifier = wg_identifier() if identifier is None else identifier
    static_kdf = wg_kdf if static_kdf is None else static_kdf
    static_dh_peer = cfg.target_public_key if static_dh_peer is None else static_dh_peer

    our_pub = get_public_key_from_private_key(cfg.server_private_key)
    e_priv, e_pub = wg_dh_generate()

    init = WireguardInitiation()
    init.sender_index = random.randint(0, 2 ** 32 - 1)

    # KDF_2 emits two blocks: t1 -> chaining key, t2 -> AEAD key (spec = 1).
    c = wg_hash(construction)
    h = wg_hash(c + identifier)
    h = wg_hash(h + cfg.target_public_key)
    c = wg_kdf(c, e_pub, 1)
    h = wg_hash(h + e_pub)
    outs = static_kdf(c, wg_dh(e_priv, static_dh_peer), 2)
    c = outs[0]
    k = outs[static_key_pick]  # N4 deviates to index 0 (t1 used as AEAD key)

    # encrypted static: AEAD(k, counter, S_i_pub, h). Spec nonce is
    # 0^32 || LE64(0); N6 swaps counter value / byte order.
    nonce = bytes(4) + struct.pack((">" if static_nonce_be else "<") + "Q", static_counter)
    init.unencrypted_ephemeral = e_pub
    init.encrypted_static = aead_encrypt(k, nonce, our_pub, h)

    # encrypted timestamp (spec TAI64N, AEAD counter 0)
    h = wg_hash(h + init.encrypted_static)
    c, k = wg_kdf(c, wg_dh(cfg.server_private_key, cfg.target_public_key), 2)
    init.encrypted_timestamp = aead_encrypt(k, bytes(4) + struct.pack("<Q", 0),
                                            wg_timestamp(), h)
    h = wg_hash(h + init.encrypted_timestamp)

    # mac1 — transcript-independent, stays valid unless mac1 itself deviates
    if mac1_fn is None:
        key = wg_hash(wg_label_mac1() + cfg.target_public_key)
        prefix = bytes(Wireguard(message_type=1) / init)[:INIT_MAC1_PREFIX_LEN]
        init.mac1 = wg_mac(key, prefix)
    else:
        init.mac1 = mac1_fn(init, cfg)

    return bytes(Wireguard(message_type=1) / init), init, \
        {"e_priv": e_priv, "s_priv": cfg.server_private_key, "c": c, "h": h}


# -------------------------------------------------------------------- cases

def case(**kw):
    return kw


NEGATIVE_CASES = [
    {"id": "N1", "name": "construction_constant", "refs": "A1-9",
     "desc": "CONSTRUCTION literal 'IKpsk0' (same length, one char)",
     "kw": case(construction=b"Noise_IKpsk0_25519_ChaChaPoly_BLAKE2s")},
    {"id": "N2", "name": "identifier_constant", "refs": "A1-9",
     "desc": "IDENTIFIER literal NDSS-era 'WireGuard v0 ...'",
     "kw": case(identifier=b"WireGuard v0 zx2c4 Jason@zx2c4.com")},
    {"id": "N3", "name": "construction_ndss2017", "refs": "A1-9",
     "desc": "CONSTRUCTION literal NDSS-2017 'Noise_IK_...' (no psk2)",
     "kw": case(construction=b"Noise_IK_25519_ChaChaPoly_BLAKE2s")},
    {"id": "N4", "name": "kdf_output_selection", "refs": "A1-4",
     "desc": "static-step AEAD key = HKDF block t1 (chain key) instead of t2",
     "kw": case(static_key_pick=0)},
    {"id": "N5", "name": "kdf_hmac_sha256", "refs": "A1-4/A1-3",
     "desc": "static-step KDF uses HMAC-SHA256 instead of HMAC-BLAKE2s",
     "kw": case(static_kdf=kdf_hmac_sha256)},
    {"id": "N6", "name": "aead_nonce_encoding", "refs": "A1-10/A1-2",
     "desc": "static nonce 0^32||BE64(1) instead of 0^32||LE64(0)",
     "kw": case(static_counter=1, static_nonce_be=True)},
    {"id": "N7", "name": "dh_wrong_point", "refs": "A1-1",
     "desc": "static-step DH against a non-peer Curve25519 point",
     "kw": case(static_dh_peer="WRONG_POINT")},  # resolved at runtime
    {"id": "N8", "name": "mac1_blake2b", "refs": "A1-5",
     "desc": "mac1 = keyed-BLAKE2b-16 instead of keyed-BLAKE2s-16",
     "kw": case(mac1_fn=mac1_blake2b)},
    {"id": "N9", "name": "mac1_label_variant", "refs": "A1-9/D-1",
     "desc": "mac1 key from LABEL 'mac2----' instead of 'mac1----'",
     "kw": case(mac1_fn=mac1_label_variant)},
]


# ------------------------------------------------------------------ oracles

def run_negative(driver, case_def, cfg, timeout, ignore_keepalives=False):
    """Send one primitive-deviant initiation, judge the silence window.

    Returns (verdict, detail, pkt, addr); pkt/addr are None on silence.
    """
    kw = dict(case_def["kw"])
    if kw.get("static_dh_peer") == "WRONG_POINT":
        _, junk_pub = wg_dh_generate()  # valid curve point, not the peer's
        kw["static_dh_peer"] = junk_pub
    pkt_bytes, _init, _secrets = build_initiation(cfg, **kw)

    driver.drain_all()
    driver.send(pkt_bytes)
    violation = expect_silence(driver, timeout, ignore_keepalives=ignore_keepalives)
    if violation is None:
        return "PASS", "silent", None, None
    pkt, note, addr = violation
    verdict = "FAIL" if isinstance(pkt.payload, WireguardResponse) else "INFO"
    return verdict, note, pkt, addr


def verify_response_chain(sec: dict, resp, psk: bytes):
    """§5.4.3 response chain, restarted from OUR initiation's post-timestamp
    (c, h). The empty-payload AEAD only verifies if the peer derived the exact
    same chain (Curve25519 DHs + BLAKE2s + HKDF + constants + AEAD + PSK).

    Returns (ok, detail, transport) with transport = (h, t_send, t_recv) on
    success — the keys/indices needed to finish P1 and exchange data.
    """
    try:
        c, h = sec["c"], sec["h"]
        e_pub_r = bytes(resp.unencrypted_ephemeral)
        c = wg_kdf(c, e_pub_r, 1)
        h = wg_hash(h + e_pub_r)
        c = wg_kdf(c, wg_dh(sec["e_priv"], e_pub_r), 1)
        c = wg_kdf(c, wg_dh(sec["s_priv"], e_pub_r), 1)
        c, _t, k = wg_kdf(c, psk, 3)
        h = wg_hash(h + _t)
        empty = wg_aead_decrypt(k, 0, bytes(resp.encrypted_nothing), h)
        if len(empty) != 0:
            return False, "empty plaintext is not empty", None
        h = wg_hash(h + bytes(resp.encrypted_nothing))
        t_send, t_recv = wg_kdf(c, b"", 2)
        return True, "response empty-AEAD verifies under the spec chain", \
            (h, t_send, t_recv)
    except Exception as exc:  # AEAD tag failure / structure error
        return False, f"chain mismatch: {type(exc).__name__}: {exc}", None


def run_positive(driver, cfg):
    """Spec-compliant handshake via the same builder; every crypto property
    of the target's response re-derived from scratch (§5.4.3) and checked,
    then a transport echo round-trip on the derived keys."""
    checks = []  # (name, refs, ok, detail)
    psk = cfg.preshared_key or bytes(32)

    init_bytes, _init, sec = build_initiation(cfg)  # no deviation -> spec path
    if len(init_bytes) != 148:
        checks.append(("initiation_frame_148B", "A2-5", False, f"{len(init_bytes)}B"))
        return checks, False

    driver.drain_all()
    driver.pace_handshakes()
    driver.send(init_bytes)

    deadline = time.monotonic() + 5.0
    resp_pkt = None
    while time.monotonic() < deadline:
        pkt, addr = driver.recv_wg(timeout=max(0.1, deadline - time.monotonic()))
        if pkt is None:
            break
        if isinstance(pkt.payload, WireguardResponse):
            resp_pkt, resp_addr = pkt, addr
            break
        if isinstance(pkt.payload, WireguardCookieReply):
            checks.append(("handshake_responder_reply", "A5-1", False,
                           "cookie reply (load state) instead of processing"))
            return checks, False
    if resp_pkt is None:
        checks.append(("handshake_responder_reply", "A4-7", False,
                       "no response to a spec-compliant initiation"))
        return checks, False
    checks.append(("handshake_responder_reply", "A4-7", True, "response received"))

    resp = resp_pkt.payload
    checks.append(("response_frame_92B", "A2-5",
                   len(bytes(resp_pkt)) == 92, f"{len(bytes(resp_pkt))}B"))
    checks.append(("response_receiver_index", "A2-10",
                   int(resp.receiver_index) == int(_init.sender_index),
                   f"rx={int(resp.receiver_index)} want={int(_init.sender_index)}"))
    our_pub = get_public_key_from_private_key(cfg.server_private_key)
    ok_mac1 = bytes(calc_mac_1(resp, our_pub)) == bytes(resp.mac1)
    checks.append(("response_mac1_keyed_blake2s_label", "A1-5/D-1", ok_mac1,
                   "mac1 == MAC(HASH('mac1----'+S_i_pub), prefix)"))

    # §5.4.3 response chain re-derived from OUR initiation's (c, h)
    ok_chain, detail, transport = verify_response_chain(sec, resp, psk)
    checks.append(("response_chain_decrypts", "A1-1..A1-4/A1-9", ok_chain, detail))
    if not ok_chain:
        return checks, False

    # Derived transport keys: complete P1, then echo through the tunnel
    _h, t_send, t_recv = transport
    session = WgSecureSessionShim(t_send, t_recv, int(resp.sender_index))

    keepalive = session.encapsulate(b"")  # counter 0, zero-length inner
    driver.send(bytes(keepalive), addr=resp_addr)

    payload = b"A1-P0-echo-%d" % int(time.time())
    req = (IP(src=cfg.server_wg_ip, dst=cfg.target_wg_ip)
           / UDP(sport=cfg.echo_port, dport=cfg.echo_port)
           / Raw(load=payload))
    driver.send(bytes(session.encapsulate(bytes(req))), addr=resp_addr)

    ok_echo, detail = False, "no inner reply"
    deadline = time.monotonic() + 5.0
    while time.monotonic() < deadline:
        pkt, _addr = driver.recv_wg(timeout=max(0.1, deadline - time.monotonic()))
        if pkt is None:
            break
        if isinstance(pkt.payload, WireguardResponse):
            continue  # retransmit of the handshake we just completed
        inner = session.decapsulate(pkt)
        if inner is None:
            continue  # keepalive
        if inner.haslayer(Raw) and bytes(inner[Raw].load) == payload:
            ok_echo, detail = True, "echo round-trip through tunnel"
            break
        detail = f"unexpected inner packet: {inner.summary()}"
        break
    checks.append(("transport_echo_roundtrip", "A1-1..A1-4 (symmetric)", ok_echo, detail))
    return checks, ok_echo


class WgSecureSessionShim:
    """Minimal active-initiator transport codec for P0 (counter discipline
    per §5.4.6): built from the keys we derived ourselves, no library state."""

    def __init__(self, t_send, t_recv, peer_index):
        self.t_send, self.t_recv = t_send, t_recv
        self.peer_index = peer_index
        self.ctr_send = 1  # counter 0 is the completing keepalive
        self.ctr_recv = 0

    def encapsulate(self, inner: bytes) -> Wireguard:
        pkt = WireguardTransport()
        pkt.receiver_index = self.peer_index
        pkt.counter = self.ctr_send
        pkt.encrypted_encapsulated_packet = wg_aead_encrypt(
            self.t_send, self.ctr_send, inner, b"")
        self.ctr_send += 1
        return Wireguard(message_type=4) / pkt

    def decapsulate(self, pkt):
        """Decrypt one transport message; None for keepalives."""
        tp = pkt.payload
        if not isinstance(tp, WireguardTransport):
            return None
        plain = wg_aead_decrypt(self.t_recv, int(tp.counter),
                                bytes(tp.encrypted_encapsulated_packet), b"")
        self.ctr_recv = max(self.ctr_recv, int(tp.counter)) + 1
        if len(plain) == 0:
            return None
        return IP(plain) if plain[0] >> 4 == 4 else None


# -------------------------------------------------------------------- main

def run_selftest() -> int:
    """Offline builder check: feed the spec-path initiation to a black_noise
    WgSecureSession (reference responder, no network) and verify (a) it is
    accepted, (b) our §5.4.3 re-derivation agrees with the reference response.
    Guards the whole suite against builder bugs — an earlier version of this
    builder missed the H ‖= ephemeral mix-in and only P0 caught it."""
    # targets/shared key material (see target.py): the target's
    # PRIVATE key lets the reference responder decrypt what we built.
    target_priv = base64.b64decode("yPjffkEFH3SAerBEgKuM1mnp7I2Y5TEb2Y9aKzTmwWU=")
    cfg = get_target("ubuntu2204-self")

    init_bytes, init_pkt, sec = build_initiation(cfg)
    responder = WgSecureSession(server_private_key=target_priv)
    responder.send_cookie = False
    try:
        reply = responder.handle_packet(Wireguard(init_bytes))
    except Exception as exc:
        print(f"selftest FAIL: reference responder rejected the spec-path "
              f"initiation: {type(exc).__name__}: {exc}")
        return 1
    if not isinstance(reply.payload, WireguardResponse):
        print(f"selftest FAIL: reference responder replied with "
              f"{type(reply.payload).__name__}, expected a response")
        return 1

    resp = reply.payload
    ok, detail, _ = verify_response_chain(sec, resp, bytes(32))
    print(f"selftest {'OK' if ok else 'FAIL'}: builder spec path accepted; "
          f"response-chain re-derivation {detail}")
    return 0 if ok else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--selftest", action="store_true",
                        help="offline: validate the builder against the "
                             "reference state machine, no target, no reset")
    parser.add_argument("--target", required=True,
                        choices=["ubuntu2204-self", "ubuntu2204",
                                 "boringtun-lab", "wireguard-go-lab", "wireguard-lwip-lab", "netbsd-lab", "openbsd-lab", "freebsd-lab", "wireguard-nt-lab"])
    parser.add_argument("--timeout", type=float, default=SILENCE_DEFAULT,
                        help=f"silence window per negative case (default {SILENCE_DEFAULT}s)")
    parser.add_argument("--json", default=None,
                        help="result JSON path (default: results/a1_<target>.json)")
    args = parser.parse_args()

    if args.selftest:
        return run_selftest()

    cfg = get_target(args.target)
    # Local reset.sh backend runs `sudo -n` — pointless as root,
    # fatal without NOPASSWD otherwise; prefer direct execution under root.
    as_root = getattr(os, "geteuid", lambda: 0)() == 0
    driver = StateDriver(cfg, use_sudo=not as_root)

    results = {"test": "A1-crypto-primitive-binding", "target": args.target,
               "date": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
               "cases": [], "positive": {}, "all_pass": False}

    with driver:
        driver.reset()  # s0 — the whole battery shares this single baseline
        driver.drain_all()
        print(f"== A1 crypto-primitive binding — {args.target} "
              f"(s0 restored, silence window {args.timeout}s) ==")

        absorbed, notes, answered = precharge(driver, cfg)
        results["precharge"] = {"absorbed": absorbed, "notes": notes,
                                "answered": answered}
        if absorbed:
            print(f"[pre] absorbed target-side reactions: "
                  f"{', '.join(f'{k}x{v}' for k, v in absorbed.items())}"
                  + (" — retry loop ANSWERED, background session exists"
                     if answered else ""))
            for note in notes:
                print(f"      {note}")
        else:
            print("[pre] nothing to absorb (quiet target)")

        any_fail = False
        for case_def in NEGATIVE_CASES:
            for attempt in range(3):  # retry cases polluted by stray handshakes
                try:
                    verdict, detail, pkt, pkt_addr = run_negative(
                        driver, case_def, cfg, args.timeout,
                        ignore_keepalives=answered)
                except StateDriverError as exc:
                    verdict, detail, pkt, pkt_addr = "ERROR", str(exc), None, None
                if verdict == "INFO" and pkt is not None \
                        and isinstance(pkt.payload, WireguardInitiation):
                    for note in settle_stray(driver, cfg, pkt, pkt_addr):
                        print(f"      [settle] {note}")
                    print(f"      [retry] {case_def['id']} after stray-handshake settle")
                    continue
                break
            line = (f"[{case_def['id']}] {case_def['name']:<24} {case_def['refs']:<11} "
                    f"{verdict:<5} {detail}")
            print(line)
            results["cases"].append({"id": case_def["id"], "name": case_def["name"],
                                     "refs": case_def["refs"], "desc": case_def["desc"],
                                     "verdict": verdict, "detail": detail,
                                     "attempts": attempt + 1})
            if verdict == "FAIL":
                any_fail = True
            if verdict == "INFO" and pkt is not None and \
                    isinstance(pkt.payload, WireguardCookieReply):
                print("    ! load state triggered — remaining silence verdicts may "
                      "degrade to cookie replies (B1-3); continuing anyway")
            time.sleep(CASE_GAP)

        checks_ok = True
        try:
            checks, checks_ok = run_positive(driver, cfg)
        except StateDriverError as exc:
            checks = [("positive_run", "A1", False, str(exc))]
        for name, refs, ok, detail in checks:
            print(f"[P0 ] {name:<24} {refs:<11} "
                  f"{'PASS' if ok else 'FAIL':<5} {detail}")
            results["positive"][name] = {"refs": refs, "ok": ok, "detail": detail}
        if not checks_ok:
            any_fail = True
            print("    ! P0 failed AFTER the negative battery — silence verdicts "
                  "above may be target-death or builder artifacts; re-run before "
                  "trusting them")

        results["all_pass"] = not any_fail

    out_path = Path(args.json) if args.json else HERE / "results" / f"a1_{args.target}.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"results -> {out_path}")
    return 0 if not any_fail else 1


if __name__ == "__main__":
    sys.exit(main())
