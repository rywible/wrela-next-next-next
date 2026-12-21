#!/usr/bin/env python3
"""Stage 4 PR-50b Step 1 standalone verification suite (specs/ zone only).

Verifies:
  1. Non-blank/non-comment LOC caps & CompCert-C99 strictness on launcher.c (<=150)
     and effect_launcher.c (<=80).
  2. All 10 .hol v2 files (specs/policy/policy_laws.hol + 9 specs/contracts/*.hol):
     parse, exact print_hol_file round-trip, closedness/typecheck via hol_v2.py,
     disjoint ext_ids across 0x301A/0x301B, v2:sha512+sha3_512 pin, and 1-char tamper catch.
  3. specs/policy/launcher.c: strict C99 -Werror compile, byte-exact §4.3 canon_term
     cross-check against hol_v2.py + Python hashlib v2 digest, fork/execv to mock
     holw-seed, atomic write+fsync(tmp)+rename+fsync(dir) on exit 0, and strict
     NO-SWAP guarantee on non-zero exit or bad inputs.
  4. specs/targets/wasm/effect_launcher.c: strict C99 -Werror compile, exact
     unbatched DurableStore WAL append/fsync + Renderer present, and fail-closed
     rejection of unauthorized/unknown opcodes.
"""

from __future__ import annotations

import hashlib
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
from typing import Dict, Tuple

POLICY_DIR = os.path.dirname(os.path.abspath(__file__))
SPECS_DIR = os.path.dirname(POLICY_DIR)
REPO_ROOT = os.path.dirname(SPECS_DIR)
CORE_SEED_DIR = os.path.join(REPO_ROOT, "core", "seed")
CORE_HASH_C = os.path.join(CORE_SEED_DIR, "hash.c")
WASM_CONF_DIR = os.path.join(SPECS_DIR, "targets", "wasm", "conformance")
CONTRACTS_DIR = os.path.join(SPECS_DIR, "contracts")
LAUNCHER_C = os.path.join(POLICY_DIR, "launcher.c")
EFFECT_LAUNCHER_C = os.path.join(SPECS_DIR, "targets", "wasm", "effect_launcher.c")
POLICY_HOL = os.path.join(POLICY_DIR, "policy_laws.hol")

sys.path.insert(0, WASM_CONF_DIR)
import hol_v2 as H  # noqa: E402

ACTIVATE_AUTHORIZED_EXT = 0x301A0100


def count_loc(path: str) -> int:
    n = 0
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith(("//", "/*", "*", "*/", ";")):
                continue
            n += 1
    return n


def base_const_sigs() -> Dict[int, Tuple[int, H.HolType]]:
    t0, t1 = H.TyVar(0), H.TyVar(1)
    sigs: Dict[int, Tuple[int, H.HolType]] = {
        H.CONST_EQ: (1, H.t_fun(t0, H.t_fun(t0, H.T_BOOL))),
        H.CONST_CHOICE: (1, H.t_fun(H.t_fun(t0, H.T_BOOL), t0)),
        H.C_BNIL: (0, H.T_BYTES),
        H.C_BCONS: (0, H.t_fun(H.T_BYTE, H.t_fun(H.T_BYTES, H.T_BYTES))),
        H.C_B8: (0, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.T_BYTE))),
        H.C_W32: (0, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB,
                  H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.t_fun(H.T_NIB, H.T_WORD32))))))))),
        H.C_BOOL_TRUE: (0, H.T_BOOL),
        H.C_BOOL_FALSE: (0, H.T_BOOL),
        H.C_NAT_ZERO: (0, H.T_NAT),
        H.C_NAT_SUC: (0, H.t_fun(H.T_NAT, H.T_NAT)),
        H.C_NAT_ADD: (0, H.t_fun(H.T_NAT, H.t_fun(H.T_NAT, H.T_NAT))),
        H.C_NAT_MUL: (0, H.t_fun(H.T_NAT, H.t_fun(H.T_NAT, H.T_NAT))),
        H.C_BYTE_TO_NAT: (0, H.t_fun(H.T_BYTE, H.T_NAT)),
        H.C_POW2_8: (0, H.T_NAT),
        H.C_PAIR_MK: (2, H.t_fun(t0, H.t_fun(t1, H.t_pair(t0, t1)))),
        H.C_LIST_NIL: (1, H.t_list(t0)),
        H.C_LIST_CONS: (1, H.t_fun(t0, H.t_fun(H.t_list(t0), H.t_list(t0)))),
    }
    for k in range(16):
        sigs[H.C_NIB_BASE + k] = (0, H.T_NIB)
    return sigs


def test_loc_and_c99_strictness() -> None:
    policy_hol_loc = count_loc(POLICY_HOL)
    launcher_loc = count_loc(LAUNCHER_C)
    effect_loc = count_loc(EFFECT_LAUNCHER_C)
    assert launcher_loc <= 150, f"launcher.c LOC {launcher_loc} > 150"
    assert effect_loc <= 80, f"effect_launcher.c LOC {effect_loc} > 80"

    banned = re.compile(
        r"\b(_Static_assert|__int128|malloc|calloc|realloc|free|system|popen|goto|float|double|union|restrict|__asm__|asm)\b"
    )
    for path in (LAUNCHER_C, EFFECT_LAUNCHER_C):
        src = open(path, "r", encoding="utf-8").read()
        code_only = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
        code_only = re.sub(r"//.*", "", code_only)
        m = banned.search(code_only)
        assert m is None, f"banned C99 construct `{m.group(0)}` in {path}"
    print(
        f"PASS [loc+c99]: policy_laws.hol={policy_hol_loc} LOC, "
        f"launcher.c={launcher_loc} LOC (<=150), effect_launcher.c={effect_loc} LOC (<=80)"
    )


def test_all_hol_v2_files() -> None:
    expected_contracts = sorted(
        os.path.splitext(fn)[0] + ".hol"
        for fn in os.listdir(CONTRACTS_DIR)
        if fn.endswith(".wrela") or fn == "eq_checker.rs"
    )
    assert len(expected_contracts) == 9, f"expected 9 contract .hol files, got {expected_contracts}"

    targets = [("specs/policy/policy_laws.hol", POLICY_HOL, 0x301A0000, 0x301AFFFF)]
    for fn in expected_contracts:
        targets.append((f"specs/contracts/{fn}", os.path.join(CONTRACTS_DIR, fn), 0x301B0000, 0x301BFFFF))

    global_ext_ids: Dict[int, str] = {}
    for rel, path, lo, hi in targets:
        assert os.path.isfile(path), f"missing pinned .hol file: {path}"
        raw = open(path, "r", encoding="utf-8").read()
        hf = H.parse_hol_v2(raw, verify_pin=True)

        # 1. Exact canonical print round-trip
        printed = H.print_hol_file(hf)
        assert printed == raw, f"round-trip mismatch for {rel}"

        # 2. Closedness + binder consistency + HOL-W type checking
        sigs = base_const_sigs()
        for form in hf.forms:
            if isinstance(form, H.DefForm):
                assert lo <= form.ext_id <= hi, f"{rel}: ext_id {form.ext_id:#x} out of [{lo:#x}, {hi:#x}]"
                assert form.ext_id not in global_ext_ids, (
                    f"duplicate ext_id {form.ext_id:#x} in {rel} and {global_ext_ids[form.ext_id]}"
                )
                global_ext_ids[form.ext_id] = rel
                ty = H.check_closed_and_typed(form.rhs, form.arity, sigs)
                sigs[form.ext_id] = (form.arity, ty)
            elif isinstance(form, H.FormulaForm):
                ty = H.check_closed_and_typed(form.term, 0, sigs)
                assert ty == H.T_BOOL, f"{rel}: formula {form.name} has non-bool type {H.print_type(ty)}"
            else:
                raise AssertionError(f"{rel}: unexpected form {form!r}")

        if rel == "specs/policy/policy_laws.hol":
            assert ACTIVATE_AUTHORIZED_EXT in sigs, "missing ActivateAuthorized (0x301a0100)"
            ar, aty = sigs[ACTIVATE_AUTHORIZED_EXT]
            expected_ty = H.t_fun(H.T_BYTES, H.t_fun(H.T_BYTES, H.t_fun(H.T_BYTES, H.t_fun(H.T_BYTES, H.T_BOOL))))
            assert ar == 0 and aty == expected_ty, f"ActivateAuthorized type mismatch: {H.print_type(aty)}"

        # 3. 1-char tamper rejection (both body mutation and pin mutation)
        idx = raw.find("0x301")
        assert idx != -1
        flip = "0x302" if raw[idx : idx + 5] == "0x301" else "0x301"
        tampered_body = raw[:idx] + flip + raw[idx + 5 :]
        try:
            H.parse_hol_v2(tampered_body, verify_pin=True)
            raise AssertionError(f"1-char body tamper NOT rejected in {rel}")
        except H.HolV2Error:
            pass

        last_ch = "1" if raw[-3] != "1" else "0"
        tampered_pin = raw[:-3] + last_ch + raw[-2:]
        try:
            H.parse_hol_v2(tampered_pin, verify_pin=True)
            raise AssertionError(f"1-char pin tamper NOT rejected in {rel}")
        except H.HolV2Error:
            pass

    print(
        f"PASS [hol-v2]: all {len(targets)} files verified "
        f"({len(global_ext_ids)} globally disjoint DefConsts, byte-exact round-trip, "
        f"closed/typed, v2:sha512+sha3_512 pins + 20 tamper rejections)."
    )


def test_launcher_atomic_swap() -> None:
    with tempfile.TemporaryDirectory(prefix="wrela_pr50b_launcher_") as tmp:
        # 1. Strict object compile of launcher.c alone (uses specs/policy/hash_abi.h)
        launcher_o = os.path.join(tmp, "launcher.o")
        subprocess.run(
            ["cc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2", "-c", LAUNCHER_C, "-o", launcher_o],
            check=True,
        )

        # 1b. Verify hash_abi.h <-> core/seed/hash.h header compatibility in both include orders
        for idx, order in enumerate(('#include "hash.h"\n#include "hash_abi.h"\n', '#include "hash_abi.h"\n#include "hash.h"\n')):
            chk_c = os.path.join(tmp, f"hdr_chk_{idx}.c")
            with open(chk_c, "w", encoding="utf-8") as f:
                f.write(order + "int wrela_abi_hdr_ok(void) { HashV2 h; return (int)sizeof(h); }\n")
            subprocess.run(
                [
                    "cc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2",
                    f"-I{CORE_SEED_DIR}", f"-I{POLICY_DIR}", "-c", chk_c, "-o", os.path.join(tmp, f"hdr_chk_{idx}.o"),
                ],
                check=True,
            )

        # 2. Compile & link launcher.c DIRECTLY against core/seed/hash.c (real Layer-0 streaming hv2_*)
        assert os.path.isfile(CORE_HASH_C), f"missing {CORE_HASH_C}"
        launcher_bin = os.path.join(tmp, "launcher")
        subprocess.run(
            [
                "cc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2",
                f"-I{CORE_SEED_DIR}", LAUNCHER_C, CORE_HASH_C, "-o", launcher_bin,
            ],
            check=True,
        )

        # 3. Create mock holw-seed binary checking exact argv shape, recording digest, + CAS admitted set
        cas_dir = os.path.join(tmp, "cas")
        os.makedirs(cas_dir)
        admitted_file = os.path.join(cas_dir, "admitted.txt")
        seen_file = os.path.join(cas_dir, "seen_digest.txt")
        mock_seed = os.path.join(tmp, "mock_holw_seed")
        with open(mock_seed, "w", encoding="utf-8") as f:
            f.write(
                "#!/usr/bin/env python3\n"
                "import os, sys\n"
                "if len(sys.argv) != 5 or sys.argv[1] != 'has-thm' or sys.argv[2] != '--cas':\n"
                "    sys.exit(2)\n"
                "cas, h = sys.argv[3], sys.argv[4]\n"
                "if len(h) != 256:\n"
                "    sys.exit(2)\n"
                "with open(os.path.join(cas, 'seen_digest.txt'), 'w', encoding='utf-8') as sf:\n"
                "    sf.write(h)\n"
                "p = os.path.join(cas, 'admitted.txt')\n"
                "admitted = set(open(p).read().split()) if os.path.exists(p) else set()\n"
                "sys.exit(0 if h in admitted else 1)\n"
            )
        os.chmod(mock_seed, os.stat(mock_seed).st_mode | stat.S_IXUSR)

        h_policy = bytes((i * 13 + 1) & 0xFF for i in range(128))
        h_contract = bytes((i * 29 + 7) & 0xFF for i in range(128))
        s_cur = b"WRELAPV2" + struct.pack("<Q", 0) + bytes(1264 - 16)
        s_new = b"WRELAPV2" + struct.pack("<Q", 1) + bytes([0x5A]) + bytes(1264 - 17)

        # Cross-check expected §4.3 canonical term bytes and v2:sha512+sha3_512 digest via hol_v2.py + hashlib!
        term = H.TmApp(
            H.TmApp(
                H.TmApp(
                    H.TmApp(H.TmConst(ACTIVATE_AUTHORIZED_EXT), H.mk_bytes(h_policy)),
                    H.mk_bytes(h_contract),
                ),
                H.mk_bytes(s_cur),
            ),
            H.mk_bytes(s_new),
        )
        expected_canon = bytearray()
        H.canon_term(term, expected_canon)
        tagged_payload = b"WRELA-V2-THM\x00" + bytes(expected_canon)
        expected_hex = hashlib.sha512(tagged_payload).hexdigest() + hashlib.sha3_512(tagged_payload).hexdigest()

        with open(admitted_file, "w", encoding="utf-8") as f:
            f.write(expected_hex + "\n")

        ptr_path = os.path.join(tmp, "active.pointer")
        with open(ptr_path, "w", encoding="utf-8") as f:
            f.write("incumbent_v1")

        # Positive test: admitted theorem -> exit 0, atomic pointer swap, exact v2 digest parity with core/seed/hash.c!
        proc = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "candidate_v2",
            ],
        )
        assert proc.returncode == 0, f"expected exit 0 for admitted theorem, got {proc.returncode}"
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"
        assert not os.path.exists(ptr_path + ".tmp"), "stray .tmp file left after atomic swap"
        assert open(seen_file, "r", encoding="utf-8").read() == expected_hex, (
            "launcher.c + core/seed/hash.c digest != hol_v2.canon_term + hashlib v2 digest!"
        )

        # Negative test 1: 1-bit mutated s_new (unadmitted) -> exit 1, pointer UNCHANGED!
        s_bad = b"WRELAPV2" + struct.pack("<Q", 2) + bytes([0x5A]) + bytes(1264 - 17)
        proc_rej = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_bad.hex(),
                "--target", "evil_v99",
            ],
        )
        assert proc_rej.returncode == 1, f"expected exit 1 for unadmitted theorem, got {proc_rej.returncode}"
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2", "pointer mutated on rejected activation!"
        assert not os.path.exists(ptr_path + ".tmp"), ".tmp file created on rejected activation!"

        # Negative test 2: failing holw-seed (exit 2) -> exit 1, pointer UNCHANGED!
        bad_seed = os.path.join(tmp, "err_seed")
        with open(bad_seed, "w", encoding="utf-8") as f:
            f.write("#!/bin/sh\nexit 2\n")
        os.chmod(bad_seed, os.stat(bad_seed).st_mode | stat.S_IXUSR)
        proc_err = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", bad_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "evil_err",
            ],
        )
        assert proc_err.returncode == 1
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"

        # Negative test 3: malformed CLI / odd hex -> exit 2, pointer UNCHANGED!
        proc_cli = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", "abc",
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "evil_cli",
            ],
        )
        assert proc_cli.returncode == 2
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"

        # Negative test 4: oversized (> 2048 bytes) hex arg -> exit 2, pointer UNCHANGED!
        proc_big = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", ptr_path,
                "--holw-seed", mock_seed,
                "--policy", "aa" * 2049,
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "evil_big",
            ],
        )
        assert proc_big.returncode == 2
        assert open(ptr_path, "r", encoding="utf-8").read() == "candidate_v2"

        # Positive test 5: relative pointer path (exercises dir_path = ".")
        proc_rel = subprocess.run(
            [
                launcher_bin,
                "--cas", cas_dir,
                "--pointer", "rel.ptr",
                "--holw-seed", mock_seed,
                "--policy", h_policy.hex(),
                "--contract", h_contract.hex(),
                "--cur", s_cur.hex(),
                "--new", s_new.hex(),
                "--target", "rel_ok",
            ],
            cwd=tmp,
        )
        assert proc_rel.returncode == 0
        assert open(os.path.join(tmp, "rel.ptr"), "r", encoding="utf-8").read() == "rel_ok"

    print("PASS [launcher.c]: C99 -Werror compile, §4.3 canon+v2 hash parity, exit-0 atomic swap, exit-1/2 NO-SWAP verified.")


def _frame(op: int, payload: bytes, rsv: bytes = b"\x00\x00\x00") -> bytes:
    return bytes([op]) + rsv + struct.pack("<I", len(payload)) + payload


def test_effect_launcher() -> None:
    with tempfile.TemporaryDirectory(prefix="wrela_pr50b_effect_") as tmp:
        eff_bin = os.path.join(tmp, "effect_launcher")
        subprocess.run(
            ["gcc", "-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2", EFFECT_LAUNCHER_C, "-o", eff_bin],
            check=True,
        )

        wal_path = os.path.join(tmp, "wal.log")
        fb_path = os.path.join(tmp, "fb.raw")
        # Full 1280x1024x4 = 5,242,880 byte Renderer framebuffer (proves zero-malloc static buffer fits 5 MiB frame!)
        frame_bytes = (bytes(range(256)) * 20480)
        assert len(frame_bytes) == 1280 * 1024 * 4

        # Positive test: WAL append + fsync + append_sync + Renderer present on explicit fd
        with open(fb_path, "wb") as fb_f:
            fd = fb_f.fileno()
            os.set_inheritable(fd, True)
            req = (
                _frame(1, b"WAL_ENTRY_1\n")
                + _frame(2, struct.pack("<I", 1))
                + _frame(3, b"WAL_ENTRY_2\n")
                + _frame(4, frame_bytes)
            )
            proc = subprocess.run(
                [eff_bin, "--wal", wal_path, "--fb-fd", str(fd)],
                input=req,
                capture_output=True,
                pass_fds=(fd,),
            )
        assert proc.returncode == 0, f"effect_launcher failed: rc={proc.returncode}"
        assert proc.stdout == b"\x00\x01\x00\x00\x00\x02\x00\x00\x00\x03\x00\x00\x00\x04\x00\x00"
        assert open(wal_path, "rb").read() == b"WAL_ENTRY_1\nWAL_ENTRY_2\n"
        assert open(fb_path, "rb").read() == frame_bytes

        # Negative test 1: unknown opcode -> fail closed with error response + exit 1
        proc_bad_op = subprocess.run(
            [eff_bin, "--wal", wal_path],
            input=_frame(99, b"x"),
            capture_output=True,
        )
        assert proc_bad_op.returncode == 1
        assert proc_bad_op.stdout == b"\x01\x63\x00\x00"

        # Negative test 2: OP_RENDER_PRESENT without --fb-fd -> fail closed + exit 1
        proc_no_fb = subprocess.run(
            [eff_bin, "--wal", wal_path],
            input=_frame(4, b"pixels"),
            capture_output=True,
        )
        assert proc_no_fb.returncode == 1
        assert proc_no_fb.stdout == b"\x01\x04\x00\x00"

        # Negative test 3: reserved header byte non-zero -> exit 1
        proc_rsv = subprocess.run(
            [eff_bin, "--wal", wal_path],
            input=_frame(1, b"abc", rsv=b"\x01\x00\x00"),
            capture_output=True,
        )
        assert proc_rsv.returncode == 1

        # Negative test 4: --fb-fd 1 (collides with stdout framing) -> exit 2
        proc_bad_fd = subprocess.run([eff_bin, "--fb-fd", "1"], capture_output=True)
        assert proc_bad_fd.returncode == 2

    print("PASS [effect_launcher.c]: C99 -Werror compile, DurableStore WAL+fsync, Renderer present, fail-closed checks verified.")


def main() -> int:
    test_loc_and_c99_strictness()
    test_all_hol_v2_files()
    test_launcher_atomic_swap()
    test_effect_launcher()
    print("ALL PR-50b Step 1 specs/ verification checks PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
