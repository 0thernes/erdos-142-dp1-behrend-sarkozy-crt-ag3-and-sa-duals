#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Static & Dynamic Lean 4.36.0 Trust-Base Auditor for 0TH-2026-106.
Checks:
  1. Zero `sorry`, `admit`, `native_decide`, `decide +native`, `unsafe`, `partial`,
     `@[extern]`, `@[implemented_by]`, or custom `axiom` declarations in all .lean files.
  2. VerifyAxioms output strictly subset of {propext, Classical.choice, Quot.sound}
     (ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler).
  3. Live negative tamper test: proves Lean 4.36.0 rejects a deliberately false theorem
     with non-zero exit code.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bdecide\s*\+native\b", "decide +native"),
    (r"(?m)^\s*axiom\s+", "custom axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bpartial\s+def\b", "partial def"),
    (r"@\[extern\b", "@[extern]"),
    (r"@\[implemented_by\b", "@[implemented_by]"),
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def audit_lean_sources() -> int:
    lean_files = sorted(ROOT.glob("*.lean")) + sorted((ROOT / "Wave8Crowns").glob("*.lean"))
    assert lean_files, "No .lean files found!"
    for lf in lean_files:
        cleaned = strip_comments(lf.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN:
            if re.search(pat, cleaned):
                raise AssertionError(f"Forbidden token `{label}` found in {lf.relative_to(ROOT)}")
    print(f"[PASS] Static source audit: {len(lean_files)} .lean files clean (0 sorry/admit/native_decide/axiom/unsafe).")
    return len(lean_files)


def audit_verify_axioms() -> int:
    proc = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout + "\n" + proc.stderr
    # Join wrapped axiom blocks cleanly
    normalized = re.sub(r"\n\s+", " ", out)
    count = 0
    for line in normalized.splitlines():
        m_none = re.search(r"'([^']+)' does not depend on any axioms", line)
        m_some = re.search(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        if m_none:
            count += 1
        elif m_some:
            thm = m_some.group(1)
            axs = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                raise AssertionError(f"Disallowed axioms on {thm}: {sorted(bad)}")
            count += 1
    assert count >= 66, f"Expected >= 66 audited declarations, found {count}"
    # Verify committed audit_artifacts/verify_axioms_output.txt matches strictly
    art = ROOT / "audit_artifacts" / "verify_axioms_output.txt"
    if art.exists():
        art_text = art.read_text(encoding="utf-8").replace("\r\n", "\n").strip()
        live_text = proc.stdout.replace("\r\n", "\n").strip()
        assert art_text == live_text, "audit_artifacts/verify_axioms_output.txt drifted from live VerifyAxioms.lean!"
    print(f"[PASS] Dynamic #print axioms audit: {count}/{count} declarations strictly within {{propext, Classical.choice, Quot.sound}}.")
    return count


def negative_tamper_test() -> None:
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", dir=str(ROOT), delete=False, encoding="utf-8") as tf:
        tf.write("import Wave8Crowns\ntheorem tamper_must_fail : (1 : Nat) = 2 := by decide\n")
        tpath = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tpath)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, "Tamper test MUST fail Lean kernel typechecking!"
        print(f"[PASS] Live negative Lean tamper test rejected with exit code {proc.returncode}.")
    finally:
        tpath.unlink(missing_ok=True)


def main() -> int:
    audit_lean_sources()
    audit_verify_axioms()
    negative_tamper_test()
    print("LEAN 4.36.0 TRUST-BASE AUDIT PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
