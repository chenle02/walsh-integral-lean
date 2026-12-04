#!/usr/bin/env python3
"""Mutation tests for scripts/check_palomar_defs.py.

Each case changes the guarded files in memory, never on disk, and expects the guard to refuse the
change; the unchanged files must pass. Every case first checks that its edit applies, so a case
cannot pass by changing nothing. Exit status 0 means every case behaved as expected.
"""

import importlib.util
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
SPEC = importlib.util.spec_from_file_location(
    "check_palomar_defs", Path(__file__).resolve().parent / "check_palomar_defs.py")
guard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(guard)
ORIGINAL = {key: (guard.ROOT / rel).read_bytes() for key, rel in guard.FILES.items()}
HEADING = guard.HEADING.encode()
PROOF_LINE = b"  exact WalshIntegral.Integral.integral_walshL2 _ G\n"


def edit(key, old, new, count=1):
    old = old.encode() if isinstance(old, str) else old
    new = new.encode() if isinstance(new, str) else new

    def mutate(files):
        if old not in files[key]:
            raise AssertionError(f"case setup: {old!r} not found in {key}")
        files[key] = files[key].replace(old, new, count)
    return mutate


def both(*mutations):
    def mutate(files):
        for m in mutations:
            m(files)
    return mutate


def append(key, data):
    def mutate(files):
        files[key] = files[key] + data
    return mutate


def config(change):
    def mutate(files):
        doc = json.loads(files["config"])
        change(doc)
        files["config"] = (json.dumps(doc, indent=2, ensure_ascii=False) + "\n").encode()
    return mutate


def swap_first_two(doc):
    names = doc["theorem_names"]
    names[0], names[1] = names[1], names[0]


CASES = [
    # Defs
    ("defs: a definition changed",
     edit("defs", "Lp ℝ 2 timeSpaceVolume", "Lp ℝ 3 timeSpaceVolume")),
    ("defs: extra import", edit("defs", "public import Mathlib\n",
                                "public import Mathlib\nimport WalshIntegral\n")),
    ("defs: CRLF line ending", edit("defs", b"\n", b"\r\n")),
    ("challenge and defs: same CRLF in both", both(edit("challenge", b"\n", b"\r\n"),
                                                   edit("defs", b"\n", b"\r\n"))),
    ("challenge: a proof filled in", edit("challenge", "  sorry\n", "  exact trivial\n")),
    # Solution statements section
    ("solution: statement changed", edit("solution", "(hp : 2 ≤ p)", "(hp : 1 ≤ p)")),
    ("solution: docstring changed", edit("solution", "**Mean zero.**", "**Mean zero, a.s.**")),
    ("solution: CRLF in a docstring line (review 2)",
     edit("solution", b"standard Gaussian measures\n", b"standard Gaussian measures\r\n")),
    ("solution: theorem appended at the end",
     append("solution", b"\ntheorem extra : True := trivial\n")),
    ("solution: invalid UTF-8", append("solution", b"\xff")),
    # Solution header
    ("header: theorem before the heading (review 2)",
     edit("solution", HEADING, b"theorem extra : True := True.intro\n\n" + HEADING)),
    ("header: open line before the heading",
     edit("solution", HEADING, b"open Classical\n\n" + HEADING)),
    ("header: option changed", edit("solution", "set_option autoImplicit false",
                                    "set_option autoImplicit true")),
    ("header: second docstring", edit("solution", HEADING, b"/-! note -/\n\n" + HEADING)),
    ("header: import added", edit("solution", "import WalshIntegralPalomarBridge\n",
                                  "import WalshIntegralPalomarBridge\nimport Mathlib\n")),
    # Solution proofs
    ("proof: sorry", edit("solution", PROOF_LINE, b"  sorry\n")),
    ("proof: admit (review 2)", edit("solution", PROOF_LINE, b"  admit\n")),
    ("proof: native_decide", edit("solution", PROOF_LINE, b"  native_decide\n")),
    # Comparator configuration
    ("config: a theorem missing", config(lambda d: d["theorem_names"].pop())),
    ("config: extra theorem",
     config(lambda d: d["theorem_names"].append("WalshIntegralPalomar.extra"))),
    ("config: two theorems swapped", config(swap_first_two)),
    ("config: wrong solution module",
     config(lambda d: d.update(solution_module="WalshIntegralSolution"))),
    ("config: wrong namespace", config(lambda d: d.update(theorem_names=[
        n.replace("WalshIntegralPalomar.", "WalshIntegral.") for n in d["theorem_names"]]))),
]


def main() -> int:
    bad = []
    errors, _ = guard.check(dict(ORIGINAL))
    print(f"{'unchanged files':48s} {'pass' if not errors else 'REFUSED'} (expected pass)")
    if errors:
        bad.append("unchanged files")
    for name, mutate in CASES:
        files = dict(ORIGINAL)
        mutate(files)
        errors, _ = guard.check(files)
        print(f"{name:48s} {'refused' if errors else 'ACCEPTED'} (expected refused)"
              + (f": {errors[0][:70]}" if errors else ""))
        if not errors:
            bad.append(name)
    print(f"{len(CASES) + 1 - len(bad)} of {len(CASES) + 1} cases as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
