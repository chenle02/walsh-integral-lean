#!/usr/bin/env python3
"""Mutation tests for scripts/check_palomar_defs.py.

Each case edits the guarded files in memory, never on disk. It passes only when its edit changed
the bytes of at least one file and the guard's errors include the case's expected diagnostic, so a
case cannot pass by changing nothing or by tripping an unrelated check. The unchanged files must
pass with no error. Exit status 0 means every case behaved as expected.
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
MARKER = guard.MARKER
SQ_LINE = b"  exact WalshIntegral.Integral.integral_sq_walshL2 _ G\n"
MEAN_LINE = b"  exact WalshIntegral.Integral.integral_walshL2 _ G\n"


def edit(key, old, new, count=1):
    old = old.encode() if isinstance(old, str) else old
    new = new.encode() if isinstance(new, str) else new
    if old == new:
        raise AssertionError(f"case setup: empty edit in {key}")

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


def setbytes(key, data):
    def mutate(files):
        files[key] = data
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


def drop_module_docstring(files):
    s = files["solution"]
    i = s.index(b"/-!\n# Proofs")
    j = s.index(b"-/\n", i) + 3
    files["solution"] = s[:i] + s[j:]


def tail_both_proofs(first, second):
    """Append first to the last line of one proof and second to the last line of a later one."""
    return both(edit("solution", SQ_LINE, SQ_LINE[:-1] + first + b"\n"),
                edit("solution", MEAN_LINE, MEAN_LINE[:-1] + second + b"\n"))


IMPORT = "public import Mathlib\n"
CASES = [
    # Defs and the Challenge prefix
    ("defs: a definition changed",
     edit("defs", "Lp ℝ 2 timeSpaceVolume", "Lp ℝ 3 timeSpaceVolume"),
     "Defs differs from the Challenge prefix"),
    ("defs: extra import in Defs only",
     edit("defs", IMPORT, IMPORT + "import WalshIntegral\n"),
     "Defs differs from the Challenge prefix"),
    ("challenge and defs: same extra import",
     both(edit("challenge", IMPORT, IMPORT + "import WalshIntegral\n"),
          edit("defs", IMPORT, IMPORT + "import WalshIntegral\n")),
     "the Defs header must be"),
    ("challenge and defs: same indented import",
     both(edit("challenge", IMPORT, IMPORT + "  import WalshIntegral\n"),
          edit("defs", IMPORT, IMPORT + "  import WalshIntegral\n")),
     "the Defs header must be"),
    ("challenge and defs: same sorry in a definition",
     both(edit("challenge", MARKER, b"def junk : Nat := sorry\n\n" + MARKER),
          edit("defs", MARKER, b"def junk : Nat := sorry\n\n" + MARKER)),
     "Defs contains ['sorry']"),
    ("defs: CRLF line ending", edit("defs", b"\n", b"\r\n"), "contains a carriage return"),
    ("challenge and defs: same CRLF",
     both(edit("challenge", b"\n", b"\r\n"), edit("defs", b"\n", b"\r\n")),
     "contains a carriage return"),
    ("challenge: marker line twice", edit("challenge", HEADING, MARKER + b"\n" + HEADING),
     "the marker line must occur exactly once"),
    ("challenge: a proof filled in", edit("challenge", "  sorry\n", "  exact trivial\n"),
     "every Challenge theorem must end"),
    # The Solution's statements section
    ("solution: statement changed", edit("solution", "(hp : 2 ≤ p)", "(hp : 1 ≤ p)"),
     "Statements section differs"),
    ("solution: docstring changed", edit("solution", "**Mean zero.**", "**Mean zero, a.s.**"),
     "Statements section differs"),
    ("solution: CRLF in a docstring line (review 2)",
     edit("solution", b"standard Gaussian measures\n", b"standard Gaussian measures\r\n"),
     "contains a carriage return"),
    ("solution: theorem appended at the end",
     append("solution", b"\ntheorem extra : True := trivial\n"),
     "Statements section differs"),
    ("solution: second Statements heading", append("solution", b"\n" + HEADING),
     "must contain the heading"),
    ("solution: invalid UTF-8", append("solution", b"\xff"), "is not valid UTF-8"),
    # The Solution's header
    ("header: theorem before the heading (review 2)",
     edit("solution", HEADING, b"theorem extra : True := True.intro\n\n" + HEADING),
     "the Solution header must be"),
    ("header: open line before the heading",
     edit("solution", HEADING, b"open Classical\n\n" + HEADING),
     "the Solution header must be"),
    ("header: option changed",
     edit("solution", "set_option autoImplicit false", "set_option autoImplicit true"),
     "the Solution header must be"),
    ("header: import added",
     edit("solution", "import WalshIntegralPalomarBridge\n",
          "import WalshIntegralPalomarBridge\nimport Mathlib\n"),
     "the Solution header must be"),
    ("header: second module docstring (review 3)",
     edit("solution", HEADING, b"/-! note -/\n\n" + HEADING),
     "exactly one module docstring"),
    ("header: no module docstring (review 3)", drop_module_docstring,
     "exactly one module docstring"),
    # The Solution's proofs
    ("proof: sorry", edit("solution", MEAN_LINE, b"  sorry\n"),
     "proof of integral_eq_zero contains ['sorry']"),
    ("proof: admit (review 2)", edit("solution", MEAN_LINE, b"  admit\n"),
     "proof of integral_eq_zero contains ['admit']"),
    ("proof: native_decide", edit("solution", MEAN_LINE, b"  native_decide\n"),
     "proof of integral_eq_zero contains ['native_decide']"),
    ("proof: sorryAx (review 3)", edit("solution", MEAN_LINE, b"  exact sorryAx _ false\n"),
     "proof of integral_eq_zero contains ['sorryAx']"),
    ("proof: ofReduceBool",
     edit("solution", MEAN_LINE, b"  exact Lean.ofReduceBool _ _ rfl\n"),
     "proof of integral_eq_zero contains ['ofReduceBool']"),
    ("proof: comment across two proofs (review 3)", tail_both_proofs(b" /-", b" -/"),
     "proof of integral_sq_eq contains the delimiters ['/-']"),
    ("proof: string across two proofs", tail_both_proofs(b' "', b' "'),
     "proof of integral_sq_eq contains the delimiters ['\"']"),
    ("proof: quoted name across two proofs", tail_both_proofs(" «".encode(), " »".encode()),
     "proof of integral_sq_eq contains the delimiters ['«']"),
    # The comparator configuration
    ("config: a theorem missing", config(lambda d: d["theorem_names"].pop()), "theorem_names"),
    ("config: extra theorem",
     config(lambda d: d["theorem_names"].append("WalshIntegralPalomar.extra")),
     "theorem_names"),
    ("config: two theorems swapped", config(swap_first_two), "theorem_names"),
    ("config: wrong solution module",
     config(lambda d: d.update(solution_module="WalshIntegralSolution")),
     "solution_module is"),
    ("config: wrong namespace", config(lambda d: d.update(theorem_names=[
        n.replace("WalshIntegralPalomar.", "WalshIntegral.") for n in d["theorem_names"]])),
     "theorem_names"),
    ("config: sorryAx permitted (review 3)",
     config(lambda d: d["permitted_axioms"].append("sorryAx")),
     "permitted_axioms is"),
    ("config: a standard axiom dropped", config(lambda d: d["permitted_axioms"].pop()),
     "permitted_axioms is"),
    ("config: definition_names not empty",
     config(lambda d: d.update(definition_names=["WalshIntegralPalomar.H"])),
     "definition_names is"),
    ("config: malformed JSON", setbytes("config", b"{"), "is not valid JSON"),
]


def main() -> int:
    bad = []
    errors, _ = guard.check(dict(ORIGINAL))
    print(f"{'unchanged files':50s} {'pass' if not errors else 'REFUSED'} (expected pass)")
    if errors:
        bad.append("unchanged files")
    for name, mutate, expected in CASES:
        files = dict(ORIGINAL)
        mutate(files)
        changed = [key for key in files if files[key] != ORIGINAL[key]]
        errors, _ = guard.check(files)
        if not changed:
            verdict = "EDIT CHANGED NOTHING"
        elif not errors:
            verdict = "ACCEPTED"
        elif not any(expected in error for error in errors):
            verdict = f"REFUSED FOR ANOTHER REASON: {errors[0][:60]}"
        else:
            verdict = "refused as expected"
        print(f"{name:50s} {verdict} [{', '.join(changed)}]")
        if verdict != "refused as expected":
            bad.append(name)
    print(f"{len(CASES) + 1 - len(bad)} of {len(CASES) + 1} cases as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
