#!/usr/bin/env python3
"""Mutation tests for scripts/check_palomar_defs.py.

Each file case edits the guarded files in memory, never on disk. It passes only when its edit
changed the bytes of at least one file and the guard's errors include the case's expected
diagnostic, so a case cannot pass by changing nothing or by tripping an unrelated check. Each table
case changes one entry of the guard's PROOF_LINES in memory and expects the guard to refuse its own
table. Each acceptance case makes a valid edit that the guard must accept: its bytes must change
and the guard must report no error. The unchanged files must pass with no error, and an exception
raised by the guard counts as a failed case. EXPECTED_FORBIDDEN pins the guard's forbidden words:
one case per word is generated from it, and the run fails if the guard's list differs from it.
Exit status 0 means every case behaved as expected.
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
SQ_LINE = b"  exact Bridge.integral_sq_eq hW hJ G\n"
MEAN_LINE = b"  exact Bridge.integral_eq_zero hW hJ G\n"
TIME_LINE = b"  exact Bridge.measurable_timeSection F hf t x\n"
DOC_CLOSE = b"It does not parse Lean.\n-/\n"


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
    """Append first to the proof line of one theorem and second to that of a later one."""
    return both(edit("solution", SQ_LINE, SQ_LINE[:-1] + first + b"\n"),
                edit("solution", MEAN_LINE, MEAN_LINE[:-1] + second + b"\n"))


def duplicate_key(files):
    old = b'"definition_names": []'
    if old not in files["config"]:
        raise AssertionError("case setup: definition_names not found")
    files["config"] = files["config"].replace(old, b'"definition_names": ["x"],\n  ' + old, 1)


IMPORT = "public import Mathlib\n"
EXPECTED_FORBIDDEN = ["sorry", "sorryAx", "admit", "axiom", "opaque", "unsafe", "implemented_by",
                      "extern", "native_decide", "ofReduceBool", "ofReduceNat", "run_cmd",
                      "run_elab", "run_tac", "include_str", "debug.skipKernelTC"]
C_MEAN = "    ∫ ω, J G ω ∂P = 0 := by\n  sorry\n"
S_MEAN = "    ∫ ω, J G ω ∂P = 0 := by\n  exact Bridge.integral_eq_zero hW hJ G\n"
C_HIDDEN = "    ∫ ω, J G ω ∂P = 0 := by sorry\n/- := by\n  sorry\n-/\n"
S_HIDDEN = ("    ∫ ω, J G ω ∂P = 0 := by sorry\n/- := by\n"
            "  exact Bridge.integral_eq_zero hW hJ G\n-/\n")
HP = "(hp : 2 ≤ p) (G"
MEAN_DOC = "**Mean zero.**"
PREFIX_NOTE = MEAN_DOC + " (Compare theorem integral_eq_zero_extra.)"
C_SQ = "(G.val q) ^ 2 ∂spaceTimeSample P := by\n  sorry\n"
END_STATEMENTS = b"\nend Statements\n"
JUNK = b"def junk : Nat := sorry\n\n"
TACTIC = b"def junk : Nat := by run_tac pure ()\n\n"
FILE_CASES = [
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
     "the Defs file must start with"),
    ("challenge and defs: same indented import",
     both(edit("challenge", IMPORT, IMPORT + "  import WalshIntegral\n"),
          edit("defs", IMPORT, IMPORT + "  import WalshIntegral\n")),
     "the Defs file must start with"),
    ("challenge and defs: same U+00A0 line in the header",
     both(edit("challenge", "module\n", "module\n \n"),
          edit("defs", "module\n", "module\n \n")),
     "the Defs file must start with"),
    ("challenge and defs: same sorry in a definition",
     both(edit("challenge", MARKER, JUNK + MARKER), edit("defs", MARKER, JUNK + MARKER)),
     "Defs contains ['sorry']"),
    ("challenge and defs: same run_tac in a definition",
     both(edit("challenge", MARKER, TACTIC + MARKER), edit("defs", MARKER, TACTIC + MARKER)),
     "Defs contains ['run_tac']"),
    ("defs: CRLF line ending", edit("defs", b"\n", b"\r\n"), "contains a carriage return"),
    ("challenge and defs: same CRLF",
     both(edit("challenge", b"\n", b"\r\n"), edit("defs", b"\n", b"\r\n")),
     "contains a carriage return"),
    ("challenge: marker line twice", edit("challenge", HEADING, MARKER + b"\n" + HEADING),
     "the marker line must occur exactly once"),
    ("challenge: a proof filled in", edit("challenge", "  sorry\n", "  exact trivial\n"),
     "proofs ':= by' and '  sorry' for 9 theorems"),
    ("challenge: a theorem added",
     append("challenge", b"\ntheorem extra : True := by\n  sorry\n"),
     "PROOF_LINES pins"),
    ("challenge and solution: placeholder inside a comment (review 5)",
     both(edit("challenge", C_MEAN, C_HIDDEN), edit("solution", S_MEAN, S_HIDDEN)),
     "the Challenge text of integral_eq_zero up to its sorry contains"),
    ("challenge and solution: same := in a statement",
     both(edit("challenge", HP, "(hp : 2 ≤ p := by norm_num) (G"),
          edit("solution", HP, "(hp : 2 ≤ p := by norm_num) (G")),
     "up to its sorry contains [':=']"),
    ("challenge and solution: same line comment in a statement",
     both(edit("challenge", HP, "(hp : 2 ≤ p) -- p at least 2\n    (G"),
          edit("solution", HP, "(hp : 2 ≤ p) -- p at least 2\n    (G")),
     "up to its sorry contains ['--']"),
    ("challenge and solution: same -/ in a statement",
     both(edit("challenge", HP, "(hp : 2 ≤ p) -/ (G"), edit("solution", HP, "(hp : 2 ≤ p) -/ (G")),
     "up to its sorry contains ['-/']"),
    ("challenge and solution: same /- in a statement",
     both(edit("challenge", HP, "(hp : 2 ≤ p) /- (G"), edit("solution", HP, "(hp : 2 ≤ p) /- (G")),
     "up to its sorry contains ['/-']"),
    ("challenge and solution: same sorry in a docstring",
     both(edit("challenge", "**Mean zero.**", "**Mean zero.** (No sorry here.)"),
          edit("solution", "**Mean zero.**", "**Mean zero.** (No sorry here.)")),
     "occurrences of sorry"),
    ("challenge: a command between the marker and the heading (review 5)",
     edit("challenge", HEADING, b"set_option autoImplicit true\n\n" + HEADING),
     "between the definitions marker and the Statements heading"),
    ("challenge and defs: marker not at the start of a line (review 5)",
     both(edit("challenge", b"\n" + MARKER, b"\nx " + MARKER),
          edit("defs", b"\n" + MARKER, b"\nx " + MARKER)),
     "the marker must start a line"),
    ("challenge and solution: a theorem added to both (review 6)",
     both(edit("challenge", END_STATEMENTS,
               b"\ntheorem extra : True := by\n  sorry\n" + END_STATEMENTS),
          edit("solution", END_STATEMENTS,
               b"\ntheorem extra : True := by\n  exact Bridge.extra\n" + END_STATEMENTS)),
     "PROOF_LINES pins"),
    ("challenge: Statements heading twice (review 6)", append("challenge", b"\n" + HEADING),
     "WalshIntegralPalomarChallenge.lean must contain the heading"),
    ("challenge: a placeholder moved past the next theorem, same count (review 6)",
     both(edit("challenge", C_SQ, "(G.val q) ^ 2 ∂spaceTimeSample P := by\n  trivial\n"),
          edit("challenge", C_MEAN, C_MEAN + "  -- := by\n  sorry\n")),
     "the Challenge proof of integral_sq_eq must be exactly"),
    ("challenge and solution: a tab-indented line after a blank line (review 11)",
     both(edit("challenge", C_MEAN, C_MEAN + "\n\tdone\n"),
          edit("solution", S_MEAN, S_MEAN + "\n\tdone\n")),
     "the next non-blank line must start in column 0"),
    ("challenge and solution: a comment line ending in the heading (review 11)",
     both(edit("challenge", END_STATEMENTS, b"\n-- " + HEADING + END_STATEMENTS),
          edit("solution", END_STATEMENTS, b"\n-- " + HEADING + END_STATEMENTS)),
     "must contain the heading"),
    ("challenge and solution: done after the placeholder (review 8)",
     both(edit("challenge", C_MEAN, C_MEAN + "  done\n"),
          edit("solution", S_MEAN, S_MEAN + "  done\n")),
     "must be followed by a blank line or the end"),
    ("challenge and solution: an indented line after a blank line",
     both(edit("challenge", C_MEAN, C_MEAN + "\n  done\n"),
          edit("solution", S_MEAN, S_MEAN + "\n  done\n")),
     "the next non-blank line must start in column 0"),
    ("challenge and solution: a docstring line starting with theorem",
     both(edit("challenge", MEAN_DOC, MEAN_DOC + "\ntheorem integral_eq_zero_extra is not stated."),
          edit("solution", MEAN_DOC, MEAN_DOC + "\ntheorem integral_eq_zero_extra is not stated.")),
     "PROOF_LINES pins"),
    # The Solution's statements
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
     "the Solution header differs"),
    ("header: open line", edit("solution", HEADING, b"open Classical\n\n" + HEADING),
     "the Solution header differs"),
    ("header: option changed",
     edit("solution", "set_option autoImplicit false", "set_option autoImplicit true"),
     "the Solution header differs"),
    ("header: import added",
     edit("solution", "import WalshIntegralPalomarBridge\n",
          "import WalshIntegralPalomarBridge\nimport Mathlib\n"),
     "the Solution header differs"),
    ("header: second module docstring (review 3)",
     edit("solution", HEADING, b"/-! note -/\n\n" + HEADING), "the Solution header differs"),
    ("header: no module docstring (review 3)", drop_module_docstring,
     "the Solution header differs"),
    ("header: /- before the docstring closer (review 4)",
     edit("solution", DOC_CLOSE, DOC_CLOSE.replace(b"\n-/\n", b"\n/- -/\n")),
     "the Solution header differs"),
    ("header: line of U+00A0 only (review 4)",
     edit("solution", "noncomputable section\n", "noncomputable section\n \n"),
     "the Solution header differs"),
    ("header: docstring reworded (accepted restriction)",
     edit("solution", "word for word", "verbatim"), "the Solution header differs"),
    # The Solution's proofs, one pinned line each
    ("proof: sorry", edit("solution", MEAN_LINE, b"  sorry\n"),
     "the proof of integral_eq_zero must be exactly"),
    ("proof: admit (review 2)", edit("solution", MEAN_LINE, b"  admit\n"),
     "the proof of integral_eq_zero must be exactly"),
    ("proof: sorryAx (review 3)", edit("solution", MEAN_LINE, b"  exact sorryAx _ false\n"),
     "the proof of integral_eq_zero must be exactly"),
    ("proof: ofReduceBool",
     edit("solution", MEAN_LINE, b"  exact Lean.ofReduceBool _ _ rfl\n"),
     "the proof of integral_eq_zero must be exactly"),
    ("proof: another Bridge lemma",
     edit("solution", SQ_LINE, b"  exact Bridge.integral_eq_zero hW hJ G\n"),
     "the proof of integral_sq_eq must be exactly"),
    ("proof: comment across two proofs (review 3)", tail_both_proofs(b" /-", b" -/"),
     "the proof of integral_sq_eq must be exactly"),
    ("proof: string across two proofs", tail_both_proofs(b' "', b' "'),
     "the proof of integral_sq_eq must be exactly"),
    ("proof: quoted name across two proofs", tail_both_proofs(" «".encode(), " »".encode()),
     "the proof of integral_sq_eq must be exactly"),
    ("proof: run_tac before the line (review 4)",
     edit("solution", TIME_LINE, b"  run_tac pure ()\n" + TIME_LINE),
     "the proof of measurable_timeSection must be exactly"),
    ("proof: dedent then a command (review 4)",
     edit("solution", TIME_LINE, b"  " + TIME_LINE + b"  #check True\n"),
     "the proof of measurable_timeSection must be exactly"),
    ("proof: a command after the line",
     edit("solution", TIME_LINE, TIME_LINE + b"  #check True\n"),
     "the proof of measurable_timeSection must be exactly"),
    # The comparator configuration
    ("config: a theorem missing", config(lambda d: d["theorem_names"].pop()), "theorem_names"),
    ("config: extra theorem",
     config(lambda d: d["theorem_names"].append("WalshIntegralPalomar.extra")),
     "theorem_names"),
    ("config: two theorems swapped", config(swap_first_two), "theorem_names"),
    ("config: theorem_names not a list", config(lambda d: d.update(theorem_names="all")),
     "theorem_names"),
    ("config: wrong solution module",
     config(lambda d: d.update(solution_module="WalshIntegralSolution")),
     "solution_module is"),
    ("config: wrong namespace", config(lambda d: d.update(theorem_names=[
        n.replace("WalshIntegralPalomar.", "WalshIntegral.") for n in d["theorem_names"]])),
     "theorem_names"),
    ("config: sorryAx added (review 3)",
     config(lambda d: d["permitted_axioms"].append("sorryAx")), "permitted_axioms is"),
    ("config: sorryAx replaces an axiom, same length (review 4)",
     config(lambda d: d.update(permitted_axioms=["propext", "Quot.sound", "sorryAx"])),
     "permitted_axioms is"),
    ("config: a standard axiom dropped", config(lambda d: d["permitted_axioms"].pop()),
     "permitted_axioms is"),
    ("config: non-string axiom entry (review 4)", config(lambda d: d.update(
        permitted_axioms=[["propext"], "Quot.sound", "Classical.choice"])),
     "permitted_axioms is"),
    ("config: definition_names not empty",
     config(lambda d: d.update(definition_names=["WalshIntegralPalomar.H"])),
     "definition_names is"),
    ("config: enable_nanoda false (review 4)", config(lambda d: d.update(enable_nanoda=False)),
     "enable_nanoda is"),
    ("config: extra key (review 4)", config(lambda d: d.update(external_kernels={})),
     "differ from"),
    ("config: a key missing", config(lambda d: d.pop("enable_nanoda")), "differ from"),
    ("config: duplicate key (review 4)", duplicate_key, "duplicate key"),
    ("config: wrong challenge module (review 5)",
     config(lambda d: d.update(challenge_module="WalshIntegralChallenge")),
     "challenge_module is"),
    ("config: a standard axiom duplicated (review 5)",
     config(lambda d: d["permitted_axioms"].append("propext")), "permitted_axioms is"),
    ("config: enable_nanoda 1 (review 8)", config(lambda d: d.update(enable_nanoda=1)),
     "enable_nanoda is"),
    ("config: not an object (review 6)", setbytes("config", b"[]\n"),
     "must contain one JSON object"),
    ("config: malformed JSON", setbytes("config", b"{"), "is not valid JSON"),
]
FILE_CASES += [
    (f"challenge and defs: same {word} in a comment line (generated)",
     both(edit("challenge", MARKER, f"-- {word}\n\n".encode() + MARKER),
          edit("defs", MARKER, f"-- {word}\n\n".encode() + MARKER)),
     f"Defs contains ['{word}']")
    for word in EXPECTED_FORBIDDEN
]
TABLE_CASES = [
    ("table: a comment in a pinned line",
     "integral_sq_eq", "exact Bridge.integral_sq_eq hW hJ G /-", "does not have the pinned shape"),
    ("table: a line naming another theorem",
     "integral_sq_eq", "exact Bridge.integral_eq_zero hW hJ G", "does not have the pinned shape"),
    ("table: a forbidden argument in a pinned line (review 7)",
     "integral_sq_eq", "exact Bridge.integral_sq_eq sorry", "does not have the pinned shape"),
]

ACCEPT_CASES = [
    ("accept: docstring naming theorem integral_eq_zero_extra, both files (review 8)",
     both(edit("challenge", MEAN_DOC, PREFIX_NOTE), edit("solution", MEAN_DOC, PREFIX_NOTE))),
    ("accept (documented limit): comment then indented line, both files (review 10)",
     both(edit("challenge", C_MEAN, C_MEAN + "\n-- comment\n  done\n"),
          edit("solution", S_MEAN, S_MEAN + "\n-- comment\n  done\n"))),
]


def guard_forbidden_words() -> list:
    body = guard.FORBIDDEN.pattern
    inner = body[body.index("(") + 1: body.rindex(")")]
    return [word.replace("\\.", ".") for word in inner.split("|")]


def main() -> int:
    bad = []
    words = guard_forbidden_words()
    same = words == EXPECTED_FORBIDDEN
    print(f"{'forbidden words: guard list equals the tested list':56s} "
          f"{'as expected' if same else 'DIFFERENT: ' + str(words)}")
    if not same:
        bad.append("forbidden words")
    errors, _ = guard.check(dict(ORIGINAL))
    print(f"{'unchanged files':56s} {'pass' if not errors else 'REFUSED'} (expected pass)")
    if errors:
        bad.append("unchanged files")
    for name, mutate, expected in FILE_CASES:
        files = dict(ORIGINAL)
        mutate(files)
        changed = [key for key in files if files[key] != ORIGINAL[key]]
        try:
            errors, _ = guard.check(files)
        except Exception as error:  # a crash is a failure, never a refusal
            errors = None
            crash = f"CRASH {type(error).__name__}: {error}"
        if errors is None:
            verdict = crash
        elif not changed:
            verdict = "EDIT CHANGED NOTHING"
        elif not errors:
            verdict = "ACCEPTED"
        elif not any(expected in error for error in errors):
            verdict = f"REFUSED FOR ANOTHER REASON: {errors[0][:60]}"
        else:
            verdict = "refused as expected"
        print(f"{name:56s} {verdict} [{', '.join(changed)}]")
        if verdict != "refused as expected":
            bad.append(name)
    for name, key, line, expected in TABLE_CASES:
        saved = guard.PROOF_LINES[key]
        guard.PROOF_LINES[key] = line
        try:
            errors, _ = guard.check(dict(ORIGINAL))
        except Exception:  # a crash is a failure, never a refusal
            errors = []
        finally:
            guard.PROOF_LINES[key] = saved
        ok = line != saved and any(expected in error for error in errors)
        print(f"{name:56s} {'refused as expected' if ok else 'NOT REFUSED'} [guard table]")
        if not ok:
            bad.append(name)
    for name, mutate in ACCEPT_CASES:
        files = dict(ORIGINAL)
        mutate(files)
        changed = [key for key in files if files[key] != ORIGINAL[key]]
        try:
            errors, _ = guard.check(files)
            verdict = ("accepted as expected" if changed and not errors else
                       "EDIT CHANGED NOTHING" if not changed else f"REFUSED: {errors[0][:60]}")
        except Exception as error:  # a crash is a failure
            verdict = f"CRASH {type(error).__name__}: {error}"
        print(f"{name:56s} {verdict} [{', '.join(changed)}]")
        if verdict != "accepted as expected":
            bad.append(name)
    total = len(FILE_CASES) + len(TABLE_CASES) + len(ACCEPT_CASES) + 2
    print(f"{total - len(bad)} of {total} cases as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
