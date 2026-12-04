#!/usr/bin/env python3
"""Source guard for the Palomar Challenge of walsh-integral-lean.

Every file is read as bytes and decoded as strict UTF-8. A carriage return or invalid UTF-8 in any
of the four files below is refused.

1. WalshIntegralPalomarDefs.lean must be the definition block of
   WalshIntegralPalomarChallenge.lean byte for byte: the Challenge up to and including the END OF
   DEFINITIONS marker line, which occurs once and starts a line, then a blank line and
   "end WalshIntegralPalomar". Defs must start with the exact bytes DEFS_START ("module", a blank
   line, "public import Mathlib", a blank line, a module docstring); Lean admits imports only
   before the first command, so no other import is possible. Defs contains no FORBIDDEN keyword.
   In the Challenge, exactly one blank line separates the marker line from the "## Statements"
   heading, so no text of the Challenge escapes both comparisons.
2. In the Challenge, from the "## Statements" heading to the end, the theorems are those of
   PROOF_LINES, in order. Each one's text, from "theorem" up to its proof, contains no ":=" and no
   comment marker ("/-", "-/", "--"), and its proof is ":= by" followed by the single line
   "  sorry". The word sorry occurs exactly once per theorem in that part. So no placeholder can
   sit in a comment that opens within a theorem's own text.

   The guard matches text, not Lean syntax. A theorem is found as the first occurrence of
   "theorem <name>" after the previous theorem's placeholder, and its placeholder as the first
   ":= by" and "  sorry" after that; theorem names are read from lines starting "theorem ", and
   sorry is counted as a word across the whole part, comments included. So a docstring that writes
   "theorem <name>" before that theorem's declaration is taken for the declaration, and the
   theorem is refused. A comment opened before a theorem is outside what the guard checks; the
   Challenge's own review covers that case.
3. WalshIntegralPalomarSolution.lean must equal, byte for byte, SOLUTION_HEADER followed by that
   part of the Challenge with each "  sorry" replaced by the theorem's line in PROOF_LINES,
   "  exact Bridge.<name> <explicit arguments>". Nothing in the Solution is normalized away, so
   no comment, string, command, option or extra line can be added to it. Each entry of PROOF_LINES
   is itself checked against PROOF_LINE_SHAPE: the theorem's own name, then plain identifiers.
4. comparator/config-palomar.json is one JSON object without duplicate keys, with exactly the keys
   of CONFIG_KEYS: the two modules; the Challenge's theorems in order as
   WalshIntegralPalomar.<name>; exactly the three standard axioms; empty definition_names;
   enable_nanoda true.

Maintenance: a change to the Solution's header (its module docstring included) or to one of its
proof lines needs the same change to SOLUTION_HEADER or PROOF_LINES here. Adding, removing,
renaming or reordering a theorem also needs PROOF_LINES and the configuration changed. A change to
the text of a statement or a docstring passes without touching either when it is made in both the
Challenge and the Solution and respects item 2: the Challenge is the authority for that text.

Accepted restrictions, each of which refuses some valid Lean: the Solution's header prose and each
proof line are fixed text; every file uses LF line endings; exactly one blank line separates the
marker from the Statements heading; a statement may contain neither ":=" (so no default or
automatic binder value) nor a comment; no theorem docstring may contain the word sorry or write
"theorem <name>" for its own theorem; Defs may not contain a FORBIDDEN word, even in a comment.

Palomar's comparator judges the compiled statements and checks the proofs in its kernels against
the permitted axioms; it does not show which proof text is active. This script keeps the source
files from drifting apart. scripts/test_check_palomar_defs.py runs it on deliberate mutations.
Exit status 0 means PASS.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FILES = {
    "challenge": "WalshIntegralPalomarChallenge.lean",
    "defs": "WalshIntegralPalomarDefs.lean",
    "solution": "WalshIntegralPalomarSolution.lean",
    "config": "comparator/config-palomar.json",
}
NAMESPACE = "WalshIntegralPalomar"
CHALLENGE_MODULE = "WalshIntegralPalomarChallenge"
SOLUTION_MODULE = "WalshIntegralPalomarSolution"
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
CONFIG_KEYS = {"challenge_module", "solution_module", "theorem_names", "definition_names",
               "permitted_axioms", "enable_nanoda"}
MARKER = b"/- END OF DEFINITIONS: everything above this line is the shared definition block. -/\n"
TAIL = b"\nend WalshIntegralPalomar\n"
DEFS_START = b"module\n\npublic import Mathlib\n\n/-!\n"
HEADING = "/-! ## Statements -/\n"
SORRY = ":= by\n  sorry\n"
SOLUTION_HEADER = """module

public import WalshIntegralPalomarDefs
import WalshIntegralPalomarBridge

/-!
# Proofs of the Palomar statements of `walsh-integral-lean`

The statements below are those of `WalshIntegralPalomarChallenge.lean`, word for word, over the
definitions of `WalshIntegralPalomarDefs.lean`, which is the Challenge's definition block byte for
byte. Each proof is one line: it applies the lemma of the same name in
`WalshIntegralPalomarBridge.lean`, which proves the statement from the library theorem that the
docstring names. `scripts/check_palomar_defs.py` checks that this file is exactly that.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WalshIntegralPalomar

"""
PROOF_LINES = {
    "exists_completed_whiteNoise": "exact Bridge.exists_completed_whiteNoise",
    "measurable_timeSection": "exact Bridge.measurable_timeSection F hf t x",
    "eLpNorm_sum_sq_le": "exact Bridge.eLpNorm_sum_sq_le P ℱ hp d hadapted hLp hcentered n",
    "existsUnique_extendsElementary": "exact Bridge.existsUnique_extendsElementary hW",
    "integral_sq_eq": "exact Bridge.integral_sq_eq hW hJ G",
    "integral_eq_zero": "exact Bridge.integral_eq_zero hW hJ G",
    "exists_predL2_of_mixedNormSq_lt_top":
        "exact Bridge.exists_predL2_of_mixedNormSq_lt_top hp G hG hfin",
    "eLpNorm_sq_le": "exact Bridge.eLpNorm_sq_le hW hJ hp G hG hfin g hg",
    "exists_predictable_modification":
        "exact Bridge.exists_predictable_modification hW hJ K Φ hΦ hfin",
}
PROOF_LINE_SHAPE = re.compile(r"exact Bridge\.(\w+)((?: [^\W\d]\w*)*)")
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|opaque|unsafe|implemented_by|extern|native_decide|"
    r"ofReduceBool|ofReduceNat|run_cmd|run_elab|run_tac|include_str|debug\.skipKernelTC)\b")
THEOREM = re.compile(r"(?m)^theorem (\S+)")
SORRY_WORD = re.compile(r"\bsorry\b")
STATEMENT_BANNED = (":=", "/-", "-/", "--")


def first_difference(a, b) -> int:
    return next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))


def where(text, n: int) -> str:
    newline = b"\n" if isinstance(text, bytes) else "\n"
    return f"offset {n}, line {text[:n].count(newline) + 1}"


def decode(name: str, data: bytes, errors: list) -> str:
    if b"\r" in data:
        errors.append(f"{name} contains a carriage return; only LF line endings are allowed")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as error:
        errors.append(f"{name} is not valid UTF-8 ({error})")
        return data.decode("utf-8", "replace")


def check_proof_lines(names: list) -> list:
    errors = []
    if list(PROOF_LINES) != names:
        errors.append(f"the Challenge states {names}; PROOF_LINES pins {list(PROOF_LINES)}")
    for name, line in PROOF_LINES.items():
        m = PROOF_LINE_SHAPE.fullmatch(line)
        if not m or m.group(1) != name or FORBIDDEN.search(line):
            errors.append(f"PROOF_LINES entry for {name} does not have the pinned shape: {line!r}")
    return errors


def check_defs(challenge: bytes, defs: bytes, defs_text: str) -> list:
    if challenge.count(MARKER) != 1:
        return ["the marker line must occur exactly once in the Challenge"]
    i = challenge.index(MARKER)
    errors = []
    if challenge[i - 1:i] != b"\n":
        errors.append("the marker must start a line")
    expected = challenge[: i + len(MARKER)] + TAIL
    if defs != expected:
        errors.append("Defs differs from the Challenge prefix plus closing line at "
                      + where(defs, first_difference(defs, expected)))
    heading = challenge.find(HEADING.encode())
    if heading >= 0 and challenge[i + len(MARKER):heading] != b"\n":
        errors.append("the Challenge must have exactly one blank line between the definitions "
                      "marker and the Statements heading")
    if not defs.startswith(DEFS_START):
        errors.append(f"the Defs file must start with {DEFS_START!r}")
    hits = sorted(set(FORBIDDEN.findall(defs_text)))
    if hits:
        errors.append(f"Defs contains {hits}")
    return errors


def expected_statements(section: str, names: list, errors: list):
    """The Challenge's statements part with each sorry replaced; also the pinned lines' spans."""
    if section.count(SORRY) != len(names):
        errors.append(f"the Challenge has {section.count(SORRY)} proofs ':= by' and '  sorry' "
                      f"for {len(names)} theorems")
        return None
    words = len(SORRY_WORD.findall(section))
    if words != len(names):
        errors.append(f"the Challenge statements contain {words} occurrences of sorry for "
                      f"{len(names)} theorems; each theorem must have exactly one, its proof")
    pieces, spans, pos, length = [], [], 0, 0
    for k, name in enumerate(names):
        start = section.index(f"theorem {name}", pos)
        stop = section.find(SORRY, start)
        following = section.find("\ntheorem ", start + 1)
        if stop < 0 or (0 <= following < stop):
            errors.append(f"the Challenge proof of {name} must be exactly ':= by' and '  sorry'")
            return None
        banned = [mark for mark in STATEMENT_BANNED if mark in section[start:stop]]
        if banned:
            errors.append(f"the Challenge text of {name} up to its sorry contains {banned}")
            return None
        head = section[pos:stop] + ":= by\n"
        line = "  " + PROOF_LINES.get(name, "") + "\n"
        spans.append((length + len(head), length + len(head) + len(line), name))
        pieces += [head, line]
        length += len(head) + len(line)
        pos = stop + len(SORRY)
    pieces.append(section[pos:])
    return "".join(pieces), spans


def check_solution(solution: str, expected: str, spans: list) -> list:
    if solution.count(HEADING) != 1:
        return [f"{FILES['solution']} must contain the heading {HEADING.strip()!r} exactly once"]
    i = solution.index(HEADING)
    errors = []
    if solution[:i] != SOLUTION_HEADER:
        n = first_difference(solution[:i], SOLUTION_HEADER)
        errors.append("the Solution header differs from SOLUTION_HEADER at " + where(solution, n))
    section = solution[i:]
    if section != expected:
        n = first_difference(section, expected)
        name = next((nm for a, b, nm in spans if a <= n <= b), None)
        if name:
            errors.append(f"the proof of {name} must be exactly '  {PROOF_LINES.get(name)}' "
                          f"({where(solution, i + n)})")
        else:
            errors.append("the Solution's Statements section differs from the Challenge's at "
                          + where(solution, i + n))
    return errors


def unique_keys(pairs):
    keys = [key for key, _ in pairs]
    duplicates = sorted({key for key in keys if keys.count(key) > 1})
    if duplicates:
        raise ValueError(f"duplicate key {duplicates}")
    return dict(pairs)


def check_config(config_text: str, names: list) -> list:
    path = FILES["config"]
    try:
        config = json.loads(config_text, object_pairs_hook=unique_keys)
    except json.JSONDecodeError as error:
        return [f"{path} is not valid JSON ({error})"]
    except ValueError as error:
        return [f"{path} has a {error}"]
    if not isinstance(config, dict):
        return [f"{path} must contain one JSON object"]
    errors = []
    if set(config) != CONFIG_KEYS:
        errors.append(f"{path}: keys {sorted(config)} differ from {sorted(CONFIG_KEYS)}")
    modules = (("challenge_module", CHALLENGE_MODULE), ("solution_module", SOLUTION_MODULE))
    for key, module in modules:
        if config.get(key) != module:
            errors.append(f"{path}: {key} is {config.get(key)!r}, expected {module!r}")
    expected = [f"{NAMESPACE}.{name}" for name in names]
    if config.get("theorem_names") != expected:
        errors.append(f"{path}: theorem_names {config.get('theorem_names')!r} differ from the "
                      f"Challenge theorems {expected!r}")
    axioms = config.get("permitted_axioms")
    if not (isinstance(axioms, list) and len(axioms) == 3
            and all(isinstance(a, str) for a in axioms) and set(axioms) == STANDARD_AXIOMS):
        errors.append(f"{path}: permitted_axioms is {axioms!r}, expected exactly "
                      f"{sorted(STANDARD_AXIOMS)!r}")
    if config.get("definition_names") != []:
        errors.append(f"{path}: definition_names is {config.get('definition_names')!r}, "
                      f"expected []")
    if config.get("enable_nanoda") is not True:
        errors.append(f"{path}: enable_nanoda is {config.get('enable_nanoda')!r}, expected true")
    return errors


def check(files: dict) -> tuple:
    """Check the four files, given as bytes under the keys of FILES. Returns (errors, summary)."""
    errors = []
    text = {key: decode(FILES[key], files[key], errors) for key in FILES}
    errors += check_defs(files["challenge"], files["defs"], text["defs"])
    if text["challenge"].count(HEADING) != 1:
        errors.append(f"{FILES['challenge']} must contain the heading {HEADING.strip()!r} "
                      f"exactly once")
        return errors, ""
    section = text["challenge"][text["challenge"].index(HEADING):]
    names = THEOREM.findall(section)
    errors += check_proof_lines(names)
    if any(name not in PROOF_LINES for name in names):
        built = None
    else:
        built = expected_statements(section, names, errors)
    if built is not None:
        errors += check_solution(text["solution"], *built)
    errors += check_config(text["config"], names)
    summary = (f"Defs is the Challenge definition block ({len(files['defs'])} bytes); the "
               f"Solution is exactly the pinned header and the Challenge's {len(names)} "
               f"statements, "
               f"each proved by its pinned line; {FILES['config']} lists exactly them with the "
               f"standard axioms: {', '.join(names)}")
    return errors, summary


def main() -> int:
    errors, summary = check({key: (ROOT / rel).read_bytes() for key, rel in FILES.items()})
    if errors:
        for error in errors:
            print("FAIL:", error)
        return 1
    print("PASS:", summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
