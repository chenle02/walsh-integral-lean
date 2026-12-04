#!/usr/bin/env python3
"""Source guard for the Palomar Challenge of walsh-integral-lean.

Every file is read as bytes and decoded as strict UTF-8, so line endings are compared as written.
A carriage return or invalid UTF-8 in any of the four files below is refused.

1. WalshIntegralPalomarDefs.lean must be the definition block of
   WalshIntegralPalomarChallenge.lean byte for byte: the Challenge up to and including the END OF
   DEFINITIONS marker line, which occurs once and starts a line, then a blank line and
   "end WalshIntegralPalomar". Before its first module docstring, Defs has exactly the lines of
   DEFS_HEADER ("module", "public import Mathlib") and blank lines. Lean admits imports only
   before the first command, so no other import can follow. Defs contains no FORBIDDEN keyword.
2. The Solution's header, everything before the "## Statements" heading, contains exactly one
   module docstring and, apart from it and blank lines, exactly the lines of SOLUTION_HEADER in
   order. No declaration, option, open line or comment can come before the statements.
3. From that heading to the end, WalshIntegralPalomarSolution.lean must repeat the Challenge byte
   for byte (comments, sections, variables, docstrings and statements) once each proof body is
   replaced by a placeholder. A proof body is the run of lines indented by at least two spaces
   after a line ending ":= by". Every Challenge proof is "sorry". No Solution proof contains a
   FORBIDDEN keyword, or a delimiter of SPANNING ("/-", "-/", a double quote, "«", "»"): each can
   open a comment, string or quoted name that runs past the proof body into the compared text.
4. comparator/config-palomar.json names the Challenge and Solution modules, lists exactly the
   Challenge's theorems in order as WalshIntegralPalomar.<name>, permits exactly the three
   standard axioms (STANDARD_AXIOMS) and has empty definition_names.

Accepted restrictions (they refuse some valid Lean): a nested comment in the Solution's module
docstring, a blank line inside a proof, and a comment, string or quoted name in a proof.

The comparator decides whether the compiled statements agree; this script keeps the source files
from drifting apart. scripts/test_check_palomar_defs.py runs it on deliberate mutations.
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
MARKER = b"/- END OF DEFINITIONS: everything above this line is the shared definition block. -/\n"
TAIL = b"\nend WalshIntegralPalomar\n"
HEADING = "/-! ## Statements -/\n"
DEFS_HEADER = ["module", "public import Mathlib"]
SOLUTION_HEADER = [
    "module",
    "public import WalshIntegralPalomarDefs",
    "import WalshIntegralPalomarBridge",
    "@[expose] public section",
    "noncomputable section",
    "set_option autoImplicit false",
    "namespace WalshIntegralPalomar",
]
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|opaque|unsafe|implemented_by|extern|native_decide|"
    r"ofReduceBool|ofReduceNat|run_cmd|run_elab|include_str|debug\.skipKernelTC)\b")
SPANNING = ("/-", "-/", '"', "«", "»")
PROOF = re.compile(r"(?m)(:= by\n)((?:[ ]{2,}\S.*\n)+)")
MODULE_DOC = re.compile(r"/-!.*?-/", re.S)
THEOREM = re.compile(r"(?m)^theorem (\S+)")


def first_difference(a, b) -> str:
    n = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
    newline = b"\n" if isinstance(a, bytes) else "\n"
    return f"offset {n}, line {a[:n].count(newline) + 1}"


def decode(name: str, data: bytes, errors: list) -> str:
    if b"\r" in data:
        errors.append(f"{name} contains a carriage return; only LF line endings are allowed")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as error:
        errors.append(f"{name} is not valid UTF-8 ({error})")
        return data.decode("utf-8", "replace")


def lines_of(text: str) -> list:
    return [line for line in text.split("\n") if line.strip()]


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
                      + first_difference(defs, expected))
    doc = defs_text.find("/-!")
    head = lines_of(defs_text[:doc]) if doc >= 0 else lines_of(defs_text)
    if doc < 0 or head != DEFS_HEADER:
        errors.append(f"the Defs header must be {DEFS_HEADER} before its module docstring; "
                      f"found {head[:6]}")
    hits = sorted(set(FORBIDDEN.findall(defs_text)))
    if hits:
        errors.append(f"Defs contains {hits}")
    return errors


def statements(text: str, name: str, errors: list):
    """Split at the heading: header, normalized section, proof bodies, theorem names."""
    if text.count(HEADING) != 1:
        errors.append(f"{name} must contain the heading {HEADING.strip()!r} exactly once")
        return None
    i = text.index(HEADING)
    section = text[i:]
    proofs = [m.group(2) for m in PROOF.finditer(section)]
    return text[:i], PROOF.sub(r"\1  <proof>\n", section), proofs, THEOREM.findall(section)


def check_header(head: str) -> list:
    errors = []
    docs = MODULE_DOC.findall(head)
    if len(docs) != 1:
        errors.append(f"the Solution header must contain exactly one module docstring; "
                      f"found {len(docs)}")
    lines = lines_of(MODULE_DOC.sub("", head))
    if lines != SOLUTION_HEADER:
        errors.append(f"the Solution header must be {SOLUTION_HEADER} plus one module docstring; "
                      f"found {lines}")
    return errors


def check_proofs(proofs: list, names: list) -> list:
    errors = []
    for k, proof in enumerate(proofs):
        name = names[k] if k < len(names) else f"proof {k + 1}"
        hits = sorted(set(FORBIDDEN.findall(proof)))
        if hits:
            errors.append(f"the Solution proof of {name} contains {hits}")
        found = [d for d in SPANNING if d in proof]
        if found:
            errors.append(f"the Solution proof of {name} contains the delimiters {found}, which "
                          f"can run past the proof body")
    return errors


def check_config(config_text: str, names: list) -> list:
    path = FILES["config"]
    try:
        config = json.loads(config_text)
    except json.JSONDecodeError as error:
        return [f"{path} is not valid JSON ({error})"]
    if not isinstance(config, dict):
        return [f"{path} must contain one JSON object"]
    errors = []
    modules = (("challenge_module", CHALLENGE_MODULE), ("solution_module", SOLUTION_MODULE))
    for key, module in modules:
        if config.get(key) != module:
            errors.append(f"{path}: {key} is {config.get(key)!r}, expected {module!r}")
    expected = [f"{NAMESPACE}.{name}" for name in names]
    if config.get("theorem_names") != expected:
        errors.append(f"{path}: theorem_names {config.get('theorem_names')!r} differ from the "
                      f"Challenge theorems {expected!r}")
    axioms = config.get("permitted_axioms")
    if not isinstance(axioms, list) or len(axioms) != 3 or set(axioms) != STANDARD_AXIOMS:
        errors.append(f"{path}: permitted_axioms is {axioms!r}, expected exactly "
                      f"{sorted(STANDARD_AXIOMS)!r}")
    if config.get("definition_names") != []:
        errors.append(f"{path}: definition_names is {config.get('definition_names')!r}, "
                      f"expected []")
    return errors


def check(files: dict) -> tuple:
    """Check the four files, given as bytes under the keys of FILES. Returns (errors, summary)."""
    errors = []
    text = {key: decode(FILES[key], files[key], errors) for key in FILES}
    errors += check_defs(files["challenge"], files["defs"], text["defs"])
    c = statements(text["challenge"], FILES["challenge"], errors)
    s = statements(text["solution"], FILES["solution"], errors)
    if c is None or s is None:
        return errors, ""
    _, c_norm, c_proofs, c_names = c
    s_head, s_norm, s_proofs, s_names = s
    errors += check_header(s_head)
    if s_norm != c_norm:
        errors.append("the Solution's Statements section differs from the Challenge's at "
                      + first_difference(s_norm, c_norm) + " after proof bodies are normalized")
    if s_names != c_names:
        errors.append(f"the Solution states {s_names}; the Challenge states {c_names}")
    if len(c_proofs) != len(c_names) or any(p != "  sorry\n" for p in c_proofs):
        errors.append("every Challenge theorem must end ':= by' followed by '  sorry'")
    if len(s_proofs) != len(s_names):
        errors.append("every Solution theorem must end ':= by' followed by an indented proof")
    errors += check_proofs(s_proofs, s_names)
    errors += check_config(text["config"], c_names)
    summary = (f"Defs is the Challenge definition block ({len(files['defs'])} bytes) with the "
               f"pinned header; the Solution header is the pinned one; the Solution repeats all "
               f"{len(c_names)} statements, its proofs are free of escapes and spanning "
               f"delimiters, "
               f"and {FILES['config']} lists exactly them with the standard axioms: "
               f"{', '.join(c_names)}")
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
