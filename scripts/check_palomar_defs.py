#!/usr/bin/env python3
"""Source guard for the Palomar Challenge of walsh-integral-lean.

Every file is read as bytes and decoded as strict UTF-8, so line endings are compared as written.
A carriage return or invalid UTF-8 in any of the four files below is refused.

1. WalshIntegralPalomarDefs.lean must be the definition block of
   WalshIntegralPalomarChallenge.lean byte for byte: the Challenge up to and including the END OF
   DEFINITIONS marker line, then a blank line and "end WalshIntegralPalomar". Its only import is
   Mathlib, and it contains no proof placeholder or escape keyword (FORBIDDEN).
2. The Solution's header, everything before the "## Statements" heading, must consist of exactly
   the lines of SOLUTION_HEADER, in order, apart from one module docstring and blank lines. No
   declaration, option or open line can come before the statements.
3. From that heading to the end, WalshIntegralPalomarSolution.lean must repeat the Challenge byte
   for byte (comments, sections, variables, docstrings and statements) once each proof body, the
   indented lines after ":= by", is replaced by a placeholder. Every Challenge proof is "sorry";
   no Solution proof contains a FORBIDDEN keyword (among them sorry and admit).
4. comparator/config-palomar.json must name the Challenge and Solution modules and list exactly
   the Challenge's theorems, in order, as WalshIntegralPalomar.<name>.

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
MARKER = b"/- END OF DEFINITIONS: everything above this line is the shared definition block. -/\n"
TAIL = b"\nend WalshIntegralPalomar\n"
HEADING = "/-! ## Statements -/\n"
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
    r"\b(sorry|admit|axiom|opaque|unsafe|implemented_by|extern|native_decide|"
    r"run_cmd|run_elab|include_str|debug\.skipKernelTC)\b")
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
    imports = re.findall(r"(?m)^(?:public |meta )*import .*$", defs_text)
    if imports != ["public import Mathlib"]:
        errors.append(f"Defs imports {imports}; only Mathlib is allowed")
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
    lines = [line for line in MODULE_DOC.sub("", head, count=1).split("\n") if line.strip()]
    if lines != SOLUTION_HEADER:
        return [f"the Solution header must be {SOLUTION_HEADER} plus one module docstring; "
                f"found {lines}"]
    return []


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
    hits = sorted({m.group(1) for p in s_proofs for m in FORBIDDEN.finditer(p)})
    if hits:
        errors.append(f"Solution proofs contain {hits}")
    errors += check_config(text["config"], c_names)
    summary = (f"Defs is the Challenge definition block ({len(files['defs'])} bytes); the Solution "
               f"header is the pinned one; the Solution repeats all {len(c_names)} statements and "
               f"{FILES['config']} lists exactly them: {', '.join(c_names)}")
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
