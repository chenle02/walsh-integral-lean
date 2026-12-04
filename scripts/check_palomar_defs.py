#!/usr/bin/env python3
"""Source guard for the Palomar Challenge of walsh-integral-lean.

1. WalshIntegralPalomarDefs.lean must be the definition block of
   WalshIntegralPalomarChallenge.lean byte for byte: the Challenge text up to
   and including the END OF DEFINITIONS marker line, then a blank line and
   "end WalshIntegralPalomar". Its only import is Mathlib, and it contains no
   proof placeholder or escape keyword.
2. WalshIntegralPalomarSolution.lean must repeat the Challenge text from the
   "## Statements" heading to the end, with every proof replaced: comments,
   sections, variables, docstrings and statements are compared byte for byte
   after each proof body (the indented lines after ":= by") is normalized.
   Every Challenge proof is "sorry"; no Solution proof is.

The comparator decides whether the compiled statements agree. This script
keeps the source files from drifting apart. Exit status 0 means PASS.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHALLENGE = ROOT / "WalshIntegralPalomarChallenge.lean"
DEFS = ROOT / "WalshIntegralPalomarDefs.lean"
SOLUTION = ROOT / "WalshIntegralPalomarSolution.lean"
MARKER = b"/- END OF DEFINITIONS: everything above this line is the shared definition block. -/\n"
TAIL = b"\nend WalshIntegralPalomar\n"
HEADING = "/-! ## Statements -/\n"
FORBIDDEN = re.compile(
    rb"\b(sorry|admit|axiom|opaque|unsafe|implemented_by|extern|native_decide|"
    rb"run_cmd|run_elab|include_str|debug\.skipKernelTC)\b")
PROOF = re.compile(r"(?m)(:= by\n)((?:[ ]{2,}\S.*\n)+)")


def first_difference(a: bytes, b: bytes) -> str:
    n = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
    return f"byte {n}, line {a[:n].count(b'\n') + 1}"


def check_defs(challenge: bytes, defs: bytes) -> list[str]:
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
    imports = re.findall(rb"(?m)^(?:public |meta )*import .*$", defs)
    if imports != [b"public import Mathlib"]:
        errors.append(f"Defs imports {imports!r}; only Mathlib is allowed")
    hits = sorted({m.group(1).decode() for m in FORBIDDEN.finditer(defs)})
    if hits:
        errors.append(f"Defs contains {hits}")
    return errors


def statements(text: str, name: str) -> tuple[str, list[str], list[str]]:
    if text.count(HEADING) != 1:
        raise SystemExit(f"FAIL: {name} must contain the heading {HEADING.strip()!r} once")
    section = text[text.index(HEADING):]
    proofs = [m.group(2) for m in PROOF.finditer(section)]
    return PROOF.sub(r"\1  <proof>\n", section), proofs, re.findall(r"(?m)^theorem (\S+)", section)


def main() -> int:
    challenge = CHALLENGE.read_bytes()
    errors = check_defs(challenge, DEFS.read_bytes())
    c_norm, c_proofs, c_names = statements(challenge.decode(), CHALLENGE.name)
    s_text = SOLUTION.read_text()
    s_norm, s_proofs, s_names = statements(s_text, SOLUTION.name)
    if c_norm != s_norm:
        errors.append("Solution statements differ from the Challenge at "
                      + first_difference(s_norm.encode(), c_norm.encode())
                      + " of the normalized Statements section")
    if len(c_proofs) != len(c_names) or any(p != "  sorry\n" for p in c_proofs):
        errors.append("every Challenge theorem must end ':= by' followed by '  sorry'")
    if len(s_proofs) != len(s_names) or any(re.search(r"\bsorry\b", p) for p in s_proofs):
        errors.append("every Solution theorem needs a proof without sorry")
    head = s_text[: s_text.index(HEADING)]
    if re.search(r"\b(sorry|admit|axiom|opaque|unsafe)\b", head):
        errors.append("the Solution header contains a placeholder or escape keyword")
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    print(f"PASS: Defs is the Challenge definition block ({len(DEFS.read_bytes())} bytes); "
          f"the Solution repeats all {len(c_names)} statements: {', '.join(c_names)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
