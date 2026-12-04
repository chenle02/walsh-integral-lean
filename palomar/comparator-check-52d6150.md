# Comparator check of the Palomar Solution at 52d6150

Run locally on 2026-12-04, after the review 5 fixes to the source guard. No Lean file, lakefile,
manifest, toolchain or comparator configuration changed since `a49ef18` (`git diff --stat a49ef18`
over them is empty), so the build and axiom results below are those recorded for `a49ef18`;
Palomar's runner was run again at this commit. These are checks, not a gate: no receipt was written
and nothing was recorded in a registry.

- commit: `52d6150bc0a2cb8180abd4e76eba9a580112a07d`
- toolchain: `leanprover/lean4:v4.35.0`
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`

## Build and axioms (unchanged since a49ef18)

`lake build WalshIntegralPalomarBridge WalshIntegralPalomarChallenge WalshIntegralPalomarSolution`:
no error; the only warnings are the nine intended `sorry` of the Challenge. `#print axioms` on each
of the nine Solution theorems: `propext`, `Classical.choice`, `Quot.sound`.

## Source guard

`python3 -B scripts/check_palomar_defs.py`: PASS. `python3 -B scripts/test_check_palomar_defs.py`:
65 of 65 cases as expected.

## Palomar's runner

`bash scripts/verify-comparator.sh comparator/config-palomar.json`, with the copy of Palomar's
`verify-comparator.sh` shipped in lean-pkg 0.30.2 (vendored from PalomarTemplate `2891de4c`, sha256
`c0b12ad0818586141ca2428b32a8edd5ea004659a8266b87ffaaaddf5de52ac3`). It runs `lake comparator` with
the toolchain's own kernels, as Palomar does. Configuration sha256
`1fb1e4b940f1a860888805f2e8b910bbc3eff01da96114d7b7351e745dd8a554`.

```text
Current branch: HEAD
Using cache from origin: (some leanprover-community/mathlib4)
No files to download
Already decompressed 9031 file(s)
lean-path-shadow: none (11 entries, roots WalshIntegral,WalshIntegralChallenge,WalshIntegralPalomarBridge,WalshIntegralPalomarChallenge,WalshIntegralPalomarDefs,WalshIntegralPalomarSolution,WalshIntegralSolution,WalshIntegralTest)
== lake comparator (toolchain) comparator/config-palomar.json
Resolving dependencies
Building WalshIntegralPalomarChallenge
⚠ [9047/9048] Replayed WalshIntegralPalomarChallenge
warning: WalshIntegralPalomarChallenge.lean:268:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:286:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:299:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:316:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:322:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:329:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:337:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:348:8: declaration uses `sorry`
warning: WalshIntegralPalomarChallenge.lean:364:8: declaration uses `sorry`
Build completed successfully (9048 jobs).
Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, WalshIntegralPalomar.exists_completed_whiteNoise, WalshIntegralPalomar.measurable_timeSection, WalshIntegralPalomar.eLpNorm_sum_sq_le, WalshIntegralPalomar.existsUnique_extendsElementary, WalshIntegralPalomar.integral_sq_eq, WalshIntegralPalomar.integral_eq_zero, WalshIntegralPalomar.exists_predL2_of_mixedNormSq_lt_top, WalshIntegralPalomar.eLpNorm_sq_le, WalshIntegralPalomar.exists_predictable_modification, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce, Nat, String, String.mk, Char, optParam, autoParam, semiOutParam, outParam] from WalshIntegralPalomarChallenge
Building WalshIntegralPalomarSolution
Build completed successfully (9062 jobs).
Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, WalshIntegralPalomar.exists_completed_whiteNoise, WalshIntegralPalomar.measurable_timeSection, WalshIntegralPalomar.eLpNorm_sum_sq_le, WalshIntegralPalomar.existsUnique_extendsElementary, WalshIntegralPalomar.integral_sq_eq, WalshIntegralPalomar.integral_eq_zero, WalshIntegralPalomar.exists_predL2_of_mixedNormSq_lt_top, WalshIntegralPalomar.eLpNorm_sq_le, WalshIntegralPalomar.exists_predictable_modification, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce, Nat, String, String.mk, Char, optParam, autoParam, semiOutParam, outParam] from WalshIntegralPalomarSolution
Running con-ron kernel on solution
con-ron: accepted 58014 declarations (--verified)
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!

real	2m29.106s
user	0m20.555s
sys	0m2.247s
exit=0
```

## Not run

No `comparator-receipt` (the lab makes receipts on its designated host), no gate, and no run of
Palomar's full mechanical preflight (`verify_submission.py`). When this record was written, the
guard changes of `52d6150` had not yet been reviewed; the restructured proofs had been, by review 5
(`palomar/review5-gpt-6.2-astra-medium.md`, recorded in `eb67fa6`).

Correction, 2026-12-04: the first version of this paragraph said that no independent review of the
restructured proofs preceded this record. Review 5 did; review 6
(`palomar/review6-gpt-6.2-astra-medium.md`) pointed out the error.
