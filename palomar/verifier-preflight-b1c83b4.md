# Palomar verifier preflight of b1c83b4

- Branch `main`, commit `b1c83b4025a77e1657cd7767680ebb64abebe5aa`: the preflight record of `2982aec`, docs only, on
  top of the README refresh `2982aec` after the re-gate at `2a5386cfb74d`. The gate binds `2a5386cfb74d`; `b1c83b4`
  adds only `palomar/` files to `2982aec`, where `lean-pkg page walsh-integral --check` was current.
- Verifier: the Palomar verifier `scripts/verify_submission.py` of `PalomarRegistry/PalomarSubmission` at
  `7877721fb1fda0cbde516be36597821dffcf0968`, subcommand `prepare`, mode `preflight`, configuration
  `comparator/config-palomar.json`; the same clone, environment and commands as `verifier-preflight-2982aec.md`.
- Run: 2026-12-05, 02:28:28 to 02:28:35 UTC, on a local Linux host, after the push of `b1c83b4`. Exit 0; nothing on
  stdout or stderr.
- `lean-pkg palomar check` (0.30.4) at the same commit, after its push (below).
- No registry submission and no registration.

## Result

`"status": "pending"`, `"stage": "prepared"`, `"phase": "preparation"`, `"errors": []`, `"warnings": []`: a passing
preflight (the success path of `prepare`, `scripts/verify_submission.py` lines 1729 and 1735; the workflow keeps such a
report in mode `preflight`, `scripts/workflow_report.py` lines 92, 114, 117 and 222).

The ORCID record of `0000-0001-8010-136X` (`orcid_validation.records`), the responsible maintainer with that iD and
the MSC2020 codes `60H15` and `60H05` are as in the `2982aec` preflight.

## Commands

As for `2982aec`, with the new event file (`$P` the PalomarSubmission clone at `7877721fb1fd`, `$V` its Python
3.11.14 environment, `$R` a fresh run directory):

```sh
cd "$R" && PALOMAR_JOB_STARTED_AT=$(date +%s) BUNDLE_GEMFILE="$P/Gemfile" \
  PATH="$V/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" timeout 3600 \
  "$V/bin/python" "$P/scripts/verify_submission.py" prepare --event "$R/submission-inputs.json" \
  --work-dir "$R/work" --output "$R/mechanical-report.json" --licensee /usr/local/bin/bundle \
  > "$R/prepare.log" 2>&1
```

`prepare` clones the submitted commit from GitHub (`clone_commit(url, commit, source)`, `scripts/verify_submission.py`
line 1410), so it ran after the push.

## Event inputs

`verifier-preflight-b1c83b4-inputs.json` is the `--event` file byte for byte (SHA-256 `93fcf972556dace29b4527e70e1fd4ea0659ae768ec6d6cb6a6ac5d2162114ec`):

```json
{"inputs": {"repository": "chenle02/walsh-integral-lean", "commit": "b1c83b4025a77e1657cd7767680ebb64abebe5aa", "request_id": "localdryrun6", "mode": "preflight", "execution_profile": "", "options": "{\"comparator_config_path\": \"comparator/config-palomar.json\", \"authorization_relationship\": \"I am a responsible author or maintainer\"}"}}
```

`request_id` `localdryrun6` is a local label. The `authorization_relationship` label is a declaration the submitter
makes on a real submission.

## Report

`verifier-preflight-b1c83b4-report.json` is the `--output` file byte for byte (SHA-256 `098c7b6f70eb70bc7c2720adfc3f561cf99c98640a912b6c1131fdb5b8f55708`):

```json
{
  "challenge": {
    "module": "WalshIntegralPalomarChallenge"
  },
  "checked_at": "2026-12-05T02:28:28Z",
  "classification": {
    "arxiv": [
      {
        "code": "math.PR",
        "name": "Probability"
      }
    ],
    "msc2020": [
      {
        "code": "60H15",
        "name": "Stochastic partial differential equations (aspects of stochastic analysis)"
      },
      {
        "code": "60H05",
        "name": "Stochastic integrals"
      }
    ]
  },
  "comparator": {
    "challenge_module": "WalshIntegralPalomarChallenge",
    "definition_names": [],
    "path": "comparator/config-palomar.json",
    "permitted_axioms": [
      "propext",
      "Quot.sound",
      "Classical.choice"
    ],
    "sha256": "1fb1e4b940f1a860888805f2e8b910bbc3eff01da96114d7b7351e745dd8a554",
    "solution_module": "WalshIntegralPalomarSolution",
    "theorem_names": [
      "WalshIntegralPalomar.exists_completed_whiteNoise",
      "WalshIntegralPalomar.measurable_timeSection",
      "WalshIntegralPalomar.eLpNorm_sum_sq_le",
      "WalshIntegralPalomar.existsUnique_extendsElementary",
      "WalshIntegralPalomar.integral_sq_eq",
      "WalshIntegralPalomar.integral_eq_zero",
      "WalshIntegralPalomar.exists_predL2_of_mixedNormSq_lt_top",
      "WalshIntegralPalomar.eLpNorm_sq_le",
      "WalshIntegralPalomar.exists_predictable_modification"
    ]
  },
  "errors": [],
  "existing_id": null,
  "formalization": {
    "automation_method_count": 1,
    "path": "formalization.yaml",
    "project_name": "walsh-integral",
    "review_status": "unchecked",
    "sha256": "a77ae279b0cdd63b5fbd6d32a1ffbf135ab13260a3a38fcc524f7ee71a445a64",
    "source_count": 1
  },
  "lake_manifest": {
    "path": "lake-manifest.json",
    "sha256": "4613d80c583a8d8ce1176241cfdc90ca5fcb69677c83cef64d742db8a8e227d8"
  },
  "lakefile": {
    "format": "toml",
    "path": "lakefile.toml",
    "sha256": "8b3935a8482105ff6b83f7be29ffcc23bc4ea3f44245912617cb64c29e252768"
  },
  "lean_toolchain": "leanprover/lean4:v4.35.0",
  "lean_toolchain_path": "lean-toolchain",
  "license": {
    "declared_identifier": "Apache-2.0",
    "detected_identifier": "Apache-2.0",
    "path": "LICENSE",
    "sha256": "19dde8d4837a5d999b9b40b6d2637857dc58ebf15903044ccd2d58a0426097e8"
  },
  "orcid_validation": {
    "checked_at": "2026-12-05T02:28:34Z",
    "records": [
      {
        "orcid": "0000-0001-8010-136X",
        "record_url": "https://orcid.org/0000-0001-8010-136X"
      }
    ],
    "registry": "https://orcid.org",
    "schema_version": 1
  },
  "phase": "preparation",
  "provenance": {
    "mathematical_sources": [
      {
        "authors": [],
        "note": "Formalization of known mathematical results with explicit hypotheses; no mathematical novelty is asserted.",
        "relationship": "formalizes",
        "title": "Space-time Gaussian white noise, Walsh integration and martingale moment estimates"
      }
    ],
    "related_formalizations": [
      {
        "identifier": "https://github.com/leanprover-community/mathlib4",
        "note": "pinned in lake-manifest.json",
        "relationship": "builds-on"
      }
    ],
    "repository_role": "substantive-development",
    "responsible_maintainers": [
      {
        "name": "Le Chen",
        "orcid": "0000-0001-8010-136X"
      }
    ],
    "result_origin": "source-based"
  },
  "schema_version": 1,
  "solution": {
    "module": "WalshIntegralPalomarSolution"
  },
  "source": {
    "bytes": 93283555,
    "commit": "b1c83b4025a77e1657cd7767680ebb64abebe5aa",
    "repository": "chenle02/walsh-integral-lean",
    "repository_url": "https://github.com/chenle02/walsh-integral-lean",
    "tree_url": "https://github.com/chenle02/walsh-integral-lean/tree/b1c83b4025a77e1657cd7767680ebb64abebe5aa"
  },
  "source_requirements": {
    "files_checked": 87,
    "maximum_lines": 10000,
    "module_required": true,
    "schema_version": 1
  },
  "stage": "prepared",
  "status": "pending",
  "submission": {
    "authorization": {
      "relationship": "maintainer"
    },
    "requested_paths": {
      "comparator_config_path": "comparator/config-palomar.json",
      "formalization_metadata_path": "",
      "project_path": ""
    },
    "submission_id": "localdryrun6"
  },
  "toolchain_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
  "verification_profile": {
    "id": "palomar-namespace-16x32-v1",
    "limits": {
      "execution_budget_seconds": 19800,
      "file_size_max_bytes": 1099511627776,
      "job_timeout_minutes": 350,
      "memory_high_percent": 95,
      "memory_max_percent": 98,
      "minimum_host_memory_bytes": 30064771072,
      "minimum_workspace_free_bytes": 21474836480,
      "open_files_max": 1048576,
      "tasks_max": 32768
    },
    "runner": {
      "architecture": "x86_64",
      "label": "nscloud-ubuntu-24.04-amd64-16x32-with-features",
      "labels": [
        "nscloud-ubuntu-24.04-amd64-16x32-with-features",
        "namespace-features:container.privileged=true"
      ],
      "provider": "namespace"
    },
    "sha256": "8a124c2d0f369a019e8cb807854b47a9c711f0592ed3bfcda49718dfb457fad0",
    "trusted_tools": {
      "bwrap_source_tag": "v0.12.0",
      "toolchain_floor": "v4.35.0-rc2"
    }
  },
  "warnings": []
}
```

## Compared with the 2982aec preflight

Against `verifier-preflight-2982aec-report.json`, 71 of 77 fields are equal, `formalization.sha256` among them. The
six that differ:

| Field | 2982aec | b1c83b4 |
|---|---|---|
| `source.commit`, `source.tree_url` | `2982aec` | `b1c83b4` |
| `source.bytes` | 93265269 | 93283555 |
| `submission.submission_id` | `localdryrun5` | `localdryrun6` |
| `checked_at`, `orcid_validation.checked_at` | 2026-12-05, 00:53 to 00:54 UTC | 2026-12-05, 02:28 UTC |

`source.bytes` is the total size of the tracked files at the commit (`git ls-tree -r -l`); it grew by 18286 bytes,
the three files of the preflight record of `2982aec` that `b1c83b4` adds.

## lean-pkg palomar check

Run in the registered checkout, read-only (`LEAN_PKG_COMMIT` and `LEAN_PKG_PUSH` unset), lean-pkg 0.30.4, at
2026-12-05, 02:28:07 UTC, after the push (the checkout had fetched, and `origin/main` was `b1c83b4`):

```sh
lean-pkg palomar check walsh-integral --rev b1c83b4 --config comparator/config-palomar.json
```

Exit 0. Output, byte for byte (SHA-256 `14d4f1066923b0e9d704be8ad490214fd452774ea7f3982bc7a56360041ebb08`):

```text
walsh-integral: Palomar check at b1c83b4025a7: READY [--rev]
rules: PalomarSubmission@d4e41c1d5b0d (committed 2026-10-05, read 2026-10-16); toolchain minimum v4.35.0-rc2; 87 .lean file(s), 0 without a module header
not checked (Palomar's verifier does): the header with Lean's parser (this check reads the first token after comments, as Palomar's own pre-installation scan does); the licence text against SPDX with licensee (only a marker for MIT, Apache-2.0, BSD); arXiv and MSC2020 codes against the taxonomies; ORCID iDs against the ORCID Registry; Challenge imports against the trusted dependencies; declaration names as canonical Lean identifiers; Git LFS pointers; dependency pins and hosts in lake-manifest.json; the build, the export and the comparator run itself
```

The output equals the post-push output for `2982aec` in `verifier-preflight-2982aec.md` apart from the commit in the
first line. The rules are those pinned in lean-pkg 0.30.4 (PalomarSubmission `d4e41c1d5b0d`).

## Not run, and differences from the workflow

As in `verifier-preflight-d95d76e.md`: the `execute` stage was not run (bubblewrap 0.12.0 and sudo), Python 3.11.14
stands in for the pinned 3.11.18, and the run had no GitHub Actions context. The comparator receipt of `2a5386cfb74d`
(`.lean-receipts/2a5386cfb74d-comparator.json`, toolchain mechanism, both configurations pass) is the closest local
evidence for the `execute` stage; it is not that stage. No registry submission and no registration.

## Facts in the report

- `formalization.review_status` is `unchecked`.
- The one mathematical source lists no authors.
