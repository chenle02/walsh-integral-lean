# Palomar verifier preflight of 2982aec

- Branch `main`, commit `2982aec890ec1b7a87320a86f1a1ba404f8536b1`: the README refresh after the re-gate at
  `2a5386cfb74d`, on top of the evidence commit `9aa74b8` (the receipts of `2a5386cfb74d`) and the preflight record
  of `2a5386c` (`f276c7a`). The gate binds `2a5386cfb74d`; at `2982aec`, `lean-pkg page walsh-integral --check`
  says `walsh-integral: page: current (README.md)`.
- Verifier: the Palomar verifier `scripts/verify_submission.py` of `PalomarRegistry/PalomarSubmission` at
  `7877721fb1fda0cbde516be36597821dffcf0968`, subcommand `prepare`, mode `preflight`, configuration
  `comparator/config-palomar.json`; the same clone, environment and commands as `verifier-preflight-2a5386c.md`.
- Run: 2026-12-05, 00:53:59 to 00:54:05 UTC, on a local Linux host, after the push of `2982aec`. Exit 0; nothing on
  stdout or stderr.
- `lean-pkg palomar check` (0.30.4) at the same commit, before and after the push (below).
- No registry submission and no registration.

## Result

`"status": "pending"`, `"stage": "prepared"`, `"phase": "preparation"`, `"errors": []`, `"warnings": []`: a passing
preflight (the success path of `prepare`, `scripts/verify_submission.py` lines 1729 and 1735; the workflow keeps such a
report in mode `preflight`, `scripts/workflow_report.py` lines 92, 114, 117 and 222).

The ORCID record of `0000-0001-8010-136X` (`orcid_validation.records`), the responsible maintainer with that iD and
the MSC2020 codes `60H15` and `60H05` are as in the `2a5386c` preflight.

## Commands

As for `2a5386c`, with the new event file (`$P` the PalomarSubmission clone at `7877721fb1fd`, `$V` its Python
3.11.14 environment, `$R` a fresh run directory):

```sh
cd "$R" && PALOMAR_JOB_STARTED_AT=$(date +%s) BUNDLE_GEMFILE="$P/Gemfile" \
  PATH="$V/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" timeout 3600 \
  "$V/bin/python" "$P/scripts/verify_submission.py" prepare --event "$R/submission-inputs.json" \
  --work-dir "$R/work" --output "$R/mechanical-report.json" --licensee /usr/local/bin/bundle \
  > "$R/prepare.log" 2>&1
```

`prepare` clones the submitted commit from GitHub (`clone_commit(url, commit, source)`, `scripts/verify_submission.py`
line 1410), so it ran only after the push.

## Event inputs

`verifier-preflight-2982aec-inputs.json` is the `--event` file byte for byte (SHA-256 `ac9cc537b5dd57411aacf0fcfc321e106f3bafea6d18d3db5b5fe731e1b2b939`):

```json
{"inputs": {"repository": "chenle02/walsh-integral-lean", "commit": "2982aec890ec1b7a87320a86f1a1ba404f8536b1", "request_id": "localdryrun5", "mode": "preflight", "execution_profile": "", "options": "{\"comparator_config_path\": \"comparator/config-palomar.json\", \"authorization_relationship\": \"I am a responsible author or maintainer\"}"}}
```

`request_id` `localdryrun5` is a local label. The `authorization_relationship` label is a declaration the submitter
makes on a real submission.

## Report

`verifier-preflight-2982aec-report.json` is the `--output` file byte for byte (SHA-256 `fad91620bc01b5155d35e7aa31c4609999c6348a987b6cdf5ef30566cee3516c`):

```json
{
  "challenge": {
    "module": "WalshIntegralPalomarChallenge"
  },
  "checked_at": "2026-12-05T00:53:59Z",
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
    "checked_at": "2026-12-05T00:54:04Z",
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
    "bytes": 93265269,
    "commit": "2982aec890ec1b7a87320a86f1a1ba404f8536b1",
    "repository": "chenle02/walsh-integral-lean",
    "repository_url": "https://github.com/chenle02/walsh-integral-lean",
    "tree_url": "https://github.com/chenle02/walsh-integral-lean/tree/2982aec890ec1b7a87320a86f1a1ba404f8536b1"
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
    "submission_id": "localdryrun5"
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

## Compared with the 2a5386c preflight

Against `verifier-preflight-2a5386c-report.json`, 71 of 77 fields are equal, `formalization.sha256` among them
(`formalization.yaml` is the same file at both commits). The six that differ:

| Field | 2a5386c | 2982aec |
|---|---|---|
| `source.commit`, `source.tree_url` | `2a5386c` | `2982aec` |
| `source.bytes` | 88847120 | 93265269 |
| `submission.submission_id` | `localdryrun4` | `localdryrun5` |
| `checked_at`, `orcid_validation.checked_at` | 2026-12-04, 22:49 to 22:50 UTC | 2026-12-05, 00:53 to 00:54 UTC |

`source.bytes` is the total size of the tracked files at the commit (`git ls-tree -r -l`; equal at `d95d76e`,
`2a5386c` and `2982aec`). It grew by 4418149 bytes: 4402292 for the six receipt files of `2a5386cfb74d`, 15420 for the
preflight record of `2a5386c` and 437 for the README refresh.

## lean-pkg palomar check

Run in the registered checkout, read-only (`LEAN_PKG_COMMIT` and `LEAN_PKG_PUSH` unset), lean-pkg 0.30.4:

```sh
lean-pkg palomar check walsh-integral --rev 2982aec --config comparator/config-palomar.json
```

After the push (2026-12-05, 00:54:23 UTC; the checkout had fetched, and `origin/main` was `2982aec`): exit 0. Output,
byte for byte (SHA-256 `f957620fb9c27067ef81eb79c88c77a6044ab07f0f6d34586f8bca9d14985235`):

```text
walsh-integral: Palomar check at 2982aec890ec: READY [--rev]
rules: PalomarSubmission@d4e41c1d5b0d (committed 2026-10-05, read 2026-10-16); toolchain minimum v4.35.0-rc2; 87 .lean file(s), 0 without a module header
not checked (Palomar's verifier does): the header with Lean's parser (this check reads the first token after comments, as Palomar's own pre-installation scan does); the licence text against SPDX with licensee (only a marker for MIT, Apache-2.0, BSD); arXiv and MSC2020 codes against the taxonomies; ORCID iDs against the ORCID Registry; Challenge imports against the trusted dependencies; declaration names as canonical Lean identifiers; Git LFS pointers; dependency pins and hosts in lake-manifest.json; the build, the export and the comparator run itself
```

Before the push (2026-12-04, 23:51:59 UTC; the commit was in no remote-tracking branch): exit 0, READY with one
warning. Output, byte for byte (SHA-256 `d2b60d526337594af313105fa575faaaf10f8390497733471f82724334ffdca8`):

```text
walsh-integral: Palomar check at 2982aec890ec: READY (1 warning(s): submission steps or advice) [--rev]
  WARN  commit.not_pushed: commit 2982aec890ec is in no remote-tracking branch (local refs; nothing fetched)
        fix: push it; Palomar pins a commit of the public repository
rules: PalomarSubmission@d4e41c1d5b0d (committed 2026-10-05, read 2026-10-16); toolchain minimum v4.35.0-rc2; 87 .lean file(s), 0 without a module header
not checked (Palomar's verifier does): the header with Lean's parser (this check reads the first token after comments, as Palomar's own pre-installation scan does); the licence text against SPDX with licensee (only a marker for MIT, Apache-2.0, BSD); arXiv and MSC2020 codes against the taxonomies; ORCID iDs against the ORCID Registry; Challenge imports against the trusted dependencies; declaration names as canonical Lean identifiers; Git LFS pointers; dependency pins and hosts in lake-manifest.json; the build, the export and the comparator run itself
walsh-integral: Palomar check at 2982aec890ec: READY (1 warning(s): submission steps or advice)
```

The warning comes from `git for-each-ref --contains <commit> refs/remotes/` in the registered checkout
(`palomar_check.py`, `repository_gaps`): it reads local refs only, so the checkout must fetch after the push. The
rules are those pinned in lean-pkg 0.30.4 (PalomarSubmission `d4e41c1d5b0d`).

## Not run, and differences from the workflow

As in `verifier-preflight-d95d76e.md`: the `execute` stage was not run (bubblewrap 0.12.0 and sudo), Python 3.11.14
stands in for the pinned 3.11.18, and the run had no GitHub Actions context. The comparator receipt of `2a5386cfb74d`
(`.lean-receipts/2a5386cfb74d-comparator.json`, toolchain mechanism, both configurations pass) is the closest local
evidence for the `execute` stage; it is not that stage. No registry submission and no registration.

## Facts in the report

- `formalization.review_status` is `unchecked`.
- The one mathematical source lists no authors.
