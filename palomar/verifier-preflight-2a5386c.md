# Palomar verifier preflight of 2a5386c

- Branch `main`, commit `2a5386cfb74d790339e95bce3cf7d0f4b4e2c29c`: `formalization.yaml` now gives the responsible
  maintainer Le Chen as a person mapping with the ORCID iD `0000-0001-8010-136X`, and the MSC2020 codes `60H15` and
  `60H05` beside arXiv `math.PR`.
- Verifier: the Palomar verifier `scripts/verify_submission.py` of `PalomarRegistry/PalomarSubmission` at
  `7877721fb1fda0cbde516be36597821dffcf0968`, subcommand `prepare`, mode `preflight`, configuration
  `comparator/config-palomar.json`; the same clone, environment and commands as `verifier-preflight-d95d76e.md`.
- Run: 2026-12-04, 22:49:57 to 22:50:02 UTC, on a local Linux host. Exit 0; nothing on stdout or stderr.
- No registry submission and no registration.

## Result

`"status": "pending"`, `"stage": "prepared"`, `"phase": "preparation"`, `"errors": []`, `"warnings": []`: a passing
preflight (the success path of `prepare`, `scripts/verify_submission.py` lines 1729 and 1735; the workflow keeps such a
report in mode `preflight`, `scripts/workflow_report.py` lines 92, 114, 117 and 222).

The new metadata passed the verifier's own checks:

- **ORCID:** `orcid_validation.records` is `[{"orcid": "0000-0001-8010-136X", "record_url":
  "https://orcid.org/0000-0001-8010-136X"}]`. Preparation checks the check digit and asks the public ORCID Registry
  whether that exact iD names a current record (PalomarSubmission README); a missing or deactivated record would be a
  metadata error. The check establishes that the record existed at that time; it does not authenticate the submitter.
- **MSC2020:** `classification.msc2020` is `60H15` "Stochastic partial differential equations (aspects of stochastic
  analysis)" and `60H05` "Stochastic integrals", named from the Palomar taxonomy.

## Commands

As for `d95d76e`, with the new event file (`$P` the PalomarSubmission clone at `7877721fb1fd`, `$V` its Python 3.11.14
environment, `$R` a fresh run directory):

```sh
cd "$R" && PALOMAR_JOB_STARTED_AT=$(date +%s) BUNDLE_GEMFILE="$P/Gemfile" \
  PATH="$V/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" timeout 3600 \
  "$V/bin/python" "$P/scripts/verify_submission.py" prepare --event "$R/submission-inputs.json" \
  --work-dir "$R/work" --output "$R/mechanical-report.json" --licensee /usr/local/bin/bundle \
  > "$R/prepare.log" 2>&1
```

## Event inputs

`verifier-preflight-2a5386c-inputs.json` is the `--event` file byte for byte (SHA-256 `81ec8248b8225ca352878b9dd3cc67155f894962c4302019a90d0d2abf74b328`):

```json
{"inputs": {"repository": "chenle02/walsh-integral-lean", "commit": "2a5386cfb74d790339e95bce3cf7d0f4b4e2c29c", "request_id": "localdryrun4", "mode": "preflight", "execution_profile": "", "options": "{\"comparator_config_path\": \"comparator/config-palomar.json\", \"authorization_relationship\": \"I am a responsible author or maintainer\"}"}}
```

`request_id` `localdryrun4` is a local label. The `authorization_relationship` label is a declaration the submitter
makes on a real submission.

## Report

`verifier-preflight-2a5386c-report.json` is the `--output` file byte for byte (SHA-256 `c050f8f34a84509a1cc9fd158b576c30635d9bd4803a1bdd8fca20e929f388f1`):

```json
{
  "challenge": {
    "module": "WalshIntegralPalomarChallenge"
  },
  "checked_at": "2026-12-04T22:49:57Z",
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
    "checked_at": "2026-12-04T22:50:02Z",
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
    "bytes": 88847120,
    "commit": "2a5386cfb74d790339e95bce3cf7d0f4b4e2c29c",
    "repository": "chenle02/walsh-integral-lean",
    "repository_url": "https://github.com/chenle02/walsh-integral-lean",
    "tree_url": "https://github.com/chenle02/walsh-integral-lean/tree/2a5386cfb74d790339e95bce3cf7d0f4b4e2c29c"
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
    "submission_id": "localdryrun4"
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

## Compared with the d95d76e preflight

Against `verifier-preflight-d95d76e-report.json`, 67 of 77 fields are equal. The ten that differ:

| Field | d95d76e | 2a5386c |
|---|---|---|
| `orcid_validation.records` | `[]` | the record of `0000-0001-8010-136X` |
| `provenance.responsible_maintainers` | `Le Chen` | `Le Chen` with `orcid` `0000-0001-8010-136X` |
| `classification.msc2020` | `[]` | `60H15`, `60H05` |
| `formalization.sha256` | `e2f5a5bc…` | `a77ae279…` |
| `source.commit`, `source.tree_url` | `d95d76e` | `2a5386c` |
| `source.bytes` | 88829774 | 88847120 |
| `submission.submission_id` | `localdryrun3` | `localdryrun4` |
| `checked_at`, `orcid_validation.checked_at` | 22:21 UTC | 22:49 to 22:50 UTC |

## Not run, and differences from the workflow

As in `verifier-preflight-d95d76e.md`: the `execute` stage was not run (bubblewrap 0.12.0 and sudo), Python 3.11.14
stands in for the pinned 3.11.18, and the run had no GitHub Actions context. The comparator receipt of `2a5386cfb74d`
(`.lean-receipts/2a5386cfb74d-comparator.json` once committed, toolchain mechanism, both configurations pass) is the
closest local evidence for the `execute` stage; it is not that stage. No registry submission and no registration.

## Facts in the report

- `formalization.review_status` is `unchecked`.
- The one mathematical source lists no authors.
