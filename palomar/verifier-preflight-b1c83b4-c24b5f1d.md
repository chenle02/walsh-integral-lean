# Palomar verifier preflight of b1c83b4 at PalomarSubmission c24b5f1d249c

- Branch `main`, commit `b1c83b4025a77e1657cd7767680ebb64abebe5aa`, the commit already preflighted at
  PalomarSubmission `7877721fb1fd` (`verifier-preflight-b1c83b4.md`), judged again by a newer verifier.
- Verifier: `scripts/verify_submission.py` of `PalomarRegistry/PalomarSubmission` at
  `c24b5f1d249c7ada417b13c4875b126a40b693eb` (committed 2026-12-05, 02:08:58 UTC), 6 commits after `7877721fb1fd`;
  subcommand `prepare`, mode `preflight`, configuration `comparator/config-palomar.json`.
- Run: 2026-12-05, 03:15:22 to 03:15:34 UTC, on a local Linux host, with a new clone and a new environment. Exit 0;
  nothing on stdout or stderr.
- No registry submission and no registration.

## Why this run

`lean-pkg palomar check walsh-integral --rules-status` (lean-pkg 0.31.0) found PalomarSubmission main at `c24b5f1d249c`
with `README.md` changed since the rules pin `d4e41c1d5b0d`, and `browser-preflight-policy.json` and `toolchains.json`
unchanged. `lean-pkg palomar check walsh-integral --rev b1c83b4 --rules-commit c24b5f1d249c` stayed READY and named the
changed README rule section: Required source layout.

## Result

`"status": "pending"`, `"stage": "prepared"`, `"phase": "preparation"`, `"errors": []`, `"warnings": []`: a passing
preflight, as at `7877721fb1fd`.

## Commands

`$W` a fresh work directory, `$P` the PalomarSubmission clone, `$V` its Python environment, `$PY` a uv-managed CPython
3.11.14, `$R` a fresh run directory. Between `7877721fb1fd` and `c24b5f1d249c`, `requirements.txt`, `Gemfile` and
`Gemfile.lock` are unchanged; four scripts changed (961 insertions, 120 deletions): `render_challenge.py`,
`verification_profile.py`, `verify_submission.py` (66 lines) and the new `verso_toolchains.py`.

```sh
git clone -q https://github.com/PalomarRegistry/PalomarSubmission.git "$P"
git -C "$P" checkout -q --detach c24b5f1d249c7ada417b13c4875b126a40b693eb
"$PY" -m venv "$V"
"$V/bin/python" -m pip install -q --disable-pip-version-check --require-hashes --no-deps -r "$P/requirements.txt"
cd "$P" && /usr/local/bin/bundle config set --local deployment true \
  && /usr/local/bin/bundle config set --local path vendor/bundle && /usr/local/bin/bundle install --jobs 4
cd "$R" && env -u GITHUB_TOKEN -u GH_TOKEN PALOMAR_JOB_STARTED_AT=$(date +%s) BUNDLE_GEMFILE="$P/Gemfile" \
  PATH="$V/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" timeout 3600 \
  "$V/bin/python" "$P/scripts/verify_submission.py" prepare --event "$R/submission-inputs.json" \
  --work-dir "$R/work" --output "$R/mechanical-report.json" --licensee /usr/local/bin/bundle \
  > "$R/prepare.log" 2>&1
```

## Event inputs

`verifier-preflight-b1c83b4-c24b5f1d-inputs.json` is the `--event` file byte for byte (SHA-256 `606e6f5e96926167b894f4644b6ce58fd89c8c503b6b78f43560f5c985f5f74a`):

```json
{"inputs": {"repository": "chenle02/walsh-integral-lean", "commit": "b1c83b4025a77e1657cd7767680ebb64abebe5aa", "request_id": "localdryrun7", "mode": "preflight", "execution_profile": "", "options": "{\"comparator_config_path\": \"comparator/config-palomar.json\", \"authorization_relationship\": \"I am a responsible author or maintainer\"}"}}
```

`request_id` `localdryrun7` is a local label. The `authorization_relationship` label is a declaration the submitter
makes on a real submission.

## Report

`verifier-preflight-b1c83b4-c24b5f1d-report.json` is the `--output` file byte for byte (SHA-256 `0e19f9cfb6b82c0334326ef2022f33c77b2bf815d7eb81ce276de86dbb550633`):

```json
{
  "challenge": {
    "module": "WalshIntegralPalomarChallenge"
  },
  "checked_at": "2026-12-05T03:15:22Z",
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
    "checked_at": "2026-12-05T03:15:33Z",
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
    "submission_id": "localdryrun7"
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

## Compared with the 7877721fb1fd run

Against `verifier-preflight-b1c83b4-report.json` (the same commit at PalomarSubmission `7877721fb1fd`), both reports
have the same 77 fields, none added or removed, and 74 are equal: the source, `formalization.sha256`, the ORCID
record, the MSC2020 codes and the verification profile among them. The three that differ:

| Field | 7877721fb1fd run | c24b5f1d249c run |
|---|---|---|
| `checked_at` | 2026-12-05, 02:28:28 UTC | 2026-12-05, 03:15:22 UTC |
| `orcid_validation.checked_at` | 2026-12-05, 02:28:34 UTC | 2026-12-05, 03:15:33 UTC |
| `submission.submission_id` | `localdryrun6` | `localdryrun7` |

## The new layout checks run in execute, not in prepare

The changed README section adds two refusals: `module_root_shadowed` now covers the Solution module as well as the
Challenge, and a Challenge or Solution source that resolves under a `.lake` directory is refused
(`challenge.module_under_lake`, `solution.module_under_lake`). In `scripts/verify_submission.py` at `c24b5f1d249c`
both run only in `execute()`: `module_root_shadowed` is raised at line 6423, and `reject_lake_module_paths`, which
raises `module_under_lake`, is called at line 6424. This `prepare` run says nothing about them.

Read-only checks for this package, not the verifier: the declared modules are `WalshIntegralPalomarChallenge` and
`WalshIntegralPalomarSolution`, both top-level files of the repository, and neither name is a top-level entry of any
of the nine dependencies (aesop, batteries, Cli, importGraph, LeanSearchClient, mathlib, plausible, proofwidgets, Qq).

## Not run, and differences from the workflow

As in `verifier-preflight-d95d76e.md`: the `execute` stage was not run (bubblewrap 0.12.0 and sudo), Python 3.11.14
stands in for the pinned 3.11.18 (`.github/workflows/submission.yml` is unchanged between the two verifier commits),
and the run had no GitHub Actions context. No registry submission and no registration.

## Facts in the report

- `formalization.review_status` is `unchecked`.
- The one mathematical source lists no authors.
