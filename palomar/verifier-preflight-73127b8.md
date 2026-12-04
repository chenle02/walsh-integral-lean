# Palomar verifier preflight of 73127b8

- Branch `palomar/challenge-draft`, commit `73127b89d9272ded162cdb96a4f541ea7b45af35` (`a8f35bf` plus its six
  receipt files).
- Verifier: the Palomar verifier `scripts/verify_submission.py` of `PalomarRegistry/PalomarSubmission` at
  `351a8fde2398f75215fc3e4ada37061d0ef4f151` (committed 2026-11-28), subcommand `prepare`, mode `preflight`.
- Configuration: `comparator/config-palomar.json`.
- Run: 2026-12-04, 18:13:22 to 18:13:26 UTC, on a local Linux host. Exit 0; nothing on stdout or stderr.
- No registry submission. The verifier holds no Palomar credential, the run had no token-like environment
  variable, and the verifier reads Palomar registry data only in `correction` mode, which was not used.

## Result

`"status": "pending"`, `"stage": "prepared"`, `"phase": "preparation"`, `"errors": []`, `"warnings": []`.

At this PalomarSubmission commit, `prepare` writes `pending` and `prepared` only on its success path, where it
also gives the workflow `ready=true` (`scripts/verify_submission.py` lines 1729 and 1735). Every failure path
writes `fail` or `error` with `ready=false`, and `prepare` returns 0 in every case (line 1760), so the report,
not the exit status, is the verdict. In the Palomar workflow a `preflight` report with status `pending` and
`ready=true` is kept as it is and passes the job gate (`scripts/workflow_report.py` lines 92, 114, 117 and 222).

## Commands

`$P` is a clone of PalomarSubmission, `$V` a Python 3.11 virtual environment, `$R` the run directory.

```sh
git clone https://github.com/PalomarRegistry/PalomarSubmission "$P"
git -C "$P" checkout --detach 351a8fde2398f75215fc3e4ada37061d0ef4f151
python3.11 -m venv "$V"   # CPython 3.11.14
"$V/bin/python" -m pip install --disable-pip-version-check --require-hashes --no-deps -r "$P/requirements.txt"
(cd "$P" && bundle config set --local deployment true && bundle config set --local path vendor/bundle \
  && bundle install --jobs 4)
cd "$R" && PALOMAR_JOB_STARTED_AT=$(date +%s) BUNDLE_GEMFILE="$P/Gemfile" \
  PATH="$V/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" timeout 3600 \
  "$V/bin/python" "$P/scripts/verify_submission.py" prepare --event "$R/submission-inputs.json" \
  --work-dir "$R/work" --output "$R/mechanical-report.json" --licensee /usr/local/bin/bundle \
  > "$R/prepare.log" 2>&1
```

pip installed PyYAML 6.0.3 against the hashes pinned in `requirements.txt`; bundler installed licensee 10.0.0
from `Gemfile.lock`. `prepare.log` stayed empty.

## Event inputs

`verifier-preflight-73127b8-inputs.json` is the `--event` file byte for byte (SHA-256 `25505e0c8887d6eb70885e12394dfa538ac673bbf3dadf9116fee5e517397ec6`):

```json
{"inputs": {"repository": "chenle02/walsh-integral-lean", "commit": "73127b89d9272ded162cdb96a4f541ea7b45af35", "request_id": "localdryrun1", "mode": "preflight", "execution_profile": "", "options": "{\"comparator_config_path\": \"comparator/config-palomar.json\", \"authorization_relationship\": \"I am a responsible author or maintainer\"}"}}
```

`request_id` `localdryrun1` is a local label, not a Palomar submission id. `authorization_relationship` is one of
the four labels of `scripts/submission_contract.py`; the report records it as `maintainer`.

## Report

`verifier-preflight-73127b8-report.json` is the `--output` file byte for byte (SHA-256 `1ab22ef3422d7ee4bebd64f2af855e36916cd18d6dd5515b89ff3673e3573a7e`):

```json
{
  "challenge": {
    "module": "WalshIntegralPalomarChallenge"
  },
  "checked_at": "2026-12-04T18:13:22Z",
  "classification": {
    "arxiv": [
      {
        "code": "math.PR",
        "name": "Probability"
      }
    ],
    "msc2020": []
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
    "sha256": "e2f5a5bcc19e05f8b016d4d37f4c679428db7173cc97efc9f3b37e85bca2478e",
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
    "checked_at": "2026-12-04T18:13:25Z",
    "records": [],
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
        "name": "Le Chen"
      }
    ],
    "result_origin": "source-based"
  },
  "schema_version": 1,
  "solution": {
    "module": "WalshIntegralPalomarSolution"
  },
  "source": {
    "bytes": 80003453,
    "commit": "73127b89d9272ded162cdb96a4f541ea7b45af35",
    "repository": "chenle02/walsh-integral-lean",
    "repository_url": "https://github.com/chenle02/walsh-integral-lean",
    "tree_url": "https://github.com/chenle02/walsh-integral-lean/tree/73127b89d9272ded162cdb96a4f541ea7b45af35"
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
    "submission_id": "localdryrun1"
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

The `verification_profile` block describes the Palomar production profile, not the host that ran this preflight.

## How this run differs from the Palomar workflow

- Python 3.11.14; the workflow pins 3.11.18, for which no build was at hand. The pinned PyYAML hashes matched.
- A local host, not the `palomar-namespace-16x32-v1` runner, and no GitHub Actions context: no `ready` step
  output was written, and the `finalize` and upload steps did not run.

## Not run

- The `execute` stage of a `full` run: `check-capacity`, the trusted downloads, the build, the export, the
  comparator and the kernels, inside bubblewrap 0.12.0 (pinned by `BWRAP_VERSION` in `scripts/install_bwrap.sh`
  line 12, checked by `execute` at `scripts/verify_submission.py` line 6112) under cgroup supervision. The
  workflow builds that bubblewrap after `sudo apt-get`, which this host did not allow. The host restricts
  unprivileged user namespaces through AppArmor (`kernel.apparmor_restrict_unprivileged_userns = 1`); its
  system bubblewrap (0.9.0) works under that setting, and a newly built one would need its own profile (not
  tested). Running the system bubblewrap under the 0.12.0 tag would misstate the sandbox.
- The closest evidence for that stage is the comparator receipt of `a8f35bf`
  (`.lean-receipts/a8f35bfbf5a7-comparator.json`, toolchain mechanism, both configurations pass), whose Lean
  sources are those of `73127b8`. It is not the Palomar `execute` stage.
- No registry submission and no registration.

## Facts in the report

- `formalization.review_status` is `unchecked`.
- `orcid_validation.records` is empty: `responsible_maintainers` gives a name and no ORCID iD.
- `classification.msc2020` is empty (0 to 8 codes are allowed).
- The one mathematical source lists no authors.
