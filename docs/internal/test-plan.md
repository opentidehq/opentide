---
title: Test plan
description: Master test plan for Project TideKit migration phases.
---

# Master Test Plan — Project TideKit

Epic: [#60](https://github.com/opentidehq/CoreTide/issues/60) · Agent guide: [`AGENTS.md`](https://github.com/opentidehq/opentide/blob/development/AGENTS.md)

---

## Summary Matrix

| Phase | Issue | Primary test type | Verification |
|-------|-------|-------------------|--------------|
| 0 | [#61](https://github.com/opentidehq/CoreTide/issues/61) | Smoke + grep | `rg` counts, pipeline scripts |
| 1 | [#62](https://github.com/opentidehq/CoreTide/issues/62) | Import smoke | Shim imports, no circular deps |
| 2 | [#63](https://github.com/opentidehq/CoreTide/issues/63) | Invariant | `Opentide` + legacy shims, capability flags |
| 3 | [#64](https://github.com/opentidehq/CoreTide/issues/64) | Regression | Schema regen, EnumResolver fixes |
| 4 | [#65](https://github.com/opentidehq/CoreTide/issues/65) | Inventory + diff | `behaviour-inventory.md`, byte diff |
| 5 | [#66](https://github.com/opentidehq/CoreTide/issues/66) | Install smoke | `pip install -e .` |
| 6 | [#67](https://github.com/opentidehq/CoreTide/issues/67) | CLI | Typer CliRunner |
| 7 | [#68](https://github.com/opentidehq/CoreTide/issues/68) | MCP | Tool/resource smoke |
| 8 | [#69](https://github.com/opentidehq/CoreTide/issues/69) | Packaging | `hatch build`, `twine check` |
| 9 | [#71](https://github.com/opentidehq/CoreTide/issues/71) | Full pytest | ≥80% cov, ruff, ty, mkdocs |

---

## Platform Capability Invariants

| Platform | Deploy | Validate |
|----------|:------:|:--------:|
| sentinel | ✅ | ✅ |
| microsoft_defender | ✅ | ✅ |
| splunk | ✅ | ✅ |
| sentinel_one | ✅ | ✅ |
| carbon_black_cloud | ✅ | ✅ |
| elastic | ✅ | ✅ |
| crowdstrike | ✅ | ❌ |
| harfanglab | ✅ | ❌ |

Tests: `tests/test_platforms/test_capabilities.py` (Phase 9).

---

## Phase Details

### Phase 0 ([#61](https://github.com/opentidehq/CoreTide/issues/61))

- Remove CDM/BDR/lookups; fix `Templates.dom` bug (L1286)
- Verify: zero deprecated refs; all `Orchestration/*.py` import clean
- Future: `test_generation/test_templates_dom_key.py`

### Phase 1 ([#62](https://github.com/opentidehq/CoreTide/issues/62))

- Decompose monoliths; re-export shims only
- Future: `test_core/test_legacy_shims.py`, `test_no_circular_imports.py`

### Phase 2 ([#63](https://github.com/opentidehq/CoreTide/issues/63))

- `DataTide` → `Opentide`; platform-centric API
- Future: `test_open_tide_registry.py`, `test_platform_access.py`

### Phase 3 ([#64](https://github.com/opentidehq/CoreTide/issues/64))

- Typed vocabularies; fix `json_schemas.py` L241, L752
- Future: `test_vocabulary_loader.py`, `test_enum_resolver_finalise.py`

### Phase 4 ([#65](https://github.com/opentidehq/CoreTide/issues/65))

- **Gating**: commit `docs/migration/behaviour-inventory.md`
- Pydantic models; delegation methods; byte-equivalent schema output
- Future: parametrised `test_behaviour_inventory.py`, `test_delegation.py`

### Phase 5 ([#66](https://github.com/opentidehq/CoreTide/issues/66))

- `src/opentide/` layout; 7 deployers, 5 validators
- Future: `test_package_import.py`, `test_data_paths.py`

### Phase 6 ([#67](https://github.com/opentidehq/CoreTide/issues/67))

- `opentide` CLI; 5-platform query validation only
- **CLI E2E** (`tests/test_cli/e2e/`): Typer `CliRunner` tests backed by `tests/fixtures/tide_corpus/` (threat/objective/rule naming, `*::1.0` baseline)
- **First-user workflow** (`test_workflow_e2e.py`): CLI-only `setup` → empty `generate` → author tutorial objects (including object `actors` and **unquoted** `metadata.created` / `modified`) → populated `generate` → `validate --strict` → `lint --strict` → `info` → `validate query` → `deploy --dry-run` (no `DEPLOYMENT_PLAN`) → `generate docs` → `setup env`/`hooks`
- Markers: `cli_e2e` (in-process), `cli_smoke` (console-script subprocess); run in CI's one `python` job (Python 3.14, with the unit tests and the coverage gate); the `full_set` E2E tests run in `python-matrix` (release pull requests and the nightly)
- Deploy dry-run returns `plan` + `payloads` (unit golden tests in `tests/test_deployment/test_deploy_payloads.py`)
- Skill: [`.agents/skills/cli-e2e-testing/SKILL.md`](../../.agents/skills/cli-e2e-testing/SKILL.md)
- Interactive `setup`: construct real Questionary prompts and mock only `.ask()` (`test_setup_interactive.py`), which keeps catching prompt-kwarg regressions such as #177.
- Full TTY wizard: `crates/opentide-cli/tests/setup_wizard.rs` spawns the `opentide` binary on a real pseudo-terminal through portable-pty and walks the wizard end to end (apply, cancel, Ctrl-C, an emptied name refused), plus every `--json` guard and the bare `opentide` home screen. Do not stub the prompts there.
- YAML shape guard: `tests/test_cli/test_simulation_yaml_shape.py` fails if tutorial/corpus quote metadata dates
- **Published commands** (`tests/test_docs/test_docs_commands_golden.py`): extracts every `opentide …` invocation from the shell fences in `docs/` (`tests/docs_commands.py`) and resolves it against the live Typer tree, executes the read-only subset against a scaffolded repo, and runs the command each `output-of="opentide …"` `text`/`json` fence names (deployers stubbed), comparing the sample and its `exit=` code to real output (#299). `state=NAME` edits the repository first, for samples of a failure. A guard fails any fence under `docs/cli/` or `docs/usage/` that reads like CLI output yet carries neither `output-of=` nor `illustrative`, so pairing cannot be skipped. The YAML-fence tutorial test covers the objects; this covers the commands, which is the half that let #247 ship.

### Phase 7 ([#68](https://github.com/opentidehq/CoreTide/issues/68))

- MCP: 13 resources, 8 tools; `dry_run=True` default
- Future: `tests/test_mcp/test_*.py`

### Phase 8 ([#69](https://github.com/opentidehq/CoreTide/issues/69))

- PyPI publish; migration guide; deprecation shims

### Phase 9 ([#71](https://github.com/opentidehq/CoreTide/issues/71))

```bash
uv sync --group dev
pytest --cov=opentide --cov-fail-under=80
ruff check src/opentide
uv run ty check src/opentide
scripts/validate-docs.sh
```

Final tree: `tests/{test_core,test_models,test_platforms,test_validation,test_generation,test_cli,test_mcp}/`

---

## Regression Policy

1. Phases 0–8: pipeline + issue verification commands pass before merge.
2. Phase 4+: behaviour inventory is the generator contract.
3. Phase 9+: pytest primary gate; ≥80% core coverage.
4. Capability invariants block merge at any phase.
5. Validate ↔ language-server parity (#678): for every registered schema revision, one-fault variants of a valid object (a required field missing, an unknown key, a field of another revision, a value outside its vocabulary, a malformed UUID). Every object-schema error `opentide validate` reports, the language server (as `opentide tui` runs it) reports on the same field. An intended difference goes in `KNOWN_DIFFERENCES` with its reason; one that disappears fails the test too. Python's `tests/test_lsp/test_parity.py` held this and went with the Python implementation. Rust holds it twice: `cargo xtask lsp parity --corpus faults` (every fault kind `validate` reports, through the engine; its own tests are in `xtask/src/lsp.rs`) and `crates/opentide-cli/tests/validate_lsp_parity.rs` (the binary's `validate --json` against `opentide_lsp::ObjectFindings`, as `opentide tui` reads it, on four one-fault files). The per-schema-revision variants of the Python test are not ported.

## Platform end-to-end tier (nightly)

Issue #735, rescoped to the Rust codebase. The real `opentide` binary is taken through a rule's whole
life against a tenant: `validate`, `validate query --live`, a dry run, `deploy`, an independent read
of the tenant, `drift`, an idempotent redeploy, an update, a tampered rule (`drift`, `drift fix`), a
rule lost on the tenant, `query`, `backtest`, a disable, a delete, `deploy --prune`, and a bulk
deploy past `max_changed_rules` (refused, then allowed). Assertions are on the `--json` fields and on
the tenant's own answer (the product's API, never `opentide`), not on wording. What a pull request
runs is unchanged: the tier is the nightly's and never gates a merge.

| Where | What | Runs |
|---|---|---|
| Stand-in tenants | Sysdig, SentinelOne, CrowdStrike (and the stand-ins the cassettes add) | `platform-e2e.yml` `stand-ins`; by hand `run.py --target stand-ins` |
| Containers | Elastic 8.19 and 9.5 (Elasticsearch and Kibana), Splunk 9.4 and 10.6, Graylog 6.3 and 7.2 (with OpenSearch and MongoDB), from digest-pinned images | `containers`, one job per version; by hand `E2E_START_CONTAINERS=1 run.py --target elastic-9.5` |
| Falco | every Sysdig rule opentide generates, loaded by `falco --validate` in 0.40 and 0.45 | `falco`, one job per version |
| Real tenants | the tenants a secret reaches; a missing secret skips the target | `real-tenants`, the nightly and Run workflow only |

**Where it runs.** `.github/workflows/platform-e2e.yml`: nightly.yml calls it; Run workflow runs it
with a `target` filter (a target, a group or a Falco version); a pull request that changes
`scripts/platform_e2e/**`, a cassette's `tenant.py` or the workflow runs it too, without the real
tenants (a change to the tier is tested by the tier). The CLI is built once (debug) and shared as an
artifact. `report` merges every job's JSON report and, from `development`, opens or updates **one**
issue ("Nightly platform e2e: failures", label `platform-e2e`), closing it when a night passes.

**How to run it locally.** The tier is stdlib Python 3.12 and a built binary:

```bash
export OPENTIDE_BIN=target/debug/opentide-cli          # cargo build -p opentide-cli (and -p xtask:
export OPENTIDE_XTASK_BIN=target/debug/xtask           #   the stand-ins' route proxy)
python3 -I scripts/platform_e2e/run.py --list
python3 -I scripts/platform_e2e/run.py --target stand-ins --report e2e.json
E2E_START_CONTAINERS=1 python3 -I scripts/platform_e2e/run.py --target graylog-7.2   # Docker, minutes
python3 -I -m unittest discover -s scripts/platform_e2e/tests                        # the harness's tests
```

`E2E_START_CONTAINERS=1` starts the product's container with its `start.sh` on free ports and
removes it at the end; `E2E_CONTAINER_PREFIX` keeps two runs' containers apart. A start takes 3 to
5 minutes: to iterate, `eval "$(bash scripts/platform_e2e/containers/<product>/start.sh <version>)"`
once and run the harness against it as often as needed, then `stop.sh`. `scripts/platform_e2e/README.md`
has the options, how to write a target, and the groups.

**Known failures** are product defects this tier found: a target lists the step and the issue
(`known_failures`), the step is reported `known_failure` and does not fail the night, and a listed
step that starts to pass **fails** it until the entry is removed. Today:

| Target | Step | Cause | Issue |
|---|---|---|---|
| `graylog-6.3` | `confirm_drift`, `update_drift`, `drift_detect`, `drift_fix`, `drift_missing`, `graylog_aggregation`, `disable_drift`, `delete_drift` | Graylog 6.3 returns no `tags` on an event definition, so `opentide drift` reports every freshly deployed rule drifted (difference `tags`, observed null); Graylog 7.2 passes the same steps | [#3994](https://github.com/opentidehq/opentide/issues/3994) |
| `splunk-9.4` | none, but its container starts with a version 3 server certificate (`E2E_SPLUNK_CERT=v3`) | Splunk 9.4's default certificate is X.509 version 1, which `opentide` refuses even with `ssl = false`; a fix is in its own pull request, and the workaround is removed with it | |
