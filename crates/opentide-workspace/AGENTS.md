# opentide-workspace — agent guide

Loading a Tide workspace once, in parallel, into the index the CLI, the SDK, `serve`, MCP and the
language server share (plan §4, the `opentide-workspace` domain crate; UC-2.1, #816). It does the
workspace root and path discovery, the catalogue, object loading, signals, chaining and the
cross-object references. It runs `validate` (UC-2.2, #817) and reports every finding
as the one `Diagnostic` ([ADR 0010](../../docs/internal/adr/0010-one-diagnostic-model.md)). It
runs `lint`, `validate --fix` (safe edits as text splices) and `--watch`'s pass selection (UC-2.3,
#818), and builds the catalogue, coverage, `info`'s data and `rules unreviewed` (UC-2.4, #819).
The queries check and the language server come next (UC-2.5, UC-2.6).

## Place

domain, tier 0 (`xtask/layers.toml`): it depends on opentide-schema (the
YAML 1.2 node tree, the configuration models and their layering) and on no other domain crate.
`publish = false` while opentide-schema is unpublished; CI packages it with neither and scans its
source (`release-pipeline.yml` `sources`, `scripts/ci-local.sh`).

## Layout

| Path | What |
| --- | --- |
| `src/fs.rs` | `FileSystem` (every read goes through it), `OsFs` (the disk), `MemoryFs` (tests, editor buffers; counts reads by path); `write_atomically`, `write_durable` and `remove_durable` (the disk writes of a state shard and of `migrate`); `WriteFs` (what `--fix` and `migrate-state` write: `replace` only while the file holds what was read, through a temporary file renamed into place, the file and its folder flushed; `rename_file`), `Stamp` (`--watch`'s snapshot) |
| `src/root.rs` | `RootOptions` (`--repo`, `OPENTIDE_REPO_ROOT`, `OPENTIDE_TIDE_WORKSPACE`, the working directory: the host passes them, `from_env` reads the process's), `resolve` |
| `src/config.rs` | The configuration folders read through the `FileSystem` and resolved once (`opentide_schema::configuration::resolve`), `paths.toml` checked, the object folders (`load`); `resolve_only`, the merged files unchecked, for what reads a configuration whose `paths.toml` its model refuses (`setup ci`'s statuses, #957) |
| `src/discover.rs` | Object files: direct children of a family folder, `.yaml`/`.yml` case-sensitively, `.debug.*` left out; deeper files are nested; linked folders are not entered |
| `src/load.rs` | One file: bytes to a YAML 1.2 `Document`, or its `Failure` (`not_utf8_problem` and `root_mapping_problem` word for word as opentide 0.23.0's) |
| `src/index.rs` | `assemble`: the index from the scans and parses, in discovery order: objects, `file_paths`, duplicates, load errors (`yaml_parse`, `missing_uuid`), nested files, signals, references, chaining |
| `src/workspace.rs` | `Workspace::open` (parallel read and parse with rayon), `Stats`, `invalidate` |
| `src/session.rs` | `Session`: workspaces kept warm between runs by their `Options` (UC-2.7, `serve`); each open lists the folders again, compares stamps taken before the last read and invalidates only what changed, plus the paths `invalidate` named; a moved root opens afresh; each open hands out a clone. The process-wide session `activate` turns on makes `Workspace::open` on a `FileSystem::shared` one (the disk) go through it |
| `src/fields.rs` | Reading fields by their model role: role paths from `opentide_schema::objects::fields`; a scalar's text as YAML 1.2 writes it (`true`, `null`) |
| `src/coverage.rs` | Own and inherited techniques of each rule, `info coverage`'s match |
| `src/catalogue.rs` | `info catalog`'s document (UC-2.4): object rows, load-error rows read from the text, edges (`covers`, `implements`, `parent`, `chains`, `technique`, `logsource`), signals, the ATT&CK matrix, the summary |
| `src/state.rs` | The deployment state shards, read only, for the catalogue's `deployment` |
| `src/state/shard.rs` | One rule's shard as a model (#1954): `Shard` (`load`, `from_file` through the `FileSystem`, `get`, `set`, `remove`, `render`), `ExternalId` and `normalise_external_id`, `StateError` with its `code`, `recorded` and `recorded_uuids` |
| `src/state/sysdig.rs` | Sysdig's bindings (#3448, deployment-state 1.14): `Recorded`, `SysdigBinding` and `read` of the object `{id, name, policies}` (a bare id or `replaces` refused), and on `Shard` `sysdig_recorded`, `sysdig_binding`, `set_sysdig` and `unbind`; the object is kept beside the Verus-verified id map, untouched |
| `src/state/write.rs` | The shard's writer: `Shard::save` (durable write, or the file removed when no platform is left), `record_created`, `record_sysdig` (a Sysdig binding, whole) and `record_deleted` under one process lock (a deploy sends to several tenants at once, #1940); the writes are `fs::write_durable` and `fs::remove_durable`, never `std::fs` here |
| `src/state/migrate.rs` | What `opentide deploy migrate-state` plans (#1954): the vendor ids found on one rule's YAML (`plan`, `plan_file`: the `rule_id` keys, their lines located from the node marks, the edited text that must parse to the original minus those keys) and `check_shard` (the ids against the rule's shard, through the `FileSystem`) |
| `src/state/migrate/run.rs` | The run (#1954): `migrate(fs, workspace, rules_dir) -> Migration` finds the rule files through the `FileSystem`, plans each, and `apply`s it through a `WriteFs` (the shard first, then the rule, only while it still holds the planned text); each rule that needed something is a `RuleReport`, in file order. The log and the report are the command line's |
| `src/info.rs` | `info`: the platforms with their tenants (names of variables, never values), the vocabularies and their pins |
| `src/review.rs` | `rules unreviewed`: the window, review instants (jiff), the RFC 0008 predicate |
| `src/diagnostic.rs` | `Diagnostic`, `Severity`, `Fix`, `TextEdit`: the one finding type, serialised exactly as an issue of `validate --json` (keys in order); the frame's label and notes ride along unserialised |
| `src/validate/mod.rs` | `validate` / `Workspace::validate`: the checks in opentide 0.23.0's order, `--check`, `--queries`, `--strict`, the report (errors sorted as `sort_issues`), `checks` statuses, `summary`; `QueryCheck`, the host's query analysis (UC-2.5) |
| `src/validate/scope.rs` | `--file`, `--uuid`, `--type` |
| `src/validate/objects.rs` | One object's checks: UUID format, schema (`revisions::dispatch`), the vocabulary and configured values its revision's table names, deprecated fields, `platform_not_enabled`, vendor ids, references, chaining, `merge_reference_findings` |
| `src/validate/table.rs` | An object revision's checked fields (`tide.vocab`, `tide.config.*`) in one flat table, read once from its JSON Schema with its pins (#4806); `table/tests.rs` holds it to the JSON on every field of every revision and on random schemas |
| `src/validate/states.rs` | `.opentide/states/deployment/` shards |
| `src/validate/annotate.rs` | `path`, `line`, `column`, `end_*`, `help`, `fix`, label and notes of each finding (`diagnostic_from_issue`) |
| `src/fix.rs` | `validate --fix`: `plan` (safe edits re-checked at their span, the file still parsing and differing in that one value), `FixPlan::write`, `FixPlan::diff` (the `similar` crate's unified diff, never a port of difflib), `Workspace::validate_fix` |
| `src/lint/` | `lint` / `Workspace::lint`: every `LINT_CODES` rule, `lint.toml`, `--check`, `--file`, `--changed` (the host's diff), `--strict`, `--fix` renames; `LintFinding` (the JSON entry, keys in opentide 0.23.0's order, then the group, the setting of its level and what it assumes, and its `Diagnostic`; `info` is `Severity::Info`, framed `note`); `levels.rs` (the facts of an object that conditions read, and `Levels`, what the language server and MCP ask for the level of a finding); `plan.rs` (`--plan`); `lint_file` (the editor's file name and metadata findings, KG-03/KG-05); `stems.rs` (`slugify`, `expected_stem`, `.debug` suffixes) |
| `src/watch/` | `--watch`: `Watcher` (snapshot, references, findings by file), `select_pass` and `scoped_pass_holds` (the full-versus-scoped rules of `docs/internal/cli-experience.md`), `WorkspaceValidate`; `events.rs`, `notify`'s events that wake the loop (not on WebAssembly). Drawing a pass is UC-3.5's |
| `src/views/` | What `opentide tui` shows beside the catalogue (UC-3.6d, #951): `chains.rs` threat chaining read once whichever end wrote it, the flow layers and the neighbourhood of a threat; `object.rs` an object as a page under its revision's fields from the field catalog, the fields it could add, what each UUID names |
| `examples/load.rs` | `cargo xtask bench`'s `load` command for the Rust engine |
| `examples/validate.rs` | `cargo xtask bench`'s `validate_*` commands for the Rust engine |
| `tests/loading.rs` | Discovery, counts (one read and one parse per file, one resolution), load errors, duplicates, signals, references, invalidation, the disk |
| `tests/validate.rs` | Each check's findings, places and steps, the scope, the verdict and counts; every recorded `validate --json` finding round-trips through `Diagnostic` byte for byte |
| `tests/session.rs` | The warm session: a repeat open reads nothing, an edit re-reads one file, creations, deletions, configuration changes, announced paths, a moved root, keys, the process session only while active and only on the disk |
| `tests/index.rs` | Property test: after any edits, creations, deletions, renames and `paths.toml` changes, the incremental index equals a full rebuild |
| `tests/lint.rs` | Each lint rule's JSON entry and frame, `lint.toml`, the scope options, `--fix` renames, `lint_file` |
| `tests/fix.rs` | Property test: any set of fixes changes no byte outside its spans and the result parses; a file changed after it was read is not written |
| `tests/watch.rs` | The watch pass rules case by case, the watcher end to end, `notify` on disk |
| `tests/external_difflib.rs` | The dry run's diff against CPython's `difflib` (needs a Python: `OPENTIDE_PYTHON` or `.venv`; left out of the fast profile): both patch the file to the same result |

## Invariants

- What the index holds is the recorded registry's (opentide 0.23.0, retired in #1142): it changes only
  on purpose, with its CHANGELOG lead.
- Each object file is read once and parsed once per load; an invalidation re-reads only the files
  its changes name. The configuration is resolved once per load and again only when a path in a
  configuration folder changes. `Stats` counts all three; the tests hold them.
- The index is a pure function of the scans and the parses (`index::assemble`), taken in discovery
  order: a full load and an incremental one build the same index from the same parses.
- `validate` reports what opentide 0.23.0's `validate --json` reported (the recordings and `cargo xtask
  validate diff` were retired in #1142): the CLI's `validate` snapshots hold it, and a change is
  deliberate, with its CHANGELOG lead. `cargo xtask corpus faults --check` holds the codes of
  every fault kind.
- A `Diagnostic`'s JSON keys and their order are the CLI contract (plan §3): never add, drop or
  move one; what only a frame shows goes in `label` and `notes`.
- YAML is opentide-schema's (YAML 1.2, saphyr); never re-implement a YAML 1.1 rule for parity.
- No panics on what a file holds. `std::fs` only in `fs.rs` (`OsFs`); the rest reads and writes
  through the `FileSystem` and `WriteFs`, and `watch/events.rs` holds the one other OS handle,
  `notify`'s watcher. No environment read but `RootOptions::from_env`.
- `lint` reports what opentide 0.23.0's `lint --json` reported, key for key; the CLI's `lint` and
  `validate --fix` snapshots hold it now (#1142).
- A fix is a text splice: every byte outside its span is kept (`tests/fix.rs`), and a file is
  written only while it holds the text the plan read. Never write YAML back from a parsed tree.

## Test

```bash
cargo nextest run -p opentide-workspace loading index validate lint fix watch
OPENTIDE_PYTHON=python3 cargo test -p opentide-workspace --test external_difflib
cargo xtask bench --engine rust --only validate_clean,validate_warnings,validate_file
cargo xtask bench --engine rust --only load
```

## Work items that change this crate

UC-2.1 (#816) loading; UC-2.2 (#817) validation and the diagnostic model; UC-2.3 (#818) lint and
fixes; UC-2.4 (#819) catalogue and info; UC-2.5 (#820) query analysis; UC-2.6 (#821) the language
server on it; UC-2.7 (#822) the Python wiring. Lints, tests and the layer rule:
[`crates/AGENTS.md`](../AGENTS.md).
