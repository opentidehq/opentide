---
title: opentide lint
description: Catalogue hygiene — filename convention, recommended metadata and fields, placeholders and query style, distinct from validation.
---

# opentide lint

Convention and style checks that `opentide validate` does not cover: is the catalogue clean? `validate` decides whether it deploys. Lint does **not** replace `--strict` schema/graph validation.

```bash
opentide lint
opentide lint --check filenames
opentide lint --check queries
opentide lint --fix
opentide lint --strict
opentide lint --strict --changed
opentide lint --file objects/rules/example.yaml
```

## Checks

| `--check` | What it does | `--fix` |
|----------|----------------|---------|
| `filenames` | Object YAML stem must follow the [filename convention](#filename-convention): `slugify(name)` by default | Renames files to the stem `style` expects. On a collision in the same folder, appends `{uuid[:8]}`. A `pattern` finding is not fixed |
| `metadata` | Reports each `metadata` key in [`required`](#configuration) that is missing or empty, as a note (by default `author` and `organisation`), and a rule (`rule::1.1` metadata, the only schema with `reviewed`) whose `metadata.reviewed` day is before its `metadata.modified` day, as a warning (`reviewed_before_modified`) | Not auto-fixed |
| `recommended` | Reports each field the templates ask for and `validate` does not require that is missing, as a note: a rule's `configurations` and `response`. The editor reports the same finding, `recommended_field_missing` | Not auto-fixed |
| `placeholders` | Reports each value [`opentide new`](./new.md) filled in for you, marked `# opentide:placeholder` | Not auto-fixed |
| `queries` | Reports the analysis engine's warnings and notes on each query (slow shapes, deprecated commands) and Elastic block settings (see [Queries](#queries)) | Not auto-fixed |

Default (no `--check`) runs every check that [`lint.toml`](#configuration) leaves enabled, which out of the box is all five. YAML formatting and orphan doc pages are not in this command yet. Vocabulary pins ship inside opentide, so lint does not check them: opentide's own CI checks the bundled pins against the specifications whenever they change.

Lint reads the `.yaml` and `.yml` files directly in the object folders and does not rebuild the object registry. The folders are `objects/{threats,objectives,rules}/`, or the ones `[paths.objects]` sets in [`paths.toml`](../usage/configuration.md). A file in a subfolder is not an object: the `filenames` check reports it once as a `warning` with `code: nested_object_file` and checks nothing else in it. These findings do not depend on the filename convention: a catalogue with `style = "none"` still gets them.

## Flags

| Flag | Purpose |
|------|---------|
| `--check` | Repeatable. `filenames`, `metadata`, `recommended`, `placeholders` or `queries`. Runs only the named checks, including one `lint.toml` disables |
| `--changed` | Lint only the object files this run changed: the pull or merge request, the push, or outside CI the last commit. See [Linting what changed](#linting-what-changed) |
| `--file` | Lint only this object file: a repo-relative path, an absolute path or a bare file name, matched as in [`validate`](./validate.md#selecting-a-file). A query file (`.kql`, `.spl`, `.datadog`, … as [`validate query --file`](./validate-query.md#offline-the-analysis-engine) takes) is linted as one query ([below](#query-files)). Repeatable. Cannot be combined with `--changed` (exit `2`) |
| `--fix` | Apply safe filename renames |
| `--strict` | Exit `1` when an error or a warning is left (CI gate). Notes never fail it. Default is report-only |
| `--format` | `text` (code frames, the default), `sarif` or `codequality`: the findings as a SARIF 2.1.0 or GitLab Code Quality report, as for [`validate`](./validate.md#reports-and-ci-annotations) |
| `--output` | Write the `--format` report to this file and still print the code frames. Without it the report is all of stdout. Required with `--json`. Needs `--format sarif` or `codequality`: with `text` it exits `2` |

`--fix` is idempotent.

### Linting what changed

`--changed` and `--file` narrow every check, `queries` included, to the files they select; a finding in any other file is not reported and does not fail `--strict`. A catalogue that inherited hundreds of objects without `author` can gate new work on the convention at once, and clear the backlog with a full `opentide lint` at its own pace:

```bash
opentide lint --strict --changed
```

`--changed` reads the diff [`deploy`](./deploy.md) and [`validate query --changed`](./validate-query.md#which-rules-are-checked) read: on a pull or merge request, the request's changes against its target branch; on any other GitHub Actions, GitLab CI or Azure Pipelines run, the pushed commits; outside CI, the last commit (uncommitted edits are not in it). A repository's first commit has no parent, so every file it holds counts as added. It selects the added, renamed and modified files directly in `objects/threats/`, `objects/objectives/` and `objects/rules/` (debug fixtures included, as lint reads them) and the changed files in their subfolders, which get their `nested_object_file` warning. When none changed, the run passes, `--strict` too, with `No changed object file to lint`. A repository with no commit yet has no last commit, so nothing changed: the run passes the same way, with a warning saying so. Without a git checkout it fails with exit `1`, as does a diff it cannot compute (a shallow clone without the base commit). Outside CI the scope is the object files the last commit changed, read from disk as they are now: an object file in any object folder that you edited or created, and that commit did not touch, is not linted, and the run warns `N uncommitted object files are not in scope (…); commit them or pass --file`. On a push, `OPENTIDE_PUSH_BASE` names the commit the diff starts at ([CI/CD](../usage/workflows/ci-cd-deploys.md#which-commits-an-azure-push-deploys)); a wrong value exits `2`.

`--file` matches as `validate --file` does. Every target must select a file directly in an object folder: one that selects none, a path to a file in a subfolder included, fails the run with exit `1` before any check, and `--json` lists it under `unmatched`.

### Query files

A `--file` with a query extension (`.kql`, `.spl`, `.esql`, `.eql`, `.kuery`, `.lucene`, `.falco`, `.cql`, `.yar`, `.yara`, `.exabeam`, `.yaral`, `.yl2`, `.datadog`, `.sigma`, in any case) is one query in that language, read as `validate query --file` reads it without `--platform`: as a search (a `.datadog` file under the search profile, where `*:term` is allowed). Its warnings and notes are the `queries` check's findings, at their line and column in the file, under `lint.toml`'s `[queries]` severities, and `--strict` fails on them; its errors are [`validate`](./validate.md)'s, as an object's are. It counts as one file linted, beside the object files the other `--file` targets select; named alone, no object file is read. A query file that cannot be read, or is not UTF-8, fails the run with exit `1` and is listed under `unmatched`. Through 1.2 `lint` refused every query file.

The filenames check still reads every file in the selected files' folders: a file that is not selected keeps the stem it has, or claims the one its name asks for, so a selected file whose expected stem is taken gets `-{uuid[:8]}` exactly as in a full run, and `--fix` renames only the selected files. A narrowed run's findings on a file are the ones a full run reports on it. The JSON result carries `scope`, `changed` or `selected`, and `summary.files` counts the selected object files. The `opentide lint --fix` next step repeats the narrowing flags.

In a GitHub Actions or Azure Pipelines job each finding is also an annotation on stdout, and the outcome line and the findings go to the job summary, as for [`validate`](./validate.md#reports-and-ci-annotations). A `note` finding (an `info` severity) is a GitHub notice and is not sent to Azure, which has no such level.

## Output

Human output prints each finding as a code frame, like [`validate`](./validate.md), then one line counting them. The [tutorial](../usage/tutorial.md) catalogue passes every check:

```text output-of="opentide lint"
✓ 3 files clean
```

A finding prints `severity[code]: message` (an `info` finding prints as `note`), the path with `:line:column` when it points at a key, and that line of the file. This is the shape, from a threat whose file was not renamed to its slug and whose recommended metadata is empty:

```text illustrative
warning[filename_mismatch]: Filename 'Simulated Actor.yaml' does not match slugify(name)='simulated-actor'
  ╭─▶ objects/threats/Simulated Actor.yaml
  ╰─ help: rename it to objects/threats/simulated-actor.yaml

note[metadata_recommended]: Recommended metadata missing: author, organisation
  ╭─▶ objects/threats/Simulated Actor.yaml:2:1
  │
1 │ name: Simulated Actor
2 │ metadata:
  │ ━━━━━━━━
  │
  ╰─ help: add the missing keys under metadata

! 2 findings in 1 file · 1 warning, 1 note
→ opentide lint --fix · rename 1 file to match their names
```

When more than one severity is left, the count splits them. Notes alone are no warning: the line counts them as notes and takes `✓` (`✓ 6 notes in 6 files`), while the JSON `status` stays `issues`. A note is something worth knowing that is not wrong, such as a missing optional field. Its frame prints only with the global [`--verbose`](./global-options.md); without it, the count still includes the notes and is followed by `→ opentide lint --verbose · show 6 notes, such as a missing optional field`. `--json` and the `--format` reports always include them. When a filename finding can be fixed by renaming, the count is followed by the command that does it. A file renamed by `--fix` gets `note: renamed from <old path>`; the count leaves it out and ends with `· 1 fixed`, so a run whose findings were all fixed prints `✓ 3 files clean · 1 fixed`. Under `--strict`, errors and warnings fail the run (notes do not): the count prints as `✗ 2 findings in 1 file` and `failure.code` is `issues_found`. A workspace with no object files passes, and says where it looked.

### JSON findings

`--json` returns the same findings under `findings`, with `count` and `fixed` totals. Every finding has these keys:

| Key | Value |
|-----|-------|
| `check` | `filenames`, `metadata`, `recommended`, `placeholders` or `queries` |
| `severity` | `error`, `warning` or `info` (table below) |
| `path` | Object file, relative to the workspace |
| `yaml_line` | Zero-based line of the key the finding is about, like `yaml_line` in `validate`: for a block value (a mapping or a list) the line of its first child, where `line` is the key's. `null` when the finding is about the whole file, or the key comes from a `<<:` merge and has no line of its own |
| `uuid` | The object's `metadata.uuid`. `null` when the file did not parse or has no UUID |
| `message` | What is wrong |
| `code` | `filename_mismatch`, `filename_pattern`, `name_missing`, `metadata_recommended`, `reviewed_before_modified`, `placeholder`, `yaml_parse`, or the engine's code for a `queries` finding (`kql_where_not_first`, `spl_wildcard`, `lookback_zero`, ...). `opentide explain <code>` describes it |
| `field_path` | The key the finding is about (`["metadata"]`, `["configurations", "sentinel", "query"]`), or `[]` |
| `line`, `column`, `end_line`, `end_column` | One-based position of that key, of the YAML error, or of the engine's finding in the query: the span runs from (`line`, `column`) up to (`end_line`, `end_column`), `end_column` exclusive and on `end_line`. `end_line` equals `line` for a span on one line, and is the line of the last character of one that spans several (a query finding over a block scalar's lines). `null` when unknown |
| `help` | What to do, or `null` |
| `fix` | Always `null`: a rename is not a text edit. `opentide lint --fix` renames |
| `explain` | `opentide explain <code>` |

`summary` counts the object `files` read, the `findings` and the `fixed` ones.

A placeholder's `help` is the step that clears it, and a `filename_pattern` finding's `help` shows the configured pattern. A filename mismatch adds `expected`, the path the file should have; a `filename_pattern` finding has none, because no name derives from a pattern. Under `--fix` it also has `fixed`, and `from` (the old path) when the file was renamed. `fixed` is `false` when a file already exists at `expected`.

| Finding | `severity` | `yaml_line` |
|---------|------------|-------------|
| Object YAML does not parse, or is not a mapping | `error` | `null` |
| Object has no `name` | `error` | The `name:` key when it is present but empty or not a string, else `null` |
| Filename is not the stem `style` expects (`slugify(name)` by default) | `warning` | `null` |
| Filename does not match `[filenames].pattern` | `warning` | `null` |
| A `metadata.required` key missing or empty | `info` | The `metadata:` key, or `null` when there is no `metadata` block |
| `metadata.reviewed` is a day before `metadata.modified` (`reviewed_before_modified`; skipped when either is missing or not a date) | `warning` | The `metadata:` key |
| A field the templates ask for missing (`recommended_field_missing`) | `info` | The finding's line |
| A value marked `# opentide:placeholder` | `warning` | The marked line |
| An engine warning on a query or an Elastic block | `warning` | The finding's line |
| An engine note (a hint) on a query | `info` | The finding's line |

These are the defaults; a check's `severity` in `lint.toml` replaces them for every finding of that check, unless the check's `codes` table sets the code ([Severity per code](#severity-per-code)). `--strict` exits `1` when an error or a warning is left; an `info` finding never fails it. To gate CI on a missing author, raise the check's `severity` to `warning` or `error`.

## Configuration

Lint reads `lint.toml` like any other [configuration file](../usage/configuration.md): opentide ships the defaults below, and `.opentide/configurations/lint.toml` in your workspace overrides the keys it sets. Without that file, lint behaves as it did before it was configurable.

```toml
# Bundled defaults
[filenames]
enabled = true
style = "slug"

[metadata]
enabled = true
required = ["author", "organisation"]

[recommended]
enabled = true

[placeholders]
enabled = true

[queries]
enabled = true
```

| Key | Tables | Value |
|-----|--------|-------|
| `enabled` | `[filenames]`, `[metadata]`, `[recommended]`, `[placeholders]`, `[queries]` | `false` skips the check when no `--check` is given. `--check` wins: `opentide lint --check metadata` runs the metadata check even when it is disabled. The unparsable-file and missing-`name` findings belong to `filenames`, so disabling it drops them too (`validate` still reports both) |
| `severity` | `[filenames]`, `[metadata]`, `[recommended]`, `[placeholders]`, `[queries]` | `error`, `warning` or `info`. Replaces the severity of every finding the check reports, an unparsable file included, unless the check's `codes` table sets the code. The language server follows `[filenames]`, `[metadata]` and `[recommended]` too, so the editor shows the same severity |
| `codes` | `[filenames.codes]`, `[metadata.codes]`, `[recommended.codes]`, `[placeholders.codes]`, `[queries.codes]` | A table of `<code> = "<level>"`: `error`, `warning`, `info` or `off`, for one finding code of that check. It wins over the check's `severity`, so one code can be tamed (or raised) without touching the others, and `off` drops the code's findings. `--strict` counts the severity it sets. See [Severity per code](#severity-per-code) |
| `style` | `[filenames]` | How the expected file stem derives from `name`: `slug` (the default), `name` or `none`. See [Filename convention](#filename-convention) |
| `pattern` | `[filenames]` | A regular expression the whole stem must match. See [Filename convention](#filename-convention) |
| `style`, `pattern` | `[filenames.threats]`, `[filenames.objectives]`, `[filenames.rules]` | The same keys for one kind of object, over `[filenames]`. See [A convention per object kind](#a-convention-per-object-kind) |
| `required` | `[metadata]` | The `metadata` keys every object must fill. It replaces the default list rather than adding to it, and `[]` stops the check asking for any key (`reviewed_before_modified` still runs; turn it off under `[metadata.codes]`) |

`required` takes any key a `metadata` block can hold: `uuid`, `schema`, `version`, `created`, `modified`, `tlp`, `author`, `contributors`, `organisation`, `reviewed`. A key counts as missing when it is absent, `null`, a blank string or an empty list; `organisation` needs a `name` (or the `organization` spelling). Each object is asked only for the keys its own schema accepts: `reviewed` exists on `rule::1.1` metadata alone, so it is never demanded of a threat, an objective or a `rule::1.0` rule, whose schemas reject it.

A workspace that wants authors but tracks organisations elsewhere, and treats a missing author as an error:

```toml
# .opentide/configurations/lint.toml
[metadata]
required = ["author"]
severity = "error"
```

A value lint cannot use fails the command with exit `2` and a message that names the key, before any object is read. That covers an unknown `required` field, an unknown table or key (a typo such as `requried`), a `severity` outside the three values, an `enabled` that is not `true` or `false`, a `style` that is not `slug`, `name` or `none`, a `pattern` that is not a string or does not compile as a regular expression, and a `[filenames.<kind>]` table for a kind other than `threats`, `objectives` and `rules`. From a workspace whose `lint.toml` sets `required = ["owner"]`:

```text illustrative
FATAL: lint.toml [metadata].required: unknown metadata field(s) 'owner'. Known fields: uuid, schema, version, created, modified, tlp, author, contributors, organisation, reviewed
```

### Severity per code

`severity` moves a whole check, which is too coarse where only one code is a problem: setting `[queries] severity = "info"` to quiet an inherited `kql_join_summarize_before_project` also silences `kql_table_not_declared` and `kql_unknown_table`. A `codes` table under the check sets one code and leaves the others:

```toml
[queries.codes]
kql_join_summarize_before_project = "info"   # a note: --strict no longer fails on it
kql_unknown_table = "error"                  # raised: --strict fails on it
kql_wildcard_table = "off"                   # dropped
```

- A value is `error`, `warning`, `info` or `off`. A code's value wins over the check's `severity`; a code the table does not list keeps the check's `severity`, or its own.
- Each code goes under the check that reports it: the engine's codes (`kql_*`, `spl_*`, `lookback_zero`, ...) under `[queries.codes]`, `filename_mismatch`, `filename_pattern`, `name_missing`, `yaml_parse` and `nested_object_file` under `[filenames.codes]`, `metadata_recommended` and `reviewed_before_modified` under `[metadata.codes]`, `recommended_field_missing` under `[recommended.codes]` and `placeholder` under `[placeholders.codes]`. A code that does not exist is refused with the nearest one (`unknown code "kql_unknown_tabel". Did you mean "kql_unknown_table"?`), and so is one under the wrong check, naming the right table. `lint.toml` is read as strictly as before: a typo is an error, never silently ignored.
- An `off` finding is not reported and does not count, as if the code did not exist. `filename_mismatch = "off"` also stops `--fix` renaming: a file name the table drops is left alone.
- The table changes what lint reports. Under `[filenames.codes]` that includes lint's own errors (`yaml_parse`, `name_missing`); under `[queries.codes]` it is the engine's warnings and notes, never an engine error, which is `validate`'s to report (`lint` does not print it). A code that only `validate` reports, such as `vocab_unknown`, is accepted and has no effect on `lint`.
- A retired code (`filename_slug`, `missing_author`, `missing_organisation`, `crowdstrike_unsupported`, `yara_x_incompatible`) is accepted so an old `lint.toml` keeps working: it has no effect, and the run's `warnings` name its replacement.
- `opentide lint` and `lint --strict` apply the table. [`opentide validate`](./validate.md) does not read `lint.toml`'s severities: its `--queries` flag is its own control. The language server follows the tables of `[filenames]`, `[metadata]` (`reviewed_before_modified` included) and `[recommended]`, as it does their `severity`; its query diagnostics are the editor's own analysis, which `[queries.codes]` does not change.

### Filename convention

The `filenames` check compares each object file's stem (the name without `.yaml` or `.yml`) with its `name`. `style` chooses the stem it expects, and `pattern` adds a rule the stem must follow:

```toml
# .opentide/configurations/lint.toml
[filenames]
style = "name"      # "slug" (default) | "name" | "none"
pattern = '^\[(SEN|XDR)\]\[[^\]]+\].+\[[^\]]+\]$'   # optional
```

| `style` | Expected stem | A different stem |
|---------|---------------|------------------|
| `slug` | `slugify(name)`: letters and digits in lower case, other runs replaced by `-`. `Simulated Actor` is `simulated-actor` | `filename_mismatch`, fixed by `--fix` |
| `name` | The name, less the characters a file name cannot hold. `[SEN][AWS]Some rule[TenantA+TenantB]` stays as it is, and `Rule: part 1` is `Rule part 1` | `filename_mismatch` ("does not match name"), fixed by `--fix` |
| `none` | None: the stem is not compared with `name` | No finding |

With `style = "name"`, case counts (`some rule.yaml` does not match `Some rule`), and these characters are removed from the name: `< > : " / \ | ? *`, control characters, and spaces and dots at either end, which Windows would drop and Unix would hide. A name with nothing left (`???`) has no expected stem and is not compared. With both styles, a stem Windows reserves for a device (`CON`, `PRN`, `AUX`, `NUL`, `CONIN$`, `CONOUT$`, `COM0`-`COM9`, `LPT0`-`LPT9` and `COM¹`-`COM³`, `LPT¹`-`LPT³`, in any case and with any extension) gets a `_` before it, since Windows cannot create or check out such a file: `CON` is `_con` under `slug` and `_CON` under `name`. With both styles `--fix` renames the file and, when another object in the folder already has the expected stem (without regard to case, which macOS and Windows do not tell apart), appends `-{uuid[:8]}`. It is idempotent.

`pattern` is a regular expression the whole stem must match (Python's `re.fullmatch`; the anchors `^` and `$` are allowed but not needed). A stem that does not match is a `filename_pattern` finding, with the severity of the `filenames` check. It cannot be fixed, so the finding has no `expected` and `--fix` leaves the file: its `help` shows the pattern. `pattern` applies together with `style`; with `style = "none"` it is the only comparison. When `--fix` renames a file, the pattern is checked against the new name.

```text illustrative
warning[filename_pattern]: Filename 'Some rule.yaml' does not match the configured filename pattern
  ╭─▶ objects/rules/Some rule.yaml
  ╰─ help: rename the file so its name matches the pattern ^\[(SEN|XDR)\]\[[^\]]+\].+\[[^\]]+\]$
```

A debug fixture (`*.debug.yaml`, `*.debug.yml`) is not in the catalogue, so nothing indexes, validates or deploys it, but lint checks it. Its stem is the name without `.debug`, and `--fix` keeps the suffix whole: `0005 - Testing.debug.yaml`, named `B`, becomes `B.debug.yaml`, never `B.yaml`. A rename never moves a file into or out of the catalogue. `pattern` is matched against the stem without `.debug`, and under `style = "name"` a trailing `.debug` in the name is dropped from the stem (`Probe.debug` expects `Probe`). A fixture and the object it copies are two files, so `B.debug.yaml` and `B.yaml` do not collide; two fixtures that want the same stem do, and the second gets `-{uuid[:8]}`.

Unparsable files, objects without a `name` and files in subfolders are reported under every `style`. [`opentide new`](./new.md) names the file it writes by its kind's `style` too (`none` keeps the slug), so a new object and an existing one agree.

#### A convention per object kind

`[filenames.threats]`, `[filenames.objectives]` and `[filenames.rules]` set `style` and `pattern` for one kind of object, the files in its folder: `objects/threats/`, `objects/objectives/` or `objects/rules/`, unless `paths.toml` sets another. A key a kind's table leaves unset is taken from `[filenames]`, and a kind with no table follows `[filenames]`. A catalogue whose rules are named after their name, and whose threats and objectives keep slugs:

```toml
# .opentide/configurations/lint.toml
[filenames]
style = "slug"

[filenames.rules]
style = "name"
pattern = '^\[(SEN|XDR)\]\[.+'   # the whole stem: a prefix ends in .+
```

Each file is compared, and renamed by `--fix`, by its own kind's `style`, and held to its own kind's `pattern`: `objects/threats/simulated-actor.yaml` and `objects/rules/[SEN][Identity]Some rule[TenantA].yaml` both pass, `objects/rules/sen-identity-some-rule.yaml` is a `filename_mismatch` and a `filename_pattern` finding, and the rules' pattern does not apply to a threat. A kind's table takes only `style` and `pattern`: `enabled` and `severity` stay with `[filenames]`, for every kind. A table for another kind exits `2` naming it:

```text illustrative
FATAL: lint.toml [filenames.hunts]: unknown object kind(s) 'hunts'. Known kinds: threats, objectives, rules
```

`style` and `pattern` change only the check. [`opentide generate docs`](./generate.md) still names each page `slugify(name)`, so with `style = "name"` an object file and its documentation page no longer share a stem. That is the catalogue's trade-off to make; `slug` is the default because it keeps the two aligned.

### Templates follow `required`

[`opentide generate templates`](./generate.md) writes each `required` key uncommented in the object templates and VS Code snippets, so a new object shows every key lint will ask for. Optional keys that lint does not require stay commented. With the defaults, a template's `metadata` block ends:

```yaml
  author:
  #contributors:
    #-
  organisation:
    uuid:
    name:
```

Fill those keys, or delete the block if you set `required` to leave it out: `organisation` left empty fails `validate`, which needs its `uuid` and `name`. Regenerate templates after changing `required`. [`opentide new`](./new.md) fills `author` from git and `organisation` from `organisation.toml` (written by `setup --org`), and comments out a key it has no value for, so the object it writes still validates.

### Placeholders

`opentide new` writes a valid object at once, so a required value nobody has chosen yet gets a stand-in: the first value the schema allows (an ATT&CK technique, a category) or `...` for free text. Each such line ends in `# opentide:placeholder`, and `lint` reports it as a `placeholder` warning. The message names the key, or the key and index for an item of a list (`mitre_attack[0]`), and the finding carries `line`, `column` and `end_column` (1-based, end exclusive) around the value, or around the key of a block scalar:

```text illustrative
warning[placeholder]: mitre_attack[0] holds a placeholder value written by opentide new
   ╭─▶ objects/threats/credential-dumping.yaml:30:7
   │
29 │   mitre_attack:
30 │     - T1548  # opentide:placeholder
   │       ━━━━━
   │
   ╰─ help: replace the value, then delete the '# opentide:placeholder' comment
```

Plain `lint` and `validate` still pass, so a draft can be committed (a placeholder query, `...`, is not sent to the analysis engine: neither `validate` nor the `queries` check reports it as a query): the commit hook runs `validate --strict --allow-empty` only. The CI pipeline from `opentide setup ci` also runs `lint --strict`, which fails until every marked value is replaced and its marker deleted. A placeholder looks like a real choice, so until then `generate` exports it like one (an ATT&CK technique in the coverage layer, for instance).

### Queries

The `queries` check runs the analysis engine that [`opentide validate`](./validate.md#queries) runs, and reports what `validate` leaves out: the engine's warnings and notes. A query the platform would reject is an error, and `validate`'s; what lint reports would deploy, but reads as a slow query shape (`kql_where_not_first`, `spl_wildcard`), a deprecated command, or an Elastic block setting that misses events (`lookback_zero`, `risk_band`). Each finding prints as the engine frames it, at its place in the rule file, with the query coloured at a terminal; its help links the language's reference, and `opentide explain <code>` describes it.

```text illustrative
warning[kql_where_not_first]: `where` is not the first operator after the table reference; filter before later operators
   ╭─▶ objects/rules/sentinel-kql-rule.yaml:33:9
   │
32 │       | summarize count() by Account
33 │       | where Account != ""
   │         ━━━━━━━━━━━━━━━━━━━
   │
   ╰─ help: the KQL reference: https://learn.microsoft.com/kusto/query/
```

A warning is `warning`, a note `info`; `[queries] severity` replaces both, unless `[queries.codes]` sets the code. A placeholder query is left to the `placeholders` check. When the engine does not load, lint fails with exit `1` and `failure.code` `engine_unavailable`, as `validate` does; `--check` without `queries` does not need it.

## Source

`crates/opentide-cli/src/commands/lint.rs`, `crates/opentide-workspace/` (the checks)
