---
title: opentide generate
description: Build documentation, exports, templates and editor schemas from your catalogue.
---

# opentide generate

`generate` turns your objects into readable pages and exports, and refreshes the templates and editor schemas. Run it after you change objects or configuration, and after upgrading opentide.

## Run it

```bash
opentide generate
```

It works in a new repository with no objects too. Run it inside a workspace, or it exits `1` with `workspace_not_found` and suggests `opentide setup`.

| Command | What it writes |
|---------|----------------|
| [`generate docs`](#generate-docs) | A Markdown page per rule, objective and threat, with indexes |
| [`generate exports`](#generate-exports) | The ATT&CK Navigator layer, an objects export and a revisions export |
| [`generate explorer`](#generate-explorer) | Data for the explorer website |
| [`generate inflight`](#generate-inflight) | Previews of the objects in open pull requests |
| [`generate extract`](#generate-extract) | Rules imported from a platform |

## The default run

With no argument, these run in order:

| Order | Phase | Writes |
|-------|-------|--------|
| 1 | `docs` | Markdown documentation |
| 2 | `exports` | The three exports |
| 3 | `vocabs` | Vocabulary indexes, in memory only |
| 4 | `templates` | `.opentide/templates/`, including one per enabled platform |
| 5 | `schemas` | `.opentide/schemas/` and the language server's catalogs |
| 6 | `snippets` | VS Code snippets |

Name `schemas`, `templates`, `vocabs` or `snippets` to run only those, in that order. This refreshes the editor files without building documentation:

```bash
opentide generate schemas templates vocabs snippets
```

Any other word exits `2`. `extract` is never part of the default run, because it calls live platform APIs.

## When a phase fails

A phase fails when it stops on an error, or when it logs one and carries on, such as after skipping a broken file. The run stops there and exits `1`.

The result names the `phase` and says what was wrong, sometimes ending `while rendering <uuid>`. For example, a rule that points at a missing objective:

```bash
opentide --json generate docs
```

```json output-of="opentide --json generate docs" exit=1 state=dangling-reference
{
  "phase": "docs",
  "ok": false,
  "status": "failed",
  "message": "docs: detection_model 00000000-0000-4000-8002-DEADBEEF0000 does not exist in the catalogue while rendering 00000000-0000-4000-8003-000000000001"
}
```

A failed phase writes nothing, so the previous run's files stay. Run [`opentide validate`](./validate.md) to see every broken object at once.

<details>
<summary>More about failures</summary>

- The message can report logged errors, such as `docs: logged an error: malformed_object_yaml (…)` or `logged 3 errors, first: …`. Every error is on stderr.
- Each phase moves its files into place only on success. A run cut off during that move can leave old and new files side by side, never a half-written one.
- A broken object file fails the first phase that reads it. In `generate schemas templates vocabs snippets`, that is `schemas`.
- `generate extract` and `generate docs --changed` without a git baseline report a failure with no `phase` field.

</details>

## generate docs

This is the only command that writes Markdown documentation.

```bash
opentide generate docs
opentide generate docs --changed
opentide generate docs --rules --threats --objectives
opentide generate docs --output docs --flavor github
```

| Flag | What it does |
|------|--------------|
| `--output <dir>` | Where to write the pages |
| `--flavor <name>` | `github`, `gitlab`, `azure_devops` or `generic` |
| `--changed` | Only pages affected by changed objects |
| `--rules`, `--threats`, `--objectives` | Limit the run to those kinds |

The subcommands `rules`, `objectives`, `threats` and `index` take `--output` and `--flavor` too. Without `--flavor`, opentide guesses from your CI or `origin` remote, else uses `[flavor] default`.

`--changed` works only on a full `generate docs` run, not with `--rules`, `--threats` or `--objectives`. It also updates pages that link to a renamed object, and the indexes.

### Changed-object baseline

`--changed` and `generate inflight` compare your work with the first of these that exists:

1. The branch's upstream.
2. `origin/development`, `origin/main`, `origin/master`.
3. Local `development`, `main`, `master`.

The current branch is never its own baseline. A full single-branch clone with no other baseline uses `HEAD`, so uncommitted files still count.

`generate docs --changed` exits `1` with `--changed could not read the git baseline:` when it cannot. The usual cause is a shallow CI checkout: fetch the full history.

| CI | Setting |
|----|---------|
| GitHub Actions | `fetch-depth: 0` |
| GitLab | `GIT_DEPTH: "0"` |
| Azure Pipelines | `fetchDepth: 0` |

It also fails with no git repository or first commit, or when git cannot read a file. `generate inflight` only warns and writes nothing.

### What the pages contain

Each page starts with a subtitle (version, date, TLP), the description, and an overview table. A TLP banner appears unless the marking is `TLP:CLEAR`. Metadata comes last.

| Page | Main sections |
|------|---------------|
| Rule | Deployment, platform configuration, response, ATT&CK, coverage |
| Objective | Composition, threats addressed, signals, ATT&CK, coverage |
| Threat | Assessment, surface, actors, ATT&CK, CVE, chaining, coverage |

A warning marks a threat that no objective addresses, and a signal that no rule implements. Your description's Markdown is kept, but raw HTML is shown as text.

A page is named after the slug of its object's name. Every run removes generated pages that no object writes any more. Hand-written pages and `README.md` are never touched.

<details>
<summary>Deployment tables, platform settings and exclusions on rule pages</summary>

**Deployment** shows each platform block's status, the runs that act on it (`PREVIEW`, `RELEASE`), the tenants they reach and why others are not reached. It lists recorded vendor ids, draws a deployment map and warns about unknown platforms, statuses or tenants. No `$VARIABLE` is resolved, and no credential is needed.

**Platform configuration** shows every value of each block with its field description. Defaults you did not write are marked *(default)*. Queries are highlighted in their language.

**Exclusions** shows the [exclusions](../usage/concepts/exclusions.md) that apply on every tenant. Exclusions for named tenants, and `exclusions.toml` entries, are only counted per tenant.

- A disabled exclusion is not counted. An expired one is, until you remove it.
- A tenant whose exclusions cannot be read shows `unknown`. `validate` says why.
- `--changed` follows object files only. After changing `exclusions.toml`, run without it.

</details>

<details>
<summary>File names, links and flavors</summary>

- Names reserved by Windows get a `_` (`CON` is `_con.md`), and long names are cut.
- An object named `README` gets `readme-<uuid[:8]>.md`. Two identical slugs: the lowest UUID keeps the plain name.
- `github` and `generic` write lowercase `docs/{rules,objectives,threats}/<slug>.md`.
- `gitlab` keeps UUID file names when `[gitlab] uuid_permalinks = true`. Other flavors ignore it.
- `azure_devops` pages have no breadcrumb. GitLab and Azure draw their own contents list.
- Azure diagrams have no lanes, colours or screen-reader title. `generic` has no screen-reader title.
- Callouts are GitHub alerts on `github`, and blockquotes elsewhere.

</details>

<details>
<summary>Diagrams</summary>

Pages hold Mermaid diagrams: coverage, deployment, threat chaining, and on the root index a kill-chain map and threat landscape. A table of related objects sits under each, because GitHub ignores Mermaid clicks.

The threat landscape is left out above 60 threats. Choose the rows of the related table in `documentation.toml`:

```toml
[diagrams]
# upstream | downstream | both
relations_direction = "both"
```

</details>

### Index pages

Set these in [`documentation.toml`](../usage/configuration.md#documentation-pages):

```toml title=".opentide/configurations/documentation.toml"
folder_index_pages = true

[index]
relation_counts = true
icons = false
```

- `folder_index_pages` writes `README.md` indexes for each folder and the root, with coverage statistics.
- `index.relation_counts` adds relation counts.
- `index.icons` adds emoji to labels. Pages have none by default.

### CVE details

```toml title=".opentide/configurations/documentation.toml"
[cve]
base_url = "https://vulnerability.circl.lu"
default_db_link = "https://vulnerability.circl.lu/vuln/"
# Fetch severity, EPSS, exploitation, weakness and products
retrieve_details = true
```

With `retrieve_details`, threat pages show CVSS severity, EPSS, known exploitation, CWE and publication date. A failed lookup keeps the link and says so. Set it to `false` to write links only, with no API calls.

CVE, GHSA and GCVE identifiers are accepted. `GCVE-0-2024-3094` is looked up as `CVE-2024-3094`. Old NVD `default_db_link` values are replaced by CIRCL.

## Templates, schemas and snippets

`generate templates` writes a YAML template per object kind and per enabled platform. Required keys are live. Optional keys are commented, and ready to uncomment.

The keys that [`lint`](./lint-toml.md#templates-follow-required) requires are live too.

`generate schemas` writes one JSON Schema per revision (`rule.1.1.schema.json`) and a router, `opentide.schema.json`. Point your editor at the router, which picks the revision from `metadata.schema`. See [Schema revision](../usage/concepts/schema-revision.md).

`generate snippets` adds VS Code snippets with the prefixes `tide-threat`, `tide-objective`, `tide-rule` and `tide-<platform>`. It fails if a needed template is missing.

<details>
<summary>The language server catalogs</summary>

The `schemas` phase writes `.opentide/lsp/catalogs/generated/fields.json` and `deprecations.json`. The language server does not read them. Commit them only if another tool does.

[`opentide doctor`](./doctor.md) warns when a committed schema or catalog is out of date (`schemas_fresh`, `lsp_catalog`).

</details>

## generate exports

```bash
opentide generate exports
opentide generate exports navigator
opentide generate exports objects
opentide generate exports revisions
```

Files go to `.opentide/exports/`.

| Export | File | Holds |
|--------|------|-------|
| `navigator` | `attack-navigator.json` | ATT&CK coverage layer, with threats and rules per technique |
| `objects` | `objects.export.json` | Every object, with actor ids turned into names |
| `revisions` | `revisions.export.json` | Each object's versions, with schema, dates and author |

- A rule covers the techniques it lists and those it inherits through `detection_model`, as [`info coverage`](./info.md#coverage-lookup) counts them.
- A technique that only a rule covers shows as "Rule Only". A platform's `alert.techniques` is not counted.
- In `objects`, `chaining` is JSON text in a string; `actors`, `attack`, `childs` and `parents` are comma-separated.
- `revisions` covers the versions in your working tree. An object without `metadata.version` is left out.

## generate explorer

This builds the data for the [explorer](https://github.com/opentidehq/explorer) website. It is not part of the default run.

```bash
opentide generate explorer
```

| File in `.opentide/exports/` | Holds |
|------------------------------|-------|
| `explorer.bundle.json` | Every object, a summary of each, and the threat chaining graph |
| `explorer.search.json` | One search entry per object |
| `explorer.visibility.json` | Only with `--include-visibility` |

It includes the [previews](#generate-inflight) of open pull requests. The pipelines from `opentide setup ci github --explorer-pages` publish the site to GitHub Pages.

### Visibility export

<Callout type="warn" title="This file is public wherever the site is">
The visibility inventory shows what your organisation can and cannot see. Anyone with the site's URL can read it, so it is off by default.
</Callout>

```bash
opentide generate explorer --include-visibility --visibility-tlp red
```

| Flag | What it does |
|------|--------------|
| `--include-visibility` | Also write `explorer.visibility.json`, for the Visibility view |
| `--visibility-tlp` | The marking shown: `clear`, `green`, `amber` (default), `amber+strict` or `red` |

Running without `--include-visibility` removes an earlier file. A bad `--visibility-tlp`, or using it without the flag, exits `2`.

<details>
<summary>What the visibility file holds</summary>

The log sources in `visibility.toml` and what uses them, as the TUI's [Visibility tab](./tui.md#visibility) shows them.

| Key | Contents |
|-----|----------|
| `version`, `generatedAt`, `tlp` | Format, time and marking |
| `present`, `problem`, `reads_unavailable` | Whether `visibility.toml` exists and could be read |
| `systems`, `logsources` | Each system and log source, with columns and the rules and signals using it |
| `undeclared` | Datasets rules read that no log source declares |
| `unknown_signal_sources` | Signal log source names that are not declared |
| `reads` | Each dataset each rule's queries read |

</details>

## generate inflight

A preview, or shard, is a saved copy of an object from an open pull request. It lets docs and the explorer show the change before it merges.

```bash
opentide generate inflight
opentide generate inflight prune
```

The CI pipelines run this on every pull request and commit only `.opentide/inflight/` to the default branch. `prune` removes shards that the default branch already holds.

- A changed object that is invalid (such as `created: 20256-11-06`) fails the run with exit `1`, and writes no shard.
- With no git baseline, it writes nothing and logs `inflight_no_git_baseline`.
- `generate docs` and `generate explorer` skip a broken preview with a warning, and show the committed object. A preview never fails them.

<details>
<summary>When a preview is skipped</summary>

It is skipped when the object is invalid, a reference in it does not resolve, or it drops a signal that a committed rule uses. A preview that depended on a skipped one is skipped too. The warning names the file, object and pull request:

```text
inflight preview .opentide/inflight/<uuid>.json skipped: <uuid> "Typo Rule" from PR #12: … ; the committed object is shown instead
```

</details>

## generate extract

Import existing rules from a platform. Configure the tenant under `.opentide/configurations/platforms/` first. Rules are written to `Imported/` in your current folder.

```bash
opentide generate extract sentinel
opentide generate extract defender
opentide generate extract elastic
opentide generate extract elastic --space staging --include-prebuilt
```

Use `opentide generate extract sentinel`, `opentide generate extract defender` or `opentide generate extract elastic`. The Defender import is experimental.

Imported files are never overwritten: a second rule of the same name gets part of its UUID. A rule that cannot be read is skipped and listed under `skipped` in JSON.

### generate extract defender

<Callout type="warn" title="Check ids before you deploy">
Read the warnings. A rule reported as `defender_import_new_uuid` is created again on deploy, so delete the original in the portal first, or rename its name and alert title.
</Callout>

Graph refuses a new rule while another holds either name, even if disabled (`microsoft_defender_rule_conflict`).

<details>
<summary>How Defender ids are imported</summary>

- A rule becomes a `microsoft_defender` block ([spec](/docs/specifications/specs/platforms/microsoft-defender-1.0/)).
- An id `opentide-<uuid>` becomes `metadata.uuid`, so a deploy updates the same rule.
- One rule found in several tenants is imported once, with all of them under `tenants`. If copies differ, the first wins (`defender_import_tenants_differ`).
- A bare UUID id is kept as `metadata.uuid`. Other ids get a new one.
- When a bare-UUID rule and its `opentide-` copy both exist, the `opentide-` one is imported (`defender_import_rule_skipped` for the other).
- A missing field skips the rule (`defender_import_rule_skipped`). The listing follows all pages, with a 60-second timeout per page.

</details>

### generate extract elastic

| Option | Default | What it does |
|--------|---------|--------------|
| `--space` | `default` | The Kibana space. A tenant's `setup.space` must match |
| `--include-prebuilt` | off (`--custom-only`) | Also convert prebuilt rules into custom copies |

- A rule's `rule_id` becomes `metadata.uuid`. A custom rule whose id is not a UUID is skipped.
- Prebuilt copies are named `… (Custom)`, with a new UUID, so deploying them never touches the original.
- An enabled rule is `PRODUCTION`, a disabled one `DISABLED`.
- Rules are imported as `tlp: amber`. Review it before a `share push`, which shares `PRODUCTION` rules by default.
- A rule that would not load, such as `saved_query`, is skipped (`elastic_import_rule_skipped`).
- An unusual schedule logs `elastic_import_window_widened` or `elastic_import_schedule_defaulted`.

No deployment state is written.

### generate extract sentinel

A rule that would not parse or lacks a field is skipped with `sentinel_import_rule_skipped`. Files are named `Imported/<rule name> - <tenant>.yaml`.

## Older command names

These still work, print `DEPRECATED` and run the new command:

| Old | New |
|-----|-----|
| `opentide document` | `opentide generate docs` |
| `opentide export …` | `opentide generate exports …` |
| `opentide extract …` | `opentide generate extract …` |

## Related

- [`opentide validate`](./validate.md)
- [Configuration](../usage/configuration.md#documentation-pages)
- [CI/CD](../usage/workflows/ci-cd.md)
- [`opentide info`](./info.md)
