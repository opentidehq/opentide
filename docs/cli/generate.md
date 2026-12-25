---
title: opentide generate
description: Output-first generation pipeline — docs, exports, vocabs, templates, schemas, snippets, and optional platform import.
---

# opentide generate

Builds client-visible outputs first, then framework internals from the Tide models and bundled vocabulary.

```bash
opentide generate                    # full pipeline (no extract)
opentide generate schemas            # single phase
opentide generate schemas templates vocabs snippets
opentide generate docs --output docs
opentide generate exports navigator
opentide generate explorer
opentide generate inflight
opentide generate inflight prune
opentide generate extract sentinel   # opt-in platform import
```

| Subcommand | Writes |
|------------|--------|
| [`generate docs`](#generate-docs) | Markdown pages for rules, objectives and threats, and their indexes |
| [`generate exports`](#generate-exports) | `.opentide/exports/`: the ATT&CK Navigator layer, the objects export and the revisions export |
| [`generate explorer`](#generate-explorer) | `.opentide/exports/explorer.bundle.json` and `explorer.search.json`, for the explorer site; with `--include-visibility`, `explorer.visibility.json` |
| [`generate inflight`](#generate-inflight) | Preview shards of changed objects under `.opentide/inflight/` |
| [`generate extract`](#generate-extract) | `Imported/`: rules exported from a platform, converted to opentide rules |

## Phases

`opentide generate` with no argument runs every phase below, in order. Name one or more of `schemas`, `templates`, `vocabs` and `snippets` to run only those, in the order you give them: `opentide generate schemas templates vocabs snippets` regenerates the editor files without rendering the documentation. A name that is neither a phase nor a subcommand is a usage error (exit `2`). `docs` and `exports` are subcommands, with options of their own.

## Default pipeline order

When run without a subcommand, phases execute in this order:

| Order | Phase | Subcommand | Output |
|-------|-------|------------|--------|
| 1 | docs | `generate docs` | Markdown documentation for rules, objectives, threats |
| 2 | exports | `generate exports` | ATT&CK navigator layer, objects export, revisions export |
| 3 | vocabs | `generate vocabs` | In-memory object vocabulary indexes |
| 4 | templates | `generate templates` | `.opentide/templates/*.template.yaml`, and `.opentide/templates/platforms/<platform>.template.yaml` for each enabled platform |
| 5 | schemas | `generate schemas` | `.opentide/schemas/*.schema.json`, IDE router `opentide.schema.json`, and the language server's catalogs in `.opentide/lsp/catalogs/generated/` |
| 6 | snippets | `generate snippets` | VS Code snippets from templates |

`extract` is **not** part of the default run — it calls live platform APIs and writes `Imported/` in the working directory. Use `opentide generate extract sentinel`, `opentide generate extract defender` or `opentide generate extract elastic` explicitly when importing rules.

`generate` writes only into a workspace: when neither `.opentide/` nor `objects/` is in the directory `--repo` names, or the one discovery finds, `opentide generate` and its subcommands (but `extract`) exit `1` with `workspace_not_found`, write nothing, and suggest `opentide setup`, as [`opentide new`](./new.md) does.

A freshly scaffolded repository (no objects yet) is a valid generate target. Docs and exports write empty artifacts. Snippet conversion requires the YAML templates from the templates phase and fails if a core or enabled-platform template is missing. Snippet prefixes are `tide-threat`, `tide-objective`, `tide-rule`, and `tide-<platform>` for enabled platforms, with `scope: "yaml,opentide-yaml,opentide-threat,opentide-objective,opentide-rule"` (plain YAML files, and the languages the opentide VS Code extension gives object files) and tabstops on empty values.

## When a phase fails

A phase fails the run when it raises, and also when it logs an error and carries on, for example after skipping an object file it could not parse. The run stops at that phase and exits `1`. The result names the phase in `phase` and at the start of `message`. The message says what was wrong, such as ``missing key `version` `` or a reference to an object that does not exist. When the phase failed on one object's docs page, index row or export entry, the message names that object as `while rendering <uuid>`. With `--json`, a failed phase prints this one document instead of a traceback:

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

A failed phase writes nothing: each phase stages its files and moves them into place only when it succeeds, so the files of the previous run stay as they were, and the exports, pages or bundle of a run that failed are never half-written. The files go into a hidden staging folder beside the output folder, then each replaces its predecessor with a rename. A run cut off while it moves them can leave some files of the new run beside the rest of the old one, but never a half-written file. Files the generator keeps, such as hand-written pages in the output folder, stay where they are.

A phase that logged errors reports the first one, as `docs: logged an error: malformed_object_yaml (path=…, error=…)` or `logged 3 errors, first: …`. The same error logged twice counts once. A phase that logged an error and then raised reports both, the logged error after a `;`, because the skipped object is often what broke the later one. Every error is on stderr. Run [`opentide validate`](./validate.md) to list every broken object at once.

Every phase that loads the registry parses every object file, and the `schemas` and `templates` phases load it again. A malformed object file therefore fails the first such phase: `opentide generate schemas templates vocabs snippets` stops at `schemas`.

[`generate extract`](#generate-extract) is not a phase, and [`generate docs --changed`](#changed-object-baseline) with no git baseline fails before it renders anything. Both print their own failed document, with no `phase` field.

## generate templates

`opentide generate templates` walks the Tide models' fields (not JSON Schema `$defs`). Output is line-oriented YAML:

- Uncommented keys are the model's required fields (aliases honoured: `att&ck`, `schema`).
- Optional `metadata` keys that [`opentide lint`](./lint.md#configuration) requires are uncommented too: `author` and `organisation` by default, or the `[metadata].required` list in `lint.toml`.
- Optional fields are the same YAML with `#` hugging each key (`#references:` / `  #public:`). Nested optionals inside that block are not commented again. Spacer blank lines stay blank (they are not turned into a lone `#`). Uncomment a block and it is valid YAML.
- Placeholders are typed: empty strings, `YYYY-MM-DD`, multiline `|` + `...`, `https://`, `3`, `false`. There are no YAML `null` tokens.
- Vocabulary fields are empty scalars (no enum dump).
- A rule's `file` and other path or hidden fields are omitted.
- Rule `configurations` is a live key whose platform slots (`#sentinel:`, `#splunk:`, …) are commented stubs including nested `query: |`. It is never `configurations: {}`.
- Each enabled platform's block is written to `.opentide/templates/platforms/<platform>.template.yaml` (`sentinel.template.yaml`), named by the platform file, never by its display `name`. `generate snippets` reads it there. Nothing is written into the installed package.

JSON Schema generation (`generate schemas`) stays a separate pipeline. It writes one schema per registered revision (`rule.1.0.schema.json`, `rule.1.1.schema.json`, …) and the router `opentide.schema.json`, which applies the revision named in each object's `metadata.schema`. Map the router in your editor; see [Schema revision](../usage/concepts/schema-revision.md). VS Code snippets copy the YAML templates and add tabstops; they do not re-walk models.

The `schemas` phase also writes the language server's catalogs, `.opentide/lsp/catalogs/generated/fields.json` (every field of every revision of each object family, with its type, whether it is required, enum values and their descriptions, and the objects that take no other key) and `deprecations.json`, from the same models. The language server does not read them: it generates the same catalogs from the models and the workspace's configuration itself. Commit them with the schemas if another tool reads them; `opentide doctor` warns when a committed copy does not parse, comes from another opentide version, is missing a file or differs from what the phase writes now (`lsp_catalog`); it likewise warns when a schema differs from what the phase writes now (`schemas_fresh`), as after a change to the objects or the configuration the schemas are built from.

Generated schemas are written for editor hovers and completions. Every field carries a `title` and a `description`, taken from the docstring under the model field; a description that uses Markdown also gets a `markdownDescription`. Vocabulary enums carry one description per value: the full entry in `markdownEnumDescriptions`, and its name and first sentence in `enumDescriptions` (VS Code) and `x-enumDescriptions` (the same list, for other editors). An ATT&CK technique, a threat actor or another value a vocabulary keys by id is listed twice: as the value, then as a search hint, the value, ` #` and the entry's name and aliases (`T1548.002 #Abuse Elevation Control Mechanism: Bypass User Account Control`), so an editor that completes from the schema finds it by its name; a hint past 60 characters writes `and`, `with` and `without` as `&`, `w/` and `w/o`. YAML reads what follows ` #` as a comment, so a hint the editor inserts is the value. The language server's catalog (`fields.json`, above) lists each such value once, without its hint, and names the field's vocabulary in `vocab`. Configuration enums (statuses, log sources, detectors, tenants) carry their whole description as plain text in the same two keys. Each schema's `$comment` names opentide and its tagline. These are annotation keywords: they change what an editor shows, never what validates. Each snippet carries a description naming the object or platform block it inserts.

## generate docs

The only supported entry point for markdown documentation.

```bash
opentide generate docs
opentide generate docs --changed
opentide generate docs --rules --threats --objectives
opentide generate docs --output docs --flavor github
opentide generate docs rules
opentide generate docs index
```

| Flag | Purpose |
|------|---------|
| `--output` | Docs output directory |
| `--flavor` | `github`, `gitlab`, `azure_devops` or `generic` (CommonMark). Omitted: the CI platform running the job, else the `origin` remote's host, else `[flavor] default` |
| `--changed` | Generate only docs for changed object YAMLs (from git merge-base diff + untracked files), expanded with upstream referrer closure and with the pages that link to a renamed object, remove generated pages no object writes any more, then rewrite affected indexes |
| `--rules` / `--threats` / `--objectives` | Limit scopes on the default callback |

`--changed` is only supported on full `opentide generate docs` runs and cannot be combined with `--rules`, `--threats`, or `--objectives`.

### Changed-object baseline

`--changed` and `generate inflight` resolve the same baseline, in order: the current branch's upstream, then `origin/development`, `origin/main`, `origin/master`, then the local `development`, `main`, `master`. The current branch is never its own baseline. A full single-branch clone with no other baseline falls back to `HEAD`, so uncommitted and untracked object files still count as changed.

`generate docs --changed` fails with a structured result (`status: failed`, exit `1`, an `error` that starts `--changed could not read the git baseline:`) rather than guess which files changed when:

- there is no git worktree, or no first commit;
- the clone is shallow and does not hold the merge base with the baseline, or holds no ref it can tell is the default branch (`origin/HEAD`, `development`, `main` or `master`, or the branch's upstream when it tracks another branch; `actions/checkout` fetches one commit of one ref by default). The message says to check out the full history: `fetch-depth: 0` on GitHub Actions, `GIT_DEPTH: "0"` on GitLab, `fetchDepth: 0` on Azure Pipelines;
- git cannot read a baseline commit, tree or file, or an object folder or file in the work tree cannot be read.

`generate inflight` logs a warning and writes no shards instead.

Subcommands `rules`, `objectives`, `threats`, and `index` accept the same `--output` and `--flavor` flags.

### Page layout

Every object page has the same layout:

1. a **breadcrumb** back to the catalogue and the folder index (`Catalogue / Detection rules`), then the title (front matter with `[gitlab] uuid_permalinks`). Azure DevOps pages have no breadcrumb: its wiki addresses pages by name, and every index is named `README`;
2. a **subtitle**: what the object is, its schema, version, modification date and TLP marking;
3. a **TLP banner** when the marking is anything but `TLP:CLEAR`, quoting what the marking allows;
4. the object's **description**, as written: the author's Markdown (paragraphs, lists, emphasis, links, code) is kept, but raw HTML is not. A `<` that would open a tag, a comment or a declaration outside code is written `&lt;`, so no renderer runs markup (`<` in code spans, fenced code and plain text such as `a < b` is unchanged). Bare links (`https://…`, `www.…`, email addresses) stay as written, and each renderer decides whether to make them live;
5. an **overview** table with the facts a reader needs first, and any warning about the object (a threat no objective addresses, a signal no rule implements);
6. **On this page**: one line of links to the sections. GitLab and Azure DevOps render their own contents instead (`[[_TOC_]]`);
7. the sections below, each left out when it has nothing to say;
8. **Metadata** last: UUID, schema, version, created and modified dates, TLP, and author, contributors and organisation when set. An HTML comment at the end of the file, invisible when rendered, says the page is generated.

| Object | Overview | Sections, in order |
|--------|----------|--------------------|
| Rule | Severity (the one deploy sends), detection model, ATT&CK techniques, each platform with its status and the runs that deploy it, playbook, responders | Deployment (with its deployment map and Tenant targeting), Platform configuration (one subsection per platform), Response, ATT&CK techniques, Detection coverage (with Related objects), References, Metadata |
| Objective | Priority (the author's text, not looked up in `criticality::1.0`), type, composition, investment, threats addressed, signal and rule counts, platforms, ATT&CK | Composition, Threats addressed, Signals (a summary table, then one subsection per signal), ATT&CK techniques, Detection coverage, References, Metadata |
| Threat | Criticality, severity, kill chain, surface, actors, ATT&CK techniques, detection coverage | Assessment (criticality, terrain, kill-chain position, assessment table), Surface, Actors, ATT&CK techniques, CVE, Chaining (with Chaining relations), Detection coverage, References, Metadata |

A threat no detection objective addresses opens with a warning, and so does an objective with a signal no rule implements. A threat's kill-chain position shows its phase and stage among its neighbours (`Kill chain (phase 13 of 18, stage Network Propagation): … Execution → **Credential Access** → Lateral Movement …`), then a kill-chain map: the Unified Kill Chain's three stages (Initial Foothold, Network Propagation, Action on Objectives), each phase in order, the threat's own phase highlighted and the phases of the threats chained to it captioned with their names. ATT&CK tables follow the matrix's tactic order; on threat and objective pages a Detected by column names the catalogue's rules that detect each technique (a rule on a sub-technique detects its parent) and flags a technique no rule detects. An ATT&CK group's aliases are listed under its name in the Actors table. An objective's signal summary gives each signal's severity, methodology, effort, implementing rules and their platforms, and links to the signal's subsection. ATT&CK tables give each technique's tactics and the first sentence of its description, without citation markers. Signals are not separate pages: rule pages link to the signal's heading on its objective, which on the `github` flavor uses GitHub's own heading anchor.

#### Deployment

For each platform block a rule page states what `opentide deploy` would do with it:

| Column | Meaning |
|--------|---------|
| Status | The block's `status`, never the rule-level `status`, which no command reads |
| Deployed by | The runs that act on the block: `PREVIEW`, `RELEASE`, or both; a `DISABLEMENT` or `DELETION` status says the `RELEASE` run disables or deletes it; `INERT` is never deployed |
| Tenants | The tenants those runs reach: the block's `tenants` list when it has one, otherwise every tenant that is not `manual`, and only tenants whose `strategies` accept one of the runs |
| Block enabled | The block's `enabled` |

Under the table, each status used is listed with the strategy `deployment.toml` maps it to and its description, then a **deployment map** draws the rule, its platforms at their status, and their tenants: a solid line labelled with the runs (`PREVIEW`, `RELEASE`) where a run deploys, a dotted one where none does, and each tenant's remote id under its name. Each platform's configuration subsection repeats the block's status, runs, tenants and schema on one line.

Tenant targeting lists every candidate tenant, with the runs that reach it or why none does (`no run: the tenant takes RELEASE runs only`), and the remote rule id held in `.opentide/states/deployment/`, including ids of tenants the block no longer targets. Warnings name a platform the workspace does not enable, a status `deployment.toml` does not define, a listed tenant the platform does not configure, and a platform with no tenant. Tenants are read from the platform files as written: generating docs never resolves a `$VARIABLE` and needs no credential.

#### Platform configuration

Each platform block is documented in full, walked from its model: every value it holds, by YAML path (`scheduling.frequency`, `entities[0].entity`), with the field's description (plain-language values such as a rule name read as text; identifiers, numbers, cron expressions and templates as code), and model defaults the author did not write marked *(default)*. Code is fenced in its own language: KQL (Sentinel, Defender), SPL (Splunk), S1QL (SentinelOne), CQL (CrowdStrike), Lucene (Carbon Black), Kibana KQL, Lucene, EQL or ES|QL by the Elastic rule's `type` and `language`, YARA (HarfangLab, Bitdefender), Falco conditions (Sysdig) and Markdown (Elastic investigation guides). A list of small objects (criteria, entity mappings, Sysdig lists) is a table of its own.

#### Exclusions

A rule page shows each of the rule's [exclusions](../usage/concepts/platforms.md#exclusions) that apply on every tenant in full. It does not show an exclusion that names `tenants`, nor an entry of `exclusions.toml`: under the platform's settings, **Exclusions per tenant** gives how many of those each tenant has.

- An exclusion that is turned off (`enabled: false`) is not counted. An expired one is, until it is removed, so a page changes when a file changes and not when a date passes.
- A tenant whose exclusions cannot be read is `unknown`. `opentide validate` says why.
- `--changed` follows object files. After a change to `exclusions.toml` alone, run `opentide generate docs` without it to update the counts.

[`opentide exclusions list`](./exclusions.md) shows every entry.

Internal wiki links are relative to the current folder (`../objectives/…`, `./slug.md` on indexes).

A page is named after its object's slugified name, with a `_` before a name Windows reserves for a device (`CON` is `_con.md`). A name too long for a file name is cut. A page never takes the folder index's name: an object named `README` gets `readme-<uuid[:8]>.md`, since `readme.md` and `README.md` are one file on Windows and macOS. When two objects in one folder slugify alike, the one with the lowest UUID keeps the plain name and the others get a `-<uuid[:8]>` suffix, so existing page names change only on a collision.

Every run (full, scoped and `--changed`) removes generated pages that no object writes any more, such as the old page of a renamed object, and lists them under `removed` in the result. Only files directly inside an object folder that carry the generator's metadata table are removed; `README.md` and hand-written pages are never touched.

### Diagrams

Diagrams are Mermaid flowcharts drawn left to right:

- **Detection coverage** (every page): threat vectors, detection objectives, signals and detection rules, each kind in its own lane. A rule page draws its own lineage: its threats, objective and signal, not the objective's other rules.
- **Deployment map** (rule pages): see [Deployment](#deployment).
- **Kill-chain coverage** (the root index): the same three-stage map, each phase coloured by how many of its threat vectors a detection objective addresses (green all, amber some, red none, grey no threat vector) and captioned `2 of 3 covered`.
- **Threat landscape** (the root index): every threat vector of the catalogue in its kill-chain lane, linked by chaining relations, with the threats no detection objective addresses drawn dashed and captioned `not covered`. Left out above 60 threat vectors, where it is too dense to read. When an object has no coverage path, a **Relations** diagram of its direct neighbours takes its place, under that heading.
- **Threat chaining** (threat pages): the threats chained to this one, inbound and outbound, in one lane per kill-chain phase, in kill-chain order. Each relation pair of `chaining_relations` is drawn one way, from its `from` side, so `B succeeds A` and `A precedes B` are one arrow labelled `precedes`. A relation is read as the vocabulary has it whichever way it is written: `sequence::precedes`, `precedes` and the deprecated `preceeds` are one relation. Sequence relations are solid lines, composition (`implements`, `implemented`) thick, support (`enabled`, `enabling`, `synergize`) dotted; `synergize` points both ways. The Chaining relations table lists the threat's own declarations with what each relation means.
- **Related objects** (under each diagram): a table of linked objects, since GitHub does not honor Mermaid `click`. `relations_direction` controls which rows appear (`upstream`, `downstream`, or `both`).

Shapes tell the kind: hexagon for a threat vector, stadium for an objective, circle for a signal, rectangle for a rule, cylinder for a platform deployment. A line under each diagram names the shapes and line styles it uses. Names keep their punctuation (quotes, brackets, `#`), escaped as Mermaid entity codes.

```toml
[diagrams]
relations_direction = "both" # upstream | downstream | both
```

What each flavor renders follows the Mermaid its wiki ships:

| Flavor | Keyword | Lanes | Colours and page outline | Screen-reader title |
|--------|---------|-------|--------------------------|---------------------|
| `github` | `flowchart` | Yes | Yes | Yes |
| `gitlab` | `flowchart` | Yes | Yes | Yes |
| `generic` | `flowchart` | Yes | Yes | No: the renderer's Mermaid version is unknown |
| `azure_devops` | `graph` | No: the kill-chain phase is shown under each threat instead | No | No |

Flavor notes:

- `github` / `generic` write lowercase `docs/{rules,objectives,threats}/<slug>.md`. `[gitlab] uuid_permalinks` does not apply.
- `gitlab` keeps UUID filenames when `[gitlab] uuid_permalinks = true`.
- Callouts are GitHub alerts (`> [!WARNING]`) on `github`, and labelled blockquotes elsewhere.

### Index enrichment options

Folder and root index pages can be enriched from `.opentide/configurations/documentation.toml`:

```toml
folder_index_pages = true

[index]
relation_counts = true
icons = false
```

- `folder_index_pages`: write `README.md` index pages for `rules`/`objectives`/`threats` and root. Empty sections are still written, so the root index does not link to a missing file. Folder indexes show a rule's severity, platforms with their status and techniques; an objective's priority, signal and threat counts; a threat's criticality, kill chain and techniques. The rules index opens with rules per platform and status; the threat vectors index groups its threats by kill-chain phase, in kill-chain order. The root index (`Detection catalogue`) adds the threat landscape diagram, a pie chart of platform blocks by status, each slice coloured by its strategy (grey `INERT`, amber `PREVIEW`, blue `UNIVERSAL`, green `RELEASE`, red `DISABLEMENT` and `DELETION`), the same counts per platform, coverage (threat vectors addressed by an objective, objectives and signals implemented by a rule, ATT&CK techniques detected by rules, counting each rule's own `techniques` and those it inherits through its `detection_model`; the same techniques the Navigator layer and `info coverage` count) coverage per kill-chain phase (with its stage), and ATT&CK coverage per tactic: the techniques threat vectors use, how many a rule detects, and those none does. A rule's page, its overview and the rules index show the techniques it inherits after its own, marked `(inherited)`. The threat vectors index is grouped by kill-chain stage, then phase.
- `index.relation_counts`: include relation counts (or object counts on root index table).
- `index.icons`: prefix section/object labels with emoji shortcodes. Off by default; pages carry no emoji otherwise.

CVE sections on threat pages are controlled by the same file:

```toml
[cve]
base_url = "https://vulnerability.circl.lu"
default_db_link = "https://vulnerability.circl.lu/vuln/"
retrieve_details = true  # fetch severity, EPSS, exploitation, weakness, affected products
```

With `retrieve_details`, each CVE row gives, from Vulnerability-Lookup:

| Column | From |
|--------|------|
| Severity | The newest CVSS base score and version a CNA or ADP container carries |
| EPSS | FIRST's probability of exploitation in the next 30 days, and the share of CVEs scoring higher (`GET /api/epss/{cve}`, one call per CVE; a GHSA uses its CVE alias) |
| Exploitation | `Known exploited` with the date CISA added it to its Known Exploited Vulnerabilities catalog, else CISA's SSVC decision (`Active`, `Proof of concept`, `None reported`) |
| Weakness | Each CWE, linked to MITRE's definition |
| Published | The record's publication date |

A line per CVE adds its title, up to four affected products and the CVSS vector. The threat's overview counts its CVEs with the highest CVSS score and how many are known exploited, and a warning names each CVE exploited in the wild. A lookup that fails leaves the identifier linked and says so under the table; generation does not fail.

Identifiers always link to Vulnerability-Lookup (`/vuln/{id}`). CVE, GHSA, and GCVE identifiers are accepted. GNA 0 GCVE ids map to the reserved CVE form (`GCVE-0-2024-3094` → `CVE-2024-3094`) for both API lookup and page links. Legacy NVD `default_db_link` values from older configs are remapped to CIRCL. Set `retrieve_details = false` to emit links only (no API calls).

## generate exports

```bash
opentide generate exports              # all export targets
opentide generate exports navigator
opentide generate exports objects
opentide generate exports revisions
```

`generate exports navigator` writes `.opentide/exports/attack-navigator.json`. Techniques are sorted by ID, and each comment lists threats, then rules, by name. A rule covers the techniques it lists in its own `techniques` and those it inherits through its `detection_model` (an objective's, or the objective that owns the signal it names; an objective that lists no `mitre_attack` gives the techniques of the threats it covers): the count `info coverage` and the generated docs use. A technique only a rule covers, which no threat lists, is a "Rule Only" entry in the layer. A platform block's `alert.techniques` is not counted. The file changes only when coverage or object names change, not when object files are renamed or moved.

`generate exports objects` writes `.opentide/exports/objects.export.json`. Threat `actors` are objects whose `name` is a scoped vocabulary ID (`att&ck::G0006`); the export enriches those names to display names.

Every nested value is written as text in a string field: `chaining` is JSON text (`{"leads_to":["t9"]}`, an empty string when the threat has none), where opentide 0.x wrote Python's `str()` of the dictionary, so a script parses it as JSON; `actors`, `attack`, `childs` and `parents` are comma-separated strings.

`generate exports revisions` writes `.opentide/exports/revisions.export.json`: for each object UUID, its `name`, its kind (`object`, the display name of its family), its `description`, and `versions`, keyed by `metadata.version`, each with that version's `schema`, `created`, `modified` and `author`. It snapshots the versions in the working tree; git keeps their history. An object without `metadata.version` is left out. Keys are sorted, so the file changes only when a version or its metadata does.

## generate explorer

Writes the bundle the [explorer](https://github.com/opentidehq/explorer) static site reads, under `.opentide/exports/`:

```bash
opentide generate explorer
```

| File | Holds |
|------|-------|
| `explorer.bundle.json` | `models` (every threat, objective, signal and rule body by family), `flatIndex` (the same bodies by UUID), `summaries` (per object: `uuid`, `type`, `name`, `schema`, `version`, `tlp`, `status`, `techniques`, `actors`, `relatedCount`, `platforms`), `chaining` (the threat chaining graph), `signals`, `stagingIndex` (objects by status: production, staging, other), `version` (the bundle format) and `generatedAt` |
| `explorer.search.json` | `documents`: one search document per summary, with the first 4,000 characters of the object's body as `content` |
| `explorer.visibility.json` | Only with `--include-visibility`: see [Visibility export](#visibility-export) |

### Visibility export

```bash
opentide generate explorer --include-visibility
opentide generate explorer --include-visibility --visibility-tlp red
```

| Option | Description |
|--------|-------------|
| `--include-visibility` | Also write `explorer.visibility.json`, which the explorer's Visibility view reads |
| `--visibility-tlp` | The TLP the explorer shows on that view: `clear`, `green`, `amber` (the default), `amber+strict` or `red`. Another value exits `2`, and so does the option without `--include-visibility` (`usage_missing_option`): there is no export for it to label |

A visibility inventory shows what an organisation can and cannot see, and the explorer builds a static site anyone with its URL can read, so the export is **off by default**. It is opt-in per run: `generate explorer` without the flag removes an `explorer.visibility.json` an earlier run wrote, so the site shows the view only while you keep asking for it. Without the file, the explorer has no Visibility view.

The file holds the log sources `.opentide/configurations/visibility.toml` declares and what uses them, as the TUI's [Visibility tab](./tui.md#visibility) shows them:

| Key | Contents |
|-----|----------|
| `version`, `generatedAt`, `tlp` | The format (`1.0`), when it was written, and the marking |
| `present`, `problem`, `reads_unavailable` | Whether the workspace has a `visibility.toml`, why it could not be read, and why the datasets queries read are not known (the engine did not load) |
| `systems` | Per system: `logsources`, `with_columns` and `used` |
| `logsources` | Each log source: `name`, `system`, `description`, `tenants`, `columns` (`name`, `type`, `description`), `read_by` (rules whose queries read it), `objectives` and `signals` (that name it in `data.logsources`), `signal_rules` (rules implementing those signals or objectives) and `rules` (both) |
| `undeclared` | Datasets rules read that no log source of their system declares: `system`, `name`, `rules`, and `system_declares` (whether the system declares any, so the query checks warn about it) |
| `unknown_signal_sources` | `data.logsources` names no log source declares, with the objectives that name them |
| `reads` | Each dataset each rule's queries read: `rule`, `system`, `name`, `field_path` |

The datasets a query reads come from the analysis engine, which reads the table, sourcetype or index pattern as the query checks do; a declared pattern (`logs-*`) covers the datasets it matches.

The explorer previews open pull requests: the bundle is built with the [inflight](#generate-inflight) shards on `.opentide/inflight/` applied over the object files, as `generate docs` is, and leaves out the same invalid previews. Every other command reads the object files alone. `generate explorer` is not a phase of the default run. The pipelines `opentide setup ci github --explorer-pages` writes run `opentide --json generate explorer` and publish the site to GitHub Pages ([setup](./setup.md)).

## generate inflight

Write preview shards for changed objects, or remove shards superseded by committed objects:

```bash
opentide generate inflight
opentide generate inflight prune
```

The pipelines from `opentide setup ci` run this on every pull request and commit only `.opentide/inflight/` to the default branch, from a worktree of that branch, never the pull request itself.

Outside CI, the changed objects are those of the work tree against the [baseline](#changed-object-baseline) `generate docs --changed` reads, untracked files included, read without the `git` program. Where `generate docs --changed` fails for want of a baseline, `generate inflight` writes no shard and logs `inflight_no_git_baseline` with the reason.

`generate inflight` checks each changed object as `generate docs` reads it. An object that fails its model check (a typo'd date such as `created: 20256-11-06`) fails the run with exit `1`, naming the file, the object's UUID and the first error, and no shard is written. In the pipelines this is the pull or merge request's own `inflight_shards` job, so the invalid object stays out of the default branch's previews.

`generate docs` and `generate explorer` also check every shard they read. A preview is left out when its object fails its model check, when a reference it makes (a rule's `detection_model`, an objective's `threats`) does not resolve once the previews are laid over the object files, or when it drops a signal a committed rule uses. A preview that only resolved through one left out is left out too. Each is reported as a warning (with `--json`, in `warnings`) naming the shard file, the object's UUID and name, its pull or merge request, and the first error:

```text
inflight preview .opentide/inflight/<uuid>.json skipped: <uuid> "Typo Rule" from PR #12: … ; the committed object is shown instead
```

The committed object's page is written as without the preview, and a new object's page is not written. A preview never fails the run.

## generate extract

Import detection rules from external platforms (credential-heavy, experimental for Defender):

```bash
opentide generate extract sentinel
opentide generate extract defender
opentide generate extract elastic
opentide generate extract elastic --space staging --include-prebuilt
```

Configure tenant credentials under `.opentide/configurations/platforms/` before running.

- Sentinel and Defender imports never overwrite one another: when two rules share a display name, the second file name gets the first eight characters of its UUID.
- A Defender custom detection is imported as a `microsoft_defender` block ([`platform::microsoft_defender::1.0`](/docs/specifications/specs/platforms/microsoft-defender-1.0/)) from the Graph beta API. A rule id deploy gave, `opentide-<uuid>`, becomes the rule's `metadata.uuid` (the part after `opentide-`), so deploying the file addresses the same rule; no deployment state is written. A rule found in several tenants (one rule id) is imported once, with every one of those tenants under `tenants`. When the tenants' copies differ, the first tenant's is imported and `defender_import_tenants_differ` names the others. Any other rule id is reported with `defender_import_new_uuid`, because deploying the file creates a new rule, `opentide-<uuid>`: a bare UUID (a rule opentide 1.0.0 deployed) is kept as the file's `metadata.uuid`, and an id that is not a UUID gets a new one. Before that deploy, delete the original in the portal, or rename both its name and its alert title: Graph refuses the create while another rule holds either, even a disabled one (`microsoft_defender_rule_conflict`). One file is written per uuid: when a bare-uuid rule and its `opentide-<uuid>` copy are both listed (a 1.0.0 rule renamed rather than deleted), the `opentide-` one is imported and the other is skipped with `defender_import_rule_skipped`.
- Every Sentinel file is parsed before it is written; one that would not parse is skipped with `sentinel_import_rule_skipped`.
- A Sentinel or Defender rule that lacks a field the import needs, or holds it as another type, is skipped with `sentinel_import_rule_skipped` or `defender_import_rule_skipped` and listed under `skipped` in the JSON result, with the reason (`rule <id>: field `query_period` is not a string`); the other rules are imported.
- The Defender listing follows `@odata.nextLink`, times out after 60 s per page and reports an HTTP error with the tenant and status.

### generate extract elastic

Exports the detection rules of one Kibana space and writes each one to `Imported/` as a `rule::1.0` file with a `platform::elastic::1.0` block.

| Option | Default | Meaning |
|--------|---------|---------|
| `--space` | `default` | Kibana space to export. The command uses the tenant in `elastic.toml` whose `setup.space` matches, and fails when none does; it never falls back to another tenant. |
| `--include-prebuilt` / `--custom-only` | `--custom-only` | `--include-prebuilt` also converts Elastic prebuilt rules into custom rules. Their names get a ` (Custom)` suffix and their `metadata.uuid` is derived from the prebuilt `rule_id`, so deploying them never touches the prebuilt rule. |

- A rule's Kibana `rule_id` becomes `metadata.uuid`. A custom rule whose `rule_id` is not a UUID is skipped, because deploying it under a new id would create a duplicate.
- An enabled rule gets `status: PRODUCTION`, a disabled one `status: DISABLED`, so a deploy keeps it disabled.
- Imported rules are `tlp: amber`, as Sentinel's are. Review the TLP before a `share push`: PRODUCTION rules are shared by default.
- The rule's `note` becomes `guide.investigation`.
- Every file is loaded as an opentide rule before it is written. A rule that would not load (for example a `saved_query` rule) is skipped with `elastic_import_rule_skipped` and listed under `skipped` in the JSON result, with the reason.
- Two rules with the same name do not overwrite each other: the second file name gets the first eight characters of its UUID.
- A look-back window that RFC 0007 cannot express is logged as `elastic_import_window_widened` or `elastic_import_schedule_defaulted`.
- No deployment state is written: Elastic addresses rules by `metadata.uuid`.

`generate extract defender` and `generate extract elastic` run through the command line's connectors ([the implementation](./json-output.md#the-implementation)): the same requests, deployment state, warnings and result, and the same files: Defender's byte for byte, Elastic's with the same data, written by the serde-saphyr YAML emitter (a string that must be quoted is double-quoted, non-ASCII text is written as UTF-8, and a long line is not folded, where the Python releases' PyYAML single-quoted, escaped and folded them). `generate extract sentinel` runs through the Sentinel connector (the Entra ID sign-in, then every page of the workspace's analytics rules) and writes each rule file, named after the rule (`Imported/<rule name> - <tenant>.yaml`), from the same template as the Python importer's, the one-line values written by serde-saphyr (a value that must be quoted is double-quoted where the Python releases single-quoted it; the file loads to the same data). At a terminal the `import from …` row is printed when the import is done, and a log line is one unstyled line. Unlike the Python releases, `generate extract sentinel` writes no `output-<tenant>.json` listing dump to the working directory and no space at either end of a file name (a rule with a blank display name is named after its id). Both `generate extract elastic` and `generate extract sentinel` extract a value the platform gives as one string where a list is expected (an Elastic rule's `index: "logs-*"`, a Sentinel rule's `tactics`) as a list of that one string, not of its characters.

## When to run

- After upgrading the `opentide` package version.
- When `.opentide/schemas/` is missing or stale.
- After vocabulary or model changes in the package (client repos inherit on upgrade).

## Deprecated shims

The top-level commands of earlier releases are hidden: each prints a `DEPRECATED` warning and runs its replacement, with the same options.

| Legacy command | Replacement |
|----------------|-------------|
| `opentide document` (`rules`, `objectives`, `threats`, `index`) | `opentide generate docs` (same subcommands) |
| `opentide export …` | `opentide generate exports …` |
| `opentide extract …` | `opentide generate extract …` |

## Source

`crates/opentide-cli/src/commands/generate.rs`, `crates/opentide-cli/src/commands/extract/`, `crates/opentide-compile/src/generate/`, `crates/opentide-schema/src/generate/`
