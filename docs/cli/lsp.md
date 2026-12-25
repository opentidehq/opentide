---
title: opentide lsp
description: The opentide language server, for editors.
---

# opentide lsp

`pip install opentide` installs the opentide language server: the analysis engine and the server, built from this repository's Rust workspace ([`crates/opentide-lsp`](https://github.com/opentidehq/opentide/tree/development/crates/opentide-lsp)) and compiled into the opentide package. There is no second package and no extra. The same server ships on its own as the `opentide-lsp` binary ([opentide lsp start and opentide-lsp](#opentide-lsp-start-and-opentide-lsp)). It used to come from opentidehq/language-server; if your editor runs a binary from there, see [Moving from the language-server distribution](../usage/migration/language-server.md). It understands KQL (Sentinel and Defender), SPL, ES|QL, EQL, Kibana KQL (`kuery`), Lucene, Falco (Sysdig Secure), CQL (CrowdStrike), YARA (HarfangLab and Bitdefender), Exabeam, YARA-L (Google Security Operations), Datadog (Cloud SIEM), S1QL (SentinelOne) and Sigma (the standard dialect, and HarfangLab's) queries, and Tide YAML objects, including the queries inside a rule, and opentide's configuration files.

```bash
opentide lsp start
```

`opentide lsp` serves editors. On the command line, opentide's own verbs report what the engine finds: [`opentide validate`](./validate.md#queries) the queries a platform would reject, [`opentide validate query`](./validate.md#query-validation) the same for a rule or a query file (`--file hunting/lsass.kql`), and [`opentide lint`](./lint.md#queries) their style. [`opentide tui`](./tui.md#the-language-server) shows the editor's findings for each object as you browse.

## lsp start

Serves the [language server protocol](https://microsoft.github.io/language-server-protocol/) on stdin and stdout until the editor sends `exit` or closes stdin. The editor starts it; you do not run it yourself. `--stdio` is accepted, and changes nothing, for editors that pass it: stdio is the only transport.

| Feature | What you get |
|---------|--------------|
| Diagnostics | Each query checked in its platform's language, and the object's fields, references and vocabulary, as you type. Configuration files under `.opentide/configurations/` checked as `opentide validate` checks them. Pushed, or pulled by a client that pulls ([Diagnostics](#diagnostics)) |
| Hover, completion, signature help | Query commands, functions, tables and fields; Tide fields and vocabulary values with their descriptions; configuration keys and their allowed values |
| Definition, references | Object UUIDs across the workspace: go to the object a UUID names, or list every object that names it |
| Document and workspace symbols | Each object's outline (sections, platform blocks, queries); every object of every workspace folder by name, UUID or family |
| Links, lenses, inlay hints | ATT&CK ids to attack.mitre.org and UUIDs to the object's file; "N rules use this objective" on an objective or threat ([Code lens](#code-lens)); the family and name of each object a UUID names; a Sysdig policy's current name after a stale `# <name>` comment ([Sysdig policies](#sysdig-policies)) |
| Highlights, folding, selection ranges | Every occurrence of the UUID under the cursor; a fold for each indented block; selection that grows by indentation |
| Quick fixes | Each suggestion, one at a time or all at once (`source.fixAll.opentide`), and a missing dataset declared in `visibility.toml` ([Code actions](#code-actions)) |
| Semantic tokens | Highlighting for objects and the queries inside them |

Each workspace folder the editor opens is a workspace of its own, with its own objects, `visibility.toml` and configuration; folders added or removed while it runs (`workspace/didChangeWorkspaceFolders`) are followed. The server tells the editor it runs inside opentide ([Server identity](#server-identity)).

`opentide lsp` on its own does not start the server: it names `start` and exits `2` (`usage_error`), as [`opentide mcp`](./mcp.md#mcp) does.

Like `opentide mcp start`, it runs in the `mcp` [output mode](./global-options.md): stdout carries the protocol and nothing else, logs go to stderr. When the engine does not load, it prints one `error:` line on stderr and exits `1` before any protocol byte (see [`engine_unavailable`](./diagnostics.md#engine_unavailable)). At a terminal it says on stderr what it is for. As the protocol specifies, it exits `0` when the editor sends `shutdown` and then `exit`, and `1` when the editor exits or closes stdin without `shutdown`. Ctrl-C stops it with exit `130`.

A field whose values come from a vocabulary (ATT&CK techniques, threat actors, impact, TLP) offers each value once, with its name beside it: `T1548.002  Abuse Elevation Control Mechanism: Bypass User Account Control`. Typing a word of the name or of an alias finds the value too (`bypass`, `Comment Crew`). The value is inserted on its own, and the editor shows the entry's name, identifier, vocabulary and description when you select it (the server sends it in `completionItem/resolve`, so the list carries no descriptions). An editor that shows nothing beside a label shows the name as the item's detail. The JSON Schemas [`opentide generate schemas`](./generate.md) writes still list each such value a second time as `T1548 #Abuse Elevation Control Mechanism`, for editors that know only the schema: YAML reads what follows ` #` as a comment, so what such an editor inserts is still the value.

Hover, completion and the object checks come from a catalog of every field of every schema revision. Each object is checked against the revision its `metadata.schema` names, as [`opentide validate`](./validate.md#schema-identifier) checks it: a field that revision requires and is missing, or a key it does not define (`metadata.reviewed` in a `rule::1.0`), is a `schema_validation` error. `opentide lsp start` generates the catalog from this opentide's models and the configuration of the workspace it starts in (log sources, statuses), in memory each time it starts, so it is never behind your opentide; nothing is cached on disk. The `opentide-lsp` binary on its own generates the same catalog from the models it was built with and the configuration of each workspace folder. Neither reads the copy [`opentide generate schemas`](./generate.md) writes to `.opentide/lsp/catalogs/generated/`. `opentide doctor` checks both (`lsp_catalog`). The tables, sourcetypes and index patterns the log sources of `.opentide/configurations/visibility.toml` name ([The datasets a log source fills](../usage/configuration.md#the-datasets-a-log-source-fills)) are read from the file itself, at start-up and whenever it changes: an edit in the editor applies before it is saved, an edit on disk once the editor reports it (the server asks to watch the file; for a client that watches no files, with the next request it sends), and every open document is checked again.

### Sysdig policies

In a rule's `configurations.sysdig.policies` (Sysdig policy ids, `platform::sysdig::1.1`), the server reads the tenants' snapshots that [`opentide sync sysdig`](./sync.md) writes under `.opentide/catalogs/sysdig/<tenant>/`. The tenants are the block's `tenants` when it lists any, else every tenant with a snapshot. Without a snapshot, nothing below is offered or reported.

- **Completion** lists the policies whose type fits the block's `source` (`syscall`, the default, and `observation` fit `falco`; another source fits the type of its name), without Sysdig-managed ones and those the list already names: `Runtime detections · falco · 101`. Typing part of the name or the id finds one. Accepting it replaces what was typed of the item with the id, followed by `  # <name>` in a block list (`- 101  # Runtime detections`); on a bare line under `policies:`, the whole item (`- 101  # Runtime detections`); in a flow list (`[101, ...]`), the id alone. A name read from a snapshot is shown and inserted on one line.
- **Hover** over an id shows the policy's name, type and id, and on each tenant whether it is enabled, Sysdig-managed, named differently or not in the snapshot.
- **Diagnostics:** [`sysdig_policy_type_mismatch`](./diagnostics.md#sysdig_policy_type_mismatch) (a type that does not fit the source) and [`sysdig_policy_managed`](./diagnostics.md#sysdig_policy_managed) are errors; [`sysdig_policy_missing`](./diagnostics.md#sysdig_policy_missing) (an id a tenant's snapshot does not have: the snapshot may predate the policy) and [`sysdig_policy_disabled`](./diagnostics.md#sysdig_policy_disabled) (the rule deploys, but cannot alert there) are warnings, as sysdig-1.1 names them offline. These policy checks are the editor's; `opentide validate` and `opentide lint` read the snapshots for the block's names (below).
- **Inlay hint:** a line whose `# <name>` comment no longer says its policies' names (the first tenant's that has them) gets `now: <name>` at its end.

With a snapshot, the macros and lists a block's `condition` and `exceptions` name resolve against the block's own `macros` and `lists`, then the snapshots of the tenants it deploys to only: the bundled Falco default macros and lists are not consulted ([sysdig-1.1](/docs/specifications/specs/platforms/sysdig-1.1/#tenant-snapshot)). A tenant list in parentheses (`proc.name in (shell_binaries)`) expands to the tenant's items, also where it has a Falco default's name.

- **Completion** in a condition offers the block's macros and lists and those every tenant's snapshot defines, not the Falco defaults.
- **Hover** over a tenant's macro or list shows its condition or items, grouped by the tenants that define it alike, and names the tenants whose snapshot lacks it. A block's own definition comes first; a Falco default the snapshot lacks has no hover.
- **Diagnostics:** a macro, list or rule a tenant's snapshot lacks is an error ([`falco_unknown_macro`](./diagnostics.md#falco_unknown_macro), [`falco_unknown_list`](./diagnostics.md#falco_unknown_list), [`falco_unknown_rule`](./diagnostics.md#falco_unknown_rule)) that names the tenants lacking it; without a snapshot they are warnings, against the block and the Falco defaults. `opentide validate`, `opentide lint` and `opentide tui` report the same.
- **Workspace definitions:** a bare macro or list name in a Sysdig condition resolves for each tenant the rule deploys to (its block's `tenants`, else every Sysdig tenant of `platforms/sysdig.toml`, snapshotted or not) against the block, then that tenant's enabled `[[macros]]` and `[[lists]]` entries of `.opentide/configurations/platforms/sysdig.toml`, then its snapshot, then (only without a snapshot) the Falco defaults. A name the file defines for other tenants only, which no step defines for a tenant the rule reaches, is [`sysdig_falco_not_deployed`](./diagnostics.md#sysdig_falco_not_deployed) naming that tenant. An append (`append = true`) defines no name by itself: with no base the name is an unknown macro or list. A name's text is its base, then the appends for the tenant in file order: macro conditions joined with a space, list items one after another. Hover shows the text per tenant when the tenants' texts differ; completion offers the names every tenant the rule reaches has; the items of a list of the file are type-checked as a block list's are. The server reads the file again when a watcher reports a configuration file, or on each batch for a client that watches nothing. Per tenant, a snapshot ends the search at its names (the Falco defaults are not consulted), and a tenant without one uses the defaults: a rule that reaches both kinds is judged on each by its own rule, and a missing name is an error naming the tenants that have a snapshot, a warning when none does.

A rule is checked against its snapshotted tenants only: one of its `tenants` without a snapshot adds nothing, so a name in the other tenants' snapshots is clean for it too. With no `tenants` key, every tenant with a snapshot folder counts, a folder left behind for a tenant no longer configured included.

In `.opentide/configurations/platforms/sysdig.toml`, each tenant's `[[tenants.setup.policies]]` (or its inline `policies = [...]`) is read against that tenant's own snapshot (by its `name`), by id:

- **Diagnostics:** at an entry's `id`, a Sysdig-managed policy (`sysdig_policy_managed`) is an error; an id the snapshot does not have (`sysdig_policy_missing`) and a disabled policy (`sysdig_policy_disabled`) are warnings. At its `name`, a label the tenant names otherwise is the warning [`sysdig_policy_renamed`](./diagnostics.md#sysdig_policy_renamed), which deploy also gives; `description` is never compared. A listed policy's type is the tenant's, so no type is checked there.
- **Hover** over an `id` shows the policy's name, type and state on the tenant.
- **Completion** inside `policies = [` lists the tenant's custom policies not listed yet, of every type, `<name> · <type> · <id>`, found by name or id, and inserts `{ id = 104, name = "Spare" }`. On the `id = ` of a `[[tenants.setup.policies]]` table it lists the same and inserts the id, with a `name = "…"` line below it when the table has none.
- A rule whose block names no `policies` joins the policies its tenant lists whose type is its source's: with a snapshot giving the types, one that lists none is [`sysdig_policy_required`](./diagnostics.md#sysdig_policy_required) at the block's `status`, and without a snapshot the editor says nothing.

A tenant without a snapshot is not checked.

A sync that changes a snapshot reaches open rules at once when the editor watches files (the server asks to watch `.opentide/catalogs/sysdig/`); otherwise with the next request.

### Exclusions

The server checks each query of a platform that compiles exclusions (the registry's `exclusions`) as it is deployed: once per distinct set of exclusions that apply to the block's tenants today, compiled as [`opentide deploy`](./deploy.md#exclusions) compiles them. A fault an exclusion causes is on that exclusion (on the block's query, linked to the entry, for one of `exclusions.toml`), an open `exclusions.toml` is checked against the rules it reaches, and the findings are the ones [`opentide validate`](./validate.md#exclusions) reports. An expired entry is greyed out. A code lens over the query counts the exclusions and variants, and `opentide/compiledExclusions` returns each variant.

The server also helps before an entry is refused ([`exclusion_adds_alerts`](./diagnostics.md#exclusion_adds_alerts)), in a rule:

- **Hover** over a block's `exclusions` key says whether the rule takes every entry, only one on its keys (which it lists), or none, why, and whether the filter lands on rows or on events, as [`opentide exclusions explain`](./exclusions.md) does.
- **Completion** of an entry's `field` offers only the keys on a rule that takes an entry on them alone: the `new_terms.fields` of an Elastic `new_terms` rule or the keys of an `eql` sequence with a missing event or `until`, and the safe event variables of a Google SecOps rule. On a rule that takes no entry it offers nothing.

Both read the rule as written, without a tenant's modifiers.

### Splunk search macros

In a Splunk rule's `configurations.splunk.query`, the server reads the `[[macros]]` of `.opentide/configurations/platforms/splunk.toml` and the tenants' snapshots under `.opentide/catalogs/splunk/<tenant>/`, as [`opentide validate`](./validate.md) does ([Splunk's search macros](../usage/concepts/platforms.md#splunks-search-macros)). Without an entry or a snapshot, nothing below is offered or reported.

- **Diagnostics:** each backtick call is resolved for every tenant the rule deploys to, and the search is checked with the calls expanded: [`splunk_macro_unknown`](./diagnostics.md#splunk_macro_unknown), [`splunk_macro_arity`](./diagnostics.md#splunk_macro_arity), [`splunk_macro_not_deployed`](./diagnostics.md#splunk_macro_not_deployed), [`splunk_macro_not_visible`](./diagnostics.md#splunk_macro_not_visible), [`splunk_macro_call`](./diagnostics.md#splunk_macro_call), [`splunk_macro_cycle`](./diagnostics.md#splunk_macro_cycle), [`splunk_macro_depth`](./diagnostics.md#splunk_macro_depth) and [`splunk_macro_expansion`](./diagnostics.md#splunk_macro_expansion), each at the call.
- **Completion** after a backtick lists the macros the rule's tenants can see, each with its stanza and sharing (`corp_hosts(1) (global)`).
- **Hover** over a call shows, per tenant, the macro it resolves to, its description and its expansion.
- **Go to definition** on a call opens its `[[macros]]` entry in `splunk.toml`.

In `platforms/splunk.toml` itself, the `[[macros]]` entries report what `opentide validate` reports of them, for the open buffer and the closed file: the entries' checks (`splunk_macro_config`, `splunk_macro_tenant`, `splunk_macro_name`, `splunk_macro_args`, `splunk_macro_duplicate`, `splunk_macro_cycle`) and `splunk_macro_definition` at a definition or `validation` that does not parse. Hovering an entry's `name` shows its stanza, sharing and tenants. The server reads the file and the snapshots again when a watcher reports a change, or on each batch for a client that watches nothing.

### Languages

The server picks each document's language once, when the editor opens it:

1. A `.toml` file under `.opentide/configurations/` is `opentide-config`, whatever id the editor sends. No other `.toml` is read.
2. Otherwise the editor's language id, when it is one of the ids below or an alias.
3. Otherwise the file's extension: `.kql`, `.spl`, `.esql`, `.eql`, `.kuery`, `.lucene`, `.falco`, `.cql`, `.yar`, `.yara`, `.exabeam`, `.yaral`, `.yl2`.
4. Otherwise Tide YAML. A YAML document is analysed only when the editor sends `opentide-yaml`, the file is under an `objects/` folder, or it names a Tide schema (`metadata.schema: rule::1.0`), so CI workflows and other YAML files get no findings.

| Language id | Aliases | Files |
|-------------|---------|-------|
| `opentide-yaml` | `yaml`, `tide`, `tide-yaml` | Threats, objectives and rules |
| `kql` | `kusto`, `opentide-kql` | `.kql`: Sentinel and Defender queries |
| `spl` | `opentide-spl` | `.spl`: Splunk searches |
| `esql` | `opentide-esql` | `.esql` |
| `eql` | `opentide-eql` | `.eql` |
| `kuery` | `kibana-kql`, `opentide-kuery` | `.kuery`: Kibana KQL, never confused with Microsoft KQL |
| `lucene` | `opentide-lucene` | `.lucene` |
| `falco` | `opentide-falco` | `.falco`: Falco conditions (Sysdig Secure) |
| `cql` | `opentide-cql`, `logscale`, `crowdstrike` | `.cql`: the CrowdStrike Query Language (Falcon LogScale and Next-Gen SIEM) |
| `yara` | `opentide-yara` | `.yar`, `.yara`: YARA rules (HarfangLab and Bitdefender) |
| `exabeam` | `opentide-exabeam` | `.exabeam`: the Exabeam Query Language |
| `yaral` | `opentide-yaral`, `yara-l` | `.yaral`, `.yl2`: YARA-L 2.0 (Google Security Operations) |
| `datadog` | `opentide-datadog` | `.datadog`: the Datadog log search syntax (Datadog Cloud SIEM), profile `search` |
| `s1ql` | `opentide-s1ql` | `.s1ql`: SentinelOne S1QL 2.0, a STAR rule body, profile `rule` |
| `sigma` | `opentide-sigma` | `.sigma`: Sigma rules (detection, correlation, filter), standard dialect; also a YAML document that is no Tide object and has `detection` and `logsource`, `correlation`, or `filter` at its top level |
| `opentide-config` | — | `.opentide/configurations/**/*.toml` |

There is no `sql` language. Inside a rule, each query is analysed in the language of its block: `configurations.sentinel.query` and `configurations.microsoft_defender.query` as KQL, `configurations.splunk.query` as SPL, `configurations.carbon_black_cloud.query` and `configurations.graylog.query` as Lucene (in each one's dialect), `configurations.sysdig.condition` as Falco, `configurations.crowdstrike.query` as CQL (a Next-Gen SIEM correlation rule), a Google SecOps block's `setup`, `events`, `outcome`, `condition` and `export` as YARA-L (together, as the one rule deploy assembles), a HarfangLab block's `yara.signature` as YARA and its decomposed `imports`, `strings` and `condition` as the one YARA rule deploy assembles (both under the HarfangLab profile), a HarfangLab block's `sigma` as the one Sigma document deploy assembles (under the HarfangLab dialect), a Bitdefender block's `yara.signature` as YARA under the Bitdefender profile, an Exabeam block's sequence filters in the Exabeam Query Language, a SentinelOne block's single-event query and correlation sub-queries as S1QL, and an Elastic query by the block's `type` and `language`. A hunt's search takes the language of its `system`, an Elastic one the `language` it names (without one it is not analysed). SentinelOne's is a PowerQuery pipeline, analysed as S1QL's `search` profile. A hunt on HarfangLab, Sysdig or Bitdefender is not analysed.

### Diagnostics

Each diagnostic carries `range`, `severity` (error `1`, warning `2`, information `3`, hint `4`), `code`, `message`, `source: "opentide"` and `data: { field_path, suggestion }`. For a client that declares support for them, it also carries `codeDescription.href`, the code's section of [Diagnostic codes](./diagnostics.md) (`https://opentide.org/docs/cli/diagnostics/#<code>`, the page `opentide explain <code>` prints), the `Deprecated` tag on a deprecation code, the other file of a `duplicate_id` in `relatedInformation`, and the document `version` on a published set.

A document of 4 GiB or more (`4294967295` bytes) is refused, because the engine's offsets are 32-bit: a `didOpen` of one is not held, and a `didChange` that makes one closes the document, each with a `window/showMessage` of type Error ("opentide: cannot open file:///w/a.kql: the text is too large …"); both are notifications, which have no response to carry an error.

The server publishes diagnostics as documents change (`textDocument/publishDiagnostics`). A client that pulls (`textDocument.diagnostic` and `workspace.diagnostics.refreshSupport` in its capabilities) gets a `diagnosticProvider` instead: `textDocument/diagnostic` answers one document, `unchanged` when it is the same as the report its `previousResultId` names, and `workspace/diagnostic` every object file of every folder that no editor has open, with the findings that need the whole workspace (`duplicate_id`, `invalid_ref`). The workspace pull also reports each deployment state shard under `.opentide/states/deployment/` that `opentide validate` finds a problem with (`deployment_state_shape`, `deployment_state_uuid_mismatch`, `deployment_state_platform`), at the start of the shard, so it shows in the editor's problems list though no editor opens the shard with the server. A rule open in the editor also shows its own shard's finding, over its first line, as `opentide validate --file` on that rule does; a closed rule does not, as a full `opentide validate` run files it on the shard alone. A shard that is fixed or deleted, and an object file that is deleted, renamed or no longer an object (its UUID taken away, YAML that does not load), gets an empty report, which clears what the client showed; with a file watcher, a shard written on disk (by `opentide deploy`, a branch switch) is checked again without checking every object. A document pull that arrives before the document's `didOpen` (a client that restarts replays its open documents, and the pulls can overtake the opens) is answered from the object file on disk, with the findings and the `resultId` the workspace pull gives it, and when the document is then opened the server asks the client to pull again (`workspace/diagnostic/refresh`, once), since the text it opens with may not be the file's. A pull the server cannot answer, for a file under no workspace folder or one the workspace holds no object of (yet), is refused with `ServerCancelled` and `data.retriggerRequest: true`, for the client to ask again, where an empty report is one a client keeps until the document changes. It is refused once for a document (until it is opened): a client asks again at once, with no delay, for as long as it is refused, so the second pull is answered, with nothing to report, and a `didOpen` that comes after has the client pull again. A client that only takes pushed diagnostics is shown them on an open rule only: no document of its own holds a shard. When something every document depends on changes (`visibility.toml`, a configuration file, an object another references), the server asks the client to pull again, and to refresh its semantic tokens, inlay hints and lenses.

An object file can be a symbolic link to another object file. Two open documents can then name one file, a link and the file it names. The workspace reads one text for the file: the buffer of the open document whose path sorts first, compared byte by byte as the server spells it (a `/` or `\` separator is `/`), under every name an open document gives the file; when that document closes, the next one's buffer is read, and with none the file on disk. It does not depend on which was opened first, so a server that has run for hours and one that has just started on the same documents agree. With a file watcher, an open document whose file became a link, was pointed at another file, or stopped being a link is checked again against the file its path names now; saving an open document changes nothing the workspace reads.

### Code actions

`textDocument/codeAction` offers `quickfix` actions for the diagnostics in `context.diagnostics`, or, when the client sends none, for those on the requested lines. Each names its diagnostic and is preferred.

- **Apply a suggestion.** A diagnostic with a `suggestion` gets `Apply suggestion: <suggestion>`, an edit that replaces the diagnostic's range: the bad name in a query, the key in a Tide object. Which codes carry one is in the engine's [editor notes](https://github.com/opentidehq/opentide/blob/development/docs/engine/EDITORS.md).
- **Declare a dataset.** In a workspace folder, `kql_table_not_declared`, `kql_table_misspelt`, a `kql_unknown_table` that names `visibility.toml`, `spl_dataset_not_declared` and `elastic_dataset_not_declared` get `Add a [[logsources]] entry declaring '<name>' to visibility.toml`. The edit appends a log source (`name`, an empty `description` to fill in, and `system`) to `.opentide/configurations/visibility.toml` and never edits an existing one. When the file is missing, the edit creates it for a client that can create files (`workspaceEdit.documentChanges` and `resourceOperations: ["create"]`); other clients get no action then. See [The datasets a log source fills](../usage/configuration.md#the-datasets-a-log-source-fills).
- **Fix all.** `source.fixAll.opentide`, only when `context.only` asks for it (`source`, `source.fixAll`): every suggestion of the document as one edit. Editors run it on save when you enable fix-all for the source.

### Code lens

On an objective's or a threat's `metadata.uuid`, the lens reads `N rules use this objective`, counted by family, or `No object uses this objective`. Its command is `opentide.showReferences` with the arguments `[uri, position, locations]`. The server does not run it: an editor registers that command to show the locations (in VS Code, call `editor.action.showReferences` with the arguments converted to its types). An editor that does not register it shows the lens without an action.

### Server identity

`initialize` answers `serverInfo` `{ "name": "opentide-lsp", "version": <engine version> }`, `positionEncoding` `utf-16`, incremental document sync, and `capabilities.experimental.opentide`:

```json illustrative
{
  "host": { "name": "opentide", "version": "0.21.0" },
  "engine": "1.0.0",
  "catalog": "models",
  "configurationChecks": true,
  "configurationSchemas": true,
  "workspaceUpdates": true
}
```

| Key | Meaning |
|-----|---------|
| `host` | `opentide` and its version under `opentide lsp start`; `null` from the `opentide-lsp` binary on its own |
| `engine` | The language server's version, the engine compiled into opentide |
| `catalog` | Where the Tide catalog came from: `models` (generated by the server from the models it was built with, for each workspace folder's configuration), which `opentide lsp start` always reports. `host` means a host handed the server its own catalogs, as `opentide lsp start` did on Python before this release. Earlier servers also said `workspace` (`.opentide/lsp/catalogs/generated/`) or `bundled` (compiled into the engine) |
| `configurationChecks` | Whether configuration files are checked: always `true`, the checks are the server's own |
| `configurationSchemas` | Whether configuration files have hover and completion: always `true`, under `opentide lsp start` and from the `opentide-lsp` binary alike (`opentide-lsp --version --json` prints the same object) |
| `workspaceUpdates` | Whether the server takes `opentide/didChangeWorkspace`: always `true` |

A key is added in a minor release and never removed. An editor extension reads it to tell what it is talking to. The example above is not captured output: the versions are this release's.

### Requests beyond LSP

The server answers a few requests of its own, for editor extensions and tools that know them. Params and results are JSON; positions are UTF-16, as everywhere.

| Method | Params | Result |
|--------|--------|--------|
| `opentide/analyze` | `{ text, language?, uri? }` | `{ diagnostics }`: the engine's findings for a text that need not be open, each `{ code, message, severity, range, suggestion? }` with `severity` as a word (`error`, `warning`, …). `uri` places it in a workspace folder, for its `visibility.toml` |
| `opentide/highlight` | `{ text, language? }` | `{ language_id, legend, tokens }`: the highlight tokens, each with its `capture`, `range`, `span` (bytes) and `token_type` (an index into `legend`) |
| `opentide/compiledKql` | `{ query, tenant?, uri? }` | `{ compiled }`: the KQL Sentinel runs for the query; with a rule's `uri`, with the exclusions of its Sentinel block for `tenant` |
| `opentide/compiledExclusions` | `{ uri, platform, tenant? }` | `{ variants: [{ tenants, exclusions: [{ name, source, status, expires }], compiled }] }`: each query the rule's `platform` block is deployed as, its [exclusions](#exclusions) compiled in |
| `opentide/compiledSpl` | `{ query }` | `{ compiled }`: the search Splunk runs, which is the search as written |
| `opentide/fs/read` | `{ path }` | `{ text }`: a workspace file as the server sees it, the open buffer first; empty when there is none. `path` is absolute, or relative to a workspace folder (each folder is tried in order; `./` parts are dropped) |
| `opentide/catalog` | `{ root? }`, or none | `{ roots: [{ root, objects }] }`: each workspace folder's indexed objects (`uuid`, `object_type`, `schema`, `name`, `uri`, `range`, and the `refs` each makes), open documents read as edited. `root`, a folder's URI, narrows it to that folder |

`language` takes the ids and aliases of [Languages](#languages). Without it, `opentide/analyze` reads the text as Tide YAML and `opentide/highlight` as KQL; a `language` that is none of them (`sql`) is `InvalidParams`, never "no diagnostics", and so is `opentide-config`: a configuration file is checked as the file the editor opens. A method the server does not know is `MethodNotFound` (`-32601`), and params that do not parse are `InvalidParams` (`-32602`).

Two notifications go with `opentide/catalog`: the client sends `opentide/didChangeWorkspace` (`{ documents?, objects?, removed?, visibility? }`) when the workspace it supplied on `initialize` changes, and the server sends `opentide/catalogChanged` (`{ root }`) when a folder's index changes after the client asked for its catalog. Their shapes are in the engine's [editor notes](https://github.com/opentidehq/opentide/blob/development/docs/engine/EDITORS.md#custom-rpcs).

A workspace pull that carries a `partialResultToken` is sent the reports of a large workspace in parts, as files are ready (`$/progress`, each value `{ items }`), and is then answered with no items: the parts are the whole result. Without a token there is one answer.

`initialize` may carry `initializationOptions.holdWorkspaceDiagnostics: true`, for a client that pulls the workspace again after every answer, as VS Code's client library does. A workspace pull with a `partialResultToken` is then not answered while nothing changed: `opentide lsp` looks again every two seconds, and answers when a report changed, or with no items when the client closes a document, pulls again or shuts the server down. The client has to watch files (`workspace.didChangeWatchedFiles.dynamicRegistration`). It is off by default, since a client that pulls once and waits for the answer would wait for the next change. The WASI and browser builds always answer at once.

`initialize` may also carry `initializationOptions.workspace`: `{ objects: [{ uuid, schema, name }], documents: [{ uri, text }], visibility }`. It is for clients without a filesystem to index, such as the engine in a browser worker; a document the editor opens replaces the one supplied with its UUID, and a folder's own files win over what is supplied.

### Configuration files

A TOML file under `.opentide/configurations/` (`deployment.toml`, `sharing.toml`, `platforms/sentinel.toml`, ...) is checked as you type with the same models and checks [`opentide validate`](./validate.md) runs (`configuration`, and `sharing-config` for `sharing.toml`). Each finding is on the key it names. A key the file lacks is reported on its table or `[[block]]` header.

- **Layers.** The file is a partial override: it is merged onto the bundled file and the parent instance's file before it is checked. A block that restates only `name` and what it changes is not reported for the keys it inherits.
- **Open buffers.** The statuses `sharing.toml` may name come from an open `deployment.toml`, saved or not. Editing one configuration file checks the others again.
- **`configurations/sharing/`** is reported as `sharing_directory` when it exists.
- **No model.** A file opentide has no model for (`resources.toml`) gets no findings.
- **Hover and completion** come from the JSON Schema of each file's model, which the server generates from the models and `opentide generate schemas` writes too. Hover shows a key's title, type, description, allowed values and default, never its value. Completion offers the keys a table may still take, table names in a header, and allowed values after `=`.
- **Highlighting** is your editor's TOML grammar: the server sends no semantic tokens for these files.

The `opentide-lsp` binary on its own checks configuration files the same way, with hover and completion.

### Configuring an editor

Run `opentide lsp start` as the server command, for YAML files under `objects/`, for query files (`.kql`, `.spl`, `.esql`, `.eql`, `.kuery`, `.lucene`, `.falco`, `.cql`, `.yar`, `.yara`, `.exabeam`, `.yaral`, `.yl2`), and for `.opentide/configurations/**/*.toml`. The completion triggers are `|`, space, `:`, `.`, `(`, `,`, `` ` `` and `=`; signature help opens on `(`, `,`, `=` and `` ` ``. The server reads a TOML file under `.opentide/configurations/` as language `opentide-config`, whatever id the editor sends, and no other `.toml`. Turn off other YAML language servers for `objects/**`, and other TOML language servers (Taplo, Even Better TOML) for `.opentide/configurations/**`: opentide reports those files' diagnostics itself.

Neovim (0.11 or later). Neovim knows few of the query file types, and reads `.cql` as Cassandra's `cqlang`, so name them first:

```lua
vim.filetype.add({
  extension = {
    kql = "kql", spl = "spl", esql = "esql", eql = "eql", kuery = "kuery", lucene = "lucene",
    falco = "falco", cql = "cql", yar = "yara", yara = "yara", exabeam = "exabeam",
    yaral = "yaral", yl2 = "yaral",
  },
  pattern = { [".*/%.opentide/configurations/.*%.toml"] = "opentide-config" },
})
vim.lsp.config("opentide", {
  cmd = { "opentide", "lsp", "start" },
  filetypes = { "yaml", "kql", "spl", "esql", "eql", "kuery", "lucene", "falco", "cql",
                "yara", "exabeam", "yaral", "opentide-config" },
  root_markers = { ".opentide" },
})
vim.lsp.enable("opentide")
```

The repository's [Neovim sample](https://github.com/opentidehq/opentide/tree/development/editors/nvim) also runs on Neovim 0.9 and 0.10.

Helix (`languages.toml`):

```toml
[language-server.opentide]
command = "opentide"
args = ["lsp", "start"]
```

Then add `opentide` to the `language-servers` of the languages you edit. Zed takes the same command; this repository has [samples for Helix, Neovim and Zed](https://github.com/opentidehq/opentide/tree/development/editors), which run `opentide-lsp`. In VS Code, install the opentide extension (`opentide.opentide-vscode`), which brings the language server.

## Supported languages and platforms

| Platform | Query language | Offline check |
|----------|----------------|:-------------:|
| Sentinel | KQL (Sentinel tables) | ✅ |
| Microsoft Defender | KQL (Defender tables) | ✅ |
| Splunk | SPL | ✅ |
| Elastic | ES\|QL, EQL, Kibana KQL, Lucene (by the block's `type` and `language`; ES\|QL against the tenants' `setup.version`) | ✅ |
| Carbon Black Cloud | Lucene (Carbon Black dialect) | ✅ |
| Sysdig Secure | Falco (the block's `condition`, exceptions, macros and lists) | ✅ |
| SentinelOne | S1QL 2.0 (a block's single-event query and correlation sub-queries; `.s1ql` files), and a hunt's PowerQuery pipeline | ✅ |
| CrowdStrike | CQL (the block's `query`, a correlation rule; a hunt with `system: crowdstrike`) | ✅ |
| Exabeam New-Scale SIEM | the Exabeam Query Language (each sequence's filter, profile `rule`; `system: exabeam` hunts and `.exabeam` files, profile `search`) | ✅ |
| Google Security Operations | YARA-L 2.0 (the block's sections as the assembled rule; `system: google_secops` hunts as searches; `.yaral` and `.yl2` files) | ✅ |
| HarfangLab | YARA (`yara.signature`, and the rule the decomposed form assembles) | ✅ |
| Datadog Cloud SIEM | the Datadog log search syntax (`.datadog` files, profile `search`); the platform's block is not in the registry yet | ✅ (files only) |

## opentide lsp start and opentide-lsp

The engine is also published on its own, as the `opentide-lsp` binary: each opentide [GitHub Release](https://github.com/opentidehq/opentide/releases) carries it for glibc Linux and macOS (`opentide-installer.sh` installs it with `opentide`), and crates.io has it (`cargo binstall opentide-lsp`, or `cargo install opentide-lsp`). No Windows binary ships: on Windows, install opentide with `uv tool install opentide` (or pip, pipx, npm) and point the editor at `opentide lsp start` ([Installation](../usage/installation.md#windows)). It has the version of the opentide release it ships with. `opentide lsp start` runs the same server, with what only opentide can add:

| | `opentide lsp start` | `opentide-lsp --stdio` |
|---|---|---|
| Tide catalog | Generated from this opentide's models and the workspace's configuration | Generated from the models the binary was built with and each workspace folder's configuration |
| Configuration files | Checked, with hover and completion | Checked, with hover and completion |
| `capabilities.experimental.opentide.host` | `opentide` and its version | `null` |

Use `opentide lsp start` when opentide is installed; the binary on its own suits an editor without Python. Its own command line (`--listen` for TCP, `--version --json`, `analyze`, `highlight`) is documented in [`crates/opentide-lsp`](https://github.com/opentidehq/opentide/tree/development/crates/opentide-lsp#command-line).

## Source

`crates/opentide-cli/src/commands/lsp.rs`, the server in `crates/opentide-lsp/`, and the engine in `crates/`.
