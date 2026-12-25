---
title: opentide lsp
description: Check objects and queries as you type, in your editor.
---

# opentide lsp

`opentide lsp start` is the language server: it gives your editor errors, completion and hover for objects, queries and configuration files. It comes with `pip install opentide`, and your editor runs it for you.

It understands KQL, SPL, ES|QL, EQL, Kibana KQL, Lucene, Falco, CQL, YARA, Exabeam, YARA-L, Datadog, S1QL, Sigma and Tide YAML.

If your editor still runs a server from opentidehq/language-server, see [Moving from the language-server distribution](../usage/migration/language-server.md).

## Configuring an editor

<Tabs items={['VS Code', 'Neovim', 'Helix', 'Zed']} groupId="editor">
<Tab value="VS Code">

Install the opentide extension, `opentide.opentide-vscode`. It brings the language server.

```bash
code --install-extension opentide.opentide-vscode
```

</Tab>
<Tab value="Neovim">

For Neovim 0.11 or later. Name the query file types first, because Neovim reads `.cql` as Cassandra:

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

For Neovim 0.9 and 0.10, use the [sample](https://github.com/opentidehq/opentide/tree/development/editors/nvim).

</Tab>
<Tab value="Helix">

In `languages.toml`:

```toml
[language-server.opentide]
command = "opentide"
args = ["lsp", "start"]
```

Then add `opentide` to the `language-servers` of the languages you edit. The [sample](https://github.com/opentidehq/opentide/tree/development/editors/helix) lists them all.

</Tab>
<Tab value="Zed">

Use `opentide lsp start` as the server command. The [sample](https://github.com/opentidehq/opentide/tree/development/editors/zed) lists the languages and file types.

</Tab>
</Tabs>

Any other editor: run `opentide lsp start` for YAML files under `objects/`, query files and `.opentide/configurations/**/*.toml`. Turn off other YAML and TOML language servers on those files, or you get two sets of findings.

## lsp start

```bash
opentide lsp start
```

The server speaks the [language server protocol](https://microsoft.github.io/language-server-protocol/) on stdin and stdout, so you do not run it yourself. `--stdio` is accepted and changes nothing. Logs go to stderr.

| Exit | When |
|-----:|------|
| `0` | The editor sends `shutdown`, then `exit` |
| `1` | The editor leaves without `shutdown`, or the query engine does not load ([`engine_unavailable`](./diagnostics.md#engine_unavailable)) |
| `2` | `opentide lsp` without `start` |
| `130` | Ctrl-C |

## What you get

| Feature | What you see |
|---------|--------------|
| Findings | Query errors, field and reference errors, and configuration errors, as you type |
| Hover and completion | Query commands, functions, tables and fields; Tide fields and vocabulary values; configuration keys |
| Definition and references | Jump to the object a UUID names, or list every object that names it |
| Symbols | An outline of each object, and search across objects by name, UUID or family |
| Links and hints | ATT&CK ids link to MITRE; UUIDs show the object's name |
| Editing | Highlighting, folding, selection, and highlighting of the UUID under the cursor |
| Quick fixes | Apply a suggestion, fix all, or declare a dataset |

A vocabulary value shows its name beside it, such as `T1548.002  Abuse Elevation Control Mechanism: Bypass User Account Control`. Type a word of the name or an alias (`bypass`, `Comment Crew`) to find it.

The command line reports the same findings: [`validate`](./validate.md#queries), [`validate query`](./validate-query.md#query-validation), [`lint`](./lint.md#queries) and [`tui`](./tui.md#the-language-server).

### Each object is checked against its schema

The server checks an object against the revision its `metadata.schema` names, as `validate` does. It builds that from your opentide version and workspace configuration each time it starts.

Editing `visibility.toml` re-checks open files at once, so a [declared dataset](../usage/configuration.md#the-datasets-a-log-source-fills) takes effect before you save.

### Code actions

- **Apply suggestion:** replaces a misspelt name or key.
- **Declare a dataset:** adds a `[[logsources]]` entry to `visibility.toml` for an unknown table, sourcetype or index pattern. It never edits an existing entry.
- **Fix all:** `source.fixAll.opentide`. Turn on fix-all on save in your editor to use it.

### Code lens

An objective or threat shows `N rules use this objective` or `No object uses this objective` above its UUID. Clicking it needs an editor that registers the `opentide.showReferences` command. A rule's query shows how many exclusions apply.

### Configuration files

TOML files under `.opentide/configurations/` are checked as `opentide validate` checks them, including your unsaved changes. Hover shows a key's type, description and default. Completion offers keys and allowed values.

Highlighting comes from your editor's TOML grammar. `resources.toml` gets no findings.

### Exclusions

On platforms that take [exclusions](../usage/concepts/exclusions.md), each query is checked as `deploy` would send it. A problem an exclusion causes is shown on that exclusion, and an expired one is greyed out.

- **Hover** over a block's `exclusions` key to see which entries the rule takes (every entry, only entries on its keys, or none) and where the filter lands, as [`opentide exclusions explain`](./exclusions.md#explain) says.
- **Completion** of an entry's `field` offers only the keys on a rule that takes nothing else.
- On any other rule, **completion** of `field` offers the fields where the filter lands, when they are known: the result columns of a Sentinel, Defender or ES|QL query (after `| project UserPrincipalName, IPAddress`, exactly those two), and the ECS fields of an Elastic rule on ECS indices. Where they are not known, such as a custom table, nothing is guessed.

### Splunk search macros

In a Splunk query, macros come from `[[macros]]` in `platforms/splunk.toml` and from the tenant snapshots under `.opentide/catalogs/splunk/` ([search macros](../usage/platforms/splunk.md#splunks-search-macros)).

- Each call is expanded and checked for every tenant the rule deploys to.
- Completion after a backtick lists the macros the rule's tenants can see.
- Hover shows the expansion per tenant, and go to definition opens the `[[macros]]` entry.
- The `[[macros]]` entries themselves are checked in `splunk.toml`.

The findings are [`splunk_macro_unknown`](./diagnostics.md#splunk_macro_unknown) and the other `splunk_macro_*` codes.

### Sysdig policies

In a rule's `configurations.sysdig`, the server reads the tenant snapshots that [`opentide sync sysdig`](./sync.md) writes. Without a snapshot, policy completion and checks are off.

- **Completion** lists the policies that fit the rule's `source`, and inserts the id with a `# <name>` comment.
- **Hover** shows a policy's name, type and state on each tenant.
- **Hints** show `now: <name>` when a comment holds an old name.

| Code | Severity | Meaning |
|------|----------|---------|
| [`sysdig_policy_type_mismatch`](./diagnostics.md#sysdig_policy_type_mismatch) | error | The policy type does not fit the source |
| [`sysdig_policy_managed`](./diagnostics.md#sysdig_policy_managed) | error | Sysdig manages the policy |
| [`sysdig_policy_missing`](./diagnostics.md#sysdig_policy_missing) | warning | The id is not in a tenant's snapshot |
| [`sysdig_policy_disabled`](./diagnostics.md#sysdig_policy_disabled) | warning | The rule deploys but cannot alert there |

With snapshots, macros and lists in conditions resolve against the block, then the snapshots, not the built-in Falco defaults. A missing one is an error. Without snapshots it is a warning.

<details>
<summary>How Sysdig names resolve, and checks in sysdig.toml</summary>

A name in a condition is looked up for each tenant the rule deploys to, in this order:

1. The block's own `macros` and `lists`.
2. That tenant's enabled `[[macros]]` and `[[lists]]` in `platforms/sysdig.toml`.
3. The tenant's snapshot.
4. The Falco defaults, only when the tenant has no snapshot.

- A name the file defines only for other tenants is [`sysdig_falco_not_deployed`](./diagnostics.md#sysdig_falco_not_deployed).
- An `append = true` entry adds to a base and defines no name alone.
- With no `tenants` on the block, every tenant with a snapshot folder counts, even one no longer configured.
- A rule is checked only against its tenants that have a snapshot.
- A missing macro, list or rule is [`falco_unknown_macro`](./lint-rules.md#falco_unknown_macro), [`falco_unknown_list`](./lint-rules.md#falco_unknown_list) or [`falco_unknown_rule`](./lint-rules.md#falco_unknown_rule).

In `platforms/sysdig.toml`, each tenant's `[[tenants.setup.policies]]` is checked against its own snapshot, with completion and hover on the ids. A wrong `name` is [`sysdig_policy_renamed`](./diagnostics.md#sysdig_policy_renamed). A rule that names no policy and finds none of its type is [`sysdig_policy_required`](./diagnostics.md#sysdig_policy_required).

</details>

## Languages

The server picks a language when the file opens:

1. A `.toml` file under `.opentide/configurations/` is `opentide-config`. No other `.toml` is read.
2. Otherwise your editor's language id, if it is listed below.
3. Otherwise the file extension.
4. Otherwise Tide YAML. A YAML file is checked only if it is under `objects/`, names a Tide schema, or your editor sends `opentide-yaml`.

| Language id | Aliases | Files |
|-------------|---------|-------|
| `opentide-yaml` | `yaml`, `tide`, `tide-yaml` | Threats, objectives and rules |
| `kql` | `kusto`, `opentide-kql` | `.kql` (Sentinel and Defender) |
| `spl` | `opentide-spl` | `.spl` |
| `esql` | `opentide-esql` | `.esql` |
| `eql` | `opentide-eql` | `.eql` |
| `kuery` | `kibana-kql`, `opentide-kuery` | `.kuery` (Kibana KQL) |
| `lucene` | `opentide-lucene` | `.lucene` |
| `falco` | `opentide-falco` | `.falco` (Sysdig conditions) |
| `cql` | `opentide-cql`, `logscale`, `crowdstrike` | `.cql` (CrowdStrike) |
| `yara` | `opentide-yara` | `.yar`, `.yara` |
| `exabeam` | `opentide-exabeam` | `.exabeam` |
| `yaral` | `opentide-yaral`, `yara-l` | `.yaral`, `.yl2` |
| `datadog` | `opentide-datadog` | `.datadog` |
| `s1ql` | `opentide-s1ql` | `.s1ql` |
| `sigma` | `opentide-sigma` | `.sigma`, and YAML with Sigma's top-level keys that is no Tide object |
| `opentide-config` | | `.opentide/configurations/**/*.toml` |

There is no `sql` language.

Inside a rule, each query is checked in the language of its platform block. A hunt takes the language of its `system`. Hunts on HarfangLab, Sysdig or Bitdefender are not checked.

<details>
<summary>Details per platform block</summary>

- A Google SecOps block's `setup`, `events`, `outcome`, `condition` and `export` are checked together as one YARA-L rule.
- HarfangLab `yara` and `sigma` blocks are checked as the single rule `deploy` assembles, under HarfangLab's dialect.
- A Bitdefender `yara.signature` uses the Bitdefender profile.
- An Elastic query follows the block's `type` and `language`. An Elastic hunt needs `language`.
- A SentinelOne hunt is a PowerQuery pipeline. Its rule queries are S1QL 2.0.

</details>

### Offline checks by platform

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
| Exabeam New-Scale SIEM | the Exabeam Query Language (each sequence's filter; `system: exabeam` hunts and `.exabeam` files) | ✅ |
| Google Security Operations | YARA-L 2.0 (the block's sections as the assembled rule; `system: google_secops` hunts; `.yaral` and `.yl2` files) | ✅ |
| HarfangLab | YARA (`yara.signature`, and the rule the decomposed form assembles) | ✅ |
| Datadog Cloud SIEM | the Datadog log search syntax (a rule's `queries`; `.datadog` files) | ✅ |

## opentide lsp start and opentide-lsp

The server also ships alone as the `opentide-lsp` binary, for editors on machines without Python. Use `opentide lsp start` when opentide is installed.

| | `opentide lsp start` | `opentide-lsp --stdio` |
|---|---|---|
| Object schemas | From your installed opentide | From the binary's version |
| Configuration files | Checked | Checked |
| `capabilities.experimental.opentide.host` | `opentide` and its version | `null` |

Get the binary from a [GitHub Release](https://github.com/opentidehq/opentide/releases) (glibc Linux and macOS, also installed by `opentide-installer.sh`), or with `cargo binstall opentide-lsp`. There is no Windows binary: install opentide instead ([Windows](../usage/installation.md#windows)). Its [command line](https://github.com/opentidehq/opentide/tree/development/crates/opentide-lsp#command-line) has `--listen`, `analyze` and `highlight`.

## For extension authors

Skip this unless you write an editor integration. JSON params and results use UTF-16 positions.

Completion triggers are `|`, space, `:`, `.`, `(`, `,`, `` ` `` and `=`. Signature help opens on `(`, `,`, `=` and `` ` ``.

### Server identity

`initialize` answers `serverInfo` `{ "name": "opentide-lsp", "version": … }`, uses `utf-16` positions and incremental sync, and adds `capabilities.experimental.opentide`. The versions here are examples.

```json illustrative
{
  "host": { "name": "opentide", "version": "1.5.2" },
  "engine": "1.5.2",
  "catalog": "models",
  "configurationChecks": true,
  "configurationSchemas": true,
  "workspaceUpdates": true
}
```

| Key | Meaning |
|-----|---------|
| `host` | `opentide` and its version, or `null` from the binary alone |
| `engine` | The language server's version |
| `catalog` | `models`: schemas built by the server |
| `configurationChecks`, `configurationSchemas` | Always `true` |
| `workspaceUpdates` | The server takes `opentide/didChangeWorkspace` |

Keys are added in minor releases and never removed.

### Diagnostics

Each diagnostic has `range`, `severity`, `code`, `message`, `source: "opentide"` and `data: { field_path, suggestion }`. `codeDescription.href` links to the lint's own page, or to the code's section of [Diagnostic codes](./diagnostics.md). Hover on a lint shows the page of [Lint rules](./lint-rules.md) as `opentide explain` prints it.

The server pushes diagnostics. A client that supports pull diagnostics is pulled from instead, including `workspace/diagnostic` for files that are not open.

<details>
<summary>Pull, symlink and size behaviour</summary>

- `textDocument/diagnostic` answers `unchanged` when `previousResultId` matches.
- The workspace pull covers unopened object files and problem shards under `.opentide/states/deployment/`.
- A shard that is fixed or deleted, and a deleted or renamed object file, gets an empty report.
- A pull the server cannot answer yet is refused once with `ServerCancelled` and `data.retriggerRequest: true`.
- When a shared dependency changes, the server asks the client to refresh diagnostics, tokens, hints and lenses.
- A workspace pull with a `partialResultToken` is sent in parts as `$/progress`.
- `initializationOptions.holdWorkspaceDiagnostics: true` delays an unchanged workspace answer until something changes. The client must watch files.
- When two open documents name one file through a symlink, the buffer whose path sorts first wins.
- A document of 4 GiB or more is refused with a `window/showMessage` error.

</details>

### Requests beyond LSP

| Method | Params | Result |
|--------|--------|--------|
| `opentide/analyze` | `{ text, language?, uri? }` | `{ diagnostics }` for a text that need not be open |
| `opentide/highlight` | `{ text, language? }` | `{ language_id, legend, tokens }` |
| `opentide/compiledKql` | `{ query, tenant?, uri? }` | `{ compiled }`, with the rule's exclusions when `uri` is given |
| `opentide/compiledExclusions` | `{ uri, platform, tenant? }` | `{ variants }`: each query the block deploys as |
| `opentide/compiledSpl` | `{ query }` | `{ compiled }`: the search as written |
| `opentide/fs/read` | `{ path }` | `{ text }`, the open buffer first |
| `opentide/catalog` | `{ root? }` or none | `{ roots }`: the indexed objects of each folder |

`language` takes the ids and aliases above. It defaults to Tide YAML for `analyze` and KQL for `highlight`. An unknown language or `opentide-config` is `InvalidParams` (`-32602`), and an unknown method is `-32601`.

The client sends `opentide/didChangeWorkspace` when a workspace it supplied changes, and receives `opentide/catalogChanged`. A client with no filesystem can pass `initializationOptions.workspace` (`objects`, `documents`, `visibility`). See the [editor notes](https://github.com/opentidehq/opentide/blob/development/docs/engine/EDITORS.md#custom-rpcs) for the shapes.

## Related

- [Troubleshooting](../usage/troubleshooting.md)
- [`opentide tui`](./tui.md)
- [`opentide validate`](./validate.md)
- [Diagnostic codes](./diagnostics.md)
