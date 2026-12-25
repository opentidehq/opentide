---
title: "Editor hosts"
description: "How an editor hosts the opentide language server: language ids, the TypeScript client, TextMate grammars, settings and the custom requests."
---

# Editor hosts

The opentide LSP owns Tide diagnostics. Disable yamlls / Red Hat YAML on `objects/**`.

### Tide diagnostics

An object's diagnostics are `opentide validate`'s findings on it (the queries check is the engine's own analysis of the same text), and `opentide lint`'s file name, metadata and `rules` findings on it (`filename_mismatch` and `metadata_recommended`, as `.opentide/configurations/lint.toml` enables them and at the level it gives them: lint's `advisory` is Information, its `info` a Hint): the same codes and severities, placed from the finding's 1-based line and code-point columns (end column exclusive) to LSP's 0-based lines and UTF-16 columns. A finding without a line is at the start of the file; one with a column and no end column, on its own line, is a point at that column; one with no column covers its line (to its end line's end when it names one). `cargo xtask lsp parity --corpus faults` (the nightly's `lsp-parity` job) compares the server's with `validate`'s and lint's on every fault kind `validate` reports.

Languages: `opentide-yaml`, `kql`, `spl`, `esql`, `eql`, `kuery` (Kibana KQL), `lucene`, `falco`, `cql` (CrowdStrike Query Language), `yara` (YARA, in .yar and .yara files), `exabeam` (Exabeam Query Language, in .exabeam files), `yaral` (YARA-L 2.0, Google Security Operations, in .yaral and .yl2 files), `datadog` (the Datadog log search syntax, Datadog Cloud SIEM, in .datadog files), `s1ql` (SentinelOne S1QL 2.0, in .s1ql files), `sigma` (Sigma rules, in .sigma files, and a YAML document the server reads as Sigma) and `opentide-config`. There is no `sql`.

Semantic tokens come from the server. TextMate grammars must be **copied from the language-server highlight zip**, never hand-authored.

The Tide grammar (`tide.tmLanguage.json`, `source.opentide-yaml`) marks the queries whose path fixes their language as embedded regions of that language's grammar (#171): `configurations.sentinel.query` and `configurations.microsoft_defender.query` are `meta.embedded.block.kql`, `configurations.splunk.query` (and the legacy `search`) `meta.embedded.block.spl`, `configurations.carbon_black_cloud.query` and `configurations.graylog.query` `meta.embedded.block.lucene`, `configurations.sysdig.condition` `meta.embedded.block.falco`, `configurations.crowdstrike.query` `meta.embedded.block.cql`, `configurations.sentinel_one.condition.single_event.query` and each `sub_queries[].query` `meta.embedded.block.s1ql`, and the section texts of `configurations.google_secops` (`setup`, `events`, `outcome`, `condition`, `export`) `meta.embedded.block.yaral`, for a block scalar (`query: |`) or a value on the key's line. Comment toggling and bracket matching inside them follow the query language. `configurations.elastic.query` is a region too, its language chosen by the block's `type` and `language` when they are written above it (#1809): `type: esql` is `meta.embedded.block.esql`, `type: eql` `meta.embedded.block.eql`, `language: kuery` (and the event types `query`, `threshold`, `new_terms`, `threat_match` with no `language`, as the server reads them) `meta.embedded.block.kuery`, and `language: lucene` `meta.embedded.block.lucene`. A query written above its `type` gets none: semantic tokens colour it. The selectors are matched at any indentation under `elastic:`, so a nested `type: esql` opens a region as well. The selector's value (`esql`, `eql`, `kuery`, `lucene`, the event types) is an enumeration member, as the server colours it; any other `language` is a plain value. The Tide grammar's scopes follow the server's tokens in every theme: its innermost scope for a key is `entity.name.tag.yaml.tide`, for a plain or quoted value `string.unquoted.plain.out.yaml.tide`, for block text `string.unquoted.block.yaml.tide` and for an enumeration member `support.constant.enum.tide` (above `variable.other.enummember.tide`), which are the scopes a YAML file has and the first an editor's `semanticTokenScopes` lists for `property`, `string` and `enumMember`. Grammar changes bump the HighlightSpec patch version, which every generated grammar carries. A query inside a list item is an embedded region too (#1919): `configurations.exabeam.sequences[].query` is `meta.embedded.block.exabeam` and `configurations.datadog.queries[].query` `meta.embedded.block.datadog`, whether the key follows the item's dash or another key of the item. An editor that maps regions to languages copies `generated/package-contributions.json` from the zip: its `embeddedLanguages` maps each region to the language id.

## Configuration TOML

`.opentide/configurations/**/*.toml` is `opentide-config`, whatever language id the editor sends. Any other `.toml` (`Cargo.toml`, `pyproject.toml`) is not read.

- **opentide checks it.** The findings are the configuration checks `opentide validate` runs (`opentide-schema`'s), placed on the keys they name. `opentide-lsp` runs them itself, on its own, in the WASI build and in the browser too (UC-2.6). Hover and completion come from the configuration schemas `opentide-schema` generates (what `opentide generate schemas` writes), which the server generates itself, in every host. See [ARCHITECTURE.md](ARCHITECTURE.md#configuration-toml).
- **The editor's TOML grammar highlights it.** The server sends no semantic tokens for `opentide-config`, and there is no opentide TOML grammar, except in the `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`: the Falco in a macro's `condition` and the items of a list are sent as semantic tokens at the bytes the file wrote them (a basic or literal string, on one line or many).
- **Keep generic TOML language servers off `.opentide/configurations/**`** (taplo, Even Better TOML, tombi), so a file is not reported twice. Give the glob its own language (`opentide-config`), as the samples do.
- **The `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`** (an organisation's Falco macros and lists) report what `opentide validate` reports of them, for the open buffer and for the closed file in a workspace pull, each at its value in `sysdig.toml`: the entries' own checks (`sysdig_falco_config`, `sysdig_falco_tenant`, `falco_definition_name`, `falco_append_condition`, `sysdig_falco_duplicate`, `falco_definition_cycle`), the Falco engine's findings on each macro's `condition` (an append's is a fragment), and `sysdig_falco_base_missing` on an append whose base is in no definition, snapshot or default. An entry's `tenants` array completes with the file's own `[[tenants]]`, and hovering a `name` says what it is and where it deploys. A `platforms/sysdig-falco.toml`, where opentide 1.3.0 kept the entries, is never read: open or closed, it gets one `sysdig_falco_file_moved` at its start.
- **The `[[macros]]` of `platforms/splunk.toml`** (an organisation's Splunk search macros, splunk-macros-1.0) report what `opentide validate` reports of them, for the open buffer and for the closed file in a workspace pull: the entries' own checks (`splunk_macro_config`, `splunk_macro_tenant`, `splunk_macro_name`, `splunk_macro_args`, `splunk_macro_duplicate`, `splunk_macro_cycle`) and `splunk_macro_definition`. In a Splunk rule's query, each backtick call is resolved and expanded per tenant (the `splunk_macro_*` rule codes), completes after a backtick, shows its expansion on hover, and goes to its entry.
- Editing one configuration file re-checks the others that are open: a status added to `deployment.toml` is one `sharing.toml` may name. `visibility.toml` still declares datasets live, and is checked like the other files.

## Helix

See `editors/helix/languages.toml`.

## Neovim

See `editors/nvim/opentide.lua`.

## Zed

See `editors/zed/opentide.json`.

## VS Code

Lives in **opentidehq/vscode-extension** (other repository, #17). EUPL-1.2, like opentide.

Language ids are the server's: `opentide-yaml`, `kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `falco`, `cql`, `yara`, `exabeam`, `yaral`, `datadog`, `s1ql`, `sigma`, `opentide-config`. Use `DOCUMENT_SELECTOR` from `@opentide/lsp-client`, which matches each language by id and by file pattern (`opentide-config` is `**/.opentide/configurations/**/*.toml`). Its patterns match `file:` URIs only. On vscode.dev and github.dev, where documents are `vscode-vfs:` and other virtual URIs, use `WEB_DOCUMENT_SELECTOR`: the same filters with no scheme ([#197](https://github.com/opentidehq/language-server/issues/197)).

Both are plain arrays, so they are vscode-languageclient's `documentSelector` as they are:

```ts
import { DOCUMENT_SELECTOR, WEB_DOCUMENT_SELECTOR } from "@opentide/lsp-client";
import * as vscode from "vscode";
import type { LanguageClientOptions } from "vscode-languageclient";

const clientOptions: LanguageClientOptions = {
  documentSelector: vscode.env.uiKind === vscode.UIKind.Web ? WEB_DOCUMENT_SELECTOR : DOCUMENT_SELECTOR,
};
```

`esql` is also the id of Elastic's own ES|QL extension. The ids are the shared vocabulary, so the opentide extension registers `esql` too, never a second id for the same language. Its TextMate grammar uses the scope `source.opentide.esql`, not Elastic's `source.esql`, so the two grammars never collide. The server's semantic tokens are authoritative for colour either way. The other three Elastic ids (`eql`, `kuery`, `lucene`) have no prior VS Code owner.

`cql` is the CrowdStrike Query Language, not Cassandra's CQL, which uses the same `.cql` extension (and, in some VS Code extensions, the `cql` id). The samples here map `.cql` to opentide's `cql`, as each other language's extension is mapped. In a workspace that holds Cassandra scripts, match opentide's `cql` by language id alone (leave out the `**/*.cql` pattern) or by a narrower glob.

`exabeam` is the Exabeam Query Language of Exabeam's New-Scale SIEM. Exabeam's guides call it "EQL"; the id is `exabeam` so it is never taken for Elastic's `eql`.

`datadog` is the Datadog log search syntax (Datadog Cloud SIEM detection-rule queries; [DATADOG.md](DATADOG.md)). A `.datadog` file is a search. The language has no comment syntax.

`s1ql` is SentinelOne's S1QL 2.0, the language of a STAR rule body ([S1QL.md](S1QL.md)). A `.s1ql` file is a rule body. A hunt's PowerQuery, in a Tide object, is `s1ql` under its `search` profile: the server highlights, checks and completes it, and the TextMate grammar leaves it YAML, as it does every hunt. Comments are `//`.

`sigma` is Sigma, the detection rule format ([SIGMA.md](SIGMA.md)). A `.sigma` file is Sigma under the standard dialect. `.yml` and `.yaml` are Tide's, so no file pattern claims them; the server reads a YAML document as Sigma when it is no Tide object (no `metadata.schema`, not under `objects/`, not sent as `opentide-yaml`) and has a top-level `detection` and `logsource`, or `correlation`, or `filter`. An editor that sends such a document as `yaml` is served; one that sends `sigma` is served for any file. Helix, Neovim and Zed map `*.sigma` to `sigma`.

TextMate scopes ([#195](https://github.com/opentidehq/language-server/issues/195)): `highlights/generated/esql.tmLanguage.json` is `source.opentide.esql`. VS Code keeps one grammar per scope, so a second `source.esql` would replace Elastic's grammar or be replaced by it. `highlights/generated/cql.tmLanguage.json` is `source.opentide.cql` for the same reason: Cassandra CQL extensions already contribute `source.cql`, so CrowdStrike's CQL starts in the opentide namespace, and `yara.tmLanguage.json` is `source.opentide.yara` because the YARA extensions contribute `source.yara`. The other grammars keep `source.<id>` (`source.kql`, `source.spl`, `source.eql`, `source.kuery`, `source.lucene`, `source.falco`, `source.exabeam`, and `source.yaral`, which yara-l-1.0 names so it differs from Google's own `source.yara-l`) and Tide objects `source.opentide-yaml`. No published extension we know of contributes those scopes. Renaming them would break every editor that already includes them, for no collision. A grammar moves to `source.opentide.<id>` when one is found to collide, as ES|QL did, in the same change as its CHANGELOG entry. The scope is not a HighlightSpec capture: renaming it leaves `highlights/spec.toml` at its version, and every capture keeps its TextMate scope. `opentide_highlight::tm_scope_name` gives each grammar's scope.

## WASI hosts

Each release carries the language server as a WASI module, `opentide-lsp-wasm32-wasip1.wasm`. Under wasmtime, compile it once when you install it and start the compiled file:

```bash
wasmtime compile opentide-lsp-wasm32-wasip1.wasm -o opentide-lsp.cwasm
wasmtime run --allow-precompiled --dir / -S inherit-env opentide-lsp.cwasm --stdio
```

A start from the compiled file maps it into memory. `wasmtime run` on the `.wasm` finds the compiled module in wasmtime's own cache, but hashes the module and decompresses the cached copy on every start: first diagnostics took 191 ms that way and 55 ms from the compiled file ([the measurements](../internal/perf-wasi-cold-start-2026-11-22.md#the-models-schemas-are-data-not-code-4263)).

- Compile again after you update the module or wasmtime: wasmtime refuses a file that another version compiled.
- `--allow-precompiled` runs the file as native code without checking it, so use it only on a file you compiled yourself.

A Node host compiles the module once per process with `WebAssembly.compile` and starts each server from it.

## Structure providers

`initialize` advertises these providers. The behavior below is
`crates/opentide-lsp/src/handlers.rs`; which parts a client gets follows its
capabilities ([.agents/skills/lsp-host](../../.agents/skills/lsp-host/SKILL.md#dispatch-and-capabilities)).

| Method | Behavior |
| --- | --- |
| `textDocument/documentSymbol` | Tide YAML: a tree. The object (kind Class, `5`, named by `name`, `detail` = `metadata.uuid`) holds each top-level section (Namespace, `3`); `configurations` holds each platform block (Object, `19`), and a platform block or `response` holds each query (String, `15`, `detail` = its language). Raw query files list the engine's symbols. |
| `workspace/symbol` | Indexed Tide objects of every root whose name, UUID, or schema family (`rule`, `objective`, `threat`) contains the query, ignoring case. Kind Class (`5`), `containerName` = the family. Range is the first occurrence of the name in the file. |
| `textDocument/documentHighlight` | Every occurrence of the UUID under the cursor in that file (kind Text, `1`). Empty when the cursor is not on a UUID. |
| `textDocument/inlayHint` | Tide YAML only. After each UUID that matches an indexed object, a label part `{family} {name}` (kind Type, `1`) whose `location` is the object's UUID in its file: Ctrl-click opens it. The document's own `metadata.uuid` is skipped. Only hints on the requested lines are returned. |
| `textDocument/documentLink` | Tide YAML only. Each ATT&CK technique (`T1059`, `T1059.001`) or tactic (`TA0002`) id links to its attack.mitre.org page; each UUID of another indexed object links to that object's file. |
| `textDocument/codeLens` | Tide YAML only. On the object's `metadata.uuid`: `N rules use this objective` (counted by family, from the index), or `No object uses this objective` for an objective or threat nothing references. The command is `opentide.showReferences` with `[uri, position, locations]`; a client registers that command to show the locations (VS Code: `editor.action.showReferences` after converting the arguments). |
| `textDocument/foldingRange` | For each line followed by more-indented lines, one `region` from that line to the last of them. Only spaces count as indent, and blank lines are skipped. A region from the first line to the last line is omitted. |
| `textDocument/selectionRange` | Inner range is the whole cursor line. Parent runs from the nearest earlier less-indented line through the last more-indented line after it. |
| `textDocument/codeAction` | `quickfix` actions (below) for the diagnostics the client sends in `context.diagnostics`, read back from their `data`, or for those on the requested lines when it sends none; each names its diagnostic and is `isPreferred`. `source.fixAll.opentide`, only when `context.only` asks for it (`source`, `source.fixAll`): every suggestion of the document as one edit. |
| `textDocument/diagnostic` | Pull diagnostics (`interFileDependencies: true`, `workspaceDiagnostics: true`), for a client that pulls; a report repeated with its `previousResultId` is `unchanged`. A pull for a document not yet opened is answered from the file on disk and followed by a `workspace/diagnostic/refresh` when it opens; one the server cannot answer is `ServerCancelled` with `retriggerRequest`, once for a document (the second pull is answered, empty, since a client retries at once). |
| `workspace/diagnostic` | Every object file of every root that no editor has open, with its `duplicate_id`, `invalid_ref` and the rest. With a `partialResultToken`, a large workspace is sent in parts (`$/progress`, 500 files or more each but the last) as its files are ready, and the answer is then `{ "items": [] }`: the parts are the whole result, and the last report of a file wins. A client that also sets `initializationOptions.holdWorkspaceDiagnostics: true` and watches files is not answered while there is nothing new: the server looks again every two seconds and answers once a report changed, or, with no items, when the client closes a document, pulls again or shuts down. Set it only in a client that keeps one workspace pull open, as `vscode-languageclient` does; one that waits for the answer before it goes on would wait for the next edit. |

Diagnostics carry `range`, `severity` (error 1, warning 2, information 3,
hint 4), `code`, `message`, `source: "opentide"` and
`data: { field_path, suggestion, undeclared? }` (`undeclared: { platform, name }`, the dataset the `[[logsources]]` quick fix declares), pushed or pulled. A client that reads them also gets
`codeDescription.href` (`https://opentide.org/docs/cli/lint-rules/<code>/` for a lint,
`https://opentide.org/docs/cli/diagnostics/#<code>` for another code),
the `Deprecated` tag on deprecation codes, the other file of a `duplicate_id`
in `relatedInformation`, and the document `version` on a published set.

`capabilities.experimental.opentide` says who runs the server:
`{ host: { name, version } | null, engine, catalog: "models" | "host", configurationChecks, configurationSchemas, workspaceUpdates }`. `catalog` is
`models` when the Tide field catalogs hover, completion and highlighting read
come from opentide's models, for each root's configuration (#926), and `host` when the host supplied them; servers before #926 said
`workspace` or `bundled`. `configurationSchemas` is always `true` since #926.
`workspaceUpdates` is `true` when the server takes `opentide/didChangeWorkspace`
(the release after 0.10.0 on); a client of an older server restarts it to give it a new
workspace. `opentide lsp start` sets the
host to `opentide`; the binary alone has none. `opentide-lsp --version --json`
prints the same object without starting a session, so an extension can check
a binary before it uses it. The object is stable for clients: a key is added in
a minor release and never removed.

Code actions:

- **Apply a suggestion.** A diagnostic with a `suggestion` gets `Apply suggestion: {suggestion}`. The edit replaces the diagnostic's range with the suggestion string, except for `kql_unknown_operator` and `spl_unknown_command`, whose range is the whole pipe stage: there it replaces only the word the stage starts with, so the stage's arguments stay ([#887](https://github.com/opentidehq/opentide/issues/887)). `source.fixAll.opentide` makes the same edits.
- **Declare a dataset.** When the document has a workspace root, `kql_table_not_declared`, `kql_table_misspelt`, a `kql_unknown_table` whose message names `visibility.toml` (the Sentinel warning, and the Defender error once the workspace declares Defender tables), `spl_dataset_not_declared` and `elastic_dataset_not_declared` get `Add a [[logsources]] entry declaring '{name}' to visibility.toml`. The edit appends a new log source (`name` = the table, sourcetype or index pattern, an empty `description` to fill in, and `system`) to the root's `.opentide/configurations/visibility.toml`, never edits an existing one, and creates the file when it is missing, for a client that can create files (`workspaceEdit.documentChanges` and `resourceOperations: ["create"]`); other clients get no action while the file is missing. The server reads that file live: [kql/columns.md](kql/columns.md).

Suggestions the KQL, SPL, YARA-L, Exabeam and Tide engines attach (and the command line's "did you mean" for the values a command checks; a mistyped command or option is clap's). Every one is chosen by the rule all engines share, `opentide_core::suggest` (#790): the same name once case, whitespace, `-` and `_` are ignored wins; otherwise the fewest edits (strsim's optimal string alignment distance, a swapped pair one edit), at most a third of the name's length and of the words that hold the part that differs (so two letters cut from or changed side by side in a long name are found: `SecurityEve` suggests `SecurityEvent`); ties go to the name whose start matches best (Jaro-Winkler), then to the first in sort order. "The shared rule" below is that rule; a check that reports only near misses keeps its own threshold for whether it reports at all, and the shared rule chooses among the names within it:

| Code | Range | Suggestion |
| --- | --- | --- |
| `kql_unknown_operator` | the pipe stage: the operator and its arguments (the quick fix replaces the operator alone, [#887](https://github.com/opentidehq/opentide/issues/887)) | the catalog operator of the same name in another case (`WHERE` → `where`, `Project-Away` → `project-away` as a whole word: KQL is case-sensitive, [#3405](https://github.com/opentidehq/opentide/issues/3405)), else a catalog operator, by the shared rule |
| `kql_unknown_function` (scalar) | the function name | the catalog function, aggregation or typed-literal type of the same name in another case (`ToLower` → `tolower`, `DATETIME` → `datetime`), else a non-deprecated catalog function within Levenshtein distance 1–2, chosen by the shared rule. No diagnostic when nothing is that close, or when the workspace declares the name |
| `kql_unknown_function` (evaluate plugin) | the plugin name | the catalog plugin of the same name in another case (`BAG_UNPACK` → `bag_unpack`), else a catalog plugin, by the shared rule |
| `kql_deprecated_function`, `kql_deprecated_operator` | the function name, the operator | the replacement the catalog names |
| `kql_unknown_table` | the table reference | a declared table written as a bare identifier (`[A-Za-z_][A-Za-z0-9_]*`), else a catalog table written as one, by the shared rule. Without declarations, only names that start with an ASCII uppercase letter are reported (a lower-case name may be a workspace function); a catalog table in another case is `kql_table_misspelt` whatever the first letter |
| `kql_table_misspelt` | the table reference | the nearest declared table (a bare identifier), else the nearest catalog table, by the length bound of the typed name (one edit up to seven characters, two beyond; case, `_`, `-` and spaces ignored). A catalog table or ASIM parser in another case (`securityevent`, `_im_networksession`) is always this error, with its exact name; any other near miss is an error once the workspace declares `sentinel` log sources, a warning before that. The *Declare a dataset* action is offered too |
| `kql_table_not_declared` | the table reference | none: the table is a real one, and the fix is the *Declare a dataset* action |
| `kql_unknown_column` | the column | column of the source within Levenshtein distance 2 (ignoring case) and less than half the name's length, chosen by the shared rule ([kql/columns.md](kql/columns.md)) |
| `kql_unknown_value` | the string literal (the quick fix replaces it whole) | the quoted ASIM value of the column within the shared rule's bound (`"Sucess"` → `"Success"`, `"success"` → `"Success"`); none when no value is near ([kql/columns.md](kql/columns.md)) |
| `kql_asim_parameter` (unknown name) | the argument's name | the parameter of the parser by the shared rule (`StartTime` → `starttime`); a name near none is not reported. No suggestion for a literal of the wrong type or an argument past the last parameter |
| `spl_unknown_command` | the pipe stage: the command and its arguments (the quick fix replaces the command alone, [#887](https://github.com/opentidehq/opentide/issues/887)) | catalog command. The finding is an error when the name is one typo from a command (one edit, or one or two swapped neighbours), and then suggests the best of those commands by the shared rule's order (`tsast` suggests `stats`); a warning otherwise, with a command by the shared rule |
| `spl_unknown_function` | the function name | the function it is a typo of (`lenn` → `len`); none when it is no typo, or an aggregate of `stats` |
| `spl_search_operator` | the operator | `=`, `!=`, `>=` or `<=` ([spl/search-syntax.md](spl/search-syntax.md)) |
| `spl_command_without_pipe` | the command word | `\| {command}` |
| `spl_unknown_datamodel`, `spl_unknown_datamodel_field` | the data model reference, or the field of a tag-scoped base search | the corrected name ([spl/cim-fields.md](spl/cim-fields.md)) |
| `spl_datamodel_value` | the value (a hint) | the listed value it is a near miss of, none for a narrow enumeration ([spl/cim-fields.md](spl/cim-fields.md)) |
| A `validate` finding whose fix is one edit (`vocab_unknown`, `invalid_ref`, the other value typos) | the value | the replacement `validate --fix` would write ([OBJECTS.md](OBJECTS.md)) |
| `filename_mismatch` (lint's, #926) | the start of the file | a file name: the quick fix renames the file (`RenameFile`, for a client with `workspaceEdit.documentChanges` and `resourceOperations: ["rename"]`) beside it, only for a `file:` document and when no other file, open document or supplied document has that name (the same file under another case is renamed), and is never a text edit nor part of `source.fixAll.opentide` |

A reference finding (`invalid_ref` on `detection_model`, on each
`objective.threats` entry and on a `threat.chaining` `vector`) is on the UUID
value, so applying its edit replaces the value and the YAML stays valid
([#215](https://github.com/opentidehq/language-server/issues/215)); a value
the text does not spell out after its key (an alias, whose UUID is at its anchor) keeps the key's range. On other Tide
keys the range is the key, so applying the edit overwrites the key text. On query tokens the range is the bad name, so the edit replaces that
name. The Elastic engines attach suggestions too ([LANGUAGE.md](LANGUAGE.md)).

## Custom RPCs

Requests beyond LSP, for clients that know them (`crates/opentide-lsp/src/handlers.rs`, `mod custom`). Params and results are JSON objects, and positions are UTF-16, as everywhere. Params that do not deserialize are `InvalidParams` (-32602); a method the server does not know is `MethodNotFound` (-32601). `language` takes a language id or one of its aliases (`kusto` for `kql`, `kibana-kql` for `kuery`, `yaml` and `tide` for `opentide-yaml`, `opentide-<id>` for each), as `LanguageId::parse` reads them.

| Method | Params | Result |
| --- | --- | --- |
| `opentide/analyze` | `{ text, language?, uri? }` | `{ diagnostics }`, in the engine's own shape: `{ code, message, severity, range, suggestion? }`, `severity` a word (`error`, `warning`, `information`, `hint`). The text need not be open. Without `language` it is Tide YAML; a `language` that is no id or alias, or `opentide-config` (a configuration file is checked as the file the editor opens), is `InvalidParams`. `uri` picks the root whose workspace (`visibility.toml`, the index) the analysis reads; without it the text is analysed as `memory`, outside every root. A Tide text outside every root and `objects/` folder gets `validate`'s findings too, checked on its own with what the host supplied; an open document's text gets its published ones |
| `opentide/highlight` | `{ text, language? }` | `{ language_id, legend, tokens }`: each token's `capture` (a HighlightSpec capture), `range`, `span` (bytes) and `token_type` (an index into `legend`). Without `language` it is KQL; a `language` that is no id or alias, or `opentide-config`, is `InvalidParams` |
| `opentide/compiledKql` | `{ query, tenant?, uri? }` | `{ compiled }`: the KQL Sentinel runs for the query on `tenant`: the query as written, or, with the `uri` of a rule, with the exclusions of its Sentinel block that apply to `tenant` today (an empty `query` is the block's) |
| `opentide/compiledExclusions` | `{ uri, platform, tenant? }` | `{ variants: [{ tenants, exclusions: [{ name, source, status, expires }], compiled }] }`: the queries the rule's `platform` block is deployed as today, one for each distinct set of applicable [exclusions](#exclusions), with the tenants that take it (none when the platform has no tenant configured). `source` is `rule` or `workspace`; `status` is `applied`, as an entry that does not apply is in no variant; `expires` is `null` without one. With `tenant`, only its variant. `variants` is empty for a document that is no rule of a workspace, a platform that compiles no exclusions (one that is not a platform that compiles exclusions, the registry's `exclusions`) and a block with no query |
| `opentide/compiledSpl` | `{ query }` | `{ compiled }`: the search Splunk runs, the authored text (an implicit leading `\| search` is not a rewrite) |
| `opentide/fs/read` | `{ path }` | `{ text }`: the file as the server sees it: the open buffer, else the copy the server indexed or the host supplied; `""` when there is none. `path` is absolute, or relative to a workspace folder (each folder is tried in order; `./` parts are dropped) |
| `opentide/didChangeWorkspace` (notification) | `{ documents?, objects?, removed?, visibility? }` | None. The workspace a host supplied on `initialize` changed (below): `documents` and `objects` as on `initialize`, added or replacing what has their URI; `removed`, the URIs of files that are gone (`opentide-object:<uuid>` for an object supplied with no `uri`); `visibility`, the new text of `visibility.toml`, or `null` when it is gone (absent: unchanged). The index is rebuilt, open documents are checked again (or the client asked to pull), and a catalog the client got that changed gets `opentide/catalogChanged`. Params that are not an object are logged and ignored |

Debug builds also answer `opentide/__panic`, `opentide/__hold`, `opentide/__sleep` and `opentide/__stats`, for the server's own tests, and with `OPENTIDE_LSP_HOLD_CATALOGS` set to a path they generate no field catalog before that path exists, so a test decides when the catalogs arrive. Release builds do not have them.

### Exclusions

The editor checks what deploy sends. The findings on a rule are `opentide validate`'s: for each block of a platform that compiles exclusions (the registry's `exclusions`) the tenants are grouped by their set of applicable [exclusions](../usage/concepts/exclusions.md) on today's UTC date, each set is compiled once with deploy's compiler and checked by that platform's language check, and a fault only a compiled query has is `exclusion_query` on the entry that causes it (`match` or `raw`), naming the tenants; for an entry of `exclusions.toml` it is on the block's `query`, with related information at the entry. An open `exclusions.toml` shows what `validate` reports on it against the rules, and the queries its entries break, on the entry, linked to the rule. `exclusion_expired` is tagged `Unnecessary`. An edit of `exclusions.toml`, a platform file or a rule, in the editor or reported by a watcher, checks the open files again.

Code lenses: `3 exclusions · 2 variants` over a block's query runs the client command `opentide.showCompiledExclusions` with the arguments `[uri, platform]` (a client shows what `opentide/compiledExclusions` answers for them); each entry of `exclusions.toml` has one saying how many rules and tenants it reaches, with no command.

### `opentide/catalog`

The workspace index, for catalogue, graph and search views that follow unsaved edits, on the web too ([#198](https://github.com/opentidehq/language-server/issues/198)). Params `{ root? }`: a root's URI, as the catalog reports it, or every root without it (params `{}`, `null` or none). A root on disk is its `file:` URI; a workspace folder of another scheme (`vscode-vfs://github/org/repo` on vscode.dev and github.dev) is the folder's own URI, as are its objects'. A `root` the server does not have gives `{ roots: [] }`.

```jsonc
{
  "roots": [{
    "root": "file:///w",                 // null when there is no root: the documents outside every root
    "objects": [{
      "uuid": "00000000-0000-4000-8003-000000000001",
      "object_type": "rule",             // the schema family
      "schema": "rule::1.0",             // metadata.schema as written
      "name": "Sentinel KQL Rule",
      "uri": "file:///w/objects/rules/rule.yaml",
      "range": { "start": { "line": 0, "character": 6 }, "end": { "line": 0, "character": 23 } },
      "refs": [{
        "uuid": "00000000-0000-4000-8002-000000000001",
        "field_path": "detection_model",  // keys and list indexes joined with "."
        "range": { "start": { "line": 16, "character": 17 }, "end": { "line": 16, "character": 53 } }
      }]
    }]
  }]
}
```

- **Objects** are the ones the other requests see: each object file of the root, an open document in place of its file, and the objects a host supplied on `initialize` (`initializationOptions.workspace`; one known by its metadata alone has the `uri` the host gave, else `opentide-object:<uuid>`, and no refs). They are sorted by path, then UUID. Each file is read from the parse the root's workspace made of it for `validate` (#926), not parsed a second time; a file the workspace does not read is parsed with the same parser.
- **`range`** is the `name` value's (the key's when the value is not on its line; the file's start without a `name`). Positions are UTF-16, as everywhere.
- **`refs`** are the values the reference fields of the body hold, other than the object's own `metadata.uuid` and empty ones, in document order: a rule's `detection_model`, an objective's `objective.threats.<i>` and `objective.signals.<i>.parent`, and a threat's `threat.chaining.<i>.vector`. A signal's own UUID is listed too (`objective.signals.0.uuid`): signals live inside their objective and are not objects here, so this is where a client finds them, and a rule's `detection_model` naming a signal is a ref to one of those. Other UUID-valued fields identify something that is not an object and are not refs: `metadata.organisation.uuid`, a platform's ids (`configurations.sentinel.template.uuid`). Any other ref whose `uuid` no object of the root carries dangles (the object's diagnostics say `invalid_ref` where the check applies). A value that is not a UUID (a typo, `TODO`) is such a ref too, with that value as its `uuid`, as `invalid_ref` reports it. Ranges are those of the indexed text: the open buffer, else the file.
- The references are kept in the index, found once per text; `textDocument/references` and the reference lens read them too.

### `opentide/catalogChanged`

A notification, `{ root }` (the same `root` as above), sent at the end of a batch, once the client has asked for a catalog:

- for a root whose catalog the client got and whose index changed: an object file created, saved with other contents, or deleted, or a folder of objects under `objects/` deleted, created or moved (reported by the client's file watcher, which reports a deleted folder as one event for the folder; without one, the server notices on the next request that reads the workspace), or an open object's UUID, name, schema or references edited. An edit that changes only ranges or prose sends none;
- for a root the client got that is gone: a workspace folder removed (`workspace/didChangeWorkspaceFolders`), or `root: null` once the documents outside every root have a root;
- for a root that appeared, once the client has asked for every root (`{}`): a folder added, or the `.opentide/` or `objects/` ancestor of a document opened outside every folder. That root is followed from then on.

The client asks for `opentide/catalog` again.

## TypeScript client

`@opentide/lsp-client` reaches the engine three ways. Each answers `highlight()`, `legend()` and, where the transport has an analyzer, `analyze()`. A transport that cannot answer rejects; it never returns an empty result in place of one.

| Transport | Runs | `analyze` |
| --- | --- | --- |
| `stdio` | `opentide-lsp --stdio` (`command`, default `opentide-lsp` on `PATH`), started once, over JSON-RPC | yes |
| `worker` | the language server in a Web Worker you pass as `worker` (`serveLanguageServer` from `@opentide/lsp-worker`), over JSON-RPC; or, given a `module` instead, `highlight()` in this thread | yes with `worker`; no with `module` |
| `wasi` | the `wasm32-wasip1` CLI you pass as `wasi`, under `node:wasi`, once per call | yes |

```ts
import { createOpentideClient } from "@opentide/lsp-client";

const client = createOpentideClient({ transport: "stdio" });
const { diagnostics } = await client.analyze("kql", "SecurityEvent | take 1");
await client.dispose();
```

In a browser, run the language server itself in a Web Worker. `serveLanguageServer` answers one JSON-RPC message per `postMessage`, the messages any LSP client sends without `Content-Length` headers, so `@codemirror/lsp-client` talks to it through a `Transport` that posts and receives them, and `createOpentideClient` through its `worker` option:

```ts
// worker.ts
import * as glue from "./opentide_wasm.js"; // wasm-bindgen --target web
import { loadLanguageServer, serveLanguageServer } from "@opentide/lsp-worker";

serveLanguageServer(self, loadLanguageServer(glue, new URL("./opentide_wasm_bg.wasm", import.meta.url)));

// the page
const worker = new Worker(new URL("./worker.ts", import.meta.url), { type: "module" });
const client = createOpentideClient({ transport: "worker", worker });
const { diagnostics } = await client.analyze("kql", "SecurityEvent | take 1");
```

The browser has no filesystem to index, so pass the workspace on `initialize`: `workspace: { objects: [{ uuid, schema, name }], documents: [{ uri, text }], visibility }` (`initializationOptions.workspace` for any other client). Without it, a rule's `detection_model` is an `invalid_ref`. A document the client opens is that object, not a second one with its UUID, and a root's own files win over what is supplied. A supplied document under a workspace folder belongs to that folder's root alone, as a file on disk would, so a reference from one folder to another's object is an `invalid_ref`, as the CLI reports it; an object supplied with no `uri`, or one outside every folder, is every root's. A root's `.opentide/configurations/visibility.toml` among the documents declares that root's datasets; `visibility` declares them for a root that has none. The documents are the files `validate` reads in the browser: a root's objects and its `.opentide/configurations/*.toml`, which the server checks natively too; an object known by its metadata alone stands in as a file of its family's folder. When those files change, send `opentide/didChangeWorkspace` with what changed ([Custom RPCs](#custom-rpcs)), `client.updateWorkspace(change)` with `createOpentideClient`: the server has no file watcher to read, since it has no files.

To highlight in the same thread instead, load the module with `loadHighlightModule` and hand it over as `module`:

```ts
import { loadHighlightModule } from "@opentide/lsp-worker";

const module = await loadHighlightModule("/opentide/opentide_wasm.js"); // wasm-bindgen --target web
const client = createOpentideClient({ transport: "worker", module });
```
