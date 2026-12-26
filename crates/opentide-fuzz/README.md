# opentide-fuzz

The fuzz targets of opentide, as functions, and the replay that runs them on every pull request
(epic [#2759](https://github.com/opentidehq/opentide/issues/2759)). Stable Rust, no sanitizer, nothing
shipped.

A **target** is a name, a format and a function:

```rust
pub struct Target {
    pub name: &'static str,
    pub format: u32,
    pub run: fn(&mut arbitrary::Unstructured<'_>) -> arbitrary::Result<()>,
}
```

`run` reads what it needs from the bytes and runs the code under test. **A panic is the failure.**
An `Err` (the bytes were too short or malformed for what the target wants) is not. `opentide_fuzz::all()`
lists the targets and `opentide_fuzz::find(name)` finds one. Two drivers run the same function:
nextest (below) and the engine of #2761 (`cargo xtask fuzz`).

## The targets

| Area | Targets | What each does with its input |
|------|---------|-------------------------------|
| `lang` | `kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `falco`, `cql`, `datadog`, `s1ql`, `exabeam`, `yara`, `yaral`, `sigma` | `s1ql` has no generator yet: it reads the setting and the text (format 2). For `kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `datadog`, `falco`, `cql`, `exabeam`, `yara` and `yaral`, a mode byte first (a multiple of four, or none: the rest is text; any other: a query drawn from the bytes after the setting, `generate::query`). Three setting bytes (the platform, which picks the dialect; the profile; the ES\|QL stack), then the input's text (up to its first invalid UTF-8 byte, and to its first whole lines within 256 KiB, `lang::MAX_TEXT`: Datadog's 789 KB published rules ran past the 2 s timeout once on a slow instrumented runner, #3087). Every request after the analysis parses the whole text again, so a text over 64 KiB (for YARA, over 6 KiB: `lang::EXTRA_MAX_INPUT_YARA`, a 12 KB hex rule ran past the timeout once, #4058) is asked four offsets and 32 sampled lines, no session and no rewrites. It goes through `analyze()` and, under the drawn setting, the engine; then hover, completion and signature help at twelve offsets drawn from the text and its token edges, semantic tokens (checked against the highlight tokens), `compiled_kql` and `compiled_spl` (re-parse), and for YARA `format` (idempotent, re-parses), `rename`, `references`, `definition` and `folding`. A query that parses is also rewritten (`src/targets/lang/metamorphic.rs`: comments, among them ones that hold quotes and brackets, `\r\n` and `\r` line ends, blanks doubled, a renamed `let`, parentheses), as its language allows, and must keep its findings, each at its place; a failure's code is the rewrite and the finding, `crlf/kql_unknown_column`. No parse may take a repair (`opentide_parse::repairs`). `kuery`'s analysis is also tied to the text and to the parse (`src/targets/lang/kuery.rs`, #3024): a text with a letter has tokens, a text the parse rejects (`opentide_kuery::parse_tree`) has a `KQL syntax error` diagnostic and the reverse, and a whitespace or a missing-piece message is true of the text beside its range, so a gutted `analyze`, `parse_tree` or `cut` fails the replay. `yara`'s draws are held to what the generator knows of them (`src/targets/lang/clean.rs`, #3602): a file with no flaw has no error under the platform it was drawn for (but Bitdefender's ASCII check on a file drawn to have a character outside it, and a profile's refusal of the YARA-X-only `with` one file in thirty of a profile is drawn to slip in), a flawed one has an error of its flaw; and its editing requests are tied together (`src/targets/lang/findings/yara.rs`): a rename edits exactly the places `references` names, past their sigils, and a name `definition` resolves has a hover that names it; and to what `yara-x-parser`'s tree says: a module member the catalogue has hovers as itself, completion after a string's `$` offers it, a string alone on its line has that line as its symbol's detail, a text string with two different letters side by side is never slow, no finding about a condition cuts a pair of its parentheses, and no syntax error is placed past the last token. `cql`'s draws are held to what its generator keeps out (`src/targets/lang/clean.rs`, #3603): no syntax error, no unknown function but its flaw's, and no error but the parameter checks' it does not model; a flaw has its error. And its findings (`src/targets/lang/findings/cql.rs`): an unknown-event warning never names a catalog event or a pattern and suggests only an event, and a name the lexer reads as a function's is highlighted as a function. Datadog's findings are tied to the text they cover (`src/targets/lang/findings/`, #3604): no finding but a syntax error starts or ends on whitespace, and a lower-case operator warning covers `and`, `or` or `not` spelled other than upper case, the word its message names. Lucene's and Exabeam's hover, at the ends of the text and of each token, answers in one of its forms, about an operator, keyword, function or value the text has. Exabeam's lexer cuts a run of letters only where a keyword ends and leaves no piece going on past a keyword it starts with, and in the tree of a text that parses no token is empty and each clause starts with the keyword its kind names, and its checker says a search is in the advanced form exactly where a rule is refused for it. Falco's fields are its `property` tokens, an `and` or `or` of its AST has two operands or more, and its list expansion, under a block list of one bare word, one whose item holds spaces and two that name each other, is the parse of the expanded text. YARA-L's string escape finding covers a `\` and the one character after it that no double-quoted string escapes (`\\`, `\"`, `\n`, `\r`, `\t`), the two its message names. ES\|QL's (`findings/esql.rs`): a hover names a word of the query (a function by its name or the alias written) and answers about a function only at a call; commands are offered after a new `\|`; no suggestion is empty, and a command or function one edit from a known one gets one; a pattern finding is about the string after `LIKE` or `RLIKE`, and a `LIKE` escape Elasticsearch refuses is one; `FROM i \| WHERE ...` is told it lacks `METADATA _id`; `LIKE` on a field ECS maps as no string is a mismatch; `output_columns` of a `KEEP` and of `ROW ... \| ENRICH ... WITH` are the names as written, a name defined again last; and a run of more than 300 `(` is said to nest that deep. Each holds only where the text parses and names no unknown command when the engine answers only such text. An ES\|QL draw with no flaw and no command the catalogue lacks parses (`clean.rs`). The query inside `KQL("…")` and `QSTR("…")` (`findings/embedded.rs`) has in the string what its own engine says of it alone: the same findings on the bytes that write what they cover, the same suggestions read back from the string, and the same hover and completions at each place asked. S1QL's OCSF hints (`findings/s1ql.rs`): a value finding covers one literal, which hover does not call a value of the attribute, and with a finding's suggestion applied, in a text with no error and for the first few findings, it is gone and hover knows the value or the path (a path under the root the author wrote). An S1QL text, as a rule body and as a hunt, and a Sigma file, of 16 KiB at most, whose tree has no syntax error conforms to its `.ungram`, and each accessor of the typed AST returns what the grammar declares (`findings/shape.rs`). KQL's (`findings/kql.rs`): a tree with no syntax error conforms to `kql.ungram` and has the same ranges found from a node's ends or by walking its tokens; and on plain shapes that parse, a name of more than two characters (Kusto's bound for a near miss of one edit) one edit from a column of the table's schema (and not one) is an unknown column, as is a real column less a letter, a name a `datatable` does not declare (and one it declares is not), one after `distinct A`, and one after `summarize X = f(...) by K` that is neither `X` nor `K`, `f` an aggregate of one column (not `arg_max`, `take_any` or `percentiles`); a `where` that reads a column the operator before it makes is not told to come first; a `join` on a `let` that ends in `summarize` is not told to project first; `arg_max(A, *) by K` copies no `K1` the table lacks; a string operator after a `:` term and `union A B` with no comma are syntax errors; and `project N` and `project ['N']` say the same. SPL's (`findings/spl.rs`): an empty-stage, leading-`NOT` or wildcard finding covers its `\|`, `NOT` or `*`; in a text that parses a trailing `\|` is told it is an empty stage, a top-level `join` or `append` that it truncates, and a base search that starts with `NOT` or with a leading wildcard nothing narrows is told so; no CIM field finding covers the name an `as` gives; hover names something in bold and a command's signature help carries its hover's description; in a last stage of a command that takes names its quote ends a word; `==1` is no syntax error; `mvexpand x`, `x` a field name, reads as `mvexpand(x)` and `rename dst=` as `rename dst`; in a text that parses, the calls among an unknown command's arguments, and the `where` of `tstats` and `inputlookup`, highlight as after `search`; and with one sourcetype declared, each other one a plain base search reads (not under a `NOT`) is told it is not declared. An SPL draw with no flaw parses (`clean.rs`). The requests of the language server host that are not the analysis crate's (`documentHighlight`, `selectionRange`, `documentSymbol`, `prepareRename`, `codeAction`, `completionItem/resolve`, `inlayHint`, `codeLens`, `documentLink`) are driven by the `session` target of #2777, which sends every request the server advertises. `tide` takes no setting. `sigma` is a raw target (no mode byte, no generator yet: its seeds are the structure, `seeds/sigma/`): the setting's platform byte picks the dialect (`harfanglab` or the standard one), and the text, a Sigma file, goes through the same requests and the tree's and lexer's tiling checks (`debug_roundtrip`, `debug_lex`). |
| `lang` | `query_at` | Four bytes (language, platform, position, stack), then a query: `analyze_query_at`, `validate_position` and `StackTarget::parse`; a rule with no platform is refused alone; an ES\|QL stack that does not parse checks every stack; at the rule position the findings have the codes of the same query in its platform's rule block, for the 14 pairs of platform and language that have a block holding one query (sentinel and defender KQL, splunk, crowdstrike, carbon black, graylog and elastic Lucene, elastic ES\|QL, EQL and Kibana KQL, datadog, exabeam, sysdig Falco, bitdefender YARA), not for YARA-L or HarfangLab's YARA, with the codes a block raises from its other fields left out (`BLOCK_ONLY`); the work counters hold it like a language target's |
| `lower` | `lower` | `opentide_lower` for all 14 languages of `LANGUAGES` (#5113), one target: the first byte picks the language, then a mode byte (a multiple of four: text; else a query the language's generator draws, where it has one), where the query runs (platform, rule or search) and the choices beside it (Elastic indices and fields, Splunk's time zone and more), then the text, whose parts after a `\0` are the definitions a query can name (CQL saved searches, Falco macros, lists and exceptions, Splunk macros, other Sigma files, EQL and Kibana KQL indices, KQL columns read). No panic; no stack exhaustion, on the 1 MB stack the crate's tests use; a module within `module_bound` of the text; no query given up on (`gave_up`); the module reads back as itself (`opentide_mir::read` of `write`); and the same module twice. One target and not one a language: fourteen would add some seven shards a night. Its corpus seeds are every language's (`lower::corpora`), and a unit test holds each language to a minimum of them that lower |
| `tide` | `tide` | The same, for a Tide YAML file (raw bytes, or an object from the generators), and its index, outline, links, lens and inlay hints |
| `tide` | `from_node` | An object file (raw, or generated) converted into every model; each error's span lies in the document and a value that converts writes back and reads back equal |
| `tide` | `config` | Configuration TOML: the first byte picks the file, then the buffer, then `\0`-separated field paths placed as findings; hover and completion walk the schemas |
| `tide` | `semantic` | A rule file in a template workspace that enables every platform, through `validate` and the dry run for `PREVIEW` and `RELEASE`. Generated: a rule and a configuration folder drawn together. Over 16 KiB it is skipped. Every issue has a code and a line in the file; the dry run's exit code is 0 to 2 and its payload reads as JSON. Values (#2991): a Splunk `lookback` never compiles to a negative `dispatch.earliest_time`, and under the template's settings to exactly the minutes it names (computed in `u128`) or is refused by `validate` (#1928 wrapped one in release builds without a crash) |
| `tide` | `revisions` | An object file through `revisions::dispatch::{select, read}` (they agree), `load_keeping_repeated_keys` (it loses no entry), and, when it reads, `migration::{path, chain}` and `migrate_to`: a migrated object validates (written and read back it is the same) and migrating twice changes nothing |
| `tide` | `config_resolve` | Configuration folders: `configuration::{toml::parse, resolve, merge_layers, checks}`, `parse_lint_config` and `merge_sharing`. Every finding names a key of the document it is about, the merge keeps every layer's keys |
| `tide` | `vocabularies` | `Vocabulary::{parse, from_file}` and `version::parse_version`: a version reads back from what it prints, a valid vocabulary reads with every key at its versions |
| `tide` | `sysdig_falco` | `platforms/sysdig.toml`'s `[falco]` tables (#3572): raw, the text read against fixed tenants; generated (`generate::sysdig_falco`), a file of tenants, lists and macros (appends among them, and one fault in four files) over drawn tenant snapshots (`generate::sysdig`). The file read from disk is the file parsed (a moved file's finding first); every issue and entry span lies in the text and the decoded TOML string at a name's or item's span is that name or item; every reference is an identifier; the diagnostics hold every issue's code; highlight tokens are ordered, single-line and disjoint; a snapshot's saved state reads back as written (a non-canonical id is refused); a clean file reads back its entries and a faulted one has an issue. Then the language server opens it: hover and completion at names and tenants, a pull of diagnostics, no `-32603`, every range valid; then, in a workspace of the file alone, a Sysdig rule that uses each macro's or list's name (for the tenants that have one text of it, and for a configured tenant that has no base) is hovered over the name, and the hover is held to the text Sysdig joins for it (a base and its appends, a macro's with a space, a list's with `, `) or to "not defined for" the tenant (#3604), completion at a name offers it as the workspace's definition where it is defined and not where the tenant lacks it, and a name only a tenant's snapshot defines to the snapshot's text (#4294) |
| `tide` | `splunk_macros` | `platforms/splunk.toml`'s `[[macros]]` (#3554, the nightly's reach of 2026-12-18, #3733): raw, the text up to a form feed read against fixed tenants, and the search after it (none: a call to each entry); generated (`generate::splunk_macros`), a file of tenants and macros that call earlier ones (`iseval`, validation, app and global sharing, a disabled entry, one fault in four files) beside tenants' snapshots in a `MemoryFs`, read as `validate` reads them, and a search of calls (a wrong arity, a catalogue name, an unknown one, a malformed or unclosed one). The file read from disk is the file parsed; every span lies in the text; the diagnostics hold every issue's code; a clean file reads back its entries and a faulted one has an issue; `calls` are ordered and disjoint; every call resolves to a macro or a `splunk_macro_*` code; the expansion on each tenant is bounded, deterministic, its pieces and findings lie in the text and the search; then the editor's diagnostics, hover and completion in the scope of the workspace answer at every call and offset, every range valid |
| `lsp` | `protocol` | A drawn `initialize` (as `session`'s), then `\0`-separated message bodies framed as an LSP session; no handler may answer `-32603` |
| `lsp` | `framing` | The bytes as a client's raw stream, headers included, after a framed `initialize` when the draw asks for one |
| `lsp` | `session` | A drawn client (workspace or none, UTF-8 positions, push or pull, watching, supplied workspace) and a drawn sequence of typed operations (open, edit a range, save, rename, files changed, `opentide/didChangeWorkspace`, cancel, every advertised request) as one batch through `serve`. A server told every change must agree with a fresh one on the final files (diagnostics, document symbols, semantic tokens, formatting); every range lies in its document; no `-32603`. All its disk changes are made before the server starts, so `message_session` carries the stale-cache check |
| `lsp` | `message_session` | The same session, one message at a time through `MessageSession::handle` (the WASM host's entry), each disk change just before its message. Both targets draw a small share of odd operations: an edit of a buffer that is not open, a stale version, an end column past the line, two changes in one notification, a repeated `didOpen`, a `didClose` of nothing. Not drawn: a position inside a surrogate pair, a line past the end, a request after `shutdown` |
| `cli` | `cli` | One byte (the low bit puts a generated workspace in the run's folder, drawn from a length byte and that many bytes after it: `generate::workspace`, #2775), 0 to 3 drawn environment variables and 0 to 2 credentials (variables named like secrets, generated values), then `\0`-separated arguments through the whole `opentide` command line, in-process in a scratch folder: no `error[internal]`, an exit code of 0 to 2, stdout and stderr hold no credential, and for an argv with `--json` (before any `--`) stdout is exactly one JSON value. The run never leaves the machine: every proxy variable points at a refused local port and an argv with `--proxy` is not run |
| `cli` | `serve` | A count of 0 to 7. 0: the bytes are a client's stdin to `opentide serve`, served to the end with runs that run nothing. Otherwise a client that answers `opentide/fetch` against a runner that makes tenant requests (`targets/cli/fetch.rs`): drawn runs, and for each request a drawn good, error, malformed-then-good, doubled, early or stale reply, a cancel of the run or of another, or the client leaving. No timer: the session ends by what the server writes. At the end each run id got exactly one response, and no result holds a credential of its URL. The server's own 5 s grace and 2x120 s timeouts are not replayed |
| `cli` | `mcp` | `Server::{call, read}` over the corpus workspace: all 11 tools, every resource and template, drawn or as a script of `call`/`read` lines. Errors are data, no `-32603`, a `live` or non-dry-run call without credentials ends in a typed answer, and a credential in the server's environment is in no answer. The JSON-RPC layer of `mcp start` is #2835 |
| `cli` | `mcp_protocol` | The JSON-RPC layer of `opentide mcp start` (`Server::run` over two in-memory pipes) with a client that takes turns: `initialize` (a drawn protocol version), `initialized`, then drawn requests and notifications (or `\0`-separated bodies, one line each), waiting for each request's response before the next, so there is no timer. Every line the server writes is one JSON-RPC 2.0 message with an `id` member on a response, none is `-32603`, each request got exactly one response (a hang is bounded at 60 s and fails), a notification none, and the credential in the server's environment is in no line. A request whose id is a string or an integer is answered with that id, an invalid one too (`-32600`, #2880); a response that names no request (`id: null`) is an error `-32600` or `-32700`, answers a line whose id cannot be read, and there are no more of them than lines that are no request. Not held: that nothing else is written to the process's stdout. The server runs over in-memory pipes here, so a write to descriptor 1 is not seen. That is held elsewhere: the redirection of descriptor 1 (`reserve_stdout`: what a process the server starts, or a raw write, writes there goes to stderr) by `mcp::stdio::tests` in `crates/opentide-cli/src/mcp/mod.rs`, which fails without the `dup2`, and a `println!` of a handler thread, which lands on stderr and does not stall its answer, by `app::stdout_lock_tests` in `crates/opentide-cli/src/app.rs` (a command no longer holds the `stdout` lock, #2962) |
| `cli` | `mcp_framing` | The bytes as the client's raw stream to the same server, to the end of input: every line it writes is one JSON-RPC message of that shape, none is `-32603`, and it stops at the end of input |
| `cli` | `jsonc` | `setup`'s `jsonc::{parse, merge, merge_keeping_entries, edit}`: a raw file, or a document written from the draws (comments, trailing commas, BOM, CRLF, one in eight with a byte changed). `parse` is held to an independent reader of JSON with comments; comments, other entries, BOM and line endings survive; a merge of nothing changes no byte; merging twice is merging once |
| `cli` | `redact` | The CLI's `Redactor` and the cassette's `Redaction` on text with generated secrets (the second made from the first: prefix, suffix, middle, superstring, overlap, other case): the product keeps every one, and no byte of one reaches the output |
| `tide` | `inflight` | The inflight id records of pull-request staging (`opentide_workspace::state`, #4502), by the first byte modulo 8: raw text through the readers (deployment, Falco, macros, `ChangeStates`), then, over records `generate::inflight` draws, `fold`, `retire::{plan, settle}`, the three replays, the same for a tenant's Falco and macros records, the writes of a deploy run on a disk that fills up, and the states file. What reads is written back equal; each fold outcome, each planned deletion and each replayed binding is the one the specification's tables give, no more and no fewer; no id is lost by a fold, by a save that stops half way or by a replay (a harness's own order of the two saves: the command's is `opentide-cli`'s, and does not run here); folding, replaying or retiring twice changes nothing more; a retire deletes nothing a shard, another record or production binds, and keeps what failed; a write keeps the other changes that hold the id, and one that fails changes neither file; a key written twice in a states file is refused |
| `tide` | `state` | A deployment state shard (`Shard::from_file`/`load`/`render`), a rule file's vendor ids (`migrate::plan`, then `migrate-state` over a workspace in memory) and a review window (`Window::parse`). A shard that loads renders to itself; a migration moves the ids a model reads from the rule (the platforms that keep them, by tenant), leaves every one in its shard, strips whole lines and does nothing the second time |
| `tide` | `promotion` | `splice_spans` on any spans (checked against the statement of splicing) and `promote_block_statuses` on rule files, written by hand or generated: the result reads back, differs by the promoted statuses and no more (every other line as it was), promoting again moves nothing, and an error is one of the file's (an unreadable target, an anchor, alias or merge key, a non-string key, a block scalar status) |
| `tide` | `rewriters` | `kql_with_limit`, `cql_with_limit`, `esql_with_limit`, `powerquery_with_limit`, `spl_search`, `mask_query`, `parse_telemetry_query` and `exclusions::compile`: the output parses and takes no second limit, a mask is a mask, a telemetry query reads back as itself |
| `tide` | `docs` | `markdown::to_text`, the engine's tokens through `tokens_to_html`, the Markdown helpers of the pages, `mermaid::render`, and every page, index page and export of a generated workspace: a page differs from the page of plain names in no block, emphasis, HTML, link elsewhere, Azure container or table width a name could add, the HTML of tokens is the source escaped, an export is JSON and a failed export is counted |
| `connectors` | `answers` | A platform (all 14), one thing to do with it (deploy a rule, run a query, check one live, probe, list) and a script of answers for a fake transport (`opentide_connectors::transport::install`): a recorded body of `tests/cassettes/` (`src/targets/connectors/bodies.json`) mutated as JSON, a drawn status, `Retry-After`, a failure of the wire, an echo of the request. Retries run on a paused tokio clock (feature `paused-clock`, on by default; without it the target is left out). Every answer is a result or a typed error, its virtual wait stays under 130 s a request, no planted credential (nor its percent, form, JSON and base64 forms, nor the minted access token) is in an error, a result or a log line, and a listing in honest pages comes back whole for every client that follows `paging.rs` (Sentinel, Defender, Datadog, Carbon Black Cloud, SentinelOne, CrowdStrike, Graylog, Bitdefender, HarfangLab's YARA files) |
| `core` | `core` | The first byte picks a facet: `Json` (parse, write, typed read, numbers to the bit, TOML), `text` and `text_bound`, `ids`, `duration`, positions with UTF-16 against a reference, the node tree's `Builder` up to its depth limit against a reference of its rules, and the SDK's `Workspace::from_files` over edited corpus files |
| `core` | `catalogs` | The first byte picks a facet: `glob_matches` against a reference on patterns made to be slow, `DeclaredDatasets::from_visibility` and `elastic_tenants` on text and on a model written as TOML, `declare_dataset` (its edit applied is a file that declares the name), `install_tide_fields`, and `install_catalog` followed by one language analysis under the catalog |
| `core` | `dataset` | The embedded datasets' container (`opentide_dataset`) on blobs no build wrote: the rest as a blob, or a drawn kind and length through `header_bytes` before a drawn frame. The header reads as a reference reader of the layout says (and the build's header as what it was written with), the other kind is `WrongKind`, what decodes has the header's length, and `text` is `decode` read as UTF-8. A blob whose header claims more than 1 MiB is not inflated: the header takes the length on trust, so a small frame can decode past the run's time and memory |
| `parse` | `toolkit` | The parsing toolkit (`opentide-parse`) under grammars no language has. The first byte picks a part: a `Parser` under drawn calls (look-ups without progress, tokens left, several roots or none, more nodes than may open) then `build`, against a reference of the fuel, the nesting guard and the errors, the tree holding every token as it was consumed; `tile` on lexemes that tile the source and with one missing; `quoted_body` under each `Escape` from any byte, against a reference; a node closed or abandoned while one opened after it is open counts the parse in `repairs`, and no other close does |
| `tide` | `lint` | A generated workspace (objects with their references drawn over the whole set, a configuration folder, a `lint.toml`, files that are not objects) in a `MemoryFs`: the editor's lint findings (`Workspace::editor_lint`, `lint_file`) are the command line's (`lint`) of the codes the editor keeps, for every file at once and one at a time; every finding has a code and a place in its file; `analyze_blocks`, `block_diagnostics` and `block_diagnostics_parsed` agree and place their findings in the text |
| `tide` | `fix` | The same workspaces through `validate --fix` (`fix::{safe_edits, plan}`, `FixPlan::{diff, write}`, `unified_diff`, `WriteFs::replace`): edits stay inside their spans and nothing else changes, the result parses, the diff applies, a plan is not written over a file that changed, `--dry-run` writes nothing, and fixing twice changes nothing; `lint --fix` renames files and changes no byte, and a second run has nothing left to fix |
| `tide` | `index` | The same workspaces edited: files written, deleted and renamed, `paths.toml` pointed elsewhere or broken. After each edit the workspace invalidated in place (`Workspace::invalidate`) is the one a full load makes (`assemble`), it reads only the files the edit names, and its editor findings are a full load's; documents put in an index (`Index::{overlay, reindex_signals, refresh_references}`) give the index a full load makes |
| `connectors` | `extract` | An op byte, then a generated listing (Sentinel, Defender, Elastic: keys and strings from the platforms' own) through the import plans, the renderers, `sanitize_filename` and `rule_yaml`: every file stem is one safe path component, no two files of a run share a name, every file's YAML reads back, and a document written as YAML reads back as itself |
| `connectors` | `share` | MISP's `decode`, the sharing ledger (any bytes load, save and load as the same ledger; put records come back), `share/document::load` (a body written as YAML loads as itself) and the vulnerability service's `parse_payload` and `parse_epss`; no failure repeats the body or the key. Its ledgers are saved in a scratch folder, which the nightly's shard step puts in memory (`TMPDIR=/dev/shm`, as for every target: a save syncs the file, and on a runner's disk a sync waited past the 2 s timeout, #3352, #3424); a local fuzz run of it sets the same |
| `connectors` | `credentials` | `credentials::resolve`, `Tenant::from_setup` and `entra::source`, Google SecOps credentials (a key as JSON or a path, ADC), `tls::read_bundle`, `proxy::parse`, and `opentide_compile::git` on a repository of two commits with the CI platforms' variables, a GitHub event file and any rev spec: errors are typed and no planted secret is in a message |


## Oracles

A panic finds crashes; `src/oracles.rs` states what a right answer is (#2767). Each oracle panics with
what it saw and returns when the statement holds, and each has a unit test that hands it a crafted bad
answer.

| Oracle | Statement | Used by |
|--------|-----------|---------|
| `lossless(text, tree)` | the tree prints back the input | every language target: the tree's text (SPL's through `opentide_spl::syntax::parse`); for YARA only a tiling check, its CST token spans laid end to end |
| `tokens_tile(text, spans, cover)` | sorted, in bounds, on characters, no overlap; no gap with `Cover::Whole` | every language target (highlight tokens, `Sparse`; KQL's and YARA-L's lexemes, `Whole`); a token's range is also held to its span's place |
| `ranges_valid(text, ranges)`, `spans_valid` | both ends in the text, start <= end, on characters in UTF-8 and UTF-16 | every language target: diagnostics and tokens |
| `deterministic(key, f)` | the same input, the same answer; run twice on 1 input in 16 (chosen by the input's bytes) | every language target |
| `linear_work(what, n, count, budget)` | a work counter grew by at most `c*n + k` (`oracles::budgets`) | KQL and ES\|QL parses, EQL steps, SPL nested scans (debug), `scans_from_the_start` for all |
| `round_trip(load, render, x)` | what is rendered loads back equal | `from_node` |
| `idempotent`, `reparses`, `edits_in_spans`, `no_secret`, `same_codes` | a fix twice is a fix once; output parses; edits change only their spans; a planted secret does not come out; two paths give the same codes | for the surface targets (`round_trip`: `from_node`, `revisions`; `idempotent`: `revisions`, `fix`; `edits_in_spans`: `fix`; `same_codes`: `lint`; #2774, #2775) |

Counters are thread-local: a target reads them on the thread that did the work. The envelope check
stays in `serve`.

## Generators

`opentide_fuzz::generate` (public, documented: #2775 builds on it) draws Tide objects and configuration
folders from an `Unstructured`, through `Draw`:

| Module | What it draws |
|--------|---------------|
| `generate::objects` | a rule (`rule::1.0`, `rule::1.1`) with a block for up to four of the 14 platforms, a threat vector, a detection objective; `valid` builds one that reads without a finding, `finish` breaks one field of one in five and writes the YAML |
| `generate::config` | a configuration folder: `deployment.toml` (statuses, strategies, promotion, responders), `sharing.toml` (MISP connectors), a file for up to four platforms with tenants (`strategies`, `manual`, a `setup` of `$NAME` and `${NAME}` references, an Elastic stack's `url`, `space` and `version`) and modifiers; one folder in five has a field wrong; `lint` draws a `lint.toml` apart |
| `generate::vocab` | a vocabulary document and the versions its keys name |
| `generate::workspace` | a workspace in memory (`ROOT`, `/ws`): up to four rules, three threats and three objectives with the fields that name another object drawn over the whole set (`detection_model`, `chaining`, an objective's `threats`, a signal's `parent`: mostly objects that exist, some a UUID nothing holds, some in another case), a UUID used twice now and then, vocabulary words in a spelling a safe fix corrects, schedules the engine advises against, file names lint expects or not, a byte-order mark or `\r\n`, files that are not objects, a configuration folder, a `lint.toml` and a `paths.toml`; `linked`, `valid_file_text` and `Names` draw one object over a workspace, for a target that edits one file at a time |
| `generate::alias` | `chain`: a chain of anchored lists that repeat one another through aliases (two to eight levels of two to twelve items, `width ^ depth` nodes once expanded), which `semantic`'s generated mode appends to one rule in four, after all its other choices (#2993) |
| `generate::fault` | `inject`: one field made wrong (removed, another type, `null`, empty, an unknown name, out of range, an unknown key, repeated); `multibyte`: a short text (a duration first) ended with a character of two, three or four bytes, which `semantic`'s generated mode applies to one rule in three, after all its other choices (#2992) |
| `generate::sysdig_falco` | `file`: a `platforms/sysdig.toml` with `[platform]`, one to three tenants and up to six lists and macros (strings in every TOML form, conditions over earlier macros only, appends), with one of fourteen faults (an unknown key or tenant, a reserved or invalid name, a duplicate, a cycle, an unclosed string, ...) in one file in four; `Written` is what a clean file must read back as (#3572) |
| `generate::inflight` | `side`: a rule's or a tenant's inflight ids over a few tenants, platforms and changes (bindings, `displaced`, `duplicates`), written as a deployment, Falco or macros record, a shard or a state file; `related`: the same record as another run left it; `worn`: the file as written, with one constraint broken, or with one value changed; `facts`: the change states and what the tenants and the tip answer; `op`: one write of a deploy run (#4502) |
| `generate::splunk_macros` | `file`: a `platforms/splunk.toml` with `[platform]`, one to three tenants and up to six `[[macros]]` entries (strings in each TOML form, calls to earlier entries, `iseval`, validation, app and global sharing, a disabled entry), with one of five faults (an unknown key or tenant, a name with a space, a macro that calls itself, a string left open) in one file in four; `search` draws a search over its entries; `snapshot` a tenant's `meta.json` and `macros.json` (#3733) |
| `generate::query` | a query of KQL or SPL (#2769): `kql::query(u)` and `spl::query(u)`, a query of ES\|QL and EQL (#2770): `esql::query(u, stack)` (it takes the Elastic stack the setting drew, and writes only the commands and functions the engine's catalog gives that release line; with no stack, or one that does not parse, it draws from the whole range; the string of a `KQL` or `QSTR` call holds a query of its own, `embedded`: Kibana KQL as Elasticsearch reads it, with the lists, `not` values and nested queries `kuery::query` does not draw, or a Lucene query, escaped, in `"""`, or written wrong) and `eql::query(u)`; and a field query of Kibana KQL, Lucene or Datadog (#2771): `kuery::query(u)`, `lucene::query(u, platform)` (the dialect the platform names: Elastic, Carbon Black Cloud, Graylog) and `datadog::query(u)`, whose terms `fieldcat` reads from the engines' catalogs (ECS, Carbon Black's process search fields, Graylog's message fields, Datadog's attributes) and `fieldquery` joins (`and`, `or`, `not`, parentheses, one slip a query at most: a dangling operator, an unclosed parenthesis or quote, a field with no value; 96 to 97% of 10,000 fixed-seed draws parse in each dialect, and every production of each grammar (`debug_node_kinds`) is drawn at least once, awkward values (non-ASCII, escapes, empty and nested quotes) among them: `generate/query/field_validity.rs` holds the first to 80% and the rest to all, and each generated seed to the construct it is named for); `combine` holds the small module they are written with (weighted choice, a length drawn before the items, a depth bound, one `Flaw` a query at most: a missing argument, an unknown name, an empty list), `catalog` what they read at run time (SPL's `Catalog`, KQL's `data/catalogs/kql/` files, which the crate compiles in but does not expose): the functions with their arity and kind, the operators, the tables. About one query in eight has its flaw; of 10,000 fixed-seed draws 87% of KQL and 92% of SPL parse (tests in `generate/query/mod.rs` hold both to 80%) |
| `generate::query::{yara, yaral}` | a YARA rule file (#2773): `yara::rule(u, dialect)` for HarfangLab, Bitdefender or none (a raw `.yar` file), from the module catalogue the engine compiles in (`opentide_yara::catalog`, the file `cargo xtask codegen` writes from `xtask/src/yara_modules.rs`): imports, rules with modifiers and tags, text, hex and regexp strings, and conditions over the strings and the modules' typed members and functions. And a YARA-L text (`yaral::query(u)`), a rule or a search, from the UDM and the function catalogue: `meta`, `setup`, `events`, `match` windows, `outcome`, `condition`, `options`, `export`, stages, `cross join`, `dedup`, `order`, `limit`, `select`. One text in ten has a flaw, one YARA-L text in thirty is cut short, and one Bitdefender file in thirty has a character outside ASCII; of 10,000 fixed-seed draws 93% of each profile's files are clean (no error, 98% parse) and 93% of the YARA-L texts (97% parse). `rule_validity.rs` holds the rates to 80%, every node kind of both grammars to be drawn, and the constructs, awkward values and seeds to be there |
| `generate::render` | a JSON tree as YAML (every scalar style) and TOML |
| `generate::pools` | the platform blocks of the repository's own fixtures (valid for the models), by platform, and the bundled vocabularies' names |

`tests/generators.rs` holds them to their word: every valid object reads without a finding through its
revision, every valid folder resolves without one, about one in five has a fault, and the models find
most faults. A generator that drifts from the models fails there, not in a target.

The `lint`, `fix` and `index` targets read no mode byte: every byte is a choice of `generate::workspace`. Their seeds are named for the check they reach (`filename-mismatch`, `planned-two-files`, `overlay-new`, ...): `every_seed_reaches_what_its_name_says` holds each to its name, and `the_spread_reaches_every_check` fails when a check is reached by no input of a fixed spread (a check that returns early on every input). `cargo test -p opentide-fuzz --lib -- --ignored write_seeds` writes the seeds again after a change to the generators.

A target that takes generated input reads a **mode byte** first: `0` (or no byte) is raw, the rest as the
target always read it; any other value draws from the generators. See `targets::tide::objects::mode`.

`kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `datadog`, `falco`, `cql`, `exabeam`, `yara` and `yaral` read theirs before the setting, and three values in four are generated (`lang::generated`): a byte that is a multiple of four, or none, is text. A generated input is then a query drawn from the bytes that follow the setting (`esql` hands the generator the setting's stack too). `yara` draws a rule file in the dialect the setting's platform names (`generate::query::yara`: HarfangLab, Bitdefender, or none for a raw `.yar` file, which alone gets YARA-X-only syntax), `yaral` a YARA-L rule or search (`generate::query::yaral`).

The `generated-*` seeds of `seeds/kql`, `seeds/spl`, `seeds/esql`, `seeds/eql`, `seeds/yara` and `seeds/yaral` are bytes the generator reads through the engines' catalogs, so a change to a catalog (a KQL function added, say) can change the query a seed draws. `generate::query`'s `each_generated_seed_still_draws_the_construct_in_its_name` fails for a seed that no longer draws the construct it is named for, or that draws the shape of #2272; `cargo test -p opentide-fuzz --lib regenerate_seeds -- --ignored` writes new bytes for those seeds.

A generated query is checked at `Effort::Light`: on 15 inputs in 16 (those `oracles::sampled` leaves out, a function of the input's bytes, the same sample that gets the determinism check) it skips 8 of the 12 text-drawn offsets (the 4 fixed offsets and the ends stay) and the language server session. The analysis, tiling, `lossless`, work budgets, the whole-document requests, the rewrites and the determinism check run on every generated input, and a raw input or a saved one gets the full treatment.

### The bug-history check

`history/<issue>.patch` puts one fixed bug back (`2272.patch`: `arg_max()` with no column over an unknown table, which panicked in KQL's schema pass). `tests/bug_history.rs` applies it in a `git worktree` copy of the workspace, removes the saved inputs that reproduce the bug (`history/2272.inputs`: the engine starts from `regressions/`), runs the copy's `kql_saved` replay (it must pass: no saved input that is left may reproduce the bug, or the engine would find it at start-up), builds the engine there and runs `cargo xtask fuzz run kql --cores N --seed S --minutes 1` for seeds 1 to 10 (`OPENTIDE_HISTORY_CORES`, by default the machine's cores, at most 8). Every seed's time to its first crash file is printed, or that none came in 60 s; seeds 1 to 5, fixed in advance, must all find it. It builds a second instrumented workspace, so it is `#[ignore]` (`cargo test -p opentide-fuzz --test bug_history -- --ignored --nocapture`; `OPENTIDE_HISTORY_TARGET` keeps the copy's build); #2782 times every patch each week instead (`scripts/ci/fuzz_history.py`, `engine-fuzz.yml`'s `history` jobs: the same worktree, one run on 4 cores with seed 1, stopped at the first crash file or after 30 minutes; the times are carried week to week in `history.json`, a workflow artifact, and a bug not found opens an issue). `history/targets.toml` names the target of each patch the benchmark runs (#2272 with `kql`; #1926, #1927 and #1928 with `semantic`: #1926 in 4.5 s and #1927 in 5.1 s on 4 cores with seed 1, once the generated mode wrote multi-byte endings and chains of aliases, #2992 and #2993; #1927 ends in a 2 s timeout, which the engine keeps as a crash like a panic). `1928.patch` (a Splunk lookback that wraps) is a wrong value, found only in the template workspace (a drawn configuration ends the dry run first or refuses the lookback through another check; `generate::fault::splunk_lookback_edge`, #4124): `semantic` runs it through its value oracle (#2991). `every_history_patch_applies_to_the_workspace` (not ignored) holds each patch to putting a bug back into the tree as it is, and `every_history_patch_has_its_inputs_and_a_target` holds `.inputs` and `targets.toml` to the patches.

## Replaying

```bash
cargo nextest run -p opentide-fuzz                       # every saved input, and 2 s of random ones for each target
CI=1 cargo nextest run -p opentide-fuzz --profile ci     # what the pull request gate runs
OPENTIDE_FUZZ_TARGET=kql cargo nextest run -p opentide-fuzz
```

Each target has two tests:

- **`<target>_saved`** runs every saved input. They are, for a target `<t>`:
  `crates/testdata/corpus/<t>/` (each file *without its first line*, a metadata tag that is not
  query text: in SPL it opens a comment that never closes) and
  `crates/testdata/conformance/external/<t>/`, read where they are; `seeds/<t>/` (written by hand);
  `regressions/<t>/` (one for each bug the fuzzer found); and `$OPENTIDE_FUZZ_CORPUS/<t>/` when that
  variable is set. A failure names the file. An input slower than 30 s fails too. A target with no saved input at all (only `tide`, today) fails the test, so a renamed folder cannot pass with nothing in it. `OPENTIDE_FUZZ_TARGET` naming no target, or `OPENTIDE_FUZZ_CORPUS` naming no folder, fails loudly.
- **`<target>_random`** runs [arbtest](https://docs.rs/arbtest) on random bytes, for two seconds
  (`ARBTEST_BUDGET_MS`; `0` skips the run: coverage.yml sets it, since coverage must not move with
  random inputs). Under `CI` it is not a time but a count: 400 inputs whose seeds follow from the
  target's name, the same on every run and every runner, so a pull request gate passes or fails the
  same code the same way (about two seconds for the slowest target; the budget is ignored but for `0`).
  A failure prints its seed:
  `ARBTEST_SEED=0x… cargo nextest run -p opentide-fuzz <target>_random` runs that one input again.
  The search (no `CI`) derives its seeds the same way, from a base taken from the clock and printed
  when the run starts, so every input has a seed. An input that never returns is ended by a watchdog
  thread of the run after 30 s (`random::INPUT_DEADLINE`, what a saved input is allowed): it prints the
  input's seed and size and the command above, and aborts the process, so the test fails naming the
  input, not at nextest's kill of the whole run (#2834). `tests/deadline.rs` holds it.

`OPENTIDE_FUZZ_TARGET=<name>` limits a run to one target (the other targets' tests pass at once).

### Known answers

The checks hold what is true of every input; a known seed holds one input's answer itself, so a
change to one check's verdict on one construct (a finding's message, a token's role, a label
completion offers) fails the replay. A known seed is a saved input of a language target, or of
`tide`, in `seeds/<target>/known/<name>` (replayed like every seed), with `<name>.expected.json`
beside it:

```json
{
  "at": [3, 59],
  "complete": [],
  "answer": {
    "setting": { "platform": "sentinel", "profile": "file" },
    "text": "SecurityEvent\n| where EventID == 4625\n…",
    "diagnostics": [{ "code": "…", "severity": "error", "range": "0:0-0:13", "message": "…" }],
    "tokens": ["0:0-0:13 type", "1:0-1:1 operator.pipe", "…"],
    "at": [{ "offset": 3, "hover": "**SecurityEvent** table…" }, { "offset": 59, "signature": "summarize(…) [0]" }],
    "complete": []
  }
}
```

`at` and `complete` are yours: the byte offsets of the query to ask hover and signature help at,
and completion at (apart, as a list of every function is long). `answer` is the language's engine
under the setting the seed's bytes draw (`src/targets/lang/answer.rs`): each finding's code,
severity, range (`line:character`, UTF-16 from 0), message and suggestion, each highlight token's
range and capture, and the requests' answers. Nothing timed or counted is in it. A `tide` seed
(mode byte `0`, then the object file) is answered by the document API instead (`answer::of_document`:
`opentide_analysis::analyze`, `hover`, `signature_help`, `completions` over a workspace of that one
file), with no `setting`: the checks a query gets only inside an object, under its
`configurations` (the ECS checks of an Elastic block's query, Sysdig's Falco context), are held there.
`<target>_saved` fails when the answer differs, naming the first place
(`answer.diagnostics[0].message: expected "…", got "…"`; a long string is shown 40 characters
on each side of where it parts, with that character's number), when a seed has no expected file
or its file no answer yet, when an expected file has no seed, and when a folder sits in `known/`
or an `.expected.json` anywhere else in the target's seeds or regressions (nothing would read it).
To write or rewrite them, as insta's review does:

```bash
OPENTIDE_FUZZ_UPDATE_ANSWERS=1 cargo nextest run -p opentide-fuzz --test replay cql_saved
```

It keeps the offsets and writes every answer that changed, and it is refused under `CI`. Read the
diff: an answer is what the code says now, so a wrong one is a bug to fix, not to write down. To
add one, write the seed (mode byte `0`, the three setting bytes, the text: `printf
'\0\1\2\0text' > seeds/cql/known/name`), an expected file of `{"at": [], "complete": []}` (or with
your offsets), and run the update. The weekly replay's `fuzz-mutants` rows that only a unit test's
exact answer tells are answered this way (`mutants` skill, section 4).

`cargo xtask fuzz replay <target|--all> [--dir DIR]` is that replay over a folder a run wrote (a
`<target>/corpus/` is read, a `<target>/crashes/` is not).

Git holds only `seeds/` and `regressions/`. The corpus a fuzzer grows is never committed: the nightly
(#2764) keeps it as a workflow artifact, and you replay a downloaded copy with
`OPENTIDE_FUZZ_CORPUS=<folder with one folder a target>`.

### The nightly

`.github/workflows/engine-fuzz.yml` fuzzes every target on the engine each night, by class:
`xtask/fuzz.toml` gives each target a class (`deep`: 4 cores for 30 minutes; `structured`: 4 cores
for 20 minutes, stopping after 5 minutes without a new corpus entry; `decoders`: 2 cores for 10
minutes, stopping after 3), and `scripts/ci/nightly_fuzz.py plan` packs a class's targets into
shards of at most 75 minutes. The engine is built once and handed to the shards
(`OPENTIDE_FUZZ_ENGINE` names a built engine to `cargo xtask fuzz`). A shard runs `fuzz run <target>
--cores N --minutes M --plateau-minutes P` from the last night's corpus (the `fuzz-corpus` artifact), `cmin`, and
`triage --json`. The merged, minimised corpus is the next night's `fuzz-corpus` (30 days); a target
no shard reached keeps its last one. Each new crash signature opens one issue labelled
`area:fuzzing` and `bug`, with the signature, the reproducer and the minimised input in base64; a
signature an open issue holds is not filed again. The fix moves the input to `regressions/<target>/`
(the findings rule above). `workflow_dispatch` takes `minutes` (every target, in place of its
class's) and `targets` (comma-separated). A new target needs an entry under `[target]` in
`xtask/fuzz.toml`: `tests/classes.rs` fails without one, `magic` (the engine's own check) excepted.
`python3 scripts/ci/nightly_fuzz.py report --triage DIR --dry-run` prints the issues a triage
folder would file.

After the merge, the `reach` job replays the merged corpus under cargo llvm-cov
(`cargo xtask coverage fuzz --corpus <merged>`) and gates each crate's reach with `cargo xtask
coverage gate --fuzz` (the floors and the ratchet of `xtask/coverage.toml`'s `[fuzz]` table, against
the last night's `reach.json`). It uploads `reach.json` and `reach-by-target/` as the `fuzz-reach`
artifact (30 days) and lists each target's reach in the job summary. To run it by hand on a
downloaded corpus: `python3 scripts/ci/nightly_fuzz.py reach --corpus <folder> [--previous <folder
with reach.json>] [--dry-run]`.

The `catalogs` target installs catalogs for the whole process (`install_catalog`, `install_tide_fields`)
and puts the bundled ones back after each input. Targets share a process under `cargo test`, so
`Target::call`, the path the replay and the random runs take, holds `global::GLOBAL_STATE` shared around
every target and exclusively around a target in `global::WRITERS`: `catalogs`, `toolkit` (whose repairs a
language target must not count), and `serve` and `answers` (which install the transport every tenant client
of the process uses) run alone, and `tests/global.rs` holds another target to never seeing its catalog (only
under `cargo test`, whose tests share a process: nextest runs each test in its own, so it never exercises
the lock). Code that installs a transport calls `global::assert_alone`, which fails under nextest too when
its target is not in the list. A driver calls `Target::call`, not `target.run`; the
fuzzer, which runs one target in a process, holds the target's lock as long as it runs
(`opentide-fuzz-engine`'s `targets::find`); a unit test that calls such
code directly takes `global::hold` first.

nextest runs each test with stdin closed. A command line can be a server on stdio (`serve`,
`mcp start`), so replay the `cli` target under nextest, not under `cargo test` in a shell whose stdin
is a pipe that never closes.

## Fuzzing: cores, minimising, triage

`cargo xtask fuzz` runs the coverage-guided engine on these targets ([ADR 0020](../../docs/internal/adr/0020-fuzzing-engine.md),
`crates/opentide-fuzz-engine/AGENTS.md`):

```bash
cargo xtask fuzz run kql --cores 4 --minutes 30       # restarts after a crash; --plateau-minutes M stops early
cargo xtask fuzz cmin kql --out min/                  # the smallest input for each edge (never in place on seeds/)
cargo xtask fuzz triage target/fuzz-out/kql           # crashes grouped by signature, one shrunk input each
cargo xtask fuzz replay --all --dir target/fuzz-out   # the grown corpus through the replay above
```

A run writes `target/fuzz-out/<target>/{corpus,crashes}`; each crash has a `<sha>.json` saying what
failed and where. The language targets get a dictionary of their keywords and function names, and `semantic`, `tide` and `from_node` one of multi-byte characters and duration units
(`src/dictionary.rs`). Nothing a run grows is committed.

## `known.toml`: a bug found and not yet fixed

A target that finds a bug adds a row and files the issue; the fix is its own pull request.

```toml
[[known]]
target = "kql"
input = "known/kql/columns-first-mut"   # a path from this crate's folder
issue = 1234
```

The input is **expected to fail**: `<target>_saved` runs it apart from the others and fails when it
passes (with the file, the issue and what to do). The fix moves the input to `regressions/<target>/`,
removes the row and adds a unit test that names the fault. The `fix` target's #2844 input is in `regressions/fix/`.

### A fault class tolerated until its bug is fixed

A bug open for a while turns every random run red on the same fault. A `[[class]]` row in `known.toml`
says that target's runs may go on past it, so they can look for others:

```toml
[[class]]
target = "kql"
code = "lossless"          # the name of a check, or a diagnostic code
issue = 1234
reason = "the tree drops a byte after a lone surrogate escape"
```

- A tolerated failure prints a line to stderr (a class row hides every failure of its code in that target's random runs, not only the known input's). An oracle fails through `known::fail(code, message)`, which returns instead of panicking when the
  running target has a row for the code. A target or an oracle can ask `known::tolerated(target, code)`.
- The running target and its strictness are a thread-local `known::Scope`, not a global: `random` opens a
  tolerant one, and the replay opens a tolerant one for seeds and corpora and a **strict** one for each
  known input and each `regressions/` input. With no scope open, nothing is tolerated, so each check's own
  tests are strict.
- A row tolerates its code for every input of its target, so a target narrows what it tolerates itself: it runs the checks that must stay strict inside a strict `known::Scope`.
- A known input must still fail, tolerated or not, and `every_class_row_has_a_known_input_that_reproduces_it`
  fails when a class has no `[[known]]` input of its target that fails with a message containing its
  `code`. The fix removes both rows and moves the input to `regressions/<target>/`.

## `FORMAT`

`Target::format` is the version of how `run` reads its bytes: which byte picks a file, how a field
is split, what a `\0` means. Saved inputs are bytes, so a change to the reading changes what they
exercise. A change to how a target reads its bytes bumps its `format` and converts its saved inputs in
the same pull request. A saved bug's input must still fail with the bug put back (check it by hand:
revert the fix, run `<target>_saved`, restore the fix). Every target is at format 1 but `tide`, `from_node` and `semantic`, at format 2 (#2774: they read a mode byte first, and a saved input of format 1 is the same bytes after a `0`), and the language targets, at format 2 (three setting bytes in front of the text: saved inputs of `crates/testdata` get `0 0 0` in front when read, and the files of `seeds/` and `regressions/` were rewritten with them). `kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `datadog`, `falco`, `cql` and `exabeam` are at format 3 (a mode byte in front of the setting, #2769, #2770, #2771, #2772 and #2773: a saved input of format 2 is the same bytes after a `0`, and the files of `seeds/` and `regressions/` of `esql`, `eql`, `falco`, `cql`, `exabeam`, `yara` and `yaral` were rewritten with it; `lucene` draws its fields from the dialect the platform byte names). The targets of `state_rewriters` (`state`, `promotion`, `rewriters`, `docs`) read a mode byte first too, then what their module's header says; the modes that take text take it as it is, so a saved input is readable apart from its first byte or two. `serve` is at format 2 too (a drawn fetching session before what format 1 read), and `cli` at format 3 (#2775): its workspace is drawn by `generate::workspace` from a length byte and that many bytes after the first byte's low bit, where format 2 copied the static corpus workspace. A seed with the bit clear reads the same under both, so the saved seeds of `seeds/cli/` keep their bytes and the new `workspace-*` seeds have the bit set.

## Adding a target

1. Write `fn name(u: &mut Unstructured<'_>) -> arbitrary::Result<()>` in the area's module under
   `src/targets/` and list it in that module's `TARGETS` with `format: 1`. Read the bytes with
   `input::rest` (all of them) or `input::text` (the valid UTF-8 prefix) while the target is one
   function of raw input; later targets build their input from `u` with generators.
2. Add `name: name_saved, name_random;` to `target!` in `tests/replay.rs`
   (`every_target_has_its_two_replay_tests` fails until you do).
3. Put hand-written seeds in `seeds/<name>/`. A language's corpus is read from `crates/testdata`.
   Give the target a class in `xtask/fuzz.toml` (`tests/classes.rs` fails until you do): the
   nightly fuzzes it from then on.

A target is a function of its input alone: no clock, no environment, no files outside a scratch folder.
