# Changelog

Notable changes to the opentide language server, newest first. The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html); before 1.0, a minor version may change diagnostics and settings.

Each version's first paragraph is its summary: the GitHub Release and [opentide.org/releases](https://opentide.org/releases/language-server/) show it above the change lists. How to write a version: [`.agents/skills/engine-release-notes/SKILL.md`](../.agents/skills/engine-release-notes/SKILL.md). Versions before 0.5.0 were tagged after the fact, each on the commit where that stretch of work ended. The crates still said 0.1.0 then, so a binary built from those tags reports 0.1.0, and none of them was published to crates.io.

## [Unreleased]

## [1.6.0] - 2027-01-03

Exclusions in the language server and the engine, and `explain query`: what a query of fourteen languages means, with the translations proved.

### Breaking

#### `opentide-core`

- **A completion's kind is an enum** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). `CompletionItem.kind` is a `CompletionKind`, and `CompletionItem::new` takes one. Its JSON is unchanged.
- **`datasets::Declares` replaces `FIELDS_ONLY_SYSTEMS`** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). It says what a platform's log sources declare to the query checks: datasets, fields only or nothing.
- **A finding carries the dataset it says is undeclared** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). `Diagnostic` has a new public field, `undeclared`: the platform and the name a `[[logsources]]` entry would declare.
- **`PlatformId` is in `opentide_core::platform`** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). `opentide_schema::platforms` still exports it.

#### `opentide-analysis`

- **`InjectedQuery.platform` is a `PlatformId`** instead of its text ([#4704](https://github.com/opentidehq/opentide/issues/4704)).

#### `opentide-kql`

- **`Dialect::platform` returns a `PlatformId`** instead of its text ([#4704](https://github.com/opentidehq/opentide/issues/4704)).
- **Operators that repeat a part return all of them** ([#5222](https://github.com/opentidehq/opentide/issues/5222)). `ast::DistinctOperator::star_arg` is now `star_args`, and `ast::KeywordOperator::operator_option` is `operator_options`.

#### `opentide-schema`

- **`PlatformId::spec` is now `Platform::of`** ([#4704](https://github.com/opentidehq/opentide/issues/4704)).

#### `opentide-workspace`

- **`QueryObject` holds the object's `document`, not its `source`, and owns its fields** ([#4806](https://github.com/opentidehq/opentide/issues/4806)): `QueryCheck::check` takes the objects by value, and `document.source()` is the text `source` was.

#### `opentide-spl`

- **`HeadCommand::number()` is removed** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): `head` takes a condition too, so `HeadCommand::exprs()` returns its arguments, a number among them. `HeadCommand::command_options()` returns `limit=`, `null=` and `keeplast=`.
- **The list of an expression's `IN` is an `ExprList`** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): it holds expressions between commas (`x IN (lower(a), -1)`), and `BinExpr::expr_lists` returns it in place of `BinExpr::value_lists`. A search's `IN` keeps its `ValueList`.
- **The AST's `Stage` has a `MacroStage` variant** ([#5186](https://github.com/opentidehq/opentide/issues/5186)): a macro after a pipe that more follows, which was a `BareSearch` at the start of a pipeline.
- **The AST of `join`, the lookups and catalog commands changes** ([#5186](https://github.com/opentidehq/opentide/issues/5186)).
  - `ArgumentList`: `identifiers`, `strs`, `numbers`, `function_calls`, `macro_calls` and `subsearches` give way to `exprs`, `assignments` and `search_expressions`.
  - `JoinCommand`: `field_names` and `join_dataset` replace `identifiers` and `strs`.
  - `LookupField::field` is a `LookupName`; `LookupAlias` has `lookup_name` and `macro_call`.
  - `OutputlookupCommand` and `InputlookupCommand` list their names with `lookup_words`.

#### `opentide-exabeam`

- **An Exabeam query that its specification refuses is an error** ([#5217](https://github.com/opentidehq/opentide/issues/5217)). These passed, though a part was missing or misplaced: an operator where a value or a term belongs (`a: AND b:"c"`, `a:(b, in)`), a clause word there (`WHERE a:"b" AND LIMIT 5`, `WHERE a: LIMIT 5`), a comma with nothing after it, `RGX_EXTRACT` with its pattern first or with two patterns, `AND`, `OR` or `NOT` as a column, a dotted name after `AS` or `FROM`, a `FOREACH` inside a `FOREACH`, and a bare `*` that touches the next term. Put a value that is an operator's word in double quotes: `country:"IN"`.

#### `opentide-esql`

- **`FILLNULL` and `SAMPLE` values are an `ast::SignedConstant`.** `ast::FillNullCommand::value` and `ast::SampleCommand::probability` return it, because both may have a sign; its `Constant` variant holds what they returned before ([#5359](https://github.com/opentidehq/opentide/issues/5359)). New beside it:
  - `FillNullCommand::default_token`, the `DEFAULT` of `FILLNULL DEFAULT`
  - `FunctionCall::quoted_identifier`, a function's name in backquotes
  - `MmrCommand::unary_expressions`, a value with a sign
  - the `SyntaxKind::DEFAULT_KW` variant

### Added

#### `opentide-lsp`

- **The editor checks each query as deployed, with its exclusions** ([#4455](https://github.com/opentidehq/opentide/issues/4455)). New request `opentide/compiledExclusions` (`{ uri, platform, tenant? }` → `{ variants: [{ tenants, exclusions, compiled }] }`); `opentide/compiledKql` takes an optional `uri`, a rule whose Sentinel exclusions for `tenant` the query then holds. New code lenses over a query (client command `opentide.showCompiledExclusions`, arguments `[uri, platform]`) and on each `exclusions.toml` entry. `exclusion_query` carries related information, and `exclusion_expired` the `Unnecessary` tag.
- **`exclusion_adds_alerts`.** The language server reports an exclusion that could make its rule alert more on the entry's `match` or `raw`, in a rule and in `exclusions.toml`, with `relatedInformation` on the text of the rule that makes it unsafe ([#4740](https://github.com/opentidehq/opentide/issues/4740)).
- **`workspace/diagnostic` in parts** ([#4817](https://github.com/opentidehq/opentide/issues/4817)): a pull with a `partialResultToken` is sent the reports of a large workspace as its files are ready, by `$/progress`, and is then answered with no items. A pull without a token has one answer, as before.
- **`initializationOptions.holdWorkspaceDiagnostics`** ([#4817](https://github.com/opentidehq/opentide/issues/4817)): `opentide lsp` answers a workspace pull with a token only once there is something new, for a client that would pull again after every answer. Off by default. The WASI and browser builds answer at once.
- **Help before `exclusion_adds_alerts`** ([#5013](https://github.com/opentidehq/opentide/issues/5013)). `textDocument/hover` on a rule block's `exclusions` key says which entries the rule takes and where the filter lands; `textDocument/completion` of an entry's `field` offers only the keys on a rule that takes an entry on them alone, and nothing on a rule that takes none.
- **Completion of an exclusion's `field`** ([#5132](https://github.com/opentidehq/opentide/issues/5132)). `textDocument/completion` offers the columns of the query's result on a Sentinel, Defender or Elastic `esql` rule, and the ECS fields on an Elastic rule that reads ECS indices only, where they are known.

#### `opentide-workspace`

- **API: `opentide_workspace::exclusions`** is the KQL exclusion compiler, which `opentide_compile::exclusions` re-exports; `Workspace::compiled_exclusions` and `Workspace::exclusion_file_report` answer what an editor shows.
- **API: `opentide_workspace::exclusions::Reach::limit`** says why a rule's form takes only some entries.
- **API:** `opentide_workspace::exclusions::offered_fields` and `Workspace::offered_exclusion_fields` list the fields a block's exclusions can be on where the filter lands.

#### `opentide-sigma`

- **`opentide_sigma::rule` reads a file as what it says.** `rule::read` gives a file's rules, correlations and filters with typed values, conditions as `and`, `or`, `not` and names, and the place of each part, without the tree ([#4521](https://github.com/opentidehq/opentide/issues/4521)).

#### `opentide-analysis`

- **API: `analyze_queries_parsed`, `tide::analyze_queries_parsed` and `queries::Profiles::check_document`** ([#4806](https://github.com/opentidehq/opentide/issues/4806)): the queries of an object, checked on a parse the caller holds.
- **API: `tide_diagnostics`** ([#4816](https://github.com/opentidehq/opentide/issues/4816)): the diagnostics `analyze` finds in a Tide object, without its tokens and symbols, from a parse the caller holds or from the text.

#### `opentide-spl`

- **`analyze` checks the arguments of commands** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): the error `spl_command_arguments` is what Splunk 10.6.1 refuses in `stats` and its family, `chart`, `timechart`, `tstats`, `dedup`, `rename`, `sort`, `head`, `tail` and four others. `opentide_core::codes::SPL_COMMAND_ARGUMENTS` names it.
- **The function catalog has 17 more `eval` functions** ([#5109](https://github.com/opentidehq/opentide/issues/5109)), each run on Splunk 10.6.1: `completions` and `hover` know `ismv`, `toarray`, `json_delete`, `mvreverse` and others.
- **`analyze` checks the types of `eval` and `where`** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): the errors `spl_type_mismatch` and `spl_function_arguments`, and `spl_unknown_function`, are what Splunk 10.6.1 refuses before a search runs.
- **`analyze` checks `rex` and a backslash before a space** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): `spl_command_arguments` also reports a `rex` pattern with no named group and a broken `mode=sed` expression, and `spl_parse_error` reports `path=C:\dir\ b=1`.
- **`analyze` checks the arguments of more commands** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): `spl_command_arguments` is also what Splunk 10.6.1 refuses in `join`, `lookup`, `inputlookup`, `inputcsv`, `outputlookup`, `foreach`, `spath`, `tojson`, `append`, `appendcols`, `appendpipe` and `convert`.

#### `opentide-schema`

- **API: `opentide_schema::objects::platform::exclusion::is_field_name`** says whether a condition of a platform's block may be on a name.

### Changed

#### `opentide-analysis`

- **`validate`'s queries check reads the tree the workspace loaded** ([#4806](https://github.com/opentidehq/opentide/issues/4806)), instead of parsing each object's text again. The findings are the same.

#### `opentide-workspace`

- **The vocabulary check reads each schema once per process** ([#4806](https://github.com/opentidehq/opentide/issues/4806)), into a table of the fields it checks, instead of once per object.
- **`Workspace::editor_lint` reads no object file again** ([#4816](https://github.com/opentidehq/opentide/issues/4816)): a finding is placed in the text of the parse it was made from. `validate`'s vocabulary check skips the fields an object does not write.

#### `opentide-lsp`

- **The first `workspace/diagnostic` does less work** ([#4816](https://github.com/opentidehq/opentide/issues/4816)): a file no editor has open is analysed from the workspace's own parse, for its diagnostics alone, and its path and text are read from the disk once. The findings are the same.
- **Faster first diagnostics** ([#5057](https://github.com/opentidehq/opentide/issues/5057)). The server starts with about a quarter less processor time. The first file you open gets its diagnostics about 10% sooner on four cores, and about 25% sooner on two.

#### `opentide-kql`

- **A Sentinel table that looks misspelt is a warning until the workspace declares its tables** ([#5200](https://github.com/opentidehq/opentide/issues/5200)). `kql_table_misspelt` rejected queries that read a saved function, such as `ADOAuditLogs`. It stays an error where `visibility.toml` declares a `sentinel` log source, and for a table's name in another case.

#### Across crates

- **`@opentide/lsp-client`, `@opentide/lsp-worker` and `@opentide/wasi-host` are licensed under the EUPL-1.2**, like the rest of opentide. They were MIT, and the versions already published stay MIT.

### Deprecated

#### Across crates

- **The `opentide-syntax` and `opentide-tide` crates are deprecated on crates.io** ([#4880](https://github.com/opentidehq/opentide/issues/4880)). Neither has been part of opentide since 1.2.0. A last version of each says so and has no code; the earlier ones will be yanked when 2.0.0 is released. If you depend on either, use the `opentide` crate. The wheels, npm packages and binaries are not affected.

### Removed

#### `opentide-kql`

- **`compile_kql_query`, `Exclusion`, `LetValue` and `LetNameError` are gone** ([#4452](https://github.com/opentidehq/opentide/issues/4452)). The one KQL exclusion compiler is `opentide_compile::exclusions::compile`; `opentide_kql::filters` says whether a `raw` fragment only filters and which names a query declares.

### Fixed

#### `opentide-lucene`

- **A Carbon Black Cloud network is no longer read as an unclosed regular expression.** `netconn_ipv4:10.20.0.0/24`, the form Carbon Black documents for the netconn IPv4 fields, was reported as `lucene_parse_error` in the Carbon Black dialect ([#4460](https://github.com/opentidehq/opentide/issues/4460)).
- **A `~` after a wildcard term is a warning** (`lucene_fuzzy`), as after a regular expression: Lucene ignores it, whatever follows ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
- **A regular expression with nested repetitions no longer stalls the check.** `(((~(x)){4,27}){2,72}){3,35}` took half a second and some took several. The check now stops at its work budget, with the same findings ([#4869](https://github.com/opentidehq/opentide/issues/4869)).
- **A Carbon Black Cloud network is one term of the query's tree.** `netconn_ipv4:192.168.0.0/24` is read whole, with its own text, by hover and the backtest's planner as by the checks ([#5023](https://github.com/opentidehq/opentide/issues/5023)).
- **A large repeat of the empty string in a regular expression no longer stalls the check** ([#5467](https://github.com/opentidehq/opentide/issues/5467)). `(((()){0}){28332})` took over two seconds; it takes milliseconds, with the same findings.
- **A regular expression that repeats complements is checked in under half the time** ([#5467](https://github.com/opentidehq/opentide/issues/5467)), with the same findings.

#### `opentide-lsp`

- **Sysdig policies and tenant names complete as values** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). Editors showed them with the plain-text icon.
- **The quick fix that declares a dataset no longer reads its name from the message** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). A name with a quote in it was cut short. A finding's `data` now has `undeclared`, with the platform and the name.
- **Two quick fixes no longer write inside a comment, a quoted name or another comparison** ([#4735](https://github.com/opentidehq/opentide/issues/4735)). In rare queries the fix that adds `METADATA` wrote into a comment or a name in backticks, or before the end of the list, and the one that writes `like` for `==` could change an earlier comparison. Where the place is in doubt, the editor now offers no edit.
- **HarfangLab rules are checked as deployed.** The server checks the Sigma and YARA text deploy sends, so rules that were skipped or read differently are now checked, among them:
  - numbers and `null` in dates and references
  - a Sigma log source with no category or service
  - a YARA block with no condition
  ([#4757](https://github.com/opentidehq/opentide/issues/4757))
- **The `METADATA` quick fix no longer writes inside a source or a comment** ([#4846](https://github.com/opentidehq/opentide/issues/4846)). `esql_metadata_id`'s fix read `FROM "a\"b"` as ending at the escaped quote, and `FROM """a""""` one quote early, and put the clause inside the string. A comment within a comment, and spaces around the colon of `cluster : index`, put it in the wrong place too. Such a query now gets the suggestion without an edit.
- **The object index reads the folders `paths.toml` names** ([#4917](https://github.com/opentidehq/opentide/issues/4917)): `workspace/diagnostic`, `workspace/symbol`, references and lenses cover the closed objects of a folder outside `objects/`, as `validate` does, and follow a change of `paths.toml`.
- **A change in the folder a linked `objects/` leads to is indexed** ([#4960](https://github.com/opentidehq/opentide/issues/4960)): `workspace/symbol`, references and lenses follow a `workspace/didChangeWatchedFiles` event that names the file by its real path.
- **`exclusion_lifetime` checks only added or changed entries** ([#5015](https://github.com/opentidehq/opentide/issues/5015)). The server compares each `expires` with the merge base with the default branch and the head commit's date, and `opentide-lsp` does so too. Any change to an entry counts, not only a new `expires`. The server keeps the base between keystrokes and reads it again when HEAD or the default branch moves. With no base it is a warning on today's date.
- **Typing in a large workspace no longer goes over every file to place a finding** ([#5197](https://github.com/opentidehq/opentide/issues/5197)). With 5,000 objects, checking the open file after a key takes 3.7 ms instead of 6.0, and 5.3 in 1.5.2.

#### `opentide-core`

- **A YAML value is read once, by `opentide_core::node::scalar`** ([#4757](https://github.com/opentidehq/opentide/issues/4757)). The loader and the editor's positions use the same reader, proved equal to a reference written from YAML 1.2.2, so the text a diagnostic stands on is the text deploy sends. In a file that does not load yet, an escape such as `\x+1` is no longer read as a character, and a `|+` block of empty lines keeps its line breaks.
- **`falco::flatten_lists` inlines one level, as Falco's `compile_list_infos`**, and `falco::resolve_list` and `falco::value_passes` leave out the empty items at the start of a list ([#5249](https://github.com/opentidehq/opentide/issues/5249)).

#### `opentide-kql`

- **A reserved word used as a bare name is an error in every position.** Only a column read in an expression was checked. An assignment (`extend project = 1`), a `let`, a table, a member (`a.where`), a declared column and the names operators take are too, each with the words Kusto refuses there. The error (`kql_parse_error`) says to bracket the word ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
- **`sort` and `order` need their `by`**, as in Kusto ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
- **Four words are names where Kusto reads them:** `kind` in `mv-expand kind`, `toscalar` in an assignment, and the tables `range` and `let` ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
- **`compile_kql_query` refuses a `let` named by any reserved word.** `string` or `first` was written as it came, and the query failed ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
- **An empty set is an error**, as in Kusto: `in ()`, `in~ ()`, `has_any ()` and `has_all ()` ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
- **`top` takes one sort key.** `top 1 by a, b` is an error, and `ast::TopOperator` has `sort_item` for `sort_items` ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
- **`['f']` is a name wherever Kusto reads one**: a call, a named argument, a parameter, a plugin's column, and the names `let`, `as`, `parse`, `range`, `fork`, `facet`, `partition` and `scan` take. It is one `QUOTED_IDENT`, so `ast::FunctionCall` and `ast::ParseColumn` lose `l_brack_token` and `r_brack_token`, and `syntax::name_text` reads a name without its brackets ([#4879](https://github.com/opentidehq/opentide/issues/4879)).
- **A `QUOTED_IDENT` may hold blanks, comments and any string**: `[ 'f' ]`, `[@'f']`; read it with `syntax::name_text`. In a `dynamic(...)` a bracket is always `L_BRACKET` ([#4938](https://github.com/opentidehq/opentide/issues/4938), [#5000](https://github.com/opentidehq/opentide/issues/5000)).
- **`evaluate`'s output schema is parsed**, as `ast::EvaluateSchema`, and a function another scope stores, `database('d').f(1)`, too ([#4879](https://github.com/opentidehq/opentide/issues/4879)).
- **`typeof` takes one type, or typed columns** (`ast::TableColumn`); `typeof(1)`, `dynamic()` and a keyword called as a table are errors ([#4879](https://github.com/opentidehq/opentide/issues/4879)).
- **KQL: `kql_where_not_first` no longer suggests a change that alters the result.** It told authors to move a filter ahead of `summarize arg_max(TimeGenerated, *) by Id`, which asks for the last matching row instead of whether the last row matches. A filter after a `summarize`, or after a `join` of the default kind, is now reported only when it reads the keys alone. One after `union`, `make-series`, `evaluate`, `partition`, `as`, or a right or full `join` is not reported, nor one that reads a column a `join`, `lookup`, `mv-expand` or `parse-kv` may have made ([#4891](https://github.com/opentidehq/opentide/issues/4891)).
- **11 Azure Monitor columns are no longer `kql_unknown_column`.** The catalog now also has the columns of Microsoft's table schemas in Azure-Sentinel: 44 more on 15 tables, among them `ConditionalAccessPoliciesV2` on three sign-in tables and `ClientIP_` on `OfficeActivity` ([#5168](https://github.com/opentidehq/opentide/issues/5168)).
- **More of the queries Kusto accepts parse** ([#5200](https://github.com/opentidehq/opentide/issues/5200)). Each form was checked against Microsoft's own parser:
  - a name that starts with a digit (`3rdPartyApp = countif(...)`)
  - `join ... where` in place of `join ... on`
  - `datatable() []`, and timespans such as `5millis` and `5micros`
- **Columns Kusto names itself are known** ([#5200](https://github.com/opentidehq/opentide/issues/5200)). `make_bag(p)` makes `bag_p`, and a function that returns several values, such as `series_decompose_anomalies(l)`, makes a column for each. They were reported as `kql_unknown_column`.
- **A function's parameter in `in (...)` is not reported as a table** ([#5200](https://github.com/opentidehq/opentide/issues/5200)).
- **Every operator is read as Kusto reads it.** All short queries of each operator were put to Microsoft's parser and to ours, and the wrong verdicts are gone ([#5222](https://github.com/opentidehq/opentide/issues/5222)).
  - Accepted now: `count as Name`, `search * and "x"`, `distinct *, b`, `parse-kv ... with ()`, a hint after `take`, `limit` and `sample`, several options of `consume`, and `(a) + 1` or `(a) == b` where a table could stand.
  - Errors now: `parse-kv` without its columns, a `dynamic([...])` that ends in a comma, a `datatable` value or a parameter's default that is computed, `let f = view()` without a body, `externaldata` after a pipe, an unknown `hint.x`, and a computed `render` property.
- **`count as Name` names its column**, and `distinct *, x = 1` keeps every column and adds `x` ([#5222](https://github.com/opentidehq/opentide/issues/5222)).
- **`arg("").Resources` and `adx("…").T` are tables**, as those of `workspace("…")` are ([#5288](https://github.com/opentidehq/opentide/issues/5288)).
- **`dynamic(...)` takes typed values**: `dynamic({"at": datetime(2024-01-01)})`, `dynamic([1d])`, another `dynamic(...)` ([#5288](https://github.com/opentidehq/opentide/issues/5288)).
- **A function takes a piped table in parentheses**: `f((T | where a == 1))` ([#5288](https://github.com/opentidehq/opentide/issues/5288)).
- **An operator's name with a hyphen is one word**, as Kusto reads it: `where top-nested == 1` is an error that says to write `['top-nested']`, where it was read as `top - nested`; `top-nestedb` is a subtraction and was an error ([#5314](https://github.com/opentidehq/opentide/issues/5314)).
- **A comparison may compare another**, as in Kusto: `where Account has "x" == true` and `where a > 4 == false` were errors. `==`, `in` and `between` bind last, then `<` and its kind, each once ([#5346](https://github.com/opentidehq/opentide/issues/5346)).
- **String operators bind tighter than arithmetic**, as in Kusto: `a has b + c` is read as `(a has b) + c`, and `a has b + c has d` is no longer an error ([#5346](https://github.com/opentidehq/opentide/issues/5346)).
- **A misplaced `*` is an error**, as in Kusto: `where 1 + * == 2` and `where -* has "x"` were accepted ([#5346](https://github.com/opentidehq/opentide/issues/5346)).
- **`has_ipv4`, `has_ipv4_prefix`, `has_any_ipv4` and `has_any_ipv4_prefix` are functions only**, as in Kusto: `where s has_ipv4 "10.0.0.1"` was accepted and failed to deploy. Write `has_ipv4(s, "10.0.0.1")` ([#5347](https://github.com/opentidehq/opentide/issues/5347)).
- **`like`, `notlike`, `likecs` and `notlikecs` are read**, as Kusto reads them: old names of `contains` and its relatives, without wildcards. `kql_deprecated_operator` warns and names the current one ([#5347](https://github.com/opentidehq/opentide/issues/5347)).
- **`materialize(...)` is refused where Kusto refuses it.** It must be the whole value of a `let`: `materialize(T) | take 1`, `join (materialize(T))`, `toscalar(materialize(T))` and `let x = materialize(T) | take 1;` were accepted and failed to deploy ([#5370](https://github.com/opentidehq/opentide/issues/5370)).
- **KQL: a bracketed name reads after a keyword used as a column, however often** ([#5430](https://github.com/opentidehq/opentide/issues/5430)). A query with five or more names such as `step ['a']` or `on ['a']` was refused, and so was `['database']('d').T` after `join kind=inner`. A name with a line break in it is now refused with blanks inside its brackets too, as in Kusto.
- **A function is no value of a function's body**, as in Kusto: `let f = () { () { 1 } }; f()` and `let f = () { view() { T } }; f()` were accepted. One `kql_parse_error` says to name the function first ([#5431](https://github.com/opentidehq/opentide/issues/5431)).
- **A `view()` that ends a body is a call**, as in Kusto: `let f = () { view() }; f()` and `{ view() | take 1 }` were errors ([#5431](https://github.com/opentidehq/opentide/issues/5431)).
- **`search *` may stand right before a `}`**, as in Kusto: `let f = () { search * }; f()` was an error ([#5432](https://github.com/opentidehq/opentide/issues/5432)).
- **KQL: a function takes a piped table whose source stands in parentheses** ([#5450](https://github.com/opentidehq/opentide/issues/5450)). `f(((T) | take 1))` was reported as a parse error, where `f((T | take 1))` was read.
- **KQL: `partition` refuses a `dynamic` list that never opens** ([#5480](https://github.com/opentidehq/opentide/issues/5480)). `T | partition by k in dynamic x 5) (take 1)` was accepted, and Kusto refuses it.
- **A bracketed name parses as the value of any option** ([#5512](https://github.com/opentidehq/opentide/issues/5512)), as in Microsoft's parser: `summarize hint.shufflekey=['a b'] count() by ['a b']`. Where the option names no column (`getschema kind=['csl']`) the error is now the analysis's, and says to leave out the brackets.
- **The parser refuses what Microsoft's refuses** ([#5513](https://github.com/opentidehq/opentide/issues/5513)):
  - `print`, `union`, `range`, `search` or `find` on the right of a `join` or `lookup` without parentheses;
  - `*1d`, `kind*` and `*long` as a column or table pattern;
  - a keyword as an option's value (`union withsource=where`), and an option `externaldata` does not have;
  - a `hint.*` that `mv-expand`, `mv-apply` and `make-series` do not know;
  - a table's type in `parse`, and in `render` a signed title or a computed value (`xmin=(1)`).
- **A `join` or `lookup` names the right side's columns past the names of both sides.** Beside `k, a`, the right side's `k, a, a1` are now `k1, a2, a1`, as Kusto gives them, where the schema had `k1, a1, a11`: a correct use of `a2` is no longer reported as an unknown column ([#5963](https://github.com/opentidehq/opentide/issues/5963)).
- **The columns after `join kind=anti` are the left side's alone**, as after `leftanti`, its other name. The right side's were listed too ([#5969](https://github.com/opentidehq/opentide/issues/5969)).
- **The columns after `mv-expand with_itemindex` are the ones Kusto gives** ([#6000](https://github.com/opentidehq/opentide/issues/6000)). The number's column comes after the expanded lists. Where its name is taken it is `k1`, `k2`, …, so a later `| where k1 > 0` is no longer reported as an unknown column.
- **The columns after `mv-expand` or `mv-apply` of two lists of one name are the ones Kusto gives** ([#6110](https://github.com/opentidehq/opentide/issues/6110)). The later list's column is `x1`, `x2`, …, so a later `| where x1 > 0` is no longer reported as an unknown column.

#### `opentide-datadog`

- **A field with no value before `CIDR(…)` is an error** ([#4821](https://github.com/opentidehq/opentide/issues/4821)). `@a: CIDR(@ip, 10.0.0.0/8)` was read as the value `CIDR` and a group. As before `@a: @b:c`, the message is that a value is expected after `:`.
- **An attribute with an escaped space is read in `CIDR(…)`** ([#5019](https://github.com/opentidehq/opentide/issues/5019)). `CIDR(@net\ ip, 10.0.0.0/8)` was a syntax error.
- **Checking and colouring a Datadog query costs 6% fewer instructions** ([#5198](https://github.com/opentidehq/opentide/issues/5198)), and 8% fewer allocations, on Datadog's 2,895 published queries. The findings are the same.

#### `opentide-eql`

- **`in~(…)`, `like~(…)` and `regex~(…)` with nothing before them are syntax errors**, as in Elasticsearch ([#4821](https://github.com/opentidehq/opentide/issues/4821)). They were read as calls and reported as unknown functions.
- **A block comment ends where Elasticsearch ends it, however many `/*` it holds** ([#5466](https://github.com/opentidehq/opentide/issues/5466)). Past a limit, a comment with nested openers ended at its first `*/`, so text added further down could change how the lines above it were read.

#### `opentide-esql`

- **The keyword of `RENAME` and `ENRICH` is no name in it.** `as` in `RENAME`, `with` in `ENRICH`, and `on` as an `ENRICH` policy are errors, as in Elasticsearch; in backquotes the first two are names ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
- **ES|QL: a name pattern may start with `@*` or `_*`.** `KEEP @*`, which Elasticsearch accepts, was reported as an error ([#4951](https://github.com/opentidehq/opentide/issues/4951)).
- **Queries Elasticsearch accepts are no longer syntax errors**: a signed number after `:` and in a
  map (`field : -1`, `{"boost": -1}`), a quoted name and `*` in one pattern (`` KEEP `my-field`* ``),
  a quoted type, and names that are keywords only in other commands (`MV_EXPAND first`,
  `CHANGE_POINT with`). ([#5221](https://github.com/opentidehq/opentide/issues/5221))
- **Queries Elasticsearch refuses are now syntax errors**: a command's own keyword as a name
  (`FROM metadata`, `ENRICH with`, `LOOKUP JOIN as ON a`), arrays of mixed types, an `ENRICH` mode
  apart from its policy, `PROMQL` without a query, and wrong operands of `CHANGE_POINT`,
  `HIGHLIGHT`, `DENSE_VECTOR`, `MMR` and `FUSE`.
  ([#5221](https://github.com/opentidehq/opentide/issues/5221))
- **The diagnostics agree with Elasticsearch on more queries.** A function's name in
  backquotes (`` `abs`(x) ``), `FILLNULL -1 ON x` and `FILLNULL DEFAULT ON x` no longer fail. A cast
  as a `LIKE` pattern (`x LIKE ("a*"::keyword)`) no longer fails either: it needs Elasticsearch 9.6
  or later, and an information diagnostic says so. `LIMIT 1.5`, `SAMPLE 2`, `MMR` with a `LIMIT` of
  0, a parameter in `METADATA`, a number with a sign in a `SET`, a `SET` with no query after it, and
  a `/` in the name of a remote index or of a `LOOKUP JOIN` index, which Elasticsearch refuses, are
  now errors. In `PROMQL`, a parenthesis or a `|` in a single-quoted string or a comment no longer
  ends the query (`PROMQL rate(a{b='('}[5m])`).
  ([#5359](https://github.com/opentidehq/opentide/issues/5359))
- **A block comment ends where Elasticsearch ends it, however many `/*` it holds** ([#5466](https://github.com/opentidehq/opentide/issues/5466)). Past a limit, a comment with nested openers ended at its first `*/` and the rest of the comment was read as the query.

#### `opentide-yaral`

- **A search that starts with a word such as `rule_name` is checked as a search.** It was taken for a rule, and `yaral_section_missing` asked for its `meta` and `condition` sections. A comment before a rule the parser can't read no longer makes a search of it either ([#4878](https://github.com/opentidehq/opentide/issues/4878)).
- **A comment inside a function's name is no part of the name** ([#5055](https://github.com/opentidehq/opentide/issues/5055)). `strings. /* c */ concat(…)` got `yaral_unknown_function`, and no hover.
- **YARA-L searches take `left join` and `right join`** ([#5218](https://github.com/opentidehq/opentide/issues/5218)). `left join $e1.principal.hostname = %hosts.name` was reported as two unknown UDM fields. A detection rule has no such keyword, and says how to write the join instead.
- **A condition may count a data table** ([#5220](https://github.com/opentidehq/opentide/issues/5220)). `$e and #hosts >= 0` was refused as `yaral_undefined_variable`, though `events` reads `%hosts.name`.
- **Arithmetic after `nocase` or `in %list` is an error** ([#5219](https://github.com/opentidehq/opentide/issues/5219)). `$e.principal.hostname = "x" nocase + 1` had no finding.
- **A join outside the events is an error** ([#5218](https://github.com/opentidehq/opentide/issues/5218)). Nothing read a `cross join` in `outcome` or `condition`, and `yaral_parse_error` now says where it belongs.

#### `opentide-spl`

- **A negation takes the whole comparison** ([#4953](https://github.com/opentidehq/opentide/issues/4953)): the tree of `where NOT a = 2`, also with `not` or `!`, is the negation of `a = 2`, as Splunk reads it. It was `NOT a`, compared with 2.
- **`where !(…)` and `mvexpand "field"` parse** ([#4953](https://github.com/opentidehq/opentide/issues/4953)): a `!` directly after `where` negates, and the field of `mvexpand` may be in quotes. Both were syntax errors.
- **SPL's lexer follows Splunk 10.6.1.** White space is ASCII's six characters. A comment ends at the
  first three backticks. A macro call takes spaces and tabs before its name and before its closing
  backtick. A backslash in a string takes a line feed. An `EvalCommand` may hold an expression that
  starts with a macro, which `EvalCommand::exprs` returns.
  ([#5018](https://github.com/opentidehq/opentide/issues/5018))
- **SPL's lexer keeps an escaped backtick in its word.** A backtick after an odd run of backslashes
  neither opens a macro nor ends its arguments, unless it starts a run of three (a comment).
  ([#5020](https://github.com/opentidehq/opentide/issues/5020))
- **Every word is a field name in a command's arguments.** An `Identifier` may hold any `FIELD_WORD`,
  such as `größe`, `a\b` or `-a.b`, and the quotes inside a word (`user's`).
  ([#5043](https://github.com/opentidehq/opentide/issues/5043))
- **A field in double quotes, and extra commas in a list, parse** ([#5084](https://github.com/opentidehq/opentide/issues/5084)): `sort`, `join`, `makemv`, `regex` and `fieldformat` take `"Display Name"`, and a list of fields takes a comma before, after or twice between its fields, as Splunk does. A `SortItem` may hold a `Str`, and a `Comparison`'s field is a `NameOrString`.
- **SPL's lexer keeps an escaped punctuation character in its word.** A parenthesis, a bracket, a `|`, a
  comma, `=`, `<`, `>` or `!` after an odd run of backslashes ends no search word, as in Splunk.
  ([#5099](https://github.com/opentidehq/opentide/issues/5099))
- **Commas between search terms, and wildcard fields in a comparison, parse.** A trailing backslash and
  a stray `IN` no longer do. A `FieldRef` may hold a `Glob`.
  ([#5106](https://github.com/opentidehq/opentide/issues/5106))
- **`parse` takes the arguments Splunk takes** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): a condition in `head`, an `eval(...)` of aggregates in `chart`, `limit=` in `tail`, options of `dedup` after `sortby` and with a number or a text as value, options of `makemv` after its field, and `rex field="..."`.
- **A comma that joins two search words separates them** (`error,fatal`). After a comparison's value it
  is still an error, whose message names `IN (a, b)`.
  ([#5116](https://github.com/opentidehq/opentide/issues/5116))
- **`parse` takes a macro that more follows, and a field named `search`** ([#5186](https://github.com/opentidehq/opentide/issues/5186)): `` | `m` a=1 `` is a `MACRO_STAGE` node, and `search=5` at the start of a query is a term.
- **`parse` takes more of what Splunk takes** ([#5186](https://github.com/opentidehq/opentide/issues/5186)): a dataset as a `join`'s source, commas and macros in the lookups, calls as fields of `join`, `lookup` and `foreach`, and one assignment in `fieldformat`. `metasearch` and `inputcsv`'s `where` are read as a search.
- **`analyze` reports more of what Splunk refuses** ([#5186](https://github.com/opentidehq/opentide/issues/5186)): `foreach mode=json_array` with no field, a `fieldformat` that is not one assignment, `metasearch AND`, and a `transaction` filter's `eval(...)` that is no condition.
- **SPL: `stats`, `chart`, `timechart` and `tstats` take more of what Splunk takes.** A `reset_before` or `reset_after` condition is read as `eval` reads it (`reset_after=a-b>1`, `(a=1)AND(b=1)`), `by sum(b)` groups by that field, `stats by host` is no longer an empty command, `geostats` takes several `by` fields with `translatetoxy=f`, and a chart's `where` may hold options alone. ([#5186](https://github.com/opentidehq/opentide/issues/5186))
- **SPL: more of what Splunk refuses is reported**: an option a command does not take or takes once, a reset condition that a blank cuts or that runs into the next word, a chart's `where` or `limit` that cannot rank or cut series, `by"host"`, an open `PREFIX(` outside `tstats`, a `tstats` `span` with no `_time`, an aggregate `mstats` does not have, and `stats sum(a) by sum(a)`. ([#5186](https://github.com/opentidehq/opentide/issues/5186))
- **SPL: `table`, `fields`, `rename`, `dedup`, `sort`, `rex` and their like take more of what Splunk takes.** A field's name goes to the next blank or comma (`table sum(bytes)`, `fields a>b`, `rename sum(*) as *`), `rename` takes `to` and `->` as it takes `as`, `rex` takes a pattern without quotes, and the options and the count of `dedup` and `sort` may stand among the fields. ([#5186](https://github.com/opentidehq/opentide/issues/5186))
- **SPL: more of what Splunk refuses is reported**: an option that `fillnull`, `mvexpand` or `makemv` does not take, an option written twice, a blank beside an option's `=`, `makemv` with both `delim` and `tokenizer`, `num()` with no field in `sort`, `rename "a"as b`, `mvexpand 'a b'` and `mvexpand ( a )`. ([#5186](https://github.com/opentidehq/opentide/issues/5186))
- **A negation is read as Splunk reads it.** `not (a=1)` negates in any case of the word, and `NOT(a=1)`, whose parenthesis touches it, is a `FUNCTION_CALL`, reported as `spl_unknown_function`. After a negated comparison only `AND`, `OR` and `XOR` go on: `NOT a=1=2` is `spl_parse_error`. ([#5227](https://github.com/opentidehq/opentide/issues/5227))
- **About 1,000 nested negations no longer abort a 1 MB stack** ([#5227](https://github.com/opentidehq/opentide/issues/5227)). Each negation in `eval` and `where` is a level of `max_depth`, so `NOT f(NOT f(...` stops at 512 with one `spl_parse_error`.
- **SPL: numbers are read as Splunk reads them.** `1e5`, `1.5e-3`, `1.` and `.5e3` in `eval` and `where` are no longer `spl_parse_error`. ([#5291](https://github.com/opentidehq/opentide/issues/5291))
- **SPL: more of what Splunk refuses is reported**: a number that is none or too large (`1.2.3`, `1e`, `1e309`), a point that joins right after a number (`5.b`: write `5 . b`), and, in an expression, a name with a `:` (`a:b`: write `'a:b'`) or that goes on after a point and a number (`a.0.b`: write `'a.0.b'`). ([#5291](https://github.com/opentidehq/opentide/issues/5291))
- **In an expression `number` is one token with its point and exponent** (`1.5e-3`, and a malformed `1.2.3`), and a `Number` node may end in a `.` (`1.`): read the value from the node's text. ([#5291](https://github.com/opentidehq/opentide/issues/5291))
- **`TERM(...)` and `CASE(...)` read their text to the first `)`**, past blanks, macros and subsearches, and a backslash takes the character after it. `TermClause`, `CaseClause` and `PrefixClause` have `term_texts()`, `macro_calls()` and `subsearches()` in place of `term_text()` and `macro_call()`. `TERM (a)`, with a blank, is a word and a group. ([#5313](https://github.com/opentidehq/opentide/issues/5313))
- **A `Value` can be a `TermClause`, a `CaseClause` or a `Subsearch`** (`x=TERM(a)`, `x IN (CASE(a))`, `index=[search b]`). ([#5313](https://github.com/opentidehq/opentide/issues/5313))
- **A word takes the empty parentheses that touch it** (`a.b()`), as a wildcard did. ([#5313](https://github.com/opentidehq/opentide/issues/5313))
- **New `spl_parse_error`s, for what Splunk refuses**: a list after a comparison operator (`x=(a)`), `f()` as a field or in a list, `IN` as a value, and a `by` with no term before it in the `where` of `tstats`. ([#5313](https://github.com/opentidehq/opentide/issues/5313))
- **Commas and `TERM(` are read as Splunk reads them**: in the `where` of `tstats`, `mstats` and `inputlookup` a comma separates terms (`index=a,sourcetype=b`), but in a subsearch, and `TERM(` or `CASE(` right after a comma is a word and a group, but in parentheses and in such a `where`. ([#5313](https://github.com/opentidehq/opentide/issues/5313))
- **SPL: no truncation warning for a word of the first search** ([#5592](https://github.com/opentidehq/opentide/issues/5592)): with no leading `|`, the first stage is search terms, so `transaction=a` or a leading word `join` no longer raises `spl_subsearch_truncation`. A stage after a `|`, and a command that starts a subsearch, still do. The wildcard, leading-`NOT`, search-operator and tag checks read that stage as a search too, so `append *fail` now warns about its wildcard.
- **SPL: valid `stats`, `chart`, `timechart` and `tstats` searches are no longer refused.** A comma ends an option's value (`limit="5",count`, `current=f,window="5"`), an option may follow a comma in `by` (`by _time, span=1h`), `tstats` and `mstats` read `groupby` as `by`, and a chart's `where` over several aggregates may compare with a word (`where sum > x`), which Splunk does not read. ([#5639](https://github.com/opentidehq/opentide/issues/5639))
- **Four kinds of valid Splunk searches are no longer refused** ([#5653](https://github.com/opentidehq/opentide/issues/5653)): a `+` before a text or a condition (`where a=+"x"`); a number beside a text in quotes in the condition of `streamstats`' `reset_before` and `reset_after` (`reset_after=(1="x")`); a name for two results, or a field grouped by twice, with `tstats prestats=t`; and a name with a value given twice in `sort` (`sort a=1 a=1 b`), which is a key there. Splunk 10.6.1 takes them. They were `spl_type_mismatch` and `spl_command_arguments`.
- **SPL: signature help, hover and completion find the command as the parser does** ([#5656](https://github.com/opentidehq/opentide/issues/5656)): after a `"` that never closes, a `|` followed by a command's name starts a new stage, so help there is that command's and not that of a call left open before it. Any other `|` or bracket there is part of the string being typed, as in a regular expression. An escaped `\|`, `\(` or `\"`, and a `|` or a parenthesis in a `'` string, are text.
- **A pipe or a comma may touch a `reset_before` or `reset_after` condition** ([#5902](https://github.com/opentidehq/opentide/issues/5902)): in `streamstats count reset_after=(a=1)|search src_ip=10.0.0.0/8`, and after a condition in quotes, the searches after the pipe were read as an expression, and valid ones were syntax errors. The same held for a comma, as in `reset_after=(a=1),dc(a-b)`.

#### Across crates

- **Typed tree accessors no longer return another child's token** ([#4970](https://github.com/opentidehq/opentide/issues/4970)). In the trees of Exabeam, Falco, KQL, S1QL and Sigma, where a node has two children of the same token kind, the second one's accessor returned the first. `Call::arguments` in Exabeam began with the function's name, and `Aggregation::group` in Sigma was the counted field.

#### `opentide-sigma`

- **A line at the column of a colon with no key before it is no text of the value** ([#5053](https://github.com/opentidehq/opentide/issues/5053)). After `: |`, a comment was read as the value's text, and a finding on the document covered it.
- **A tag left open (`!<` with no `>`) ends with its line** ([#5468](https://github.com/opentidehq/opentide/issues/5468)). It took in the line break, so the next line was not read as a line of its own, and a rule got other findings with LF line endings than with CRLF.

#### `opentide-s1ql`

- **A second comparison operator is a syntax error wherever it stands.** `x and a = 1 = 2`, `x a = 1 = 2` and `a in ('b') + 1` had no error, in a rule and in a hunt, where `a = 1 = 2` was `s1ql_parse_error` ([#5073](https://github.com/opentidehq/opentide/issues/5073)).
- **A method follows any operand it touches in a rule body, as in a hunt.** `resources[*].name.len() > 40` was `s1ql_parse_error` ("an empty group"), and `tags[*].contains('x')` was read as a field and a string; it is `s1ql_unknown_function` now, because a rule body has no array methods. The tree has a `METHOD_CALL` for them, and for `(a + b).len()` and `array_get(tags, 0).name`. No accessor follows such a path in a rule body, as in a hunt: `f(x).b[*]` is `s1ql_parse_error` ([#5101](https://github.com/opentidehq/opentide/issues/5101)).
- **An unquoted glob in a hunt is no path of its `*`.** `| filter tgt.file.name != *.exe` was read as one value, `*.exe`, and passed; it is a comparison with `*` and a name, as in a rule, and is `s1ql_not_star` ([#5101](https://github.com/opentidehq/opentide/issues/5101)).
- **A hunt's subquery may start with a literal.** `a in (5 > 3 | group 1 by a)` and `a in ('x' contains 'y' | group 1 by a)` were `s1ql_parse_error`, because the parser took the parentheses for a list; so was one that starts with a `+` or an operator word. A mistake such as a missing comma (`a in ('x' 'y')`) is told what a list and what a subquery look like ([#5196](https://github.com/opentidehq/opentide/issues/5196)).
- **A named subquery in a `group` is `s1ql_named_subquery`, and so is one after `=`.** `| group n = (a = 1 | group 1 by b)` was `s1ql_parse_error`, where `let` and `columns` gave the check's own code. `| let n = b = (a = 1 | limit 1)` passed: a query in parentheses is a value of `in` alone ([#5196](https://github.com/opentidehq/opentide/issues/5196)).
- **Many quoted names on one long line are read in linear time.** Each backtick read the rest of its line again, so a one-line query with thousands of them slowed down with the square of its length.

#### `opentide-workspace`

- **What a linked folder does not hold is missing, not broken** ([#5127](https://github.com/opentidehq/opentide/issues/5127)): `FileSystem::kind_if_present` and `read_if_present` returned an error for a path whose nearest existing folder was a symbolic link, so the configuration of a workspace opened through one did not load.

#### `opentide-falco`

- **A backspace before or after a tuning's `and` or `or` is a blank.** Falco skips one as it does a space, so a condition appended to a rule may start with `and` and a backspace, or have one before its `and`. Both were reported as a syntax error ([#5183](https://github.com/opentidehq/opentide/issues/5183)).
- **Lists expand as Falco expands them, one level deep.** A list that names another list takes that list's items as written, so in a chain of three lists the innermost name stays a value. Empty items at the start of a list leave nothing. Falco limits no expansion; opentide expands a condition to 8 MiB (256 MiB written over all its lists, 8 MiB of items in one list), and past that the condition is a `falco_parse_error` and an exception that writes one is a `falco_exception` ([#5249](https://github.com/opentidehq/opentide/issues/5249)).
- **A quoted string that holds a NUL character is a syntax error.** Falco reads a string to the first NUL, so it never finds the closing quote and refuses to load the rule. `len("\0") = 1`, with a real NUL, was accepted ([#5266](https://github.com/opentidehq/opentide/issues/5266)).
- **An empty list at Falco's nesting limit is refused.** Inside 31 levels of `a and(`, Falco answers `proc.name in ()` with `parser fatal error: recursion is unbalanced`. It was accepted ([#5267](https://github.com/opentidehq/opentide/issues/5267)).
- **The check of exceptions gives Falco's answers in five more places** ([#5458](https://github.com/opentidehq/opentide/issues/5458)). `exceptions::check` refuses `comps` given as one text beside a list of one field, an empty list of `fields`, and an empty text in `fields`, `comps` or `values`. It takes an empty list of `comps` as an absent one, and a list inside a list of values as Falco writes it.

#### `opentide-parse`

- **A parser makes room for its events from the number of tokens** ([#5198](https://github.com/opentidehq/opentide/issues/5198)), so the list grows once at most in most parses.

#### `opentide-cql`

- **CQL takes every argument name CrowdStrike's grammar does.** `$enrich(user-name=x)`, `eval(#host = 1)`, `eval(404 = 1)` and `?{#host=*}` were reported as `cql_parse_error` ([#5216](https://github.com/opentidehq/opentide/issues/5216)).
- **CQL takes every parameter name CrowdStrike's grammar does.** `a=?*`, `a=?+a`, `a=?:a` and `a=?a/b` were reported as `cql_parse_error` ([#5295](https://github.com/opentidehq/opentide/issues/5295)).
- **CQL reports an array element that assigns no function call.** `[x := 1]` and `groupBy(a, function=[x := a+b])` passed, though CrowdStrike's grammar refuses them. They are now a `cql_parse_error` ([#5296](https://github.com/opentidehq/opentide/issues/5296)).

#### `opentide-exabeam`

- **An Exabeam field whose name starts with a keyword is no longer refused** ([#5217](https://github.com/opentidehq/opentide/issues/5217)): `from-host:"x"`, `web in-reply:"x"`. Nor are blanks around the dot of a context table (`user IN "table" . "column"`).

#### `opentide-lower`

- **ES|QL: `BUCKET` of a number gives what Elasticsearch gives.** `BUCKET(f, 0.1)` of `12.0` was
  `11.9`, and is `12.0`: the quotient is rounded to a double before its floor is taken, as
  Elasticsearch's `Bucket.java` does. A negative width (`BUCKET(n, -5)`) and a width of 0 (null) are
  lowered, where they were an engine call ([#5242](https://github.com/opentidehq/opentide/issues/5242)).
- **ES|QL: a span in a text may have a sign.** `TO_DATEPERIOD("-3 days")` and
  `TO_TIMEDURATION("+3 hours ")` are spans, as in Elasticsearch, where they were an engine call
  ([#5242](https://github.com/opentidehq/opentide/issues/5242)).
- **ES|QL: `IN` of one value beside `TO_LOWER` or `TO_UPPER` is compared as Elasticsearch compares it** ([#5242](https://github.com/opentidehq/opentide/issues/5242)). `WHERE "k" IN (TO_LOWER(s))` and `WHERE TO_LOWER(s) IN (CONCAT("", "k"))` kept a row whose `s` is the Kelvin sign (U+212A); Elasticsearch, which compares with the letter case of ASCII ignored and does not compute the call, does not. Such an `IN` is now read as `==` of the same sides is, and an `IN` of tuples against a query asks the engine as a box that depends on its arguments alone.
- **ES|QL: a list of one truth value is that value as a condition** ([#5242](https://github.com/opentidehq/opentide/issues/5242)). `WHERE [true]` keeps the rows, as Elasticsearch 9.5.6 does; the module held no row.
- **SPL: `stats count()` is no longer read as `stats count`** ([#5244](https://github.com/opentidehq/opentide/issues/5244)): Splunk reads `count()` as `count(*)`, a column for each field, and refuses it with `as`. The stage is now a box that Splunk answers, where a count of the rows was given.
- **SPL: `n.2.5`, a plus sign and a field beside a list give what Splunk gives** ([#5244](https://github.com/opentidehq/opentide/issues/5244)): in `eval` and `where`, a name with points puts the field and the number after the first point together (`n.2.5` is `n` and `2.5`, "52.5" where `n` is 5). It put `n`, `2` and `5` together. A plus sign before a value is that value (`+lower(s)` is the text), where it was added to `0`, which gave nothing for a text. A field and a list compare as texts (`n=split(m, ",")` holds for `5` and `5,7`, and not for `5.0`), where numbers were compared. A number that is computed is never equal to a text that is made (`len(s)="5"`), and `_time` beside a field that holds a text compares as texts. `Lowered::guessed` lists the comparisons that Splunk decides by the type a value has in a row (`coalesce(a, 5)="5"`): the module says what holds for most rows. What is proved of `eval` and `where` holds where it and `Lowered::large` are empty.
- **A YARA-L query is lowered as Google's pages say in these cases** ([#5246](https://github.com/opentidehq/opentide/issues/5246)).
  - An entity of the graph is bounded only by the ends of `metadata.interval` that it has, from its start and before its end. `yaral:interval_edges` is no open value any more.
  - An aggregate leaves out a row whose events are all absent only where its argument has no value with their fields missing, under the open value `yaral:absent_values`. One that reads data tables alone has no such test: a missing argument is left out as it is, and the default of a `coalesce` counts.
  - A `group` in a sliding window has no `$pivot` key, only the bounds of the window.
  - Below the `group` of a query whose events may be absent stands a filter that the events of each thing of `match` are there. Of a rule without `allow_zero_values` another filter asks for a value of each thing of `match` that no test of a zero value is of, as a whole time or a data table's column; else an event without the field is in the group of the missing value.
  - The join of two variables of events, or of detections, tests that they are two, under the open value `yaral:same_event`.
  - The rows of `detection.` are in each hop window that their `time_window` overlaps, and in the other windows by the open value `yaral:detection_windows`.
  - `window.median` and `window.range` give floats, of whole numbers too: `2.0`, where they gave `2`.
  - The order of `window.last` has a value that stays missing first, so it is not the last. An absent integer is 0 there, as before.
  - `earliest` and `latest` read their `min` or `max` through a `bin` of a microsecond, under the open value `yaral:microsecond_round`.
  - The columns behind `select` and `unselect` have `metadata.enrichment_state` in a search of single events, and `metadata.entity_type` and `metadata.interval.start_time` in one of entities. Those behind `select` have them too where the one event or entity is joined to data tables.
  - `arrays.min` and `arrays.max` give floats, of whole numbers too: `2.0`, where they gave `2`.
  - A grouped field beside a regular expression or a reference list is the tests of its fields, where it was a box.
  - The number of a variable of a data table is that of its rows, where it was a box.
  - `dedup` on a repeated field is a box, where it was a `keep` for each list.
  - Two `limit` or two `dedup` sections are a box (`yaral.limit`, `yaral.dedup`), and so is a line of `outcome` that assigns no variable, as `($n = 1)` (`yaral.outcome`), which was left out.
- **A YARA-L call that has no value is the box `yaral` of the whole call, as the meaning says.** A function the profile does not know, a call with a named argument, a word or `*` beside a function that takes none, `nocase` after a function but `re.regex`, and a time zone that the page refuses (`PST`, `EST`, a name without an area) were boxes named after the function, or, for `nocase`, were lowered with a letter case the pages do not give ([#5246](https://github.com/opentidehq/opentide/issues/5246)).
- **`timestamp.get_*` and `timestamp.as_unix_seconds` use `GMT` where the call names no zone, as the page says, and a first argument that is no whole number is the box.** The default was `UTC`, which semantics reads differently from `GMT`.
- **A YARA-L test used as a value is `true` or `false`, never no value.** Where the vendor's answer for a part of the test is no value, `not f($e.principal.port)` in an outcome had none either; the test does not hold then, so it is `false` ([#5246](https://github.com/opentidehq/opentide/issues/5246)).
- **A YARA-L call with an argument more than its function takes is a box with all of its arguments.** `timestamp.get_hour($e.metadata.event_timestamp.seconds, "UTC", $e.target.hostname)`, the other `timestamp.get_*` functions, `math.round(x, 2, y)` and `cast.as_string(x, "d", y)` lowered the call of the arguments the page names and dropped the last one without a word, so a field that the answer depends on was not read ([#5453](https://github.com/opentidehq/opentide/issues/5453)).
- **A KQL `join` or `lookup` gives no two columns one name.** Beside `k, a`, the right side's `a` and `a1` both became `a1`; they are `a2` and `a1` now ([#5963](https://github.com/opentidehq/opentide/issues/5963)).
- **KQL: a text that a row lacks is `""` after an `inner` join too, under the name that the join gives it.** It was so only after the outer kinds ([#5964](https://github.com/opentidehq/opentide/issues/5964)).
- **KQL: each list of an `mv-expand` or `mv-apply` is read of the row as it came.** One that an earlier list names was read with the type of that one's elements ([#5987](https://github.com/opentidehq/opentide/issues/5987)).
- **A YARA-L rule with an entity's type in `match` is evaluated.** With `$g.graph.metadata.entity_type = $t` and `match: $t over 5m`, the filter that leaves out an entity without a type had a key that the module format refuses, so the whole stage was replaced by one whose rows are not known ([#6023](https://github.com/opentidehq/opentide/issues/6023)).
- **A YARA-L search of events beside a data table shows every field of its event.** With `$e.principal.hostname = %t.host` and `unselect: $e.principal.port`, or neither `select` nor `unselect`, the rows had only the columns that the query reads, under the variable's name. They now have the event's fields under their own names, without those that `unselect` lists, beside the table's columns that the query reads ([#6024](https://github.com/opentidehq/opentide/issues/6024)).
- **A YARA-L query no longer guesses where a missing value stands in an ascending order, or which of two settings counts.** Google's pages say neither. With `order: $r asc` and `limit`, a row without `$r` came last; whether it comes first or last is now an open value, `missing_order`. With one option written twice, such as `allow_zero_values`, the whole query is now a part whose rows are not known, as with two `limit` sections ([#6025](https://github.com/opentidehq/opentide/issues/6025)).
- **KQL: a column keeps its lists up to the `mv-expand` or `mv-apply` that reads them.** After an earlier expansion, `iff`, `coalesce`, `take_any`, `arg_max`, `summarize`, `join`, `lookup`, `union` or a `let`, a bag gave one row or none and a list of one list gave a row for each element of the inner one ([#6078](https://github.com/opentidehq/opentide/issues/6078)). The modules of those queries read such a column with the new `held` term.
- **KQL: `toscalar` takes the first row of a sorted table.** `toscalar(T | sort by n desc)` gave the value of any row, because the sort was left out. The order is now also kept where the rows go through `as`, `invoke`, `mv-apply` or the parameter of a function, so that `take` after them takes the right rows ([#6164](https://github.com/opentidehq/opentide/issues/6164)).
- **KQL: `toscalar(U)` reads the `let` named `U`**, also where a column of the rows has that name ([#6165](https://github.com/opentidehq/opentide/issues/6165)).
- **KQL: `project-reorder` says which column of a table is its first.** `toscalar(T | project-reorder n)` and `x in (T | project-reorder n)` read the column that was first before it. Patterns and `asc`, `desc`, `granny-asc` and `granny-desc` are read too ([#6169](https://github.com/opentidehq/opentide/issues/6169)).

#### `opentide-mir`

- **An `expand` of several columns goes by `missing` where one of them is missing** ([#6022](https://github.com/opentidehq/opentide/issues/6022)). Where no column gives an element, `missing` now decides if one or more of the columns is missing, and `empty` only if each is an empty list. `opentide-lower` writes KQL's `mv-expand` with `missing: keep`, so a null list beside an empty one keeps its row, as Kusto does.

#### `opentide-kuery`

- **A Lucene range split over lines is reported.** `kuery_lucene_syntax` finds `[a TO b]` and `{a TO b}` when a line break or a tab, not a space, divides them.

## [1.5.2] - 2026-12-25

Two deploy fixes in the connectors, for CrowdStrike and Sysdig. The language server is the same as in 1.5.1.

### Fixed

#### `opentide-connectors`

- **CrowdStrike: a run that cannot persist state never deletes a rule it found by its marker** ([#4895](https://github.com/opentidehq/opentide/issues/4895)). Removing the schedule's `end` deletes a rule and creates it again. A pull request whose own copy was gone did that to production's rule. `deploy` now sends the rest of the update and warns `deployment_state_shard_kept`.
- **Sysdig: finishing a pending rename joins no policy when the block names the rule again** ([#4941](https://github.com/opentidehq/opentide/issues/4941)). In a run that keeps production's rule, that rule could join policies that no binding recorded, so disabling it left it running.

#### `opentide-compile`

- **`Settings::kept_elsewhere` names the rule production binds on the same backend** ([#4895](https://github.com/opentidehq/opentide/issues/4895)). It answers in a run that cannot persist state, also when the run's own copy is recorded.

## [1.5.1] - 2026-12-24

The WASI build of the language server keeps answering under VS Code's WASM WASI Core host.

### Fixed

#### `opentide-workspace`

- **`OsFs::read_dir` no longer panics when a WASI host fails to close a folder** ([#4885](https://github.com/opentidehq/opentide/issues/4885)). VS Code's `ms-vscode.wasm-wasi-core` answers `EBADF` to the second close of the workspace's root in a window, and `std::fs::ReadDir` asserts that a close succeeds, so the WASI module trapped and `workspace/diagnostic` was never answered. On WASI, folders are listed through `rustix`, which ignores the result of the close. Other systems list as before.

#### `opentide-connectors`

- **Sysdig: a rename to a rule found by its marker claims no other rule as its own** ([#4883](https://github.com/opentidehq/opentide/issues/4883)). `DeployRequest`, which is `#[non_exhaustive]`, gains a field and a builder method for it.

## [1.5.0] - 2026-12-24

Sigma and SentinelOne's S1QL are checked as you type, field names are checked against vendor schemas, and large workspaces are fast again.

### Breaking

#### `opentide-sigma`

- **HarfangLab Sigma modifiers a 6.3.25 tenant refuses now fail `opentide validate`** ([#4196](https://github.com/opentidehq/opentide/issues/4196)). Recorded on a HarfangLab 6.3.25 tenant: `exists`, `cased`, `windash`, `wide`, `utf16` and `expand`, which HarfangLab's documentation lists, are refused as unknown, so each is now `sigma_modifier_unsupported`, an error; the dialect accepts 16 modifiers, not 22. HarfangLab's `version` alone (`AgentVersion|version`) is now `sigma_modifier_combination` as an error, since the tenant refuses it; with `lt`, `lte`, `gt` or `gte` it passes as before, and its other misuses stay warnings.
- **HarfangLab Sigma rules the tenant refuses now fail `opentide validate`** ([#4196](https://github.com/opentidehq/opentide/issues/4196)). Under the HarfangLab dialect, a modifier outside HarfangLab's list (`neq`, `i`, `m`, `s`, `minute`, `hour`, `day`, `week`, `month`, `year`) is `sigma_modifier_unsupported` as an error, and a Sigma 1 `| count()` after the condition is `sigma_aggregation` as an error; both were warnings, so `validate` passed rules HarfangLab would not store. Other aggregations stay warnings.

#### `opentide`

- **`HarfangLabSigmaSelection` has a `group` field** ([#4204](https://github.com/opentidehq/opentide/issues/4204); harfanglab-1.0 1.14). It is an `Option<String>`, the selection's OR group. A struct literal of `HarfangLabSigmaSelection` needs `group: None` for an entry without one; reading the struct is unchanged.

#### `opentide-connectors`

- **Public items nothing used are gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). opentide never called them, and the facade (`opentide`) never exported them.
  - `runtime::fan_out`, `runtime::cancel_when`, `runtime::TenantRun` and `runtime::Rows`: run each tenant's work on `runtime::block_on`, and cancel its `CancellationToken` yourself
  - the `progress` module (`TenantEvent`, `ProgressSink`, `Ndjson`, `Silent`): the command line writes its own `tenant` events, and their format is unchanged
  - `error::from_reqwest`, `elastic::DEFAULT_CLIENT_TIMEOUT`, `graylog::DEFINITION_CREATED` and `drift::policy::CONTRACT`: no replacement

#### `opentide-compile`

- **`bitdefender::TARGET_UNKNOWN` and `graylog::ALIAS_UNKNOWN` are gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). Use `CompileCode::BitdefenderTargetUnknown.as_str()` and `CompileCode::GraylogAliasUnknown.as_str()`, which they held.
- **`validate::failures` is private, and the docs `Catalog` loses `names_objective` and `rule_techniques_folded`** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). `validate::Compilers` gives the failures of a workspace's rules.

#### `opentide-core`

- **`catalog::array_items_keeping` is gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). opentide never called it, and the facade (`opentide`) never exported it. `catalog::array_items` reads an array's items as before.

#### `opentide-analysis`

- **Entry points nothing used are gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). The facade (`opentide`) never exported them.
  - `analyze_tide_parsed` and `tide::analyze_parsed`: call `analyze` or `tide::analyze` with the text
  - `elastic_tenants`, which took a `WorkspaceHost`: give the text of `WorkspaceHost::elastic_configuration` to `tide::elastic_tenants`
- **`catalog_version` returns a `String`, not a `&'static str`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)). Call `.as_str()` on it where a `&str` is wanted.

#### `opentide-kql`

- **`inspect::pipeline_parts` is gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). opentide never called it.

#### `opentide-highlight`

- **Tide fields are `TideFieldRef`, not `&'static TideField`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)). `tide_field_at`, `tide_fields_of`, `tide_children` and `load_tide_fields` return it. It derefs to a `TideField` and keeps its catalog alive, so a catalog nothing uses is freed: write `&field` where a `&TideField` is wanted, and clone what outlives the field. `tide_catalog_version` returns a `String`, and `tide_schema_root` a `(String, TideSchemaRoot)`.

### Added

#### `opentide-core`

- **API: `LanguageId::Sigma`**, the Sigma detection rule format ([#1561](https://github.com/opentidehq/opentide/issues/1561)). `LanguageId::QUERY_LANGUAGES` holds it; `LanguageId::parse` reads `sigma` and `opentide-sigma`, and `LanguageId::from_extension` reads `sigma` and no other suffix: `.yml` and `.yaml` stay Tide's. `opentide_core::text::names_sigma` says whether YAML text reads as a Sigma document (a top-level `detection` and `logsource`, or `correlation`, or `filter`).
- **API: 12 codes for a hunt's pipeline** ([#4106](https://github.com/opentidehq/opentide/issues/4106)), from `codes::S1QL_UNKNOWN_COMMAND` to `codes::S1QL_SUBQUERY_POSITION`.
- **API: `codes::ECS_UNKNOWN_VALUE` and `codes::ECS_UNEXPECTED_EVENT_TYPE`.** `ecs_unknown_value` is a warning that suggests a replacement; `ecs_unexpected_event_type` is a hint.
- **API: `codes::S1QL_FIELD_NEAR_MISS`**, the 25th `s1ql_*` code.
- **A new code, `graylog_schema_field`** ([#4134](https://github.com/opentidehq/opentide/issues/4134)), a warning that suggests a replacement.
- **`spl_datamodel_value` joins `codes`** ([#4135](https://github.com/opentidehq/opentide/issues/4135)). A hint that suggests a replacement.
- **API: `codes::S1QL_OCSF_FIELD`**, the 26th `s1ql_*` code.
- **`DeclaredDatasets` keeps the columns of `graylog` log sources** ([#4143](https://github.com/opentidehq/opentide/issues/4143)). `declared_fields(system)` lists the fields a system's log sources declare and `declares_field(system, name)` asks for one by exact, case-sensitive name. `DatasetKind` is unchanged: Graylog still has no dataset-name opt-in and no `*_dataset_not_declared` code. The new `datasets::FIELDS_ONLY_SYSTEMS` lists the systems (`graylog`) whose log sources declare fields only, and `DeclaredDatasets::is_empty()` now also counts their log sources.
- **API: `codes::S1QL_OCSF_VALUE`**, the 27th `s1ql_*` code.
- **API: `codes::YARA_ENGINE_VERSION`**.
- **API: `codes::KUERY_MIXED_OPERATORS`.** `kuery_mixed_operators` is a warning.

#### `opentide-sigma`

- **Sigma** (`sigma`, `.sigma` files): rules, correlation rules and filters, checked, highlighted, hovered and completed as you type ([`docs/engine/SIGMA.md`](../docs/engine/SIGMA.md)). The new crate `opentide-sigma` reads the YAML subset Sigma uses and the condition grammar in pure Rust into one lossless tree, and consults a dialect: `standard` (the SigmaHQ taxonomy, hints only) and `harfanglab` (HarfangLab's closed catalogue of products, categories, fields and modifiers: errors where the tenant refuses the name, else warnings). It reports the `sigma_*` codes, with pySigma as the conformance reference.
- **Completion and hover offer HarfangLab's services under `Dialect::HarfangLab`** ([#4330](https://github.com/opentidehq/opentide/issues/4330)). After `service:`, `completions` offers the eight services the check knows (`application`, `security`, `system`, `powershell`, `powershell-classic`, `defender`, `terminalservices-remoteconnectionmanager`, `terminalservices-localsessionmanager`), and `hover` on one of them says what it is. A service outside the list gets no hover. The standard dialect keeps the SigmaHQ taxonomy's services.

#### `opentide-lsp`

- **The editor reads Sigma.** A `.sigma` file, the language id `sigma`, and a YAML document that reads as Sigma and is no Tide object (no `metadata.schema` naming a Tide object, not under `objects/`, not sent as `opentide-yaml`) are analysed as Sigma under the standard dialect; a Tide object is never taken for one.
- **The editor checks `.s1ql` files and SentinelOne rule bodies** ([#1562](https://github.com/opentidehq/opentide/issues/1562)). Diagnostics, hover, completion, signature help, semantic tokens and the generated `s1ql.tmLanguage.json` grammar; the Tide grammar embeds it in `single_event.query` and `sub_queries[].query`.

#### `opentide-analysis`

- **API: `opentide_analysis::queries::query_file_language_on`** names a query file's language under a platform. `.yml` and `.yaml` are Sigma on `harfanglab` alone.
- **`s1ql` is a query language of the registry and of Tide YAML** ([#1562](https://github.com/opentidehq/opentide/issues/1562)). `configurations.sentinel_one.condition.single_event.query` and `condition.correlation.sub_queries[].query` are S1QL (the sub-queries under `Context::SUB_QUERY`). `QUERY_LANGUAGES` gains `S1ql`, a `LanguageId` match needs its arm unless it has a wildcard.
- **A hunt with `system: sentinel_one` is S1QL** ([#4106](https://github.com/opentidehq/opentide/issues/4106)). `hunt_query_language` answers `LanguageId::S1ql` for it, and the editor's hooks read every hunt under the profile `search`.
- **A HarfangLab `sigma` block's OR groups are assembled as deploy sends them** ([#4204](https://github.com/opentidehq/opentide/issues/4204)). The entries of one selection name that carry a `group` become a list of maps in the document the Sigma engine checks, one per group, so a key repeated within one group is reported as `sigma_duplicate_key` on the second entry's `field` and the same key in two groups is not. The new model codes `harfanglab_sigma_group_mixed` and `harfanglab_sigma_empty` are reported on `selections[i].group`.

#### `opentide-s1ql`

- **A new crate checks SentinelOne's S1QL 2.0, the language of a STAR rule body** ([#1562](https://github.com/opentidehq/opentide/issues/1562)). `analyze` and `analyze_with(text, &Context)` return the findings and the highlight tokens; `Engine` is the crate's `QueryEngine`, which reads the profile from the setting. `Context::SUB_QUERY` adds the two checks that apply only to a Tide rule's correlation sub-query. Adds the `S1ql` variant to `LanguageId`, 24 `s1ql_*` codes in `opentide_core::codes`, and the catalogue in `data/catalogs/s1ql/`.
- **The profile `search`: a hunt, which is a PowerQuery pipeline** ([#4106](https://github.com/opentidehq/opentide/issues/4106)). `Engine` reads a setting's `Profile::Search` as one, in the analysis, hover, completion and signature help; `File` and `Rule` stay a rule body, whose trees and findings are unchanged. `Context::SEARCH` is the same for `analyze_with`, and `parses_search` for `parses`. `functions.toml` gains a `kind` for each function, and `commands.toml` is new.
- **`s1ql_field_near_miss`** (a hint, `suggests Replacement`) for a field that is not catalogued and is one edit (two from 16 characters) from a catalogued one under the same first segment when the name's first segment is catalogued ([#4133](https://github.com/opentidehq/opentide/issues/4133), specs/languages/s1ql-1.0.md 1.1). It is not reported for a field with an accessor, an escape or a hyphen join, nor for a one-segment name outside the left side of a comparison and the arguments of `any()` and `all()`. `Finding` gains a `suggestion` field. The fields catalogue gains the OS-source process role (`osSrc.process.*`) and `src.process.netConnCount`, 123 fields.
- **`s1ql_ocsf_field`** (a hint, `suggests Replacement`) for a field path that is not an OCSF attribute path but is one edit (two from 16 characters) from one, in the one segment `opentide_ocsf::first_miss` reports, with the corrected path as the suggestion ([#4141](https://github.com/opentidehq/opentide/issues/4141), specs/languages/s1ql-1.0.md 1.2). SentinelOne AI SIEM keeps a normalised event's OCSF attributes at the event root, so the namespace is open and only a near miss whose corrected path resolves whole is reported; a one-segment name, a name under a catalogued root (`src`, `event`, ...), an accessor, an escape, a hyphen join, a `:` and a path below a scalar get none. A path OCSF resolves is no longer a `s1ql_field_near_miss`, so a field has one finding. Hover on an uncatalogued OCSF path gives its OCSF type and completion after `<object>.` offers `opentide_ocsf::children`. `opentide-s1ql` depends on `opentide-ocsf`.
- **`s1ql_ocsf_value` reports a value OCSF does not define** ([#4191](https://github.com/opentidehq/opentide/issues/4191), specs/languages/s1ql-1.0.md 1.3). A hint (`suggests Replacement`) for each literal compared by `=`, `==`, `!=`, `in` or `in:anycase` with an OCSF enum attribute that no event class's enum holds (`severity_id = 7`). A quoted number is the number; a caption that one number has is suggested as that number. Hover on a number of an OCSF enum attribute gives its caption.

#### `opentide-ecs`

- **ECS allowed values are checked** ([#4129](https://github.com/opentidehq/opentide/issues/4129)). `allowed_value_near_miss(field, value, case_insensitive)` gives the allowed value of `event.category`, `event.type`, `event.kind`, `event.outcome` or another field with ECS allowed values that a literal is a near miss of (at most two edits, a third of its length; a case-only difference is one, as Elasticsearch matches keywords exactly); `unknown_value_diagnostic` builds `ecs_unknown_value` (warning, suggesting the allowed value) and `unexpected_event_type_diagnostic` builds `ecs_unexpected_event_type` (hint). `AllowedValue::expected_event_types` carries ECS's expected `event.type` values per `event.category`, and `data/catalogs/ecs/fields.json` is regenerated from the same pinned ECS commit with that one key added. Fields the workspace declares in `visibility.toml` are exempt.

#### `opentide-esql`

- **`ecs_unknown_value` and `ecs_unexpected_event_type` in ES|QL** ([#4129](https://github.com/opentidehq/opentide/issues/4129)). On ECS indices, a literal compared with `==`, `!=`, `IN` or `NOT IN` against a column read from the indices (`FROM logs-* | WHERE event.category == "proces"`) is a near miss of an allowed value; an `event.type` literal of `==` or `IN` that no `event.category` pinned by `==` or `IN` in a `WHERE` expects is hinted. Wildcards, `LIKE`, `:` and the query's own columns are not checked.
- **The query inside `KQL("…")` and `QSTR("…")` has diagnostics, semantic tokens, hover and completion** ([#4475](https://github.com/opentidehq/opentide/issues/4475)). The string is analysed as `kuery` or `lucene`, with their codes; ranges and suggestions are mapped through its escapes. A string that is not a literal is left alone. `esql_unavailable` marks the first form of the query that 8.19's older KQL grammar does not read. `query_at(source, offset)` gives the inner query (`InnerQuery`: language, text, offset) the cursor is in, also in a string not closed yet; hover and completion there answer as for the inner language, ECS fields included.

#### `opentide-eql`

- **`ecs_unknown_value` and `ecs_unexpected_event_type` in EQL** ([#4129](https://github.com/opentidehq/opentide/issues/4129)). On ECS indices, the category an event query is written for (`proces where …`) and a literal of `==`, `!=`, `in`, `in~` or `:` are checked against ECS's allowed values (`:` and `in~` ignore case, so only a typo is reported); an `event.type` that the event's category (its header, or a top-level `event.category` equality) does not expect is hinted, per event of a sequence. `ecs_diagnostics_for(source, category_field)` takes the rule's `event_category_override`: the header is then checked against that field's allowed values and pins no `event.category`; the Tide rule check passes the elastic block's `eql.event_category_override`.

#### `opentide-kuery`

- **`ecs_unknown_value` and `ecs_unexpected_event_type` in Kibana KQL** ([#4129](https://github.com/opentidehq/opentide/issues/4129)). On ECS indices, a literal of `field:value`, quoted or in a `( … )` list, is a near miss of an allowed value; an `event.type` is hinted when the query's top-level `and` chain pins `event.category` to values that do not expect it.
- **`elasticsearch`: KQL as Elasticsearch's own parser reads it** ([#4475](https://github.com/opentidehq/opentide/issues/4475)), for ES|QL's `KQL()`. `analyze`, `ecs_diagnostics` and `parses` follow the grammar of Elasticsearch 9.2; `newer_grammar` lists what 8.19 reads otherwise. New code `kuery_mixed_operators`, where `and` and `or` group otherwise than in Kibana.

#### `opentide-lucene`

- **`ecs_unknown_value` and `ecs_unexpected_event_type` in Lucene (Elastic dialect)** ([#4129](https://github.com/opentidehq/opentide/issues/4129)). On ECS indices, a term or phrase of `field:value` is a near miss of an allowed value; an `event.type` is hinted when the query's `AND` chain pins `event.category` to values that do not expect it. Wildcards, fuzzy terms, regexps and ranges are not checked.
- **The Graylog dialect checks field names against the Graylog Schema** ([#4134](https://github.com/opentidehq/opentide/issues/4134)). `data/catalogs/graylog/fields.toml` holds 292 fields (name, type, entity, origin, `lowercase`, `analyzed`), generated by `scripts/engine/sync_graylog_schema.py` from Graylog2/graylog-schema at a pinned commit (CC BY-SA 4.0: names, types and markers only, with a `NOTICE`); the new `graylog_schema` module reads it.
  - `graylog_schema_field` (warning, suggests a replacement) reports a field name that is a schema field in another case or one edit from one, unless it is likely a field of its own (a plural or singular, the field without an underscore, `http_referer`, a digit, an edit inside a word of four letters or fewer), a schema field, a built-in message field, `_exists_` or holds a wildcard. `graylog_analyzed_field` covers the `text/standard` schema fields too.
  - `hover_dialect` and `completions_dialect` in the Graylog dialect describe and offer the schema's fields. The Elastic and Carbon Black dialects are unchanged.
- **The Graylog dialect knows the fields `visibility.toml` declares** ([#4143](https://github.com/opentidehq/opentide/issues/4143)). A field declared on any `graylog` log source is a field of the site.
  - `graylog_schema_field` skips a declared name. Matching is exact and case-sensitive, so a declared `Source_IP` leaves a near miss on `source_ip` reported.
  - `graylog_analyzed_field` follows the declared type: `text` is analysed, any other type is not, even where the schema types that name as `text`. `message` and `full_message` stay analysed.
  - `hover_dialect` shows a declared field as declared (type, log source, description) in place of a schema field of the same name; `completions_dialect` offers it with the detail `<type> (visibility.toml)` and without duplicating the schema field.
  - When several log sources declare one name, the first in file order wins (type, description). The lookups are internal to the crate: this adds no public item to `opentide-lucene`.
- **API: `Dialect::Esql { lenient }`** ([#4475](https://github.com/opentidehq/opentide/issues/4475)), the query inside ES|QL's `QSTR()`. When lenient, `QSTR()`'s default, a regexp Lucene refuses is a warning.

#### `opentide-cql`

- **CQL field near misses** ([#4130](https://github.com/opentidehq/opentide/issues/4130)). `opentide-cql` depends on `opentide-ecs`. In a query that reads CrowdStrike Parsing Standard data (a `#Vendor` or `#event.module` pin, or a `#repo` pin the catalog does not list as CrowdStrike-managed, and no `#event_simpleName`), a field that `opentide_ecs::unknown_field` finds to be a near miss of an ECS field is `cql_unknown_field`, a warning with the field as its suggestion. Where every pinned `#event_simpleName` is a catalogued event, a field that is a near miss of the fields seen with it or of `common_fields` is `cql_event_field_near_miss`, a hint. Both read the left of a filter and the arguments of `field` parameters; neither reads a name the query assigns (`:=`, `as=`, `eval`, regex named groups) or any name after a parsing, join or saved-search step.
  - `Vendor.*`, `@*`, `#*` and names with a capital letter after the first segment (CPS's extension rule) are never reported. The `observer.type` values are not checked: CrowdStrike lists them as non-exhaustive.

#### `opentide-kql`

- **A string compared with an enumerated ASIM column that is not one of its values is `kql_unknown_value`, a warning** ([#4131](https://github.com/opentidehq/opentide/issues/4131)). `EventResult == "Sucess"` after `_Im_Authentication` says that `Success`, `Failure`, `Partial` and `NA` are the values, and suggests the near one as the literal to write. It covers `==`, `!=`, `in` and `!in` (exact) and `=~`, `!~`, `in~` and `!in~` (case ignored), on a column that still comes from the ASIM parser: an `extend` or `project-rename` that remade it, and a `union` of parsers of two schemas, end the check. The catalog `data/catalogs/kql/asim/asim.toml` gains `values` on 240 columns (`EventResult`, each schema's `EventType`, `EventSeverity`, `DvcAction`, the enumerated `*Type` columns), read by `scripts/engine/sync_asim_schemas.py` from `ASimTester.csv` at the same pinned commit; `AsimColumn` gains `values`, and `Asim::values(schema, column)` reads them.
- **An ASIM parser called with a misspelling of one of its parameters, or a literal of the wrong type, is `kql_asim_parameter`, an error** ([#4131](https://github.com/opentidehq/opentide/issues/4131)). `_Im_Dns(domain_has_anyy=...)` names the near parameter (names are case-sensitive in Kusto; a name near none of the parser's is not reported, as Microsoft adds parameters to its parsers); a string given for a `datetime`, `int` or `bool` parameter, a `bool` for a `string` or `int` one, a number for a `datetime` or `bool` one, and a positional argument past the parser's last parameter are errors. A call with no arguments, a parser the catalog lists no parameters of, and a `let` that shadows the parser's name are not checked.
- **Hover on an ASIM column lists its values** ([#4131](https://github.com/opentidehq/opentide/issues/4131)): `Values: Success, Failure, Partial, NA.`
- **Every Defender advanced hunting table has columns the engine checks** ([#4136](https://github.com/opentidehq/opentide/issues/4136)). 21 of the 65 tables (`EntraIdSignInEvents`, `ExposureGraphNodes`, `DataSecurityEvents`, the `DeviceTvm*` and `DeviceBaselineCompliance*` tables, ...) had columns in neither the curated catalog nor the Azure Monitor reference, so `kql_unknown_column` and `kql_type_mismatch` never fired on them. `data/catalogs/kql/defender/schema.toml`, generated by `scripts/engine/sync_defender_schema.py` from the tables' advanced hunting reference pages (names and types only), is merged under the Defender dialect by `profile_rows`: a column the curated file or the reference has (in any case) keeps its row, its docs and its type; a table the file lists is documented, so a near miss of a column is reported. Of the pages' types only `datetime` and `bool` are kept (`rows_model::trusted_page_type`): wherever the service also types a column, those two always agree with it, while the pages' `string`, `int`, `long`, `dynamic` and `guid` are wrong for 29 of the 1,121 columns both type (a JSON column `string`, a port `int`), so a column with one of them is known by name and its type unchecked. The Sentinel dialect is unchanged. The pages spell about 0.85% of their names in another case than the service does, so a name that differs only in case from a column only the generated schema lists (`accountupn` for `AccountUpn`) is not reported; the same case difference from a curated or reference column still is, and so is any other near miss.

#### `opentide-ocsf`

- **New crate: the OCSF catalog** ([#4132](https://github.com/opentidehq/opentide/issues/4132), epic [#4128](https://github.com/opentidehq/opentide/issues/4128)). `opentide-ocsf` holds the Open Cybersecurity Schema Framework 1.10 (generated by `scripts/engine/sync_ocsf_catalog.py` from a pinned `ocsf/ocsf-schema` commit, Apache-2.0): the categories, 81 event classes, 196 objects, 1,050 attributes and the enums of the `*_id` attributes, with their captions, and no description. `resolve` takes a dotted path (`src_endpoint.ip`, `evidences.actor.user.name`) to its type, container and enum, or to a `PathError` naming the failing segment and its near miss; `children` lists the attributes under a path for completion; `class_by_uid` and `class_by_name` look a class up. The query engines of the platforms that store OCSF events share it.
- **The platform extensions are in the catalog** ([#4142](https://github.com/opentidehq/opentide/issues/4142), epic [#4128](https://github.com/opentidehq/opentide/issues/4128)). `scripts/engine/sync_ocsf_catalog.py` now reads `extensions/linux`, `macos` and `windows` of the pinned `ocsf/ocsf-schema` commit: 7 event classes (Windows' `registry_key_activity` `201001`, `registry_value_activity`, `windows_resource_activity`, `windows_service_activity`, `registry_key_query` `205004`, `registry_value_query`, `prefetch_query` `205019`), 4 objects (`reg_key`, `reg_value`, `win_resource`, `win_service`), 29 attributes and the `reg_key_path_t` data type (held, but unused: the catalog keeps one type per attribute name, so `reg_key.path` is the dictionary's string `path`), for 88 classes, 200 objects and 1,079 attributes in all. An extension class's `class_uid` is the extension's uid times 100000 plus the category's times 1000 plus its own, and its category is its own or its `extends` chain's. An extension document with no name patches the core object it extends before any `extends` chain is resolved, so `process` gains `token_elevation_type_id`, `hosted_services`, `auid`, `euid`, `egid` and `group`, and `evidences`, `query_evidence` and `startup_item` gain the registry and service objects; a patched object stays core. A name that two definitions give differently stops the script.
  - `Catalog::extensions`, `Catalog::extension`, `Catalog::extension_by_uid` (and the free functions `extensions`, `extension`, `extension_by_uid`) list Linux (1), Windows `win` (2) and macOS (3) with their captions and versions; the new `Extension` struct holds them.
  - `Class::extension`, `Object::extension` and `Attribute::extension` are the name of the extension that defines the item (`Some("win")`), `None` for the core schema. Additive: nothing existing changes.
- **Checks shared by the OCSF engines** ([#4191](https://github.com/opentidehq/opentide/issues/4191)).
  - `is_unheld_extension_uid`: whether a uid belongs to an extension the catalog lacks (moved from `opentide-datadog`, whose findings are unchanged)
  - `listed` and `LIST_LIMIT`: an enum's values as a message writes them
  - `Resolved::captions`: every caption of an id's numbers, where the event classes differ on one

#### `opentide-datadog`

- **`@ocsf.*` is checked against OCSF.** Datadog Cloud SIEM puts OCSF events under the `ocsf` attribute. `datadog_ocsf_attribute` (warning, with the near miss as its suggestion) reports a path no OCSF class or object has (`@ocsf.src_endpoint.ipp`); the paths Datadog's own integrations write are spared. `datadog_ocsf_value` (warning) reports a literal an enum attribute cannot take (`@ocsf.severity_id:7`, `@ocsf.class_uid:9999`) and a caption `@ocsf.class_name` or `@ocsf.category_name` does not list; wildcards, comparisons and ranges are not checked, nor is a `class_uid` from 400000, a `type_uid` from 40000000 or a `category_uid` from 30, which only a vendor's OCSF extension defines (the Windows, Linux and macOS extensions are checked, #4142). Hover names an `@ocsf.*` attribute (its type, its values) and an enum value (`4` is High), and completion offers the attributes under `@ocsf.` and the values after an enum attribute's colon.
- **`@ocsf.*` checks cover the Windows, Linux and macOS extensions** ([#4142](https://github.com/opentidehq/opentide/issues/4142)). `@ocsf.class_uid:201001`, `@ocsf.reg_key.path` and `@ocsf.process.token_elevation_type_id:1` are checked against the catalog instead of being spared, so `@ocsf.class_uid:201099`, `@ocsf.class_uid:101001` (Linux defines no class) and `@ocsf.reg_key.pathh` (with `@ocsf.reg_key.path` as the suggestion) are reported. Only the uids of an extension the catalog lacks are still spared: a `class_uid` from 400000 whose extension uid is 4 or more, a `type_uid` from 40000000, and a `category_uid` from 30.

#### `opentide-spl`

- **CIM expected values are a hint, and a raw search scoped by a CIM tag has its fields checked** ([#4135](https://github.com/opentidehq/opentide/issues/4135)). `spl_datamodel_value` (a hint, suggesting the value) reports a literal compared with a `<Dataset>.<field>` after `tstats`, `datamodel`, `from datamodel:` or `pivot` that CIM does not list for the field when it is a near miss of a listed value or the field is a narrow enumeration (`action` of Authentication and Network_Traffic, `severity` of Alerts and Intrusion_Detection). `tag=authentication users=alice` names the tags CIM selects Authentication by, so a field of the base search that is one edit from a field of the dataset is `spl_unknown_datamodel_field` as a warning (an error for the `Prefix.field` form).
  - `DatamodelRow` gains `tags`, the tags that select a root dataset (`tag=process tag=report`), generated by `scripts/engine/sync_cim_datamodels.py` at the same `pytest-splunk-addon` commit.
- **The CIM catalogue has datasets for `Splunk_Audit`, `Assets_And_Identities` and `Incident_Management`** ([#4144](https://github.com/opentidehq/opentide/issues/4144)). They are typed from Splunk's public documentation, each dataset citing its page. `Splunk_Audit` is checked like the CIM models, `tag=modaction` included; the other two are known datasets with unchecked fields.
- **Completion offers the options of twelve more commands** ([#4476](https://github.com/opentidehq/opentide/issues/4476)). `dedup`, `transaction`, `streamstats`, `eventstats`, `mvexpand`, `top`, `rare`, `head`, `map`, `append`, `makemv` and `spath` get their Search Reference options in completion, hover and signature help: `index=main | dedup host ` offers `keepempty`, `keepevents`, `consecutive` and `sortby`, where it offered the eval functions. Inside an eval expression (`head (`, `transaction startswith=eval(`, `streamstats reset_before=(`), completion offers the eval functions and the fields.

#### `opentide-schema`

- **`graylog` is in `COLUMN_TYPES`** ([#4143](https://github.com/opentidehq/opentide/issues/4143)), so `columns` on a `graylog` log source of `visibility.toml` validates. Its types are `boolean`, `byte`, `date`, `double`, `float`, `geo_point`, `integer`, `ip`, `keyword`, `long`, `short` and `text`.
- **Sentinel's entity mapping and custom detail limits** ([#4693](https://github.com/opentidehq/opentide/issues/4693)): `sentinel_entity_mapping_limit` on `entities`, `sentinel_custom_details_limit` on `alert.custom_details`.

#### `opentide-yara`

- **`yara_engine_version`** (always a warning) flags what YARA added after a profile's oldest engine ([#4214](https://github.com/opentidehq/opentide/issues/4214)). `ProfileData` gains `engines`, the libyara versions the platform's agents run, and `oldest_engine()`. HarfangLab's agents run `["4.5", "4.3", "4.2"]`, with `engine_agents` naming the agents on each. The module members flagged are what libyara's modules declare at v4.3.0 or v4.4.0 and not at the release before (`elf.telfhash`, `dotnet.classes`, `pe.delayed_import_details`, `pe.export_details[i].rva` among them); a structure warns once. `WARNING_CODES` holds 7 codes.

### Changed

#### `opentide-lsp`

- **The WASI language server starts sooner.** The module is 7% smaller (14.8 to 13.8 MB), and under wasmtime a rule's first diagnostics arrive about 10% earlier. If you run it under wasmtime, compile it once with `wasmtime compile` and start the result with `--allow-precompiled`: first diagnostics then take about a third of the time ([Editor hosts](https://github.com/opentidehq/opentide/blob/development/docs/engine/EDITORS.md#wasi-hosts), [#4263](https://github.com/opentidehq/opentide/issues/4263)).
- **A key in an object's name checks only the objects that read it** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): the diagnostics after it no longer check every object of the workspace. The findings are those of a full run. A key in one file also no longer checks everything while two other files share a UUID.
- **Replies are written as JSON directly and requests are read in one pass** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): completion, `workspace/symbol`, `workspace/diagnostic` and hover build no JSON tree on the way out. The bytes sent are the same.
- **The first `workspace/diagnostic` analyses closed files on every core** ([#4703](https://github.com/opentidehq/opentide/issues/4703)), for a client that watches files. The findings are the same.
- **A repeated `workspace/diagnostic` is answered from the last answer** ([#4703](https://github.com/opentidehq/opentide/issues/4703)): while nothing changed and the client sends the same `previousResultIds`, the server sends the bytes it kept.
- **A rename checks the rules that share the platform's name** ([#4707](https://github.com/opentidehq/opentide/issues/4707)): typing the name Graylog, Exabeam or Google SecOps gives a rule no longer checks every object of the workspace, only the rules with that name before or after the key and those that refer to it.
- **Folders with the same configuration usually share one field catalog** ([#4795](https://github.com/opentidehq/opentide/issues/4795)): it is generated once for those that ask one after another.

#### `opentide-workspace`

- **API: `Invalidation::renamed` and `Renamed`** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): when an edit changes names alone, `renamed` holds the files whose expected file name moved, and `Renamed::may_word` says whether a finding may hold an object's name. `Workspace::held` returns which of some paths the workspace holds.
- **API: `Invalidation::crossed` replaces `cross_changed`** ([#4707](https://github.com/opentidehq/opentide/issues/4707)): a `Crossed` that says which other files' checks an edit reaches, `Nothing`, `Files` or `Everything`, where the boolean said only that it reached some.

#### `opentide-core`

- **API: `codes::marks_deprecated`** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): whether a code reports something deprecated, from the table of codes.

#### `opentide-analysis`

- **API: queries that name one scalar by an alias share its text** ([#4744](https://github.com/opentidehq/opentide/issues/4744)). `InjectedQuery`'s `inner`, `host_map` and `escapes` are `Arc<str>`, `Arc<[usize]>` and `Arc<[ByteSpan]>` (were `String`, `Vec<usize>` and `Vec<ByteSpan>`), and the queries of one scalar, language and platform share the engine's result, so a query that thousands of entries name is held and analysed once. Each entry is still a query of its own.

#### `opentide-highlight`

- **API: `installed_tide_fields`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)): keeps the installed Tide catalog built while the returned `TideFieldsHold` lives, for a host that installs several in turn.

### Fixed

#### `opentide-yaral`

- **`yaral_regex` follows RE2** ([#4148](https://github.com/opentidehq/opentide/issues/4148)): `\p{L}` and `\x{263a}` are no longer refused, and a repetition of a repetition (`a**`), a count above 1,000 alone or nested (`(a{500}){3}`), a POSIX class, group name or flag RE2 lacks are refused before `regex-syntax` reads the pattern. Refusals found there read in RE2's words (`invalid perl operator: RE2 has no look-around`, `invalid escape sequence: RE2 has no back-references`).
- **`yaral_regex` reports `[[:Alpha:]]`** ([#4285](https://github.com/opentidehq/opentide/issues/4285)): a POSIX class name RE2 lacks is refused whatever its letters (`invalid character class range: [:Alpha:]`).
- **A `/` after an operand is a division** ([#4665](https://github.com/opentidehq/opentide/issues/4665)): `$risk_score = 100 / 2 // half the score` was refused, and `$e.a / 2 + $e.b / 3` misread, because outside parentheses everything up to the next `/` of the line was read as a regular expression.

#### `opentide-exabeam`

- **`exabeam_regex` refuses nested counts past 1,000** ([#4148](https://github.com/opentidehq/opentide/issues/4148)): `(a{500}){3}` multiplies to 1,500, which RE2 refuses (`invalid repetition size: {3} multiplies nested counts past 1000`); `(a{10}){3}` and `a{1000}` are still clean. A count with a leading zero or more than nine digits (`a{01001}`) is a literal `{`, as RE2 reads it, and no longer `exabeam_regex`.
- **`exabeam_regex` reports `[[:Alpha:]]`** ([#4285](https://github.com/opentidehq/opentide/issues/4285)): a POSIX class name RE2 lacks is refused whatever its letters (`[:Alpha:] is not an RE2 character class`).

#### `opentide-core`

- **API: `re2::check`, `re2::nested_counts` and `Refusal::NestedRepetition`** ([#4148](https://github.com/opentidehq/opentide/issues/4148)): `check` is `rewrite` and, for a dialect that refuses, RE2's bound on nested counts, found by the proved `re2::read`. `Dialect::YARAL` now refuses (`refuse`), keeps the braces of `\p{..}` and `\x{..}` (`braced`) and reads classes as RE2 does (`class_machine`). `Refusal` gains a variant, so an exhaustive `match` on it needs an arm.
- **`re2::unknown_property` finds a `\p{..}` name RE2 lacks** ([#4148](https://github.com/opentidehq/opentide/issues/4148), after #4190). `unknown_property(chars)` is the `(from, to)` span of the first `\p{..}`, `\P{..}` or `\pX` of a pattern (not in `\Q..\E`, not after an escaped backslash) whose name is not `Any`, a general category or one of RE2's own script names (163, exact and case-sensitive, checked against google-re2), with an optional leading `^`. It is proved never to panic or overflow and to return a span of at least three characters that starts at a backslash. `re2::negations_flipped` writes `\p{^X}` as `\P{X}` for `regex-syntax` (it leaves a `\Q..\E` run alone). YARA-L's and Exabeam's regular-expression checks use them.
- **`re2::rewrite` refuses every POSIX class name RE2 lacks** ([#4285](https://github.com/opentidehq/opentide/issues/4285)): for a dialect that refuses, `[[:Alpha:]]`, `[[:FOO:]]` and `[[:a1:]]` are now `Refusal::PosixClass`, as RE2 refuses them; before, only an all-lower-case name was.
- **API: `re2::Re2Scripts` is public** ([#4299](https://github.com/opentidehq/opentide/issues/4299)): RE2's own 163 script names as a `Scripts` host for `re2::read`, exact and case-sensitive (`Latin`, not `Latn` or `latin`).
- **`re2::read`'s `Fault::NoArgument` spans the lazy `?`** ([#4499](https://github.com/opentidehq/opentide/issues/4499)): for a `*?`, `+?` or `??` with nothing to repeat, the span is the whole operator, the text RE2's message quotes, as it already was for `{2}?`.
- **`harfanglab_yara_os`'s description** says a value may join several systems with commas and no blanks ([#4600](https://github.com/opentidehq/opentide/issues/4600)).
- **`names_tide_schema` finds the `metadata:` block when a comment follows the key** ([#4685](https://github.com/opentidehq/opentide/issues/4685)). Outside an `objects/` folder, the language server did not check a document whose block opened with `metadata: # note`.

#### `opentide-sigma`

- **`harfanglab`: `sigma_unknown_field` and `sigma_unknown_logsource` are errors where the tenant refuses the name** ([#4196](https://github.com/opentidehq/opentide/issues/4196)): a field of another (product, category) pair, the seven names a 6.3.25 tenant refuses everywhere, a product or category outside its list, and a `product` alone. What nobody is known to have tried stays a warning. `Catalog::harfanglab_tried` says which field names were.
- **HarfangLab's Sigma catalogue is what a HarfangLab 6.3.25 tenant accepts** ([#4197](https://github.com/opentidehq/opentide/issues/4197), [#4198](https://github.com/opentidehq/opentide/issues/4198), [#4199](https://github.com/opentidehq/opentide/issues/4199), [#4200](https://github.com/opentidehq/opentide/issues/4200)). It now has 93 (product, category) pairs and 11,127 field entries, and every category lists its fields, so `sigma_unknown_field` no longer flags most fields in HarfangLab's own rules.
  - The process, session and agent fields are field families with listed members, per operating system, with no prefix. A name that only looks like one (`ProcessMadeUp`) is reported. A category with no fields of its own but a family that lists members is checked.
  - New categories: the 11 ETW Threat Intelligence ones; `file_written_executable`, `file_written_pdf`, `ldap_request`, `msi_installation`, `primary_token_change`, `volume_shadow_copy` and `wmi_event` on Windows; `driver_load` on Linux. Also added, marked undocumented: the `filesystem_*` categories, `named_pipe`, `network_event` and `ps_script` on Windows, `file_create`, `file_event` and `filesystem_create` on macOS, and `auth_event` on Linux.
  - `eventlog` takes the `eventlog` family, which the Windows services share. The seven fields the tenant refuses (`Computer`, `Keywords`, `Level`, `Message`, `Opcode`, `Provider`, `Task`) are no longer fields.
- **HarfangLab's `version` modifier is accepted** ([#4201](https://github.com/opentidehq/opentide/issues/4201)). Under the HarfangLab dialect, `AgentVersion|gte|version: 3.2.1`, the form HarfangLab's own rules use, is no longer `sigma_unknown_modifier`, and a comparison with `version` takes a version string rather than a number: an unquoted `3.2` there is not `sigma_comparison_decimal`. Other dialects still refuse it: it is not a Sigma modifier.
- **The HarfangLab dialect reads a `re` value with `regex-syntax`, not RE2** ([#4202](https://github.com/opentidehq/opentide/issues/4202), [#4203](https://github.com/opentidehq/opentide/issues/4203)). `sigma_invalid_regex` under `Dialect::HarfangLab` reports what the `regex` crate's parser refuses (`\Q…\E`, `\101`) and takes what it takes (`(?x)`, `(?i-u)`, `\u2800`, `a{1,1001}`); the standard dialect still reads RE2.
  - `sigma_invalid_regex`: the inline-flag warning is the standard dialect's alone
- **A `logsource.service` stands without a `category` under `Dialect::HarfangLab`, and the services and fields HarfangLab's tenant refuses are errors** ([#4205](https://github.com/opentidehq/opentide/issues/4205); harfanglab-1.0 1.32). The eight Windows event log services the spec lists (`application`, `security`, `system`, `powershell`, `powershell-classic`, `defender`, `terminalservices-remoteconnectionmanager`, `terminalservices-localsessionmanager`) pass under `product: windows`. Another is a `sigma_unknown_logsource` error at the service, with the nearest listed one suggested; `auditd` and `sysmon` are its warning, and so is a listed service under another product. The finding on a rule with neither a `category` nor a `service` now names both. A `service` with no `category` has the fields of the `eventlog` field family (`Catalog::harfanglab_service_fields`: the 86 a HarfangLab 6.3.25 tenant accepts and `EventID`, without the seven it refuses on `eventlog`) and the shared families, and another field is a `sigma_unknown_field` error. A field that starts with `event_data.` or `user_data.` is a field under a Windows service or `eventlog`, and a `sigma_unknown_field` error elsewhere. The standard dialect is unchanged.
- **An upper-case `AND` or `OR` between two operands of a condition is a keyword under `Dialect::HarfangLab`** ([#4206](https://github.com/opentidehq/opentide/issues/4206)). HarfangLab's tenant (6.3.25) accepts `sel1 AND sel2`; the parser now reads the exact words `AND` and `OR` after an operand as `AND_KW` and `OR_KW` and `Dialect::Standard`'s checks refuse the first of a document with `sigma_parse_error` at the keyword, which breaks the document as a syntax error does (pySigma's keywords are lower case). A missing operand's error names the operator as written (`AND`). `syntax_diagnostics` no longer reports them, as it never reads the dialect; `AND` and `OR` in an operand position stay identifiers.
- **`sigma_comparison_decimal` under the HarfangLab dialect** ([#4220](https://github.com/opentidehq/opentide/issues/4220)). A decimal value with `gt`, `gte`, `lt` or `lte` is an error under `Dialect::HarfangLab`, whose tenant refuses it; the standard dialect is unchanged. The Tide rule block's `selections[].value` follows with [#4279](https://github.com/opentidehq/opentide/issues/4279).
- **`sigma_invalid_regex` reports a script name RE2 lacks** ([#4299](https://github.com/opentidehq/opentide/issues/4299)): Sigma's reader asks RE2's list (`re2::Re2Scripts`) instead of `regex`, so `\p{Latn}`, `\p{Olditalic}`, `\p{N_Ko}` and `\p{Garay}`, negated or not, are refused in RE2's words (`invalid character class range: \p{Latn}`).
- **A quoted key spelt with an escape is the same key to the parser as to the checks** ([#4312](https://github.com/opentidehq/opentide/issues/4312)). The parser used to strip only the quotes before choosing the node for the key's value. It now also reads a double-quoted key's `\xNN` and `\uNNNN` escapes, as the model and the checks already did. This holds for every key the parser chooses a node by: `detection`, `logsource`, `filter`, `correlation`, `condition`, `rules`, `timeframe` and `timespan`. So `"\x63ondition": sel` is parsed as a `CONDITION`, where the tree used to hold a search identifier while the checks read the rule's condition.
- **A quoted field key is cut into its name and modifiers after its escapes are read** ([#4331](https://github.com/opentidehq/opentide/issues/4331)). The lexer cut a field key at its pipes on the source bytes, and the pieces kept their escapes. A double-quoted key's `\xNN` and `\uNNNN` escapes and a single-quoted key's doubled quotes are now read first, as PyYAML does before pySigma splits the key. Each `FIELD_NAME`, `PIPE` and `MODIFIER` token still covers the source characters it came from, so an escaped pipe (`\x7c`) is a `PIPE` token four characters long. The checks, the `re` highlighting and the hover read each piece as the characters its escapes stand for.
- **Every YAML 1.1 escape of a double-quoted scalar is read** ([#4354](https://github.com/opentidehq/opentide/issues/4354)). Keys, values, field keys and conditions read the escapes PyYAML reads, an escaped line break and its folding included. The lexer read six of them and kept the others as written.
- **An escape YAML refuses is a `sigma_parse_error` at the escape** ([#4354](https://github.com/opentidehq/opentide/issues/4354)). This covers an unknown escape (`\q`), too few hexadecimal digits (`\x4`), and a surrogate or a number past U+10FFFF. PyYAML refuses the same escapes, a surrogate in its libyaml loader only.
- **A null condition is one `sigma_attribute_type` error** ([#4354](https://github.com/opentidehq/opentide/issues/4354)). `~` was a `sigma_parse_error`, and `null`, `Null` and `NULL` were a `sigma_unknown_identifier`. A null item of a condition list is reported the same way, at the item. A `condition:` with no value, which had no finding, is one too, at the key.
- **The errors sigma-1.0 1.6 requires are reported** ([#4489](https://github.com/opentidehq/opentide/issues/4489)). `sigma_invalid_cidr` covers host bits set. `sigma_attribute_type` covers `.inf`, `.nan` and a float that overflows (in a correlation's `condition` too), a `related` entry without `id` or `type`, a filter's `condition` that is a list, and an empty `condition` list. `sigma_missing_attribute` covers a `logsource` that names no `category`, `product` or `service`.
- **A syntax error at the end of a document belongs to that document** ([#4489](https://github.com/opentidehq/opentide/issues/4489)). An unclosed flow collection or an unfinished condition before a `---` was reported at the marker and counted against the next document, whose checks did not run.
- **A scalar tagged `!!str` is a string** ([#4489](https://github.com/opentidehq/opentide/issues/4489)), as PyYAML reads it. A quoted `timespan` (`'5m'`) is read as a plain one is.
- **A file of many broken documents is reported in linear time** ([#4491](https://github.com/opentidehq/opentide/issues/4491)). Placing each document's `sigma_parse_error` walked the file's tree from its start, so the time grew with the square of the number of broken documents. It now goes straight to the token. No finding changes.
- **`sigma_invalid_regex` quotes a lazy operator whole** ([#4499](https://github.com/opentidehq/opentide/issues/4499)): `(*?a)` is `no argument for repetition operator: *?`, not `*`.
- **Every check of a value reads the text YAML loads** ([#4529](https://github.com/opentidehq/opentide/issues/4529)): a block scalar without its indentation, folded, and with the last line breaks its header keeps, and a quoted or a plain scalar with its lines folded. `cidr: |-` with a network under it is no longer `sigma_invalid_cidr`, nor `level: |-` and the other attributes `sigma_attribute_type`. A message writes a line break in a value as `\n`.
- **A tagged date over an empty line is a string** ([#4529](https://github.com/opentidehq/opentide/issues/4529)). `! 2000-12-32`, an empty line and `10:00:00` was a `sigma_attribute_type`.
- **`sigma_invalid_cidr` names an IPv6 zone** ([#4529](https://github.com/opentidehq/opentide/issues/4529)): `fe80::%eth0/64` was refused as no network at all.
- **A value pySigma cannot load or compare is an error** ([#4529](https://github.com/opentidehq/opentide/issues/4529)). `sigma_attribute_type` covers three more kinds of value.
  - In a search: an unquoted date or time, a number past the largest float in any base, and `!!binary` data.
  - Anywhere in the document: a date the calendar does not have (`2024-13-45`), `0b_` and `0x_`, a tag PyYAML's safe loader does not know (`!foo`), and one that does not fit its value (`!!int x`).
  - A standard tag types its scalar, quoted or not: `!!int '5'` is a number, `!!float '.inf'` an infinity.
- **A tag or an anchor on the first key of a mapping that has its own is the key's** ([#4529](https://github.com/opentidehq/opentide/issues/4529)). `x: &a` with `&b k: v` under it no longer makes the mapping's second key a `sigma_parse_error`.
- **A modifier that takes a string refuses every other value** ([#4529](https://github.com/opentidehq/opentide/issues/4529)). `sigma_modifier_combination` covers a number, a boolean or null under `contains`, `startswith`, `endswith`, `windash`, `cased`, `expand`, `base64`, `base64offset`, the UTF-16 encodings and `cidr`, as it did for `re` and `fieldref`. Beside `exists`, a comparison or a time modifier, one finding says that the two do not combine. `!!str` with nothing after it is the empty string.

#### `opentide-connectors`

- **HarfangLab's own promotion of a Sigma rule to `stable` is not drift** ([#4215](https://github.com/opentidehq/opentide/issues/4215); [harfanglab-1.0 1.14](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#drift-read-back)). `harfanglab::unchanged` and `audit_held` read a Sigma rule sent `hl_status: testing` that the tenant holds `stable` as in sync on that member, through the new `harfanglab::promoted`. Any other `hl_status` held against the one sent is still a difference, `stable` sent and `testing` held included, and a YARA file is compared exactly. The proved `compare::unchanged` is unchanged. The specification's fixture `sigma_hl_status_promoted_to_stable` is copied in.
- **HarfangLab's auditor finds a YARA file by its marker** ([#4389](https://github.com/opentidehq/opentide/issues/4389); [harfanglab-1.0 1.18](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#drift-read-back), [drift 1.20](https://github.com/opentidehq/specifications/blob/main/specs/drift.md)). A YARA read-back whose `rule_id` is the rule's uuid has no binding: the auditor looks the file up by its marker, as deploy does, and reads the one candidate. It does the same after a recorded id answers `404` and the complete listing holds that id in no source. It lists each tenant's files once per run and forgets them in `begin_run`, so `HarfangLab` now holds that state and is built with `HarfangLab::default()`, not as a unit value.
  - `AuditRequest` gains `uuid`, the rule's `metadata.uuid`, which `opentide drift` always sets.
  - `Audit` gains `found`, the tenant's id of a rule the request named no binding for and the platform found another way; `opentide drift` reports it as the finding's `remote_id`.
  - `harfanglab::names_yara_source` says whether a tenant names a YARA source.
  - `AuditError` gains `code`, and `AuditError::coded` builds an `unreadable` failure whose reason is the code: `harfanglab_rule_duplicated` or `harfanglab_rule_lookup_failed`.
  - A struct literal of any of these types now needs the new field, `None` where there is nothing to give.

#### `opentide-yara`

- **A field two levels after an index is a member** ([#4283](https://github.com/opentidehq/opentide/issues/4283)): yara-x-parser nests the access after an index (`pe.s[0].a.b`), which the checker read as bare identifiers, `yara_undefined_identifier`; it now resolves each part against the value the access has reached, at any depth, and through an index inside the nested access (`signer_info.chain[0].subject`).
- **Member completion reads the platform's profile** ([#4315](https://github.com/opentidehq/opentide/issues/4315)): `Engine::completions` passes the dialect its `Setting::platform` names to the new `assist::completions_for`, which leaves out a profile's `absent_members` and what is under them. `assist::completions` is `completions_for` with no profile.
- **A call in the access nested after an index resolves its object there** ([#4320](https://github.com/opentidehq/opentide/issues/4320)): yara-x-parser makes such a call a `FuncCall` with an object, which the checker walked as an expression of its own; the object is now resolved on the value the access has reached, and the call on it.
- **Completion takes the rule being edited from the syntax tree** ([#4343](https://github.com/opentidehq/opentide/issues/4343)): `assist::completions` and `assist::completions_for` searched the text for `rule `, so a rule named `my_rule`, or one with `rule` in a comment or a string, was offered in its own condition, and its strings could be missed. The tree is the one highlighting parsed: the same text is not parsed again.
- **`yara_x_only_syntax` names the profile's engines** ([#4489](https://github.com/opentidehq/opentide/issues/4489)): YARA 4.5, 4.3 or 4.2 for HarfangLab, libyara for Bitdefender.
- **A comment around a hex string's `=` keeps `yara_hex_string`** ([#4670](https://github.com/opentidehq/opentide/issues/4670)): a fault in `$h = /* c */ { … }` was reported as `yara_parse_error`. A comment in `xor( /* c */ 300)` or beside a rule wildcard no longer changes the finding either.
- **Completion after an import on the same line** ([#4692](https://github.com/opentidehq/opentide/issues/4692)): `import "pe" rule a { condition: pe.` offers the members of `pe`, not the modules. Two imports on one line are both read, and one in a comment is not.
- **A computed percentage is held to its range** ([#4760](https://github.com/opentidehq/opentide/issues/4760)): `(50+100)% of them` is `yara_number_out_of_range`, as YARA-X 1.23.0 and libyara refuse it; only a literal above 100 was reported. `0%`, or a computed 0, is `yara_x_only_syntax` in a HarfangLab or Bitdefender signature, since libyara reads 1 to 100; a raw `.yar` file takes it, as YARA-X does.
- **A negative upper bound of a range is an error whatever the lower one is** ([#4760](https://github.com/opentidehq/opentide/issues/4760)): `$a in (filesize..-1)` is now a `yara_number_out_of_range`, as in YARA-X.
- **A right shift of a negative number by 64 or more is 0** ([#4760](https://github.com/opentidehq/opentide/issues/4760)): `(-1 >> 64) == 0` was reported as always false, and it is always true in YARA-X and libyara.
- **Constants are folded as YARA-X types them** ([#4760](https://github.com/opentidehq/opentide/issues/4760)). A number above `9223372036854775807` is unsigned, and so is what is computed from it: conditions such as `(0xFFFFFFFFFFFFFFFF & 1) - 2 < 0` now report `yara_number_out_of_range`, as YARA-X refuses them.
  - `+`, `-` and `*` report an overflow only when the result does not fit, so `9223372036854775807 + 1 + -1` is accepted.
  - A computed offset or quantifier above `9223372036854775807` reports `yara_number_out_of_range`.
- **A hex string split by a jump above 200 gets the slow-pattern warning** ([#4761](https://github.com/opentidehq/opentide/issues/4761)): `yara_slow_pattern` now follows the jump's upper bound, as libyara does, so `{ 41 42 43 44 [300] 00 00 }` and `[150-300]` warn.

#### `opentide-esql`

- **`FROM logs/a` is an error** ([#4329](https://github.com/opentidehq/opentide/issues/4329)). `esql_parse_error` now covers an index name in `FROM` or `TS` with a character Elasticsearch refuses. Date math names (`<logs-{now/d}>`) still pass; remote and excluded names are not checked.
- **`INLINE /* c */ STATS` is underlined whole** ([#4669](https://github.com/opentidehq/opentide/issues/4669)): `esql_unavailable` covered `INLINE` alone when a comment stood between the two keywords.
- **The ECS checks follow each `FORK` branch and each subquery** ([#4809](https://github.com/opentidehq/opentide/issues/4809)). A branch reads the columns before the `FORK`, and a subquery its own indices. `elastic_dataset_not_declared` reads a subquery's indices too.
- **A misspelt command in parentheses is one finding** ([#4810](https://github.com/opentidehq/opentide/issues/4810)). Its closing `)` ends the branch or the subquery, with a space before it or not, so no `esql_parse_error` follows.
- **`esql_metadata_id` is reported on the subquery that lacks `_id`** ([#4810](https://github.com/opentidehq/opentide/issues/4810)), and not where every subquery asks for it.
- **A no-break space is an error.** It passed as white space, and Elasticsearch refuses it. The error names the character. In an index name it is a warning, since Elasticsearch looks for an index with that character in its name ([#4808](https://github.com/opentidehq/opentide/issues/4808)).

#### `opentide-parse`

- **`Parse::depth` counts the error nodes `build` adds** ([#4336](https://github.com/opentidehq/opentide/issues/4336)). It was one too low for a tree with tokens left unconsumed when the root closed, and for one with a token or a second root after a closed root. Only a grammar with a bug builds such a tree.
- **Stray closes no longer nest a repaired tree without bound** ([#4336](https://github.com/opentidehq/opentide/issues/4336)). `build` opens at most one error node around the tree and keeps it open to the end. Events that alternated a stray token and a close used to add one node each time, past `MAX_TREE_DEPTH`.

#### `opentide-spl`

- **`=<`, `=>`, `<>` and `!~` in a search are highlighted as operators** ([#4337](https://github.com/opentidehq/opentide/issues/4337)). `highlight` returned no token for the four, while `=` and `==` were `operator`. `spl_search_operator` still reports them as before.
- **Completion and signature help find the command the cursor is in** ([#4476](https://github.com/opentidehq/opentide/issues/4476)). A `|` in a quoted string or a comment starts no stage (`makemv delim="|" `), and a subsearch's commands are its own: after `join host [search index=main | fields user] `, completion offers the options of `join`. Signature help no longer marks an option that an earlier stage names.
- **A comment no longer hides `spl_search_operator`** ([#4666](https://github.com/opentidehq/opentide/issues/4666)): ``a ``` c ``` == 1`` is reported as `a == 1` is.
- **A comment no longer changes `spl_unknown_datamodel_field`** ([#4667](https://github.com/opentidehq/opentide/issues/4667)): a data model name after ``as ``` c ``` `` or ``=``` c ``` `` is not reported, and a misspelled field that touches the comment before it is.
- **Commands, expression operators and options are read in any case** ([#4691](https://github.com/opentidehq/opentide/issues/4691)): `WHERE`, `And`, `in`, `Like`, `KEEPEVENTS=` and `DATAMODEL=` parse as their usual spelling does. `xor` is an operator, with the precedence of `or` (`SyntaxKind::XOR_KW`).
- **A `(` or `[` that is closed is no longer reported as never closed in SPL** ([#4745](https://github.com/opentidehq/opentide/issues/4745)). In `(=)`, the error is now at the `=`, the text that cannot be read.
- **`spl_unknown_command` reports a subsearch that starts with search terms** ([#4776](https://github.com/opentidehq/opentide/issues/4776)). `append [ index=main ]` is an error with the suggestion `search index`: Splunk takes the first word for a command.
- **`TERM()`, `CASE()` and `PREFIX()` take a macro alone** ([#4797](https://github.com/opentidehq/opentide/issues/4797)): a directive whose whole argument is a macro is no longer a `spl_parse_error`.

#### `opentide-compile`

- **`harfanglab::compile` refuses a Sigma rule whose `name` is over 100 characters** ([#4370](https://github.com/opentidehq/opentide/issues/4370); [harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#constraints)). The rule fails with `compile_failed`, the `harfanglab_sigma_name` message, at `name`, so it has no body. Until now only the rule model's check, which `validate` runs, reported it.

#### `opentide-workspace`

- **The `configuration` check reports a HarfangLab tenant with no source of a kind a rule deploys** ([#4371](https://github.com/opentidehq/opentide/issues/4371); [harfanglab-1.0 1.22](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#tenant-setup)). The finding is `missing_field` at `tenants.<i>.setup.sigma_source_id` or `yara_source_id`, once per tenant and kind. It names the rules and carries the tenant as `context.tenant`. A tenant with no source at all stays the configuration's single finding.
- **`datadog_rule_reference` follows the rule it names** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): when a rule gets or loses its `datadog` block, `Workspace::invalidate` names the rules that count its signals, so an editor no longer keeps the old finding on them.
- **A signal's new UUID reaches the rules that use it when its objective has two UUIDs** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): with a top-level `uuid` and another `metadata.uuid`, an editor kept the rule's old `invalid_ref`, or its absence.

#### `opentide-kql`

- **Completion offers the columns the steps before the cursor leave** ([#4394](https://github.com/opentidehq/opentide/issues/4394)). After `DeviceEvents | summarize Opens = count() by DeviceName | where `, `completions` offers `DeviceName` and `Opens`, not the 72 columns of `DeviceEvents`. Columns made by `extend`, `project`, `let` tables, `print` and ASIM parsers are offered with their type and the operator or schema they come from. A source the catalog does not know still gets the general columns beside the query's own.
- **Completion offers the tabular operators while one is typed** ([#4395](https://github.com/opentidehq/opentide/issues/4395)). `DeviceEvents | wh` gets the operators that `DeviceEvents | ` gets. A `|` in a string or a comment starts no step.
- **Hover describes a column that has a table's name as a column** ([#4396](https://github.com/opentidehq/opentide/issues/4396)). `Operation` in `OfficeActivity | where Operation == "x"` is the column of `OfficeActivity`; `opentide_kql::columns` lists it among the references too.
- **The scope checks read every tabular expression** ([#4690](https://github.com/opentidehq/opentide/issues/4690)): `search *` and `union *` in a `let`, a `join`, a `union` or a function get `kql_rule_search_star` and `kql_rule_union_star` in a Sentinel rule, and `kql_unscoped_search` and `kql_unscoped_union` elsewhere.
- **The checks read the subqueries of `fork`, `partition`, `mv-apply` and `facet`** ([#4774](https://github.com/opentidehq/opentide/issues/4774)). `kql_unknown_column`, `kql_type_mismatch`, `kql_unknown_value`, `kql_where_not_first` and `kql_join_summarize_before_project` are reported there, and `schema::Analysis::pipelines` holds a pipeline for each subquery.
- **`kql_where_not_first` is not reported after an operator that picks rows** (`take`, `limit`, `top`, `sample`, `scan`), or for a filter that calls a function of the rows' order (`prev`, `next`, `row_number`, `row_cumsum`).
- **`not` without parentheses is an error.** `where not Account == "x"` passed, and Kusto refuses it: `not` is a function there. The error (`kql_parse_error`) says to write `not(...)`. A column named `not` is read as one, and `not(a) == b` compares the result of `not(a)` ([#4788](https://github.com/opentidehq/opentide/issues/4788)).
- **A keyword called as a function is an error.** `where(a)` and `sort by asc (a)` passed, and Kusto refuses them ([#4788](https://github.com/opentidehq/opentide/issues/4788)).

#### `opentide-analysis`

- **Highlighting reads flow lists, flow maps and trailing comments in Tide YAML** ([#4397](https://github.com/opentidehq/opentide/issues/4397)). `techniques: [T1003.001] # why` was one `string` token: it is now `punctuation.bracket`, `punctuation.delimiter` and `comment` tokens, with each item and key coloured as in a block list or mapping, over several lines too. A comment after any other value (`tlp: clear # note`) is a `comment` as well, and one after a key (`metadata: # note`) no longer hides which fields are under it.
- **A HarfangLab decomposed YARA rule's comma-joined `meta.os` is assembled as the systems it joins** ([#4600](https://github.com/opentidehq/opentide/issues/4600)). For `os: 'Windows,Linux'`, the rule the YARA engine checks writes `file` as `file.pe,file.elf`, exactly as for `os: [Windows, Linux]` and as deploy writes it. `harfanglab_yara_os` checks each joined system: an unknown system or a repeated one is reported, and so is a blank beside a comma.
- **`tide::extract_injections` finds a query in every YAML spelling of its key** ([#4720](https://github.com/opentidehq/opentide/issues/4720)). For a file that loads, a query's text is the loaded value and its place comes from the loader's marks; the line reader is left for files that do not load. A tab after the colon, a space between a quoted key and its colon, an anchor or tag on the key, `? query`, a flow mapping and an alias no longer hide the query.
  - `InjectedQuery::is_placed` is false for a loaded query that does not read back in place: it is analysed, and its findings are on its key
  - API: `ScalarPlace` gains the public field `flow`, so a struct literal of it needs one more field

#### `opentide-lucene`

- **`ecs_type_mismatch` reads the value after a range operator** ([#4475](https://github.com/opentidehq/opentide/issues/4475)). `event.duration:>=5` was an error, as if `>=5` were the value.
- **Lucene: a regexp with a numeric interval is checked for complexity** ([opentide#4714](https://github.com/opentidehq/opentide/issues/4714)). `/(<17-271>){1,13}/` now reports `lucene_regexp`, as Elasticsearch 8.19 and 9.x refuse it; before, any regexp holding a `<n-m>` was accepted whatever its cost.
- **An empty group is an error.** `a AND ( )` passed, and Elasticsearch fails the query ([#4790](https://github.com/opentidehq/opentide/issues/4790)).
- **`~` after a regular expression is a warning.** `/r/~2` was a syntax error. Lucene reads it and ignores the `~2`, which the warning (`lucene_fuzzy`) says ([#4790](https://github.com/opentidehq/opentide/issues/4790)).

#### Across crates

- **Signature help in KQL, EQL and YARA reads no string and no comment** ([#4635](https://github.com/opentidehq/opentide/issues/4635)). A comma or a parenthesis in a string, a comment or a YARA regular expression no longer moves the highlighted argument or picks another function. In KQL and EQL, a string left open on a line above hides that line only. In KQL, an operator's help is the current step's: a `|` in a string starts no step.

#### `opentide-lsp`

- **YARA-L and Exabeam fields complete as fields** ([#4636](https://github.com/opentidehq/opentide/issues/4636)). `textDocument/completion` gave them the kind Text. Variables (YARA-L, Falco) and constants (Falco, Sigma, CQL) have their kinds too.
- **A YARA fault in a rule block is shown once** ([#4772](https://github.com/opentidehq/opentide/issues/4772)): an `include`, a signature that can never match or a duplicate rule name in `configurations.harfanglab.yara` was shown both as `schema_validation` and under its `yara_*` code. The editor, `opentide/analyze`, `opentide-lsp analyze` and `opentide tui` now show the `yara_*` diagnostic alone, as `opentide validate` does.
- **API: `validate_file`, `validate_standalone` and `ObjectFindings::for_file` take the engine's analysis** of the text and return both, each fault once. `opentide_workspace::validate::without_engine_reported_yara` is the rule they share with `validate`.
- **Memory no longer grows with each configuration change** ([#4795](https://github.com/opentidehq/opentide/issues/4795)): each change that altered the Tide field catalog kept about 2.4 MB until the server stopped.

#### `opentide-s1ql`

- **A `$` on its own in an S1QL query is reported as one** ([#4656](https://github.com/opentidehq/opentide/issues/4656)). `$name` in a rule body, or a `$` apart from its name, was reported as a regex shorthand `$"…"` that is never closed.
- **A `\` at the end of an S1QL query is no longer reported as a string that is never closed** ([#4656](https://github.com/opentidehq/opentide/issues/4656)). It is reported as a backslash with nothing to escape.

#### `opentide-cql`

- **A comment after a blank may stand between a field and `:=`** ([#4668](https://github.com/opentidehq/opentide/issues/4668)): `[404 /* c */ := max(y)]` and `a=1 b /* c */ := 2` were refused with `cql_parse_error`.
- **`cql_unknown_field` and `cql_event_field_near_miss` read each subquery by its own data** ([#4775](https://github.com/opentidehq/opentide/issues/4775)). The subquery of `join`, `defineTable` or `correlate` is checked by its own pins, and one of `selfJoin` by the query's as well.

#### `opentide-schema`

- **A platform file with a duplicate or padded tenant name is a finding** ([#4684](https://github.com/opentidehq/opentide/issues/4684)). The language server reports `tenant_duplicate_name` at the second `[[tenants]]` table's `name`, and `tenant_name_padded` at a name with white space at either end.

#### `opentide-kuery`

- **A field named `not` is accepted.** `not:a` and `not<5` were errors. Kibana reads `not` as the operator only when white space follows it ([#4789](https://github.com/opentidehq/opentide/issues/4789)).

#### `opentide-eql`

- **A form feed or vertical tab is an error**, as in Elasticsearch ([#4808](https://github.com/opentidehq/opentide/issues/4808)).

## [1.4.1] - 2026-12-19

The browser build of the language server answers `workspace/diagnostic` again.

### Fixed

#### Across crates

- **The browser build (`opentide-wasm-web`) answers `workspace/diagnostic` again** ([#4099](https://github.com/opentidehq/opentide/issues/4099)). In 1.4.0 the workspace check's `backtest.toml` date check called `jiff::Timestamp::now()`, which panics on `wasm32-unknown-unknown` without jiff's `js` feature; the module (panic=abort) trapped, and every later `LanguageServer.handle` call threw "recursive use of an object". The browser build turns on jiff's `js` feature and reads JavaScript's `Date`.

## [1.4.0] - 2026-12-19

The engine and language server follow opentide 1.4.0: signal reuse in the editor, UUID references matched exactly, and parser fixes.

### Upgrade

#### Across crates

- If you build a `ReportDeploy`, drop `report`; if you match a `CarbonBlack::deploy_report` result, read its `change`, and `elsewhere` and `left` for the other reports ([#3619](https://github.com/opentidehq/opentide/issues/3619)).

#### `opentide-analysis`

- If you pass a UUID a person typed to `SignalLibrary::signal`, `SignalLibrary::refs` or `Index::signal`, trim it first: they compare it as written.

### Breaking

#### `opentide-connectors`

- **`CarbonBlack::deploy_report` returns `Deployed`.** It holds the rule's `ReportChange`, the other reports the rule's IOC was taken out of (`elsewhere`) and those it could not be taken out of (`left`); `ReportChange::IocRemoved` and `ReportDeploy::report` are removed: a rule's report is titled with its `name` ([#3619](https://github.com/opentidehq/opentide/issues/3619)).

#### `opentide-compile`

- **`carbon_black::Report::report` is removed.** The report's title is `Report::name`, and the deploy body has no `report` member ([#3619](https://github.com/opentidehq/opentide/issues/3619)).

#### `opentide-schema`

- **`CarbonBlackConfig::report` is removed.** A block that sets it fails the model's unknown-key check, which `validate` reports as `carbon_black_report_removed` ([#3619](https://github.com/opentidehq/opentide/issues/3619)).

#### `opentide-analysis`

- **`SignalLibrary::signal` and `SignalLibrary::refs` do not trim the UUID.** A UUID compares by its exact text with ASCII letters folded, so a value with blanks around a UUID names no signal, as `opentide validate` has it ([#4071](https://github.com/opentidehq/opentide/issues/4071)).

#### `opentide-workspace`

- **`Index::signal` and the coverage views do not trim the UUID they look up.** A `reuse` or a `detection_model` with blanks around a UUID resolves to no signal: `effective_signals`, `bound_signals`, `bound_owners`, the coverage reports, the object view's links and the catalogue's edges leave it out, where `Index::signal` trimmed its needle and `Index::object` never did ([#4071](https://github.com/opentidehq/opentide/issues/4071)).

### Added

#### `opentide-analysis`

- **`tide::SignalLibrary`** is the signal library of the workspace index: every UUID goes to its first claim in index order (threats, objectives, rules by path in byte order; an objective's own UUID before its definitions), whatever its case. `SignalLibrary::new` builds it once, and `SignalLibrary::scoped` with a `SignalScope` (the object folders `validate` reads, which a host gives through `WorkspaceHost::signal_scope`) counts only the files `validate` indexes, each under its folder's family; `resolve` gives a `SignalClaim` (an object or a `SignalDef`), `signal` the definition (the needle trimmed, as `validate` finds it), `signals` the library in order and `refs` the places that name a signal. `SignalDef` (the UUID, name, description, severity, owning objective and position of a definition, with `tlp` and `uuid_range`), `SignalRefKind`, `signal_markdown`, `hover_tide_scoped` and `completions_tide_scoped` are public too ([#587](https://github.com/opentidehq/opentide/issues/587)).
- **`ObjectRef`, and so `opentide/catalog`'s `refs`, list `objective.signals.N.reuse`** (and the definitions' `uuid` and `parent`), for `objective::1.0` as well ([#587](https://github.com/opentidehq/opentide/issues/587)).
- **`tide::ReferenceFields` and `tide::is_whole_reference` tell a whole reference from a longer value.** `ReferenceFields::of(source)` reads a buffer's reference fields once, and `is_whole(span, uuid)` says whether the UUID at a byte span is the whole value of its reference, as the buffer parses it, so an escaped blank counts. `is_whole_reference(source, at, uuid)` asks for one offset ([#4071](https://github.com/opentidehq/opentide/issues/4071)).

#### `opentide-lsp`

- **Signal UUIDs resolve in the editor.** `textDocument/definition` on a signal UUID (an `objective::1.1` `signals[i].reuse`, a definition's `uuid` or `parent`, a rule's `detection_model`) goes to the `uuid` line of its first definition in the library, the owner `validate` names (only the object files `validate` indexes claim a UUID: a buffer in a subfolder of an objects folder does not); `textDocument/hover` shows its name, owning objective, severity, TLP and description; `textDocument/references` lists its declaration (the library's definition, with `includeDeclaration`), twin definitions, bindings, parents and rules' `detection_model`s, in any letter case. A UUID an object (a threat, an objective, a rule) has first resolves to that object, never to a signal ([#587](https://github.com/opentidehq/opentide/issues/587)).
- **`textDocument/completion` offers the signal library inside `signals[i].reuse`.** Each item reads `{owner}::{signal}`, inserts the UUID, replaces the value typed and keeps the `reuse:` key, the quote and the flow mapping's brace, and leaves out the definitions the buffer being edited holds and the UUIDs it binds already ([#587](https://github.com/opentidehq/opentide/issues/587)).
- **The editor checks Splunk search macros.** In a Splunk rule's query, each backtick call resolves against the `[[macros]]` of `platforms/splunk.toml` and the tenants' snapshots, with the `splunk_macro_*` diagnostics at the call; completion after a backtick, hover with the expansion, and go to definition into `splunk.toml`, whose entries get the configuration checks as you type ([#3554](https://github.com/opentidehq/opentide/issues/3554)).
- **The editor reports `carbon_black_report_removed` and `carbon_black_report_collision`.** A Carbon Black Cloud block that still sets `report`, and two rules that would deploy to one report, are errors as you type, the second on each rule's file ([#3619](https://github.com/opentidehq/opentide/issues/3619)).

#### `opentide-compile`

- **`opentide_compile::dry_run::Request::platforms` and `Request::narrowed_to`: a plan narrowed to several platforms** ([#3591](https://github.com/opentidehq/opentide/issues/3591)). `platforms` names more platforms beside `platform`; the plan covers their union, and every platform when both are empty. `narrowed_to` lists them, each once.

#### `opentide-esql`

- **`removes_column` says whether an ES|QL query clearly leaves a column out** ([#3836](https://github.com/opentidehq/opentide/issues/3836)). It is `true` when `output_columns` knows the columns and the name is not among them, or when a `KEEP` without it, a `DROP` pattern that matches it or a `RENAME` of it removes it while the columns stay unknown, read from the tree; a query that does not parse, or one with a command that may define the name again, is `false`.

### Changed

#### `opentide-connectors`

- **`crowdstrike::Session::delete_detection_rule` returns whether the rule was gone already** ([#3849](https://github.com/opentidehq/opentide/issues/3849)). It returns `Result<bool, ConnectorError>`, `true` when a `DELETE` answered `404` or `409` was followed by a read that confirms the rule gone (`crowdstrike::confirms_gone`, new, whose error `crowdstrike::NotGone` says what the read showed); a rule listed `deleting` is read again, `connector::DELETE_PASSES` (3, new) reads at most. `sentinel_one::SentinelOne::delete_unless_gone` (new) is the deploy's delete, read back the same way after every `DELETE` (`sentinel_one::confirms_gone` and `sentinel_one::NotGone`, new), and sent again while the console still lists a rule a `200` matched, `DELETE_PASSES` passes at most; `delete_rule` sends the `DELETE` alone, as before. `crowdstrike::held_rule` finds the rule by `id` or `rule_id`, and reads a `200` whose only errors have code `404` as no rule.
- **`sysdig::RuleOutcome` has a `gone` field** ([#3849](https://github.com/opentidehq/opentide/issues/3849)). It is `true` when a delete found its rule gone from Sysdig, confirmed by the rule-name lookup, and wrote nothing. Its `Deployer` then raises `RULE_GONE`. A struct literal of `RuleOutcome` needs the field. `google_secops::client::Client::rule_listed` (new) reads the instance's rule list, every page, for one rule id, and `google_secops::client::names_rule` (new) says whether a rule resource name is that rule's. A DELETION's `NOT_FOUND` is gone only when that list answers without the rule.
- **`datadog::Session::delete_rule` returns a `datadog::Deleted`** ([#3849](https://github.com/opentidehq/opentide/issues/3849)), `Deleted` for a 2xx or `NotFound { action, resent }` for a `404`, which the deploy confirms against the org's listing before a rule is gone; it returned `bool`. `exabeam::Session::all_rules` (new) lists the tenant's rules unfiltered, each an object with an `id`. `google_secops::client::Client::rule_listed` takes only a JSON object for a page, and refuses any page token it has seen on the listing.

#### `opentide-lsp`

- **Object references resolve in any letter case in the editor.** `textDocument/definition` on a `detection_model`, an `objective.threats` entry or a `threat.chaining[].vector`, `textDocument/references`, document links, inlay hints, the reference lens and document highlights find the object when the UUID differs from the object's own only in case, as `opentide validate` does; `SignalLibrary::object` finds an object by the identifier `validate` indexes it under, as a reference does ([#4071](https://github.com/opentidehq/opentide/issues/4071)).
- **One case fold for UUIDs, the ASCII one.** Letters of ASCII compare without regard to case and every other character is as written, in the editor as in `opentide validate`: `opentide_core::ids::fold_case` is the one definition both use (`SignalLibrary`, `index_object`, `uuid_span`, document highlights), and `x-É` is not `x-é` ([#4071](https://github.com/opentidehq/opentide/issues/4071)).
- **A padded reference names nothing in the editor.** `textDocument/definition`, `textDocument/references`, `textDocument/documentHighlight`, document links and inlay hints find no object or signal for a UUID inside a quoted value with blanks around it, written as spaces or as an escape (`"\t<uuid>"`). `textDocument/references` lists each rule at the field that names the object, not at the first place the file spells its UUID ([#4071](https://github.com/opentidehq/opentide/issues/4071)).

#### `opentide-workspace`

- **`Index::object(family, uuid)` finds an object in any case, and `Index::lookup` is removed in favour of `Index::find`.** `Index::find(uuid)` resolves in index order (threat, objective, rule) in any case, where `lookup` tried the rules first and compared the UUID as written. `Index::canonical(uuid)` gives an object's or a signal's own UUID; `Index::get` stays exact, and `index::fold_uuid` is `opentide_core::ids::fold_case` ([#4071](https://github.com/opentidehq/opentide/issues/4071)).

#### `opentide-analysis`

- **The hover shows no signal or object for a padded reference.** On a UUID inside a value with blanks around it, `hover_tide` shows no signal or object, and `document_links` and `inlay_hints` leave it out, as `opentide validate` finds none ([#4071](https://github.com/opentidehq/opentide/issues/4071)).

### Fixed

#### `opentide-esql`

- **`HIGHLIGHT ... ON` and `FILLNULL ... ON` take name patterns inside a subquery or a `FORK` branch** ([#3604](https://github.com/opentidehq/opentide/issues/3604)). In `EXPLAIN (FROM a | HIGHLIGHT ON *x, b.*)`, a `FROM (...)` subquery or a branch of `FORK (...)`, `*x` and `b.*` were a syntax error ("expected a name pattern"), because the lexer read the names after `ON` only at the top of the query. They now read as they do there.

#### `opentide-falco`

- **A Falco transformer shows its hover again, with an example Falco loads** ([#3604](https://github.com/opentidehq/opentide/issues/3604)). Hovering `tolower(`, `getopt(`, any other transformer or `val(` showed nothing. Their token includes its `(`, and the lookup did not match it. Two of the examples were also refused by the engine, as libsinsp refuses them: `getopt` and `join` take a list, and `proc.args` and `proc.aname` are one string each. `getopt`'s example is now `getopt((proc.args[0], proc.args[1]), "nt:")[t]`, and `join`'s is `join(",", fd.types)`.

#### `opentide-kuery`

- **The "no implicit `and`" syntax error no longer reads a brace into a value** ([#3604](https://github.com/opentidehq/opentide/issues/3604)). For `(a:1}or b:2)` it said `1}or b` is read as one value. Kibana never reads `{` or `}` into a value, so the error now points at the brace.

#### `opentide-analysis`

- **`backtest::classify` tells an EQL event query and a row-wise ES|QL query from the rest** ([#3836](https://github.com/opentidehq/opentide/issues/3836)). Both were `QueryShape::Unknown` and so replayed run by run. A `<category> where <condition>` EQL query with no pipe is `RowWise`, and so is an ES|QL query that starts with `FROM` and holds only `WHERE`, `EVAL`, `KEEP`, `DROP`, `RENAME`, `DISSECT`, `GROK` and `ENRICH`; every other command, a sequence, a pipe or a subquery is `Aggregating`, and text that does not parse stays `Unknown`. `time_relative` is true for ES|QL that calls `NOW` or has a query parameter, and `rebase` answers `Unsupported` for it.
- **`tide::SignalLibrary` gives a UUID to the owner `validate` names in the malformed cases** ([#4072](https://github.com/opentidehq/opentide/issues/4072)). `index_object` and `index_value` index an object that writes its UUID only at the top level (`IndexEntry::uuid` is the `metadata.uuid`, else that one, and `IndexEntry::uuid_claimed` is `false` for it: an objective owns its definitions under it and claims nothing, and `IndexEntry::identifier` is the UUID `validate` indexes the object under, which a reference finds it by: `SignalLibrary::object` answers none when a library signal has the UUID, else the object written exactly so, else the first in index order in another case, so a file that writes both a top-level `uuid` and a `metadata.uuid` is found by the first alone), and an identifier that is a number (`uuid: 5` is `5`, as `validate` prints it). A signal definition whose `uuid` is a number is a definition and a claim, so `SignalDef::uuid` is a `Cow<str>`; `ObjectRef` lists a reference field that holds a number. `tests/signal_library_parity.rs` builds `opentide_workspace::Index` and the library on the signal-reuse conformance workspaces and on malformed ones and asserts each signal UUID has the same owner and each reference the same object.

#### `opentide-lucene`

- **`regexp::check` holds its work budget to the 30 ms it documents** ([#3952](https://github.com/opentidehq/opentide/issues/3952)). `WORK_BUDGET` was 8 million units, documented as about 30 ms of one construction and measured at 50 to 100 ms (6 to 11 ns a unit, up to 15 on nested repetitions), and a body is built up to three times (9.x's two readings and 8.19's). It is 3 million units now. A body whose construction needs more returns `Verdict::Unchecked`, which `elasticsearch_problems` reports as "may refuse" or "cannot be checked", never a wrong verdict; a body of 14 nested `+` groups, which 9.x refuses at 5.5 million units, is one of them. The `query_at` fuzz input of the issue spent 14.5 million units across its three constructions and now spends 8.5 million.

#### `opentide-yara`

- **A finding about a parenthesised operand shows the parentheses** ([#3953](https://github.com/opentidehq/opentide/issues/3953)). For `(1) + 1 < 2 == 3` the type error "this operand is a boolean" marked `1) + 1 < 2`, a closing parenthesis without its opening one; it now marks `(1) + 1 < 2`. The same held for an operand of `%`, `~`, `&`, `|`, `^`, `<<`, `>>`, `contains`, `matches`, a quantifier or percentage, an `at` offset, an index and a range's bounds, and for the range of `a .. b` with parenthesised bounds.

#### `opentide-spl`

- **`signature_help` no longer reads a call left open before a `|` as the call the next stage is in.** After `in(ex=main | lookup `, it showed the `in` function's help instead of `lookup`'s. A pipe now ends the calls open in its stage, a `|`, `,` or parenthesis inside a quoted string is text, and a `[` subsearch starts afresh ([#4001](https://github.com/opentidehq/opentide/issues/4001), [#4002](https://github.com/opentidehq/opentide/issues/4002)).
- **`rename` reads a quoted name glued to the rest of its word as one name, and `IN` takes a macro call as its list.** `rename "Web".* AS *` (ES's `drop_dm_object_name("Web")` expanded) no longer reports `expected `as``, and `dest IN `private_ranges`` in a search or in `where` no longer reports `expected `(` after `IN``. `InClause` gains a `macro_call` accessor: its grammar is `field:FieldRef 'IN' (ValueList | MacroCall)` ([#4026](https://github.com/opentidehq/opentide/issues/4026)).
- **The SPL grammar reads five more forms of ESCU's detection searches that Splunk 10.6 parses** ([#4030](https://github.com/opentidehq/opentide/issues/4030)). `mstats` is a `TstatsCommand`, its keyword a `tstats` token. `Assignment` takes a leading `-` glued to its name (`-time = _time`). An aggregate reads a `-name` field (`min(-time)`) and an alias with a glued parenthesis (`as aceFlags(inheritance)`, a `FunctionCall`). A search's `IN` list takes a trailing comma. `transaction`'s `startswith=` and `endswith=` take a `SearchGroup` or a `FieldValue` (`OptionValue` has both).
- **The SPL lexer and grammar read ten more forms of ESCU's detection searches that Splunk 10.6 parses** ([#4030](https://github.com/opentidehq/opentide/issues/4030)). A search word keeps a `"` that an odd run of backslashes escapes (`stops_word`, `escaped_quote`: proved with the rest of the word scan, `cargo xtask verify`; `a=x\\"y` still ends the word at the quote, as Splunk's own parser reads it). `/` may continue a field word. `Glob` takes empty parentheses glued to it, and the word after them (`*GetCurrent()*`), and a `convert` key of glued pieces (`ctime(*ttime)`). `Number` takes a leading `.`, where an operand starts (`.25`). `SearchExpression` takes commas between the terms of a group, a search's `IN` list a leading comma, and `tstats`'s `ByClause` options before its first field. `Identifier` may end in a stray `search_word` quote (`count'`). `stats` reads `.name` as a field (`values(.process_hash)`).

#### `opentide-lsp`

- **The signal library of a document in a root counts the root's configured object folders before its workspace has loaded** ([#4072](https://github.com/opentidehq/opentide/issues/4072)). The scope is read from the root's configuration, once and kept until a configuration file changes, not from the loaded workspace, so a hover, definition, references or completion on a signal answers with the owner `validate` names at once (a file in a subfolder of an objects folder, or outside the folders `paths.toml` names, claims nothing). A document outside every root, and a root whose configuration does not resolve (or broke after its workspace loaded), count every object under its schema's family.

## [1.3.1] - 2026-12-12

Sysdig's Falco macros and lists are read from `platforms/sysdig.toml`.

### Breaking

#### `opentide-lsp`

- **Falco macros and lists are read from `platforms/sysdig.toml`** ([opentide#3560](https://github.com/opentidehq/opentide/issues/3560)). Diagnostics, semantic tokens, tenant completion and hover now apply to the top-level `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, at their place in that file, open or closed. `platforms/sysdig-falco.toml` is no longer read: open or closed, it gets one `sysdig_falco_file_moved` at its start.

#### `opentide-workspace`

- **`sysdig_falco::FILE` is `platforms/sysdig.toml`** ([opentide#3560](https://github.com/opentidehq/opentide/issues/3560)). `sysdig_falco::read` reads the entries from the platform file and, while `sysdig_falco::MOVED_FILE` exists, adds the issue `sysdig_falco_file_moved`; `Issue::file` names the file an issue is about.

#### `opentide-schema`

- **`configuration::checks::FALCO_FILE_STEM` and `FALCO_FILE_KEY` are `MOVED_FALCO_FILE_STEM` and `MOVED_FALCO_FILE_KEY`** ([opentide#3560](https://github.com/opentidehq/opentide/issues/3560)). The Sysdig configuration model takes `macros` and `lists`, and `text_issues` and `file_issues` report the moved file with `MOVED_FALCO_FILE_MESSAGE`.

### Added

#### `opentide-core`

- **`codes::SYSDIG_FALCO_FILE_MOVED`** ([opentide#3560](https://github.com/opentidehq/opentide/issues/3560)): a workspace still has `platforms/sysdig-falco.toml`, which is no longer read.

## [1.3.0] - 2026-12-12

Sysdig policies, macros and lists in the editor, and formal verification of the core.

### Upgrade

#### `opentide-highlight`

- If your editor, theme or `semanticTokenScopes` keys on the Tide grammar's scopes `variable.other.property.tide`, `string.unquoted.plain.tide`, `string.unquoted.block.tide` or `string.quoted.opentide`, key on `entity.name.tag.yaml.tide`, `string.unquoted.plain.out.yaml.tide`, `string.unquoted.block.yaml.tide` and `string.quoted.opentide` (now with `string.unquoted.plain.out.yaml.tide` innermost). Regenerate the grammar with `opentide-lsp generate-highlights`, and take `highlights/spec.toml` at 0.3.4 if you keep a copy.

#### `opentide`

- If you build a `DatadogQuery` or a `DatadogDetection` with a struct expression, add `location: None`, or `learning_threshold: None` and `baseline_user_locations: None`; a block read from YAML or JSON needs no change.

### Breaking

#### `opentide-highlight`

- **The Tide YAML grammar's scopes are those of a YAML file** ([opentide#1809](https://github.com/opentidehq/opentide/issues/1809)). `generate_tm_language` for `TideYaml` emits new scopes for the ones 1.0.0 shipped, so an editor or theme that keys on the old ones no longer matches, and the `tide.property` capture's `tm` in `highlights/spec.toml` changes with them (HighlightSpec 0.3.4).
  - A key: `variable.other.property.tide` is now `entity.name.tag.yaml.tide` (the `tide.property` capture's `tm`).
  - A plain value: `string.unquoted.plain.tide` is now `string.unquoted.plain.out.yaml.tide`.
  - The text of a block scalar: `string.unquoted.block.tide` is now `string.unquoted.block.yaml.tide`.
  - A quoted value: `string.quoted.opentide` is now `string.quoted.opentide string.unquoted.plain.out.yaml.tide`.
  - An enumeration member: `variable.other.enummember.tide` is now `variable.other.enummember.tide support.constant.enum.tide`.

#### `opentide`

- **The Datadog block's models gain three fields** ([opentide#3414](https://github.com/opentidehq/opentide/issues/3414)). `DatadogQuery` gains `location` (the field `impossible_travel` compares), and `DatadogDetection` gains `learning_threshold` (`new_value`) and `baseline_user_locations` (`impossible_travel`), all `Option`s that Datadog's own rules use. Reached through `opentide::models::RuleConfigurations`, both structs can be built with a struct expression, so one that lists every field no longer compiles. See Upgrade.

### Added

#### `opentide-highlight`

- **The Tide grammar's scopes are public constants** ([opentide#1809](https://github.com/opentidehq/opentide/issues/1809)). `KEY_SCOPE`, `VALUE_SCOPE`, `BLOCK_TEXT_SCOPE`, `ENUM_MEMBER_SCOPE` and `ENUM_VALUE_SCOPE` name the scopes an editor's `semanticTokenScopes` lists first for `property`, `string` and `enumMember`, and `quoted_value_scope` builds a quoted value's.

#### `opentide-core`

- **`Node::expansion_bound` gives at least the nodes a walk from a node can meet, every alias expanded** ([#2625](https://github.com/opentidehq/opentide/issues/2625)). For a loaded document it is the loader's cap (`MAX_EXPANDED_NODES`, or `EXPANSION_FACTOR` times the nodes written if that is more); for a tree a `Builder` made, its nodes plus the bounds of the subtrees grafted into it.
- **`opentide_core::mask` masks known secrets and whole-word identifiers out of text** ([#2632](https://github.com/opentidehq/opentide/issues/2632)). `mask_secrets(text, secrets, mask)` replaces every byte any occurrence of any secret covers (occurrences that overlap one another as one) and, when every secret is longer than the mask, repeats until none is left; `mask_identifiers` replaces an identifier only as a whole word. The kernel is proved with Verus: every covered byte is masked and every other byte kept, no secret survives the repeated pass, and masking is idempotent.
- **`CompletionItem::insert_text`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)): the text accepting an item inserts when it is not the label (`with_insert_text`).
- **New codes:** `sysdig_policy_missing`, `sysdig_policy_type_mismatch` and `sysdig_policy_managed`, the codes sysdig-1.1 names, which the Sysdig connector's preflight now takes from here too.

#### `opentide-schema`

- **The walks over a whole node tree enter each node through a visit budget, `from_node::Visits`, proved never to pass its limit** ([#2625](https://github.com/opentidehq/opentide/issues/2625)). `configuration::repr::node`, `configuration::merge::to_json`, `Any`'s `Serialize` and `migration::vocab_scope::scalars` take the tree's `Node::expansion_bound` as their limit, so no document the loader accepts changes; a tree past it is cut short where the budget ran out (`Any`'s `Serialize` returns an error).

#### `opentide-parse`

- **`opentide_parse::walk` is public, with `Walk`, a preorder walk a caller's proved loop can drive** ([#2671](https://github.com/opentidehq/opentide/issues/2671)). `Walk::new` and `Walk::next` hand out a node's subtree one element at a time with its depth, as `walk_once` does with a closure. For a Verus proof, a walk keeps a ghost record of what it has handed out (`Walk::visited`), which is always a prefix of the whole walk (`Walk::whole`) and is the whole walk once `next` returns `None`. `lemma_node_depths_preorder` proves that the depths of the nodes in a walk start at 0 and rise by at most one from each node to the next. The record is ghost, so the walk costs nothing more at run time.

#### `opentide-analysis`

- **A Datadog third-party rule's case `query` is checked as the search syntax, and a scheduled rule's own calculated fields are not flagged** ([opentide#3414](https://github.com/opentidehq/opentide/issues/3414)). `cases[].query` is highlighted and checked under the `rule` profile; `datadog_calculated_field_in_rule` no longer fires on a `#name` the block's `calculated_fields` defines under a `schedule`.
- **`WorkspaceHost::sysdig_policies`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)): the host hands over each Sysdig tenant's policies (`SysdigTenantPolicies`, `SysdigPolicy`). The default is none.
  - With policies, `analyze` adds the snapshot findings to a Tide rule's diagnostics, and `completions` and `hover` answer in `configurations.sysdig.policies`.
  - `tide::sysdig_policies::inlay_hints` gives the stale-name hints (`PolicyHint`).
- **`sysdig_setup`: the tenant policies of `sysdig.toml` against the tenants' snapshots** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)). `issues` gives configuration findings by field path (`sysdig_policy_missing`, `_managed`, `_disabled`, `_renamed`), and `hover` and `completions` answer in `[[tenants.setup.policies]]`, a flat list written as tables or as an inline array. `is_sysdig_configuration` names the file; `listed_policy_ids` reads the ids each tenant lists.
- **`sysdig_falco::falco_entry_diagnostics`** ([#3493](https://github.com/opentidehq/opentide/issues/3493)) checks each macro's condition (an append after its base's text) and reports an append without a base (`sysdig_falco_base_missing`); `opentide validate`'s `queries` check runs it over `platforms/sysdig-falco.toml`; `WorkspaceHost::falco_definitions` carries the entries to the analysis.

#### `opentide-falco`

- **The Falco engine knows Sysdig's `awscloudtrail` source** ([#3446](https://github.com/opentidehq/opentide/issues/3446)). Its fields are the names Sysdig's field reference serves for it (`data/catalogs/sysdig/fields.toml`): completion offers them, and any other name is `falco_unknown_field`. `falco_unknown_source` now warns only on a source Sysdig runs that has no field catalogue yet; a source Sysdig does not run is the model's `sysdig_source_unknown` error.
- **A field catalogue for every Sysdig source** ([#3454](https://github.com/opentidehq/opentide/issues/3454)). `data/catalogs/sysdig/fields.toml` holds `windows`, `guardduty`, `azure_entra`, `azure_platformlogs`, `gcp_auditlog`, `k8s_audit`, `okta` and `github` beside `syscall` and `awscloudtrail`. A Sysdig source named as an upstream one has a key of its own (`k8s_audit+sysdig`), which `Context::field_source` selects for a Sysdig block, so a `.falco` file keeps the plugin's fields. `windows` resolves through libsinsp's classes and takes its agent's own event argument names (`evt.arg[filename]`, `evt.type.is[ReadFile]`).
- **`SysdigFields::validates` (`Validates`) and `SysdigFields::reads_libsinsp`** ([#3454](https://github.com/opentidehq/opentide/issues/3454)). A source Sysdig runs no field validator for (`azure_platformlogs`, `unvalidated = true` in the catalogue) reports an unknown field as a warning in a Sysdig block; a source whose outputs Sysdig does not validate (`awscloudtrail`, `outputs_unvalidated = true`) does so in an output. `reads_libsinsp` is computed once when the catalogue loads instead of on each resolution.
- **A dotted suffix is an argument only for libsinsp's own fields** ([#3454](https://github.com/opentidehq/opentide/issues/3454)). `Catalog::lookup` no longer resolves `entra.user.name` as `entra.user` with an argument: a plugin's or a Sysdig cloud source's field takes its argument in brackets, so the name is `falco_unknown_field`, not `falco_field_argument`.
- **`falco_unknown_source` is reserved.** Every source a Sysdig custom rule may name has a catalogue, so the engine no longer reports it.
- **Hover and completion read the snapshotted tenants** ([#3493](https://github.com/opentidehq/opentide/issues/3493)). With `Context::tenants` set, `hover` shows a bare macro's condition or a list's items as each tenant's snapshot defines them, and names the tenants that lack it. `completions` offers the macros and lists every tenant defines, not the bundled defaults. `Context::tenant_macro` and `Context::tenant_list` group the tenants by definition.
- **A Sysdig rule's names resolve against the tenant's snapshot** ([#3493](https://github.com/opentidehq/opentide/issues/3493)). The new `Context::tenants` holds the snapshotted tenants a rule deploys to (the new `opentide_core::sysdig::TenantNames`): a macro or list name, bare or inside parentheses, in the condition or an exception, then resolves against the block and every one of those snapshots, never the bundled Falco defaults, and one a tenant lacks is `falco_unknown_macro` or `falco_unknown_list` as an error that names the tenants, with suggestions drawn from their names. A tenant list expands to the tenant's items, also where it has a Falco default's name. Without a snapshot nothing changes.
- **Workspace entries in name resolution** ([#3493](https://github.com/opentidehq/opentide/issues/3493)). `Context::definitions` (`opentide_core::sysdig::Definition`, one per entry of `platforms/sysdig-falco.toml`, with the `tenants` it is for), `Context::block_tenants` and `Context::configured_tenants` give the tenants a rule reaches; a bare name resolves for each of them against the block, then its entries, then its snapshot or the defaults. `Context::workspace_macro` and `Context::workspace_list` give the verdict (`WorkspaceName`); a name the entries define for other tenants only is `sysdig_falco_not_deployed`.

#### `opentide`

- **`Workspace::sysdig_tenants` and `Workspace::sysdig_snapshot` read a Sysdig tenant's snapshot** ([#3452](https://github.com/opentidehq/opentide/issues/3452)). They return what `opentide sync sysdig` wrote into `.opentide/catalogs/sysdig/<tenant>/`, under the `workspace` feature.
  - `opentide::sysdig::SysdigSnapshot` holds a tenant's `meta` and its `snapshot`. It serialises as the files read, with `meta` beside `policies`, `rules`, `macros` and `lists`.
  - The new module also re-exports `Snapshot`, `Meta`, `Policy`, `Rule`, `Macro` and `List`, and adds `SNAPSHOT_INVALID`, the code of a file that is not what a sync writes (`Error::Configuration`).
  - `meta.url` is read without a user, password, query or fragment.

#### `opentide-lsp`

- **Sysdig policy completion, hover, diagnostics and stale-name inlay hints in `configurations.sysdig.policies`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)). They come from the tenants' snapshots under `.opentide/catalogs/sysdig/`.
  - The server reads each tenant's `policies.json` once per environment epoch.
  - It watches `**/.opentide/catalogs/sysdig/**` and the folders above it.
- **`sysdig.toml`'s tenant policies are checked, hovered and completed from the snapshots** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)), as a rule's `configurations.sysdig.policies` already is.

#### `opentide-workspace`

- **`catalogs::sysdig::policies`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)) reads a tenant's `policies.json` alone.
- **`catalogs::falco::workspace`** ([#3493](https://github.com/opentidehq/opentide/issues/3493)) reads the entries (through `sysdig_falco::read`, the one reader of `platforms/sysdig-falco.toml`) and the configured Sysdig tenants as `opentide_core::sysdig::FalcoWorkspace`, and fails on a configuration that cannot be used; `validate::line_and_column` places a byte offset.

### Changed

#### `opentide-highlight`

- **The Tide grammar colours the Elastic `type` and `language` values as enumeration members** ([opentide#1809](https://github.com/opentidehq/opentide/issues/1809)). The values of an Elastic block (`esql`, `eql`, `kuery`, `lucene`, the event types) match the server's semantic tokens; a `language:` that is none of the field's values stays a plain string.

#### Across crates

- **`opentide-parse` depends on `vstd`, Verus's library, and the new `opentide-spec` holds the ghost specifications the proofs share** ([#2588](https://github.com/opentidehq/opentide/issues/2588)). A proof lives next to the code it proves (`TokenSet` in `opentide-parse`), and a normal build erases it: `opentide-spec` compiles to nothing, and a build compiles `vstd` and the `verus!` macro (MIT, MIT/Apache-2.0) in addition.
- **`TokenSet` takes `TokenKind`s, and none of its functions can panic** ([#2588](https://github.com/opentidehq/opentide/issues/2588)). `TokenKind::new(kind)` is `None` for a kind at or past `TokenSet::CAPACITY` (a node kind); `TokenSet::with` takes a `TokenKind`; `TokenSet::new(&[SyntaxKind])` is now `TokenSet::of`, which returns `None` instead of panicking, and the `token_set![...]` macro builds a set written in the source at build time, where a node kind fails the build. Each query language's `SyntaxKind::set` is called in a `const`, so a node kind in a set fails the build too.
- **The quote and comment scans of the Falco, Exabeam and YARA-L lexers, and Falco's cuts of glued operators and transformers, are proved with Verus** ([#2639](https://github.com/opentidehq/opentide/issues/2639)). Each scan's memo of the strings that do not close answers as the scan without it, every token it ends is after its opener, inside the text and on a char boundary, and the scans read each byte at most once per delimiter or scanner; Falco's post-pass keeps the lexemes contiguous, covering and on char boundaries. The tokens are the ones they were; a normal build erases the proofs.
- **The Kibana KQL, Datadog and Lucene lexers are proved to read a bounded number of bytes per byte of the query** ([#2711](https://github.com/opentidehq/opentide/issues/2711)). Each scan that reads past its match (a word, a quoted string, a phrase, a regular expression, a term, a range bound, a boost) is checked with Verus: no query makes the lexer read the same text again for each quote or slash, and the lexemes of all three tile the source. Unclosed quotes in Kibana KQL and Lucene are read once, through a memo, as in the other proved lexers; the lexemes are the same as before.

#### `opentide-core`

- **`opentide-core` depends on `vstd` and `opentide-spec`, and its positions, YAML spans and text writers are proved** ([#2604](https://github.com/opentidehq/opentide/issues/2604), [#2606](https://github.com/opentidehq/opentide/issues/2606), [#2612](https://github.com/opentidehq/opentide/issues/2612)). Byte offsets and LSP positions convert exactly and round-trip on every char boundary, YAML lines and spans match the source, and the YARA string escaper and the templates write what they document; a normal build erases the proofs. The line tables that `opentide-analysis`, `opentide-lsp`, `opentide-schema` and `opentide-esql` kept of their own now use core's.
- **`duration` reads Defender schedules and EQL `maxspan`s, proved** ([#2607](https://github.com/opentidehq/opentide/issues/2607)). New: `decimal_u64` (`str::parse::<u64>`'s grammar), `count`, the `Schedule` the Defender import writes (`import_schedule`, `write_schedule`, `short_duration`) and reads back (`read_schedule`), and `maxspan_factor` and `maxspan_millis`. opentide-connectors' Defender import and opentide-eql's `maxspan` call them (opentide-schema's `Duration::parse`, proved on its own, is tested equal to `read_schedule`): what the import writes reads back as the same length of time, and a `maxspan` has a length exactly when `check_maxspan` reports nothing. No behaviour changes.
- **`duration::elastic_seconds` and `duration::elastic_window`, and the durations are proved** ([#2607](https://github.com/opentidehq/opentide/issues/2607)). `elastic_seconds` is `duration_seconds` refused past `ELASTIC_MAX_SECONDS` with the new `DurationError::TooLong` (opentide-compile's `elastic_seconds` calls it), and `elastic_window` is `interval` plus `lookback`, exact below that bound. `duration_seconds` is proved to be the saturating fold of its parts, exact whenever the total fits, and `Iso8601::seconds` never to return more than its `max_seconds`; its ISO 8601 reading no longer allocates an upper-case copy of the text.
- **Falco's list expansion is proved** ([#2608](https://github.com/opentidehq/opentide/issues/2608)). `falco::upsert` keeps a dictionary's names in order and unique, `flatten_lists` expands an item exactly when it names a list flattened before it, every list at most `EXPANSION_LIMIT` long, and `value_passes` replaces exactly the members equal to a list's name. Both stop copying items at `EXPANSION_LIMIT` instead of copying them and truncating, so a crafted block no longer allocates past the cap before it is cut.
- **The "did you mean" bounds and order are proved** ([#2609](https://github.com/opentidehq/opentide/issues/2609)). `suggest::bag_distance` is proved to be the characters one spelling has that the other lacks, never more than the optimal string alignment distance, so the bag cut in `Candidates::ranked` never drops a candidate the edit distance keeps; the tie order is proved total over distinct candidates, so a ranking never depends on the order the candidates came in. `max_edits` now states its bound in its contract. No behaviour changes.
- **A YAML error at the end of the input is placed on the line after an open last line in two more cases** ([#2612](https://github.com/opentidehq/opentide/issues/2612)). A file whose last line has no line break already reported `name: [` at line 2, column 1; a lone `?` now does too (it was at 1:2), and an indented sequence ended by the input after a blank line ends at the next line's column 1. The positions `opentide validate --json` prints for every other YAML error are unchanged.

#### `opentide-dataset`

- **`opentide-dataset` depends on `vstd`, and its container header is proved** ([#2610](https://github.com/opentidehq/opentide/issues/2610)). `raw_len` and `decode` read the header from the first `HEADER_LEN` bytes alone and never panic, whatever the input; the header the build writes (the new `header_bytes`, which `build::encode` writes) reads back as the kind and length it was written with; and `decode` returns bytes only as many as the header states. A normal build erases the proofs.

#### `opentide-parse`

- **The `Parser` never panics on a grammar's misuse of its markers, and the trees it records never reach `TreeTooDeep`** ([#2614](https://github.com/opentidehq/opentide/issues/2614)). A `Marker` dropped without `complete` or `abandon`, markers closed out of order, a `CompletedMarker` preceded twice, a level that opens more nodes than `TREE_BUDGET` leaves room for, and a stalled grammar loop panicked in debug builds. Each is now neutralised the same way in every build and counted in `opentide_parse::repairs()`, which the grammar tests and the fuzz targets assert stays at zero: a marker left open is abandoned when one opened before it closes, a second `precede` opens a plain node, a start past the limit opens nothing and ends the parse with one `TooDeep` error, and a stall keeps its `Stalled` diagnostic. The `Parser` now records its events through a proved recorder (Verus): whatever a grammar does with its markers, the tree `build` makes of them nests at most `MAX_TREE_DEPTH - 1` nodes, so `ErrorKind::TreeTooDeep` comes only from events built by hand.
- **`build` repairs events that are not one balanced root, and no longer panics on them in debug builds** ([#2614](https://github.com/opentidehq/opentide/issues/2614)). A grammar's bug that left a token outside the root, a second root or none, a close with nothing open, or a node open, made `build` return the whole source as one error node with an `ErrorKind::Unbalanced` diagnostic in release builds, and panic in debug builds. `build` is now total (proved with Verus): a stray close is dropped, open nodes are closed at the end, and the rest goes in one error node around the whole tree, which still reads every byte of the source. `ErrorKind::Unbalanced` is never recorded; the variant stays so code that matches on the kinds still compiles. The new `opentide_parse::repairs()` counts the trees `build` repaired in the process, and the grammar tests and the fuzz targets assert it stays at zero.

#### `opentide-schema`

- **`Context::child` spends one unit of the conversion's budget for each child it reads, a model's field included** ([#2625](https://github.com/opentidehq/opentide/issues/2625)). Before, `Fields::field` read a field without spending, so a document costs 1.5 to 4 times the units it did: a `visibility.toml` of 20 000 three-field log sources took 40 001 units and now 100 002, past `BUDGET` (100 000), and gets `ErrorKind::Limit`. The largest document of the test corpora takes 239.

#### `opentide-lucene`

- **The scan of a Graylog regular expression is proved with Verus, and `opentide-lucene` depends on `opentide-spec`** ([#2647](https://github.com/opentidehq/opentide/issues/2647)). Over the body's characters, no body panics the scan, every `graylog_regex_unsupported`, `graylog_regex_operator` and `graylog_regex_quote` finding is whole characters of the body at their byte offset, and the copy Lucene's own regexp check reads replaces only ASCII characters with `.`, so its findings land where they are in the body. The findings are the ones they were; a normal build erases the proof, and `opentide-spec` compiles to nothing.
- **The Lucene parser's lexemes are proved to tile the query** ([#2944](https://github.com/opentidehq/opentide/issues/2944)). `lex` is inside `verus!` and ensures `tiled`: it is `opentide_parse::lex_tokens` over the hand-driven `Lexer`, built by a trusted `lexer` that starts it at the source's first byte. The parser builds its `Input` in a verified `input`, so `Input::new`'s precondition is proved there, as for the other languages. The trusted-base row that said Lucene's lexer had no tiling proof now covers Exabeam alone.

#### `opentide-analysis`

- **`opentide-analysis` depends on `vstd`, and its scalar maps and assembled injections are proved** ([#2617](https://github.com/opentidehq/opentide/issues/2617), [#2652](https://github.com/opentidehq/opentide/issues/2652)). Hardening, with no change to what a caller gets: every scalar's map back to the source has one entry per byte of its text, runs forward and stays inside the source the decoder read; a query cut out of a scalar keeps the escapes its bytes need; HarfangLab's assembled YARA rule keeps one map entry per byte and its parts in order, disjoint and covering the text, where a `debug_assert_eq!` held the length before (every caller already passed maps of the right length). `escape_end`, `remap_span` and `InjectedQuery::host_end` never return a reversed span or index out of bounds. A position a decoder would give out of order is mended and counted: `opentide_analysis::tide::repairs()` reads the count, zero in a correct engine, as `opentide_parse::repairs()` is. `vstd` is erased from a normal build. `InjectionPart` moved to `tide::parts`; `opentide_analysis::tide::InjectionPart` still names it.
- **`sysdig_setup` reads a tenant's policies as a flat list** ([opentide#3459](https://github.com/opentidehq/opentide/issues/3459)), `[[tenants.setup.policies]]` tables or an inline array. It no longer reports `sysdig_policy_type_mismatch` there; completion offers every type's custom policies, and on a table's `id = ` it inserts the id and a `name` line.
- **`SysdigTenantPolicies::listed`** holds the ids the tenant's `sysdig.toml` lists (`None` when the host read none), and a rule whose block names no `policies` on a tenant whose snapshot gives none of its source's type among them is `sysdig_policy_required` at the block's `status`.

#### `opentide-spl`

- **The lints read a text's comments, macros and quoted strings from one table, not by a scan each** ([#2866](https://github.com/opentidehq/opentide/issues/2866)). `check::analyze` installs the text's hidden spans beside its plan (`plan_scope`, new `hidden` module: one pass with the proved `skip_hidden`), and the wildcard, CIM, declared-dataset and search-operator checks and the parenthesis note look a span up (`hidden::skip_hidden_at`, `comment_end_at`, `macro_end_at`, `quote_end_at`) where each scanned the macro again. Every lookup answers what its proved scan answers, and runs the scan for a start inside another span or a span that outruns the caller's bound (`hidden::tests::the_lookups_answer_what_the_scans_answer`, over every start and end of every text of up to six characters of seven). Findings and ranges do not change; `spl analyze_external` drops by about 250,000 instructions (2.6%) from #2860's, back to within 0.2% of its count before the lexer's macro rule.

#### `opentide-exabeam`

- **The Exabeam parser's lexemes are proved to tile the query** ([#2943](https://github.com/opentidehq/opentide/issues/2943)). The grammar records its tokens and the blanks between them in a verified `tiling::Tiling`, which owns the lexemes and how far they cover the text: the tiling holds the text, and that its lexemes tile it is its type invariant; a token that starts before that end is never recorded as itself, it is an error lexeme from there, never an overlap, and an end inside a character moves to the character's end. The parser builds its `Input` in a verified `tiling::input`, so `Input::new`'s precondition is proved there, as for the other languages, and the last trusted-base row for a parser's lexemes is gone.

#### `opentide-datadog`

- **The grammar reads `!` as a modifier, and the profiles follow the two Datadog APIs** ([#3411](https://github.com/opentidehq/opentide/issues/3411), [#3412](https://github.com/opentidehq/opentide/issues/3412), [#3417](https://github.com/opentidehq/opentide/issues/3417), [#3418](https://github.com/opentidehq/opentide/issues/3418)). `NotExpr` and `ValueNotExpr` take a `'!'` token (`bang_token()`); `!` must touch its operand (a space after it is a parse error). Profile `rule` makes `*:term` an error; profile `search` makes an open range bound an error. A colon in a term is an error but in a `tags` value group; `<` and `>` inside a term are literal. New codes `datadog_comparison_without_colon` (error), `datadog_duration_in_rule`, `datadog_cidr_as_value`, `datadog_slash_regex` and `datadog_or_free_text` (warnings), in `opentide_core::codes`.
- **`tests/live_verdicts.rs` holds 83 probes with no exception left**, 14 of them recorded for these issues; `tests/tenant_rules.rs` lists the errors reported on purpose (never-matches) apart from false rejections.

#### `opentide-connectors`

- **Sysdig resolves a rule's policies by type from the run's listing** ([opentide#3459](https://github.com/opentidehq/opentide/issues/3459)): `RuleDeploy::by_type` names the tenant's listed ids and the rule's policy type; `Prober::audit` takes the event sources of the workspace's rules and reports `sysdig_policy_required`.

#### `opentide-compile`

- **`Context::sysdig_policy_types`** carries each Sysdig tenant's policy types from its snapshot (`Owned::with_sysdig_policy_types`), which `compile_deployment` and `policies_required` resolve a rule's policies against; without them, they say nothing.

#### `opentide-workspace`

- **`catalogs::sysdig::policy_types`** reads each tenant's policy types from its snapshot.

### Fixed

#### `opentide-parse`

- **`Parser::at` and `Parser::eat` no longer panic on a kind past `TokenSet::CAPACITY`** ([#2588](https://github.com/opentidehq/opentide/issues/2588)). They built a one-kind `TokenSet`, which panicked for a node kind numbered 512 or more; such a kind is now compared with the current token and never recorded as expected.
- **`lex` keeps the lexer's `extras` past an error** ([#2639](https://github.com/opentidehq/opentide/issues/2639)). After a character no token takes, `lex` started a fresh logos lexer on the rest of the source, with fresh `extras`, so a language's memo of failed scans was lost at each such character: KQL's unclosed typed literals were read once per `datetime(` on a line with a `#` after each. It now resumes the same source with the same `extras`, and token offsets are the source's.

#### `opentide-esql`

- **`output_columns` matches a `KEEP`, `DROP` or `RENAME` wildcard pattern in one pass** ([#2589](https://github.com/opentidehq/opentide/issues/2589)). Each `*` tried every split of the rest of the name, so `KEEP ************z` against a 30-character column took about 10^10 steps and never finished; the texts between the stars are now found left to right, as `opentide_core::datasets::glob_matches` finds them.
- **A block comment with 32 or more nested `/*` closes** ([#2590](https://github.com/opentidehq/opentide/issues/2590)). The lexer keeps at most 64 readings of a comment and dropped the outermost one first, so the comment never closed, its `/` was an operator, and every later `/*` in the query was lexed as text. It now ends at its first `*/`, as it already did past the reading budget.
- **An invalid escape of a multi-byte character is one `esql_parse_error` on the whole character** ([#2591](https://github.com/opentidehq/opentide/issues/2591)). The message printed the character's first byte (`\Ã` for `\é`) and the range ended inside it.
- **A string cut by a line break is read once** ([#2639](https://github.com/opentidehq/opentide/issues/2639)). The lexer remembered only a string that ran to the end of the source, so a `"` followed by many `\"` and a line break was read again from each escaped quote (quadratic in the line). It now remembers where any failed string stopped, and skips the quotes before that offset.
- **`assist`'s `last_pipe` and `innermost_call` walk the lexer's tokens** ([#3187](https://github.com/opentidehq/opentide/issues/3187)). Their byte scans were unproved second quote scanners. They now read `lexer::lex`'s tokens (`code_tokens`: white space and comments left out, stopping at a `"` the lexer leaves unclosed on the cursor's line), so their strings end where the parser's do, on the shared quote kernel.
- **`assist`'s `code_tokens` knows when the cursor is in a comment or an unclosed backtick name** ([#3203](https://github.com/opentidehq/opentide/issues/3203)). It returns `None` inside a line comment that runs to the cursor or a block comment the lexer would read if it were closed (it lexes the text with `*/` added, as CQL's `ends_open` does), and `completions` and `signature_help` then give nothing. A backtick the lexer leaves unclosed (an `ERROR_TOKEN`: no backtick closes after it, on any line) stops the tokens, as a `"` unclosed on the cursor's line does. One more lex of the text, so assistance stays linear.

#### `opentide-eql`

- **`analyze` reports a `\u{…}` escape that is no Unicode scalar value as `eql_parse_error`** ([#2591](https://github.com/opentidehq/opentide/issues/2591)). A surrogate or a value past `10FFFF` passed the string check, which only counted the digits, while the decoder gave the string no value, so its `eql_regex` checks never ran. Elasticsearch refuses both.
- **`lexical::prepare` reads nested block comments with the lexer's fuelled `es_comment_end`** ([#2667](https://github.com/opentidehq/opentide/issues/2667)). Its own copy of the scanner had no fuel, so a run of nested openers cost the square of the source's length (4x the steps for 2x the input); the two copies are now one, with one budget for the source.
- **`regex::string_value` refuses the `\u{…}` escapes `check_string` reports** ([#2670](https://github.com/opentidehq/opentide/issues/2670)). It took one digit, a leading `+`, more than eight digits and a missing `}`, so `eql_regex` warnings ran on a string that also failed with `eql_parse_error`; it now takes `\u{` and 2 to 8 hex digits and `}`, as the check does.
- **Deeply nested EQL queries no longer slow hover and analysis.** A query with a long chain of `not`, unary signs or nested calls took time quadratic in its depth, about 530,000 steps at the parser's limit; it now takes time proportional to its length ([#2792](https://github.com/opentidehq/opentide/issues/2792)).
- **`lexical::prepare` reads strings with the lexer's own scans and memo** ([#2914](https://github.com/opentidehq/opentide/issues/2914)). Its string scans (`quoted_end`, `raw_string_end` for `"""`, the `?` raw-string arm) were unproved second scans, and they differed from the lexer: a backslash took a line feed, and an unclosed string stopped the walk. It now calls the lexer's proved `double_scan`, `single_scan` and `question_end` through `lexer::StringScans` (one `Memo`, at increasing starts as logos calls them), so its strings end where the lexer's tokens do, the walk reads on after an unclosed quote as the lexer does, and a line of unclosed strings (`"` then `\"` repeated) is read once. The lexer's `"` and `'` scans are now the toolkit's `quote_end` under the same rules. Their proved bound is unchanged at 21 bytes per byte.
- **`lexical::prepare` reads backtick-quoted names with the lexer's own scan and memo** ([#3202](https://github.com/opentidehq/opentide/issues/3202)). Its backtick loop was the last private quote scan in `lexical.rs`, and it differed from the lexer: an unclosed backtick, or an even run of backticks that nothing closes later, stopped the walk. It now calls the lexer's proved `scans::quoted_name_end` through `lexer::StringScans::name_end` (the same `Memo` as its strings); a read-count test holds the names to the lexer's scan and its proved bound. An exhaustive test over every text of up to six pieces, LF and CR among them (597,870 texts), holds `prepare`'s nested comments to the lexer's.
- **`lexical::prepare` ends a `//` line comment at a CR or a LF**, as the lexer's `line_end` ([#3202](https://github.com/opentidehq/opentide/issues/3202)). It ended one at a LF only, a second line-break rule of its own.

#### `opentide-yara`

- **A regular expression's `\x` escape takes two hex digits, never a sign** ([#2592](https://github.com/opentidehq/opentide/issues/2592)). It was decoded with `u8::from_str_radix`, which takes a leading `+`, so `/\x+F/` read as the byte `0x0F` and passed; it is now `yara_regexp`, "illegal escape sequence".
- **A regular expression's `{` scans are linear** ([#2948](https://github.com/opentidehq/opentide/issues/2948)). `repeat_bounds` and `yara_x_brace` each looked for the next `}` from every `{`, to the end of the text when none followed, so `/{{{{…/` read the rest of the expression from every `{` (599,950,001 reads for 20,000 `{`). Both now use the proved `regexp::brace_close`, which stops at the first byte no brace body holds; a `{` is none, so the scans read disjoint runs. Answers are unchanged.
- **`format` leaves a text the analysis reports as `yara_parse_error` as it is** ([#2961](https://github.com/opentidehq/opentide/issues/2961)). It refused only the parser's errors, so a rule with an empty text string (`$a = ""`), which the checker reports as `yara_parse_error`, "a text string cannot be empty", was reformatted: an editor's format-on-save rewrote a buffer that had a syntax error. `format` now returns `None` for it, and for the parser's errors as before; the analysis and `format` read the one check.

#### `opentide-kuery`

- **The ECS checks read `\uXXXX` only with four hex digits** ([#2592](https://github.com/opentidehq/opentide/issues/2592)). `\u+041` was read as `A` for the same reason; it now keeps its text, as any other escape that is not one.
- **The embedded `not` suggestion replaces `not` with `\u006Eot`, which reads as the same value** ([#2925](https://github.com/opentidehq/opentide/issues/2925)). The `kuery_parse_error` for `not ` inside an unquoted value is on `not`'s three bytes, and its suggestion was the whole value quoted, so applying it wrote `can"cannot run" run`. The suggestion is now `not` with its first letter as a Unicode escape (`\u006Eot`, `\u004EOT`): Kibana decodes it before it looks for the keyword, so the value, its wildcard and its `match` query are unchanged. The message says so.
- **A quoted literal is decoded as Kibana's `QuotedCharacter` decodes it** ([#2927](https://github.com/opentidehq/opentide/issues/2927)). `\t`, `\r`, `\n`, `\uXXXX`, `\\` and `\"` are escapes inside quotes. A backslash before any other character, or before a `u` without four hex digits, is now kept; it was dropped, as in an unquoted value. The value the ECS checks compare changes for such strings.
- **`embedded_not` and the `\not` warning read backslashes as pairs** ([#3135](https://github.com/opentidehq/opentide/issues/3135)). A `not` after an escaped backslash (`a\\not run`) is reported as the `kuery_parse_error` Kibana raises, and the `kuery_escape` warning no longer fires on the second backslash of a pair. The embedded-`not` message names the letter and escape its suggestion writes (`n`/`\u006E` or `N`/`\u004E`).
- **`kuery_escape` fires for `\n` before `ot` in any case, and suggests `\u006E` for the `n`** ([#3179](https://github.com/opentidehq/opentide/issues/3179)). `\nOT`, `\nOt` and `\noT` were not reported, though Kibana reads each as a newline. The suggestion replaces the four bytes with `\u006E` and the two letters as written, so the value is the author's text; it was `\NOT`. The message names the text it found. `escaped_at`, the backslash-pair reading both escaped-`not` checks use, is proved.
- **The quote rule lets a backslash take a line feed** ([#3204](https://github.com/opentidehq/opentide/issues/3204)). `scan::RULE.unescaped` is empty: `"x\<LF>y"` closes, as Kibana's `QuotedCharacter` reads it, and `lemma_rule` states it.

#### `opentide-yaral`

- **A count too large for `u64` saturates** ([#2601](https://github.com/opentidehq/opentide/issues/2601)). A window's unit count (`by 99999999999999999999 day`) failed to parse and fell back to 1, so the window passed `yaral_match_window`; a `#e` bound (`#e >= 99999999999999999999`) fell back to 0 and was classed unbounded. Both now read as `u64::MAX`.
- **A duration too large for `u64` saturates** ([#2642](https://github.com/opentidehq/opentide/issues/2642)). `99999999999999999999m` failed to parse and read as no duration, so a match window was "not a window length" rather than over its limit. Its whole minutes are now computed exactly and saturate at `u64::MAX`, as an integer literal's value does (#2601); `99999999999999999999s` is its exact 1,666,666,666,666,666,666 minutes.
- **`signature_help` finds the open call on the lexer's lexemes** ([#3129](https://github.com/opentidehq/opentide/issues/3129)). It scanned backward from the cursor and flipped an "in a string" flag at every `"` and backquote. That ignored escapes, regular expressions and comments, and a no-op `\n` arm rescanned the rest of the text at every line break, which was quadratic: `signature_help_after_many_blank_lines_is_linear` (80 000 blank lines, debug build) took 221 s on the old scan. It now lexes the text once (`lexer::lex`) and walks the lexemes before the cursor back to the open `(`, counting the commas at its depth. A cursor inside a closed string, regular expression or comment gets no help. Unclosed literals are read as the lexer reads them. The walk is cut at the first unclosed `"` or regular expression on the cursor's line, and at the first unclosed backquote on any line. A cursor inside an unclosed `/*` gets no help, and so does a line comment that ends at the cursor.

#### `opentide-core`

- **`text::with_newlines_of` writes every line break as the original's line ending** ([#2606](https://github.com/opentidehq/opentide/issues/2606)). With an LF original the text was returned as written, so a `\r\n` or a lone `\r` in it survived; with a CRLF original a lone `\r` was kept. The text is now read with universal newlines first (`\r\n`, `\r` and `\n` each one line break, borrowed when it has no `\r`), then each line break is written as `newline_of(original)`.
- **`suggest::bag_distance` counts past `u32::MAX` copies of one byte** ([#2609](https://github.com/opentidehq/opentide/issues/2609)). Its counts were `u32`: a spelling of more than `u32::MAX` copies of one ASCII byte overflowed one, a panic in a debug build and a wrong distance in a release one, which `ranked` could use to cut a candidate the edit distance keeps. The counts are now `usize`.
- **`Json::as_i64` reads a whole number held as `Json::UInt` when it fits** ([#2624](https://github.com/opentidehq/opentide/issues/2624)). `Json::UInt(5).as_i64()` was `None`, though 5 fits an `i64`; it is now `Some(5)`, and `None` only above `i64::MAX`.
- **A text of 4 GiB or more is refused where it enters, not read with clamped offsets** ([#2713](https://github.com/opentidehq/opentide/issues/2713)). `text_bound::check_len` and `check_text` return `TextTooLarge` for a text of `u32::MAX` bytes or more; `fits` is proved equal to the bound the lexers' and position kernels' proofs assume.
- **`offset_to_position`, `position_to_offset`, `LineIndex` and `CharLines` end a line at `\n`, `\r\n` or a lone `\r`** ([#2849](https://github.com/opentidehq/opentide/issues/2849)). LSP 3.17's end-of-line sequences: a CRLF line's range ends before its `\r`, a column past a line is the end of its content, and the offset between a `\r` and its `\n` reads as the end of its line. The scans and the line table are proved against `text::line_break_len`, the line reader's break.
- **`text::line_bounds` and `text::line_offset`** give each line of a text as proved `(start, content end)` byte ranges, and the byte of a column on one.

#### `opentide-connectors`

- **Datadog's request loop drives `retry::Resends::next`: at most `MAX_RATE_LIMITED + 1` sends** ([#2629](https://github.com/opentidehq/opentide/issues/2629)). Rate limits and gateway or connection failures had separate budgets of three resends, so one request could be sent seven times; they now share one (proved with Verus). `datadog::rate_limited` and `datadog::RateLimited` are crate-private, and `RateLimited::Spent` is gone: the resends are counted by `Resends`.
- **`RetryPolicy::rate_limit_wait` and `wait_out` cap a rate limit's default wait at `MAX_BACKOFF`** ([#2629](https://github.com/opentidehq/opentide/issues/2629)). A rate-limited request with no usable `Retry-After` waited the policy's `base_delay` uncapped; it now waits at most 120 s, so every wait the policy gives is at most `MAX_BACKOFF` (proved with Verus: `wait_nanos`).
- **Carbon Black Cloud's results stop on a page identical to the one before** ([#2659](https://github.com/opentidehq/opentide/issues/2659)). Its rows have no id, so a server that ignores `start` had the same rows held again for each read up to the limit; the repeat is now dropped and ends the read. `paging::Rows::page` takes whether the page repeats the one before and returns the rows to keep with whether to read on (proved with Verus: a repeat keeps nothing and stops the listing).
- **Datadog's and Carbon Black Cloud's query pagers hold each row once by its id** ([#2659](https://github.com/opentidehq/opentide/issues/2659)). Datadog's `run_query` keeps an event once by its top-level `id`, Carbon Black's process search a result once by its `process_guid`, through `paging::Seen` (proved with Verus: an id is new once); a repeated row is dropped and does not count towards the rows wanted. A row with no id is kept as before.

#### Across crates

- **Cassette redaction masks secrets that overlap one another whole** ([#2632](https://github.com/opentidehq/opentide/issues/2632)). With the secrets `12345678AB` and `ABCDEFGH`, `12345678ABCDEFGH` was recorded as `REDACTEDCDEFGH`, the tail of the second in clear; it is now `REDACTED`. The crate depends on `opentide-core` for the masking kernel.
- **`opentide-cassette`: a replay may leave out an optional interaction that the request in its place also matches** ([#2636](https://github.com/opentidehq/opentide/issues/2636)). `replay::verify` and the replay server matched each request with the first interaction it could be, so a recording `[sign-in, job, sign-in again]` replayed as two passes of `[sign-in, job]` put the second pass's sign-in on the repeated one and then failed its job. Both now follow every alignment the requests allow (at most one per interaction), and `verify` reports no difference exactly when the requests are whole passes of the recording with only optional interactions left out, whichever ones; the server answers with the nearest interaction after the last one it served.
- **`opentide-cassette`: a number or boolean under a secret key is masked in a recorded body** ([#3213](https://github.com/opentidehq/opentide/issues/3213)). `Redaction::body` masked a secret key's value only when it was a string, so `{"code":123456}` was recorded in clear. Each number, `true` and `false` under a secret key (its value, or inside the object or array it holds) is now written `"REDACTED"`, as a masked string is, so a JSON body stays JSON, and a body that does not parse is masked the same way. `code` fails closed: its number is kept only in an error envelope, an object that is the value of an `error` key or an element of an `errors` array, where it is the API's error code (CrowdStrike, SentinelOne, Bitdefender). `otp` and `pin` are now secret names, in bodies, headers and query strings.

#### `opentide-ecs`

- **`merge` agrees with the pairwise merge when a range is inverted** ([#2638](https://github.com/opentidehq/opentide/issues/2638)). The index of the ECS errors already added relies on their ends rising with their starts; an ECS error whose `end` precedes its `start` broke that, and a later error overlapping an earlier one was kept. Such an error is now kept apart from the index and compared with each error one by one, and `merge` is proved to keep exactly what the pairwise merge keeps for every input, with nothing left to fall back to.
- **`merge` stays linear when the ECS errors come out of order** ([#2638](https://github.com/opentidehq/opentide/issues/2638)). Each error added was inserted into a sorted `Vec`, shifting every error after it: errors in reverse order of position made the merge quadratic (8,002,000 steps for 4,000 errors, against 500,500 for 1,000). The errors added are now an ordered set, so each costs O(log n); the merge is still proved to keep exactly what the pairwise merge keeps.

#### `opentide-spl`

- **A `'` string a word continues is read once** ([#2639](https://github.com/opentidehq/opentide/issues/2639)). In a command that takes names, a word stops at each quote, so the token after it started at an escaped quote inside the string, whose scan read to the same closing quote again: `'a\'a\'…a'c` was quadratic. The memo now remembers where such a string closes, and a scan from a quote inside it answers without reading.
- **A string cut by a line break, and a compound value ending in a quoted part, are read once** ([#2639](https://github.com/opentidehq/opentide/issues/2639)). The lexer remembered only a string that ran to the end of the source, and a compound scan that met no quoted part, so `"` then many `\"` and a line break, and `x=` then many `a=` and a quoted part, were read again from each later quote or `=` (quadratic in the line). It now remembers where a failed string stopped, per quote kind, and a compound scan that found none skips every start before its first quoted part.
- **A word cut inside itself is read once** ([#2639](https://github.com/opentidehq/opentide/issues/2639)). The search lexer read a word to the end of its run, and a command that takes names (or `fields`' signs) then cut it at a `'` or a `+`, so the next token read the rest of the run again; the `foreach` template scan did the same for every expression token in a run of name characters. Both were quadratic in the run. The lexer now reads search words itself, with a memo of the run's end and of where its next `'`, `+`, `*` and non-letter are, and remembers a run in which no template starts.
- **`analyze` gives the same findings with or without a comment** ([#2803](https://github.com/opentidehq/opentide/issues/2803)). The wildcard lint's term scan read a quote that never closes to the end of the text, so a trailing comment became part of the term and `\'v*` gained `spl_wildcard`; a quote that never closes is now a character of a word, as the lexer reads it, so findings after an unclosed quote are placed on the lexer's words (such a query already has `spl_parse_error`, and its wildcard warnings can change or move). `scan::command_word` skipped blanks but not comments, so a comment before `join`, `append` or `transaction` hid `spl_subsearch_truncation` and let a leading comment mislead the base-search check; it now skips both. The declared-dataset and data-model scans (`declared.rs`, `cim.rs`) skipped blanks only before a `=`, an `IN` or a data model's name, so a comment there hid their findings; they skip comments too.
- **`scan::skip_comment` ends a comment after its whole closing run of backticks** ([#2828](https://github.com/opentidehq/opentide/issues/2828)). The lexer takes the run as one lexeme (`scan_tick`), while the scan stopped after three backticks, so `` ```note````m *foo* `` read the fourth as a macro's opening for `spl_wildcard`, the data model and declared-dataset checks. `comment_close` (proved) gains the run, and a test holds the scan to the lexer on runs of 3 to 8 backticks.
- **The text scans read a macro and an unclosed comment by the lexer's rule** ([#2840](https://github.com/opentidehq/opentide/issues/2840)). `scan::end_of_macro` ("from a backtick to the next backtick") is `scan::macro_end`: a name, then a closing backtick or `(arguments)` ending in `)` and a closing backtick, and `None` for a backtick that opens no macro, which every scan now steps over as the stray character the lexer reads. `comment_ref` (proved) is `None` for a comment that never closes, so the text after its backticks is no longer hidden. `lexer::tests::skip_hidden_reads_a_backtick_as_the_lexer_does` compares `skip_hidden` with the lexer's `scan_tick` over every text of up to eight characters of a five-character alphabet, at every end it can be cut at; a second test does the same for closed `"` strings.
- **`cim::from_refs` and `declared::term_values` skip a comment after `datamodel` and any white space before a `sourcetype` operator** ([#2842](https://github.com/opentidehq/opentide/issues/2842)). `from_refs` returned early when the byte after `datamodel` was neither `:`, `=` nor white space, which a comment's backtick is; `term_values` skipped only `' '` before `=`, `!=` and `IN`, where `skip_ws_and_comments` skips every ASCII blank. `crates/opentide-analysis/tests/spl_comment_trivia.rs` holds both (a comment against its blanked text, a line break against a space).
- **`parens::unbalanced` reads a backtick through `scan::skip_hidden`** ([#2868](https://github.com/opentidehq/opentide/issues/2868)). It hid a lone backtick "to the next backtick or the end of the text" and an unclosed ```` ``` ```` to the end of the text, a reading of its own that #2840 left in the one pass that still had it; a backtick that opens no comment and no macro now hides nothing, as the lexer reads it.
- **The second quote scanners take no line feed after a backslash** ([#2916](https://github.com/opentidehq/opentide/issues/2916)). These are `scan::quote_close`/`end_quoted`, which are proved and behind `skip_hidden` and `hidden`'s tables; `perf::quote_closes`; and the tests' copy `search_operators::skip_hidden_own`. A backslash before a line feed now leaves the string unclosed, as the lexer's rule (the toolkit's `quote_end` under `lexer::DOUBLE`/`SINGLE`, proved equal to `quoted_ref`) has it. An unclosed string still runs to the scan's end. `perf::quote_closes` moved to `scan::quote_closes`, proved: it is the kernel's `quoted_body` over its window, its memo (`NoClose`) holds the starts an unclosed scan stepped over, each one a string the kernel leaves unclosed, and `lemma_quote_close_kernel` proves `scan::quote_close` is the kernel's reading over its window. The lexer's string scans' reads are proved linear again on the kernel's `paid` (`lex_reading`: 95 per byte, from 89). The lexer's string scan is the toolkit's `quote_end`. A `'` string that a word continues in a search is declined with `Skip::decline`. `parens`' string walk (`string_end`, which replaces `end_of_string`) is the toolkit's quote kernel under `lexer::DOUBLE`/`SINGLE`: a string a backslash before a line feed leaves unclosed is read on after its quote, as the lexer reads it.

#### `opentide-falco`

- **List expansion's offsets never run backwards** ([#2644](https://github.com/opentidehq/opentide/issues/2644)). A list expanded among another list's items gave the space before its items the start of the outer name as its end, behind the end of the byte before it; `Expanded::original` of a span ending there ended before the name. That space now ends where the byte before it does when that is further.
- **A default macro of another source is now an unknown macro** ([#2986](https://github.com/opentidehq/opentide/issues/2986)). `kall` belongs to the `k8s_audit` default rules, yet a `syscall` rule that used it got no `falco_unknown_macro` warning, alone or in a larger condition, in the editor and in `opentide validate`. A default macro now counts as defined only for its own source, or when the block defines it.
- **A Sysdig rule's operator modifier is `falco_modifier_unsupported`** ([#3454](https://github.com/opentidehq/opentide/issues/3454)). None of Sysdig's validators parses `anyof`, `allof` or `oneof`, on any source or field: the Linux agent and falcocloud both refuse the rule (`unexpected token after 'anyof'`). Under `Context::sysdig`, a modifier is now an error at its operator on every source (sysdig-1.1 names only `syscall` and `windows`; the probe found every validator refuses it), saying what to write instead (`in (...)`, or the comparison expanded with `or` or `and`), and the `falco_newer_syntax` version note is left out. Plain Falco keeps the note.
- **`evt.around[T]` takes only `=`** ([#3454](https://github.com/opentidehq/opentide/issues/3454)). libsinsp refuses any other operator ("evt.around supports only '=' comparison operator"), but the check looked only at the field written with no argument, which `evt.around` never is. `evt.around[T] != D` is now `falco_operator_type`, in plain Falco as in a Sysdig block.
- **A Sysdig block's `syscall` condition reads the Sysdig agent's profile** ([#3454](https://github.com/opentidehq/opentide/issues/3454)). `Context::sysdig` selects it: the fields are libsinsp's plus those Sysdig's field reference serves for `syscall` (`data/catalogs/sysdig/fields.toml`, keyed `syscall+sysdig`), with their arguments read as a plugin's are; `falco_unknown_event` is a warning; and a bare name in a value list is not type-checked, as Sysdig expands tenant lists before the agent compiles the rule. With `Context::sysdig` false, plain Falco's verdicts are unchanged.
- **`Engine::analyze_for`, `hover` and `completions` check a Sysdig rule's condition as its block does** ([#3454](https://github.com/opentidehq/opentide/issues/3454)). With `Setting { platform: "sysdig", profile: Profile::Rule, .. }` the condition is a new rule's under the Sysdig agent's profile, so `analyze_query_at` and the block agree; a search, or a rule of another platform, is still a raw `.falco` file.
- **A `k8s_audit` rule's `in`, `intersects` or `pmatch` needs a list in parentheses on Sysdig** ([#3494](https://github.com/opentidehq/opentide/issues/3494)). Sysdig's validator for the `k8s_audit` source refuses `ka.verb in create` and `ka.verb in my_list` at deploy, though libsinsp accepts both and opentide only warned `falco_unknown_list`. Under a Sysdig block of source `k8s_audit`, a list operator followed by a bare word or list name is now the error `falco_bare_list_operand`, with `(create)` as the fix. Other sources, which Sysdig accepts the form on, and plain Falco keep libsinsp's reading.
- **Completion no longer offers operator modifiers in a Sysdig block** ([#3507](https://github.com/opentidehq/opentide/issues/3507)). Sysdig refuses `= anyof`, `startswith oneof`, `contains allof` and every other modified operator on every source (`falco_modifier_unsupported`), yet the editor still suggested them. A Sysdig block now gets the plain operators only, and the hover on `anyof`, `oneof` or `allof` there says Sysdig refuses it and what to write instead. Plain Falco is unchanged.

#### `opentide-datadog`

- **`template::tokens` searches for a line's end once per line, not once per tag** ([#2645](https://github.com/opentidehq/opentide/issues/2645)). A long line of tags cost the square of its length.
- **Datadog messages with many raw tags check in linear time.** ([#2711](https://github.com/opentidehq/opentide/issues/2711)) Each `{{{{raw}}}}` tag searched the rest of the message for its close, so `n` of them with no close cost `n` reads of the message; a search that finds none is now not repeated.
- **`assist`'s `source:` reading walks the lexer's tokens** ([#3152](https://github.com/opentidehq/opentide/issues/3152), [#3198](https://github.com/opentidehq/opentide/issues/3198)). `named_sources` finds its keys among `lexer::lex`'s tokens (a `source` word and a `:`), and `values_at` reads the value tokens after them: a word, a phrase (`PHRASE_TOKEN`, or `UNCLOSED_PHRASE` to the end), or a group up to its own `)` (a nested group's values are the key's too) or the next key. Completion's `in_source_value` decides from the same tokens whether the cursor is at a `source:` value (after the key, a phrase opened at the cursor, or a `(` of the group, nested ones included, or an `OR`/`AND`). There is no private quote, group or key scan left. A phrase's value is its source text between the quotes, not its decoded value.

#### `opentide-lucene`

- **`analyze_with(…, Dialect::Graylog)` reads a regular expression's `<` in linear time** ([#2647](https://github.com/opentidehq/opentide/issues/2647)). Each `<` looked for a closing `>` to the end of the body before deciding whether it starts a numeric interval (`<1-5>`), so `/<<<…/` took time quadratic in its length; the scan now stops at the first character an interval cannot hold. The findings are unchanged.
- **`analyze_with` places the findings of a Carbon Black query through one line table** ([#2794](https://github.com/opentidehq/opentide/issues/2794)). The dialect joins a query's lines before checking it and mapped each finding's range back with `position_to_offset`, a scan of the text from its start per finding (`scans_from_the_start` counted it), so a long query cost quadratic work; the ranges are now converted with the joined text's `LineIndex`.
- **`regexp::check` builds a run of quantifiers once** ([#2896](https://github.com/opentidehq/opentide/issues/2896)). For Elasticsearch 9 it builds the automata of the regexp as Lucene 10 reads it (a run such as `@++++++++++` nested as deep as the run, which doubles at each level) and of the form with the run collapsed, and reports complexity when both agree. It now builds the collapsed form first and the nested one only when the collapsed one is too complex, so `/@++++++++++/` spends a few units where it spent the whole 8,000,000-unit budget; the verdicts do not change. `regexp::check_counted` (hidden) returns the work with the verdict.
- **`regexp::Verdict::Unchecked` says a check ran out of its work budget** ([#2899](https://github.com/opentidehq/opentide/issues/2899)). `regexp::check` returned `Verdict::Ok` when building or determinizing the automaton needed more than its 8,000,000 work units, which made `{n × "("}a{n × "+)"}` from 15 levels look accepted where Lucene 10 refuses it. It now returns `Verdict::Unchecked`, and `regexp::elasticsearch_problems` reports a 9.x `Unchecked` as a warning; an 8.19 `Unchecked` alone still adds none, since Lucene 9's minimizing runs out of the budget on long bodies it accepts, such as `.{10000,}`. A `match` on `Verdict` needs the new arm.
- **`regexp::elasticsearch_problems` remembers its answers** ([#3011](https://github.com/opentidehq/opentide/issues/3011)). The problems of a body are a function of the body, and finding them (two automata constructions, up to 8,000,000 work units each) could take tens of milliseconds for a body such as `@++++$............\x17`, once per analysis of a buffer that holds it. It keeps the last 256 bodies of up to 4 KiB, behind a mutex; the problems returned do not change. `regexp::problems_computed_here` (hidden) counts the times a body was worked on.
- **`regexp::check` sorts a state set's end points by code point alone** ([#3351](https://github.com/opentidehq/opentide/issues/3351)). The subset construction sorted every `(code point, destination, sign)` end point as a whole tuple, which cost `p log p` comparisons the work budget does not count; the points of one code point are applied in any order alike, so only the code point is compared now. `(@i).ai+++++++*********.......+&i@@@@@.:********+&i@@K@@.:*` (6,451,580 work units under Elasticsearch 9) went from 233 ms to 100 ms in a release build; every verdict and work count is unchanged.
- **`regexp::check` minimizes for `Stack::Es8` by Hopcroft's refinement** ([#3487](https://github.com/opentidehq/opentide/issues/3487)). Lucene 9's `minimize` was modelled with Moore's rounds, `O(width · n²)` on a chain of states such as a long literal concatenation builds, so a body of a few hundred characters took up to 8,000,000 work units and often came back `Verdict::Unchecked`. Hopcroft's refinement gives the same minimal automaton in `O(width · n log n)`; the verdicts of bodies that fit the budget before are unchanged, and some that did not now get one (`.{10000,}` is `Verdict::TooLarge` against `Stack::Es8`). The work `regexp::check_counted` reports for `Stack::Es8` is lower. `regexp::problems_work_here` (hidden) counts the work units `regexp::elasticsearch_problems` spent on this thread.

#### `opentide-workspace`

- **`slugify` and `expected_stem` cut a stem to `MAX_STEM_BYTES`** ([#2651](https://github.com/opentidehq/opentide/issues/2651)). A name over 255 bytes gave a stem no filesystem accepts; the stem is now at most 244 UTF-8 bytes, cut on a char boundary and trimmed again, so with `.debug.yaml` it fits a file name. Proved for every name.
- **`read_bounded` and `check_file_len` read a file only below the text bound.** `OsFs::read` uses them: a file of 4 GiB or more is an `InvalidData` error naming the size, checked from the file's length before a byte is read.

#### `opentide-lsp`

- **`didOpen` and `didChange` refuse a document of 4 GiB or more.** The server shows an error message (`window/showMessage`); an oversize `didOpen` is not held and an oversize `didChange` closes the document. A ranged `didChange` of a document the server does not hold is now ignored, where it was applied to an empty text. Files the server reads from disk (`visibility.toml`, configuration, workspace YAML) are read below the same bound.
- **A diagnostic's range is clamped to the end of the text** ([#2797](https://github.com/opentidehq/opentide/issues/2797)). A `yaml_parse` finding for a text with no final newline (`name: [[`) was placed on the line after the last one, so `publishDiagnostics`, `textDocument/diagnostic` and `analyze` sent a range outside the document; a finding on a line past the end, or an end line past it, now lies at the end of the last line.
- **The server hands the workspace a file its start-up load never read** ([#2839](https://github.com/opentidehq/opentide/issues/2839)). The workspace loads on a thread of its own and lists the object folders once. A file made after that listing, then opened as a buffer holding what the disk now holds, was dropped from the changes handed to the loaded workspace as "unchanged", so `nested_object_file` was never reported for it; a file the load parsed with older text kept that parse the same way. A change is now dropped only when the loaded workspace read the same text, or the file is no object file of the workspace (a configuration file, so its configuration is not resolved a second time).
- **`didChange` ranges and every answer read lines as LSP 3.17 does** ([#2849](https://github.com/opentidehq/opentide/issues/2849)). A lone `\r` ends a line and `\r\n` is one break, so a position the server answers names the place the client reads.
- **Selection ranges, folding ranges, UUID lookup and Tide schema detection read lines as LSP 3.17 does** ([#3313](https://github.com/opentidehq/opentide/issues/3313)). A document whose lines end in a lone `\r` was one line to `textDocument/selectionRange` (the whole document), `textDocument/foldingRange`, go-to-definition on a UUID and the check that a YAML file names a Tide schema. A line now ends at `\n`, at `\r\n` or at a lone `\r`.

#### `opentide-analysis`

- **`try_highlight` and `check_text_len` refuse a text of 4 GiB or more with `TextTooLarge`.** The Python and WebAssembly hosts raise on it.
- **Tide editor requests no longer scan the document from its start** ([#2825](https://github.com/opentidehq/opentide/issues/2825)). Hover, completion and signature help indexed the workspace's objects placing each name by a scan of its file from the start; the index now uses the file's line table, so a request does no from-start scan whatever the rule's size. Positions are unchanged (UTF-16 columns); a lone `\r` still does not end a line ([#2849](https://github.com/opentidehq/opentide/issues/2849)).

#### `opentide-exabeam`

- **The parser's string scan reads a string as the lexer does** ([#2912](https://github.com/opentidehq/opentide/issues/2912)). `lexer::string_end`, behind `Reader::string`, was a second scan that took a NUL inside a string, where the lexer's (`Quotes::scan`, proved) stops at it. It is now the toolkit's `opentide_parse::quoted_body` under the lexer's rule (`DOUBLE`, `SINGLE`), so `"a<NUL>b"` is an unterminated string in both. The lexer's quote scan is the toolkit's `quote_end` under the same rule; its reads are bounded at 12 bytes per byte of the text, where they were 11 (`quote_k` 2, the kernel's).

#### `opentide-kql`

- **`perf`'s scope checks read the lexer's tokens** ([#2915](https://github.com/opentidehq/opentide/issues/2915)). Its `tokenize` and `end_quoted` were an unproved second tokenizer that disagreed with the lexer on verbatim strings (`@"a""b"`), a backslash before a line feed, `/* */` and fences. A query's checks now read the tree's tokens, gathered once in the analysis walk (`ScopeTokens::see`); a rule's checks, which have no tree, map `lexer::lex_kql`'s lexemes (`tokenize`). Either way trivia is dropped, any other token is kept in its place (`Kind::Other`), and a quoted name counts as a string. The lexer's quoted string is the toolkit's `quoted_body` under KQL's rule. `quoted_end` now requires a quote that is not `\`; its callers pass `"` or `'`.
- **KQL white space is the set Kusto.Language reads** ([#3054](https://github.com/opentidehq/opentide/issues/3054)). The lexer took Unicode's `White_Space`, so a query with a vertical tab (U+000B), a next line (U+0085) or a line or paragraph separator (U+2028, U+2029) passed, where Kusto.Language, and so Log Analytics and Defender, fails it as an unexpected character; these are now a syntax error. A byte-order mark (U+FEFF), a zero width space (U+200B) and a Mongolian vowel separator (U+180E) are white space to Kusto.Language and were syntax errors here; they are white space now.
- **`summarize take_any(A, B, C)` returns a column for each argument** ([#3379](https://github.com/opentidehq/opentide/issues/3379)). The column pass read only the first argument and closed the output, so `kql_unknown_column` flagged every later reference to `B` or `C`. Each bare column argument is now a column, named and typed as the input's. An argument that is not a bare column leaves the output open, where it was closed and short. A named `take_any`, `arg_max` or `arg_min` item with more arguments than names names its leading columns, and the rest keep their own names (`(x, y) = arg_max(T, A, B)` gives `x, y, B`; it gave `x, y`). Each result is Kusto.Language's.
- **`take_any(*)`, `take_anyif`, `any` and `anyif` name their `summarize` columns** ([opentide#3402](https://github.com/opentidehq/opentide/issues/3402)). The column pass left their output open. `take_any(*) by K` returns `K` and the input's other columns, `x = take_any(*)` names the first of them, `take_anyif(A, P)` returns `A`, and the deprecated `any(A, B)`, `any(*)` and `anyif(A, P)` prefix `any_` and `anyif_`, each checked against Kusto. A `*` in `take_any`, `any`, `arg_max` and `arg_min` now leaves out only the columns a `by` key names (`by K`, `by A = K`): `arg_max(T, *) by bin(T, 1h)` and `by T = strlen(A)` keep the input's `T` as `T1`, where the pass left it out by name.
- **Built-in names are case-sensitive** ([opentide#3405](https://github.com/opentidehq/opentide/issues/3405)). `Catalog::operator`, `function`, `scalar_operator` and `plugin` now match a name exactly. They used to ignore ASCII case, so `| WHERE`, `ToLower(…)`, `TAKE_ANY(…)`, `DATETIME(…)` and `evaluate BAG_UNPACK(…)` had no finding, though Kusto rejects each. A name that matches a built-in only when case is ignored is now an error with the exact spelling as its suggestion: `kql_unknown_operator` (a hyphenated operator, `Project-Away`, is named and fixed as a whole word), or `kql_unknown_function` for functions, aggregations, typed literals and plugins. New: `Catalog::operator_in_other_case`, `function_in_other_case` and `plugin_in_other_case`. A table or ASIM parser in another case is `kql_table_misspelt`, also when the name starts with a lowercase letter (#149 skipped those). A `let` binding, or a name the workspace declares exactly (not by a pattern), is not reported. A declared workspace function is also no longer reported as a near typo of a built-in. The column pass still reads aggregations and plugins ignoring case, so the call gets one finding and the columns after it get none.
- **Operator options are checked against `operator-options.toml`, as Kusto checks them** ([opentide#3439](https://github.com/opentidehq/opentide/issues/3439)). A new pass (`check/options.rs`) reports a `kql_parse_error` for an option name that `join`, `lookup`, `union`, `parse`, `parse-where` or `scan` does not have. It also reports an `enum` value its option does not take (exact, or ignoring case where the row sets `ignore_case`), a `boolean` or `integer` value of another kind, an option given twice in one list, a `render` chart type or `with` property Kusto does not have, and a join side other than `$left` and `$right`. A name or value that differs only in case suggests its spelling. The catalog's rows gain `ignore_case` and `numbers`, the kinds `boolean`, `integer` and `word`, and the place `with`, which completions do not offer after the operator. The rows now list Kusto's values: `join hint.strategy` takes `auto` and `centralized` too, and `render` takes 21 chart types. They gain `join hint.remote`, `hint.num_partitions` and `hint.shufflekey`, `union with_source`, `best_effort`, `hint.concurrency` and `hint.spread`, `distinct`, `sort` and `evaluate` hints, `reduce kind` and `scan`'s options. `sort`/`order` and `top` take `hint.*` options, and `getschema` takes `kind=`, as `HINT_OPTION` and `OPERATOR_OPTION` children (`kql.ungram`).
- **`render 3Dchart` parses** ([opentide#3440](https://github.com/opentidehq/opentide/issues/3440)). The lexer reads Kusto's one chart type that starts with a digit as the number `3` and the word `Dchart`. `render` now takes the two tokens, written together, as its chart name: two `IDENT` tokens in `RENDER_OPERATOR`. Before, it reported `kql_parse_error: expected a name`. `3dchart`, `3 Dchart` and `3Dchart` outside `render` stay errors, as in Kusto.
- **`typeof(…)` checks its type names** ([opentide#3441](https://github.com/opentidehq/opentide/issues/3441)). A name that is not one of Kusto's types is now `kql_parse_error` ("`foo` is not a type"). This applies in a call (`typeof(STRING)`) and after `mv-expand … to`. The types are the ones `datatable` takes, plus those of `find … project` (`float`, `int32`, `uint`, …) and `dynamic`. When only the case differs, the lowercase name is the suggestion. Kusto's parser takes any name there, so the parser does too; the check runs after it, like Kusto's semantic check (KS160). The oracle probe `typeof_type_names.kql` now names `int32` in place of `foo`, which Kusto rejects.
- **A bare name that names nothing is reported where the column pass can be sure** ([opentide#3442](https://github.com/opentidehq/opentide/issues/3442)).
  - `print`'s items read a closed schema with no column, not an open one. A name there that is no `let` name, parameter, function or name the workspace declares exactly is a `kql_unknown_column`, and the message says `print` reads no table.
  - `unknown_column` takes the binding in scope that matches the name in another case (`Scope::in_other_case`, the least name of a map, so the result does not depend on the map's order). Where the columns are all known, such a binding, or a column that differs only in case, is reported. On a documented table only a column in another case is reported, since the reference is not complete. The message adds "KQL names are case-sensitive: did you mean …?", with that name as the suggestion.
  - `check_table_named` reports a table name as `kql_table_misspelt` (Kusto's KS204) when it is a tabular parameter in another case, or a `let` name in another case that is in scope there (an earlier `let` at its level or one around it), unless the workspace declares the name, by a pattern too.
- **An unnamed expression's column is named as Kusto names it** ([opentide#3445](https://github.com/opentidehq/opentide/issues/3445)). `functions.toml` rows gain `column` (`argument`, `name_and_argument`, `prefix_and_argument`, `prefix`, `only_argument`, `argument_value`; `FunctionRow::column` is the new `ColumnName` enum) and `column_prefix`, set for the 78 scalar functions Kusto names a column after; each was read from the KQL oracle's function table and checked by query. The column pass names a `summarize … by` key, an `extend` item and a `project` item from them (`Pass::derived_name`): `tostring(A)` is `A`, `strlen(A)` is `strlen_A`, `gettype(A)` is `type_A`, `d.a` is `d_a`, and any other expression `ColumnN`. It used to make the output open for every key but a bare column and `bin`, `floor`, `bin_at`, `startofday` and `startofhour` of one; `startofhour` is not a Kusto function, and now makes the output open. A name a function outside the catalog or `toscalar` makes, or one an `extend` or `project` already has, still leaves the output open.
  - **Where the output stays open:**
    - an operator that gives a `ColumnN` after an earlier one did, since the KQL oracle numbers on across the query (`extend toupper(A) | project tolower(B)` gives `Column2`);
    - a `serialize` item named after an input column, which Kusto renames (`serialize tostring(N)` gives `N1`);
    - a `project` item named after an earlier item (`project strlen(A), strlen_A = 1` gives `strlen_A1`);
    - a `by` key named after an earlier key.
  - **`arg_max(T, *)`** leaves out a `by` key's column only when the key is the column, in parentheses or not, or a conversion of the bare column to its own type (`tostring(S)` of a string, `tolong(N)` of a long). `tostring(N)` of a long, `tostring((S))` and `tostring(tostring(S))` keep the column, renamed (`N1`), as the KQL oracle gives; the pass dropped them before (#3402).
  - `hll_merge`, `tdigest_merge` and `merge_tdigest` name their scalar forms' column (`hll_merged_result`, `tdigests_merge_result`).
  - `todecimal`, `toguid`, `totime` and `toobject` have the types Kusto gives them (`decimal`, `guid`, `timespan`, `dynamic`). The pass left them untyped, so `arg_max(T, *) by todecimal(M)` of a decimal `M` kept a copy of `M` that Kusto does not.
- **A function call takes a `datatable` or `externaldata` as an argument** ([opentide#3462](https://github.com/opentidehq/opentide/issues/3462)). `f(datatable(A:long)[1])` gave a `kql_parse_error`, though Kusto takes a tabular literal as the argument of a function's tabular parameter. The grammar's `Argument` now has `DatatableExpression` and `ExternaldataExpression` arms; a pipe, `print`, `range` or `union` there is still an error, as in Kusto. New oracle probe: `datatable_argument.kql`.
- **A real literal may end in its dot (`1.`, `1.e3`)** ([opentide#3464](https://github.com/opentidehq/opentide/issues/3464)). The lexer's `Number` needed a digit after the dot, so `1.` lexed as `1` and `.`, a `kql_parse_error`; Kusto reads `1.`, `1.e3` and `2.E-1` as reals.
  - `Number` now takes `[0-9]+(\.[0-9]*)?` with its exponent.
  - A number that runs into a range's `..` (`between (1..10)`, graph-match's `*1..3`) is read as one `1..` lexeme, since logos cannot look past the dot. The post-pass (`fix_spans`, proved by Verus to keep the lexemes tiling the source) then cuts it into `NUMBER` and `DOT_DOT`, as before.
  - `.5` and `1.0e` are still errors, as in Kusto.
  - New oracle probe: `real_trailing_dot.kql`.

#### `opentide-cql`

- **`assist`'s `code_chars` reads the lexer's tokens** ([#3181](https://github.com/opentidehq/opentide/issues/3181)). Its character scan was an unproved second quote and comment scanner. It now takes `lexer::lex`'s tokens, leaving out comments, strings and regex patterns, and stops at a `"` the lexer leaves unclosed and at a line comment that runs to the end of the text (the cursor is in it). `ends_open` asks the lexer whether the text ends in a regex or a block comment, by lexing it with the closer added (unclosed, a block comment's `/*` lexes as operators, and a regex is a pattern token to the end, so the regex case matters inside an enclosing call). This is what signature help and argument completion read; general completion is unchanged. `open_call` hands `top_level_arguments` the code characters after the `(`, so the argument list is not lexed again from a cut text.

## [1.2.0] - 2026-12-03

The Datadog log search syntax is a language. Sentinel and Defender rules are checked against Microsoft's limits, and the editor keeps up with large workspaces.

### Upgrade

#### `opentide`

- If you call `opentide::analysis::analyze_query` with `platform: Some("crowdstrike")` or `Some("exabeam")` to check a rule block's query, call `analyze_query_at(&request, QueryPosition::Rule)` instead, or check the rule's object with `Workspace::validate` or `Workspace::lint`: both report `cql_correlate_aggregate` and `exabeam_advanced_in_rule` on the block's query.
- Add a wildcard arm (`_ => …`) if you match on `opentide::analysis::LanguageId`. If you build an `opentide::models::RuleConfigurations` with a struct literal, start from `RuleConfigurations::default()` and set its fields. If you name the type of `LanguageId::QUERY_LANGUAGES`, `RuleConfigurations::PLATFORMS` or `opentide::validate::STRICT_EXEMPT_WARNINGS`, write `&'static [_]`; iterate them with `for &item in …` or `.iter().copied()`.
- If you build one of the report types with a struct expression, use its constructor instead: `PlatformFinding::new`, `Fix::new`, `TextEdit::new`, or for `Diagnostic` `Diagnostic::new` (or `error` / `warning`) and its builders `at`, `file`, `object`, `with` and `suggest`. For `validate::Summary`, `catalog::PlatformInfo`, `lint::LintSummary` and `catalog::Techniques`, start from `Default::default()` and assign the fields.
- `Report`, `LintReport`, `Stats`, `Refusal`, `Catalogue` and its rows, `Tenant`, `Variable`, `NextAction` and `Coverage` can no longer be built outside the crate. A test that built one by hand to exercise your own code should produce it from a `Workspace` on an in-memory tree instead.
- If you destructure one of these structs with a pattern that lists fields and no `..`, add `..` to the pattern.
- If you `match` on `validate::Check`, `validate::QueriesMode`, `lint::LintCheck` or `lint::LintStatus`, add a wildcard arm; `QueriesMode::as_str` and `LintStatus::as_str` give their names.
- If a Rust platform plugin implements `Platform` and overrides `sharer()` or `state_migrator()`, delete the override and any `impl` of `Sharer` or `StateMigrator`.

#### `opentide-kql`

- If you name `opentide_kql::Profile`, rename it `opentide_kql::Dialect`.

#### `opentide-yara`

- If you name `opentide_yara::Profile`, rename it `opentide_yara::Dialect`.

#### `opentide-cql`

- If you name `opentide_cql::Context`, rename it `opentide_cql::Profile`.

#### `opentide-analysis`

- If you call `queries::Profiles::check_query`, pass a `QueryPosition` after the stack: `QueryPosition::Search` checks as before.
- If you build an `opentide_analysis::Catalog` with a struct literal, drop the `deprecations` field (it is `fields` and `visibility` now); if you pass `Catalog.deprecations` text to `install_catalog`, `enter_catalog` or `set_default_catalog`, stop: nothing read it.
- If you lock `opentide_analysis::queries::ENGINE` or call `save_visibility`, remove the lock and the guard. A run that checks its own workspace's queries carries its datasets (`Datasets`, `enter_catalog`, `queries::Profiles`) and needs neither; a host that installs datasets for the process (`install_visibility`, `install_catalog`) is the only one that does.
- If you call `opentide-tide`'s `deprecations_json` or `parse_deprecation_overlay`, or name its `FieldDeprecation`, remove the calls: the engine reports no deprecation from a catalog (`deprecated_field` is `validate`'s finding), so there was nothing to read.
- If you depend on `opentide-tide`, depend on the `opentide` crate instead, or on `opentide-analysis` if you need the internals, and rename `opentide_tide::` to `opentide_analysis::tide::`.

#### Across crates

- If you read a YAML tree through `opentide_core::node::{Node, Value, Entry}`, read it through `opentide_core::tree` (or `opentide_schema::tree`): `document.root_node()` for `document.root()`, `node.value()` for `node.value`, `node.get(key)` and `node.as_str()` as before; a `Value::Seq` holds `Items` and a `Value::Map` holds `Entries` (slice-like, `get(i)` for indexing). Keep a `NodeRef` (`node.to_ref()`) where you kept an `Arc<Node>`, and build a tree with `tree::Builder` (`graft` copies a subtree) where you built a `Node` by hand.

#### `opentide-falco`

- If you read a condition with `opentide_falco::parser::parse`, run the analysis instead (`analyze_with`), and rename `opentide_falco::parser::` to `opentide_falco::expr::` for the AST types.

#### `opentide-connectors`

- Build the Graylog deployer as `Graylog`, not `Graylog::on_version(version)`. To deploy for a known version, attach it to the request with `DeployRequest::with_state(TenantState::of(version))`, or let `Deployer::begin` read it from the tenant.

### Breaking

#### `opentide`

- **Platforms, languages and codes are open sets** ([opentide#1911](https://github.com/opentidehq/opentide/issues/1911), ADR 0015 §6). From this release on, adding one is a minor release. This release switches the API over once:
  - `LanguageId` is `#[non_exhaustive]`: a `match` on it outside `opentide-core` needs a wildcard arm
  - `RuleConfigurations`, which has one field per platform, is `#[non_exhaustive]` and implements `Default`: it cannot be built with a struct literal outside `opentide-schema`
  - `LanguageId::QUERY_LANGUAGES`, `RuleConfigurations::PLATFORMS` and `validate::STRICT_EXEMPT_WARNINGS` are `&'static [_]`; in 1.1.0 they were `[_; 11]`, `[_; 13]` and `[_; 2]`
- **The report types are `#[non_exhaustive]`, as the crate's stability section promises** ([opentide#1937](https://github.com/opentidehq/opentide/issues/1937)). Code outside the crate can no longer build them with a struct expression (or `..` update), nor destructure them with a pattern that lacks `..`, nor match their enums without a wildcard arm, so a new field or variant is no longer a breaking change. Structs: `Diagnostic`, `Fix`, `TextEdit`, `Report`, `validate::{PlatformFinding, Refusal, Stats, Summary}`, `lint::{LintReport, LintFinding, LintSummary, NextAction}`, `catalog::{Catalogue, Edge, LoadErrorDetail, LoadErrorRow, ObjectRow, PlatformBlock, SignalRow, Summary, Techniques, Coverage, PlatformInfo, Tenant, Variable}`. Enums: `validate::{Check, QueriesMode}`, `lint::{LintCheck, LintStatus}`. `catalog::Row` (an object or a load error) stays exhaustive. See Upgrade.
- **`QueryRequest.platform` names a dialect, never a profile** ([opentide#1912](https://github.com/opentidehq/opentide/issues/1912), ADR 0015 §4). `analyze_query` checks a query as a file of its language is: an Exabeam or Datadog query under the `search` profile and a CQL query as plain LogScale, whatever the platform. `platform: exabeam` chose Exabeam's `rule` profile, `crowdstrike` the Next-Gen SIEM correlation rule and `datadog` Datadog's `rule`; a rule block's query is still checked as a rule by `Workspace::validate` and `Workspace::lint`, by its field path.
- **`Sharer`, `StateMigrator`, `Platform::sharer()` and `Platform::state_migrator()` are removed** ([opentide#2038](https://github.com/opentidehq/opentide/issues/2038)). They were deprecated in this release's development ([#1961](https://github.com/opentidehq/opentide/issues/1961)) and never released as such: no platform implemented either trait and no command called them, so `sharer()` and `state_migrator()` always returned `None`. `opentide::plugins::Platform` loses both methods, and `opentide_connectors::connector` both traits.
  - a plugin platform that overrides `sharer()` or `state_migrator()` no longer compiles: delete the override
  - nothing replaces them: `opentide share` speaks to MISP through `opentide_connectors::misp`

#### `opentide-kql`

- **`Profile` is renamed `Dialect`** ([opentide#1913](https://github.com/opentidehq/opentide/issues/1913), ADR 0015 §1: a product is a dialect, a use is a profile). `opentide_kql::Dialect::{Core, Sentinel, Defender}` replaces `Profile`'s variants. `Catalog.profile`, `Catalog::with_profile`, `Catalog::cached`, `Catalog::for_workspace` and the functions' `profile` parameters keep their names and take a `Dialect`, and the catalogs' `profile = "…"` rows keep their key.

#### `opentide-yara`

- **`Profile` is renamed `Dialect`** ([opentide#1913](https://github.com/opentidehq/opentide/issues/1913)). `opentide_yara::Dialect::{Harfanglab, Bitdefender}` with `key`, `display` and `for_platform`; `Context::for_profile` and `Context.profile` keep their names and take a `Dialect`.

#### `opentide-cql`

- **`Context` is renamed `Profile`** ([opentide#1913](https://github.com/opentidehq/opentide/issues/1913)): a correlation rule or a search is a use of the query, a profile. `opentide_cql::Profile { correlation_rule }`, `Profile::CORRELATION_RULE` and `analyze_with(source, &Profile)` replace `Context`'s.

#### `opentide-analysis`

- **`queries::Profiles::check_query` takes a `QueryPosition`** ([opentide#1993](https://github.com/opentidehq/opentide/issues/1993)), after the stack; pass `QueryPosition::Search` for the previous behaviour. The facade does not re-export it.
- **`Catalog.deprecations` is gone** ([opentide#926](https://github.com/opentidehq/opentide/issues/926)). `install_catalog`, `enter_catalog` and `set_default_catalog` only checked that the text parsed, and `bundled_catalog` returned a copy no one read; the editor's deprecation findings are `validate`'s. `data/catalogs/tide/generated/deprecations.json` is no longer committed or compiled in.
- **`queries::ENGINE`, `save_visibility` and `RestoreVisibility` are gone** ([opentide#2199](https://github.com/opentidehq/opentide/issues/2199)). Nothing in opentide took the lock since `validate` and `lint` carry their workspace's datasets (#1142), so it guarded nothing, and the guard restored the declared datasets but not the field catalog. Two `Workspace::validate` or `lint` runs on one rayon pool, and a run beside a language server in the same process, are now tested: they neither wait for each other nor change each other's datasets. The facade did not re-export either.
- **`opentide-tide`'s `deprecations_json`, `parse_deprecation_overlay` and `FieldDeprecation` are removed** ([opentide#926](https://github.com/opentidehq/opentide/issues/926)): the overlay was parsed and discarded since the object checks moved to `opentide-workspace`.
- **The Tide objects keep handles** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `TideObject`'s `response`, `configurations`, `objective`, `threat` and `extra` and `TideMetadata`'s `version` and `organisation` are `NodeRef`s; `IndexEntry::body` is a `NodeRef`; `tide::index_value` and `IndexedObject::from_body` take a `NodeRef`, `TideObject::from_node` and `object_refs` a `tree::Node<'_>`.
- **`opentide-tide` is now `opentide_analysis::tide`** ([opentide#1965](https://github.com/opentidehq/opentide/issues/1965), ADR 0016). The crate gets no release from this one: its code is a module of `opentide-analysis`, with the same items under the same names. Both crates were internal, with no stability promise; the `opentide` crate is the supported API.
  - `opentide-analysis` now depends on `opentide-schema` and `opentide-dataset` whatever its features; its `queries` feature no longer switches `opentide-schema` on
  - `opentide_analysis::engines` and the other items `opentide-analysis` re-exported are unchanged

#### `opentide-core`

- **The YAML node tree's old storage is gone: read and build trees through `opentide_core::tree`** ([#1595](https://github.com/opentidehq/opentide/issues/1595), ADR 0019). A document is now one arena (a vector of node records, one of child ids and one string buffer) behind the `tree::Node` and `tree::NodeRef` handles.
  - removed: `node::Node`, `node::Value`, `node::Entry` (and their public fields), `Node::get`, `Node::entry`, `Node::null_at`, `Document::root` and `Document::with_root`
  - `Document::from_tree(text, &NodeRef)` replaces `with_root`; `root_node()` and `root_ref()` replace `root()`
  - equality (`PartialEq` on `tree::Node` and `NodeRef`, `same_value`, `Any`) holds a node equal to itself without comparing it, so a `.nan` now equals its own aliases (two `.nan`s written apart are still unequal)
  - `LoadErrorKind::TooLarge`: a document past the arena's limits (`u32::MAX` nodes or children, a 4 GiB text buffer, a 128 MiB written scalar) is refused instead of wrapping; a `match` on `LoadErrorKind` needs the arm

#### `opentide-schema`

- **Models read `tree::Node` handles** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `FromNode::from_node` takes a `tree::Node<'_>`, and `#[derive(FromNode)]` generates that signature; `Any` holds a `NodeRef`; `configuration`'s resolved tree (`Resolved::tree`), `merge_layers` and `toml::parse` give `NodeRef`s; `generate::schema::Sources::config` is a `NodeRef`.
  - `opentide_schema::tree` re-exports `opentide_core::tree`; `opentide_schema::node` keeps `load`, `Document`, `Mark` and the errors
- **`opentide-schema` and the engine crates depend on no PyO3** ([opentide#2498](https://github.com/opentidehq/opentide/issues/2498)). The model crate lost its `python` and `stubs` features, its `pyo3` dependency and every `pyclass` attribute; the facade lost its `python` and `stubs` features and `opentide::python`. `cargo xtask check-layers` fails on `pyo3*` in any engine crate.
  - `opentide_schema::from_node::Model` has a new required constant, `FIELD_TYPES`: each field's Rust type as the struct writes it, which `#[derive(FromNode)]` writes

#### `opentide-workspace`

- **The index keeps handles** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `Signal::node` is a `NodeRef`, `Object::root()` returns `Option<tree::Node<'_>>`, `validate::CompileRule::root` is a `tree::Node`, and the readers that took `&Node` or `&Arc<Node>` (`fields`, `coverage`, `info`, `catalogue::build_from`, `vocabularies::object_vocabularies`, `objects::Graph::new`, the CVE readers, `states::legacy_external_id_keys`, the views) take `tree::Node<'_>`.

#### `opentide-compile`

- **A rule keeps a handle** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `Rule::node` is a `NodeRef` and `Rule::new` takes a `tree::Node<'_>`; `plan::read_object_file` and `plan::select`'s reader give `NodeRef`s; `typed::json_node`, `google_secops::node_of` and `block_node` return `NodeRef` results; `promotion`, `strategy`, `generate::relations` and `generate::inflight` take and return `tree::Node`s.

#### `opentide-connectors`

- **`plugin::host::enabled_outside_builtin` and `workspace_warnings` take `Option<tree::Node<'_>>`** ([#1595](https://github.com/opentidehq/opentide/issues/1595)).
- **Elastic reads the answers of its checks through `Deserialize` types** ([opentide#1951](https://github.com/opentidehq/opentide/issues/1951)). `elastic::Elastic::preview_rule` returns a `Preview` (`is_aborted`, `logs`, each log's `warnings` and `errors`) where it returned the answer's `Json`; the preview, `_field_caps`, `_resolve/index`, the ES|QL pre-flight, the data view lookup and the stored rule's `immutable` and `rule_source` are read as types. The rule documents that are compared and sent back stay `Json`. What `validate query --live` and `deploy` report is unchanged.
  - the crate is internal (the supported API is `opentide`)
- **Google SecOps' client returns typed answers** ([opentide#1951](https://github.com/opentidehq/opentide/issues/1951)). `google_secops::client::Client::verify` returns a `VerifyOutcome` and `udm_search` a `UdmSearch` (`into_outcome(limit)` makes the `QueryOutcome`), where each returned the answer's `Json`; `client::retry_after` takes the `Answer` in place of its body as `Option<&Json>`. `diagnostics::read_verify_answer` and `search::search_result`, which read those `Json` values, are removed. The requests it sends and what a deploy, a live check and a query report are unchanged.
  - the crate is internal (the supported API is `opentide`); callers of `google_secops::client` outside the workspace read the new types in place of the `Json`
- **Graylog's client returns typed answers** ([opentide#1951](https://github.com/opentidehq/opentide/issues/1951)). `graylog::Client::validate_query` returns a `Verdict` (`errors`, `warnings`), `search_messages` returns `Rows` (`columns`, `rows`) and `create` returns `Option<Created>` (`id`), where each returned the answer's `Json`. `read_verdict`, `read_rows`, `returned_id` and `explanation_text`, which read those `Json` values, are removed. The requests it sends and what a deploy, a live check and a query report are unchanged.
  - the crate is internal (the supported API is `opentide`); callers of `graylog::Client` outside the workspace read the new types in place of the `Json`
- **The Vulnerability-Lookup reader takes and returns `Json`, not `serde_json` maps** ([opentide#1951](https://github.com/opentidehq/opentide/issues/1951)). `vulnerability::parse_payload` and `parse_epss` take the answer as `&Json`, and `read_answer` returns `Option<Json>`, where each used `serde_json::Map<String, Value>`; the record is read through `Deserialize` types. The records, the EPSS scores and the errors are unchanged, held by a differential test against the previous reader.
  - the crate is internal (the supported API is `opentide`)
- **`Graylog::on_version` is removed; `Graylog` is a unit struct** ([opentide#1954](https://github.com/opentidehq/opentide/issues/1954)). A deploy reads the tenant's version once, in `Deployer::begin`, and passes it to each rule as the request's `TenantState`, so a `Graylog` value no longer holds a version.

#### `opentide-falco`

- **The port of libsinsp's parser is gone; libsinsp's AST is `opentide_falco::expr`** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). `parser::{parse, Parser}` are removed: the tree gives libsinsp's verdict, message and cursor, and every check reads libsinsp's AST off it. `Expr`, `Span`, `ParseError`, `escape_str`, `unescape_str` and the operator, modifier and transformer tables move from `parser` to `expr`; `Expr::map_spans` is new. What the analysis reports is unchanged, held by the digests the differential tests recorded before the port was deleted.
  - the crate is internal (the supported API is `opentide`)

### Added

#### `opentide`

- **API: `LanguageId::Datadog`**, the Datadog log search syntax (`docs/internal/rfc-datadog-cloud-siem.md`). `LanguageId::QUERY_LANGUAGES` holds twelve languages; `LanguageId::parse` reads `datadog` and `opentide-datadog`, and `LanguageId::from_extension` reads `datadog`.
- **Constructors for the findings outside code builds** ([opentide#1937](https://github.com/opentidehq/opentide/issues/1937)): `PlatformFinding::new` (a plugin platform's check), `Fix::new` and `TextEdit::new`; `QueriesMode::as_str` and `LintStatus::as_str`; `Default` for `validate::Summary` and `catalog::PlatformInfo`.
- **API: `analysis::codes::suggestion_kind`** ([opentide#1950](https://github.com/opentidehq/opentide/issues/1950)) says what a code's `suggestion` is: a `SuggestionKind::Replacement` for a near miss of a known name, or a `SuggestionKind::Step`, the text a fix writes. `None` for a code that declares none. The command line words a finding's help from it (`did you mean …?` or `try: …`) instead of from the message's words.
- **A bare query can be checked as a rule's** ([opentide#1993](https://github.com/opentidehq/opentide/issues/1993), ADR 0015 §4): `analysis::analyze_query_at(&request, position)` with `analysis::QueryPosition { Search, Rule }` (`#[non_exhaustive]`, default `Search`). At `Rule` the query is checked as the platform's rule block checks its own: an Exabeam sequence filter (`exabeam_advanced_in_rule`), a CrowdStrike correlation rule (`cql_correlate_aggregate`), a Datadog detection rule's query, a Google SecOps block's assembled YARA-L rule, a Sentinel scheduled rule (`kql_rule_union_star`, `kql_rule_search_star`, `kql_rule_too_long`); other languages check a rule's query as a search. `analyze_query` is unchanged: the search.
  - API: `analyze_query_at`, `QueryPosition`, `QueryPosition::{as_str, parse}`, `validate_position`, `QueryRequestError`, `QueryRequest::{new, with_platform, with_stack}`, and `codes::QUERY_POSITION_NEEDS_PLATFORM`: a rule position without a platform is answered with that one error, unchecked, rather than checked as a search

#### `opentide-analysis`

- **Query positions** ([opentide#1993](https://github.com/opentidehq/opentide/issues/1993)): `analyze_query_at`, `QueryPosition`, `validate_position` and `QueryRequestError::RuleWithoutPlatform` (a rule position needs a platform), `QueryRequest::{new, with_platform, with_stack}`, and `queries::check_query_at`, `check_query_on_stack`'s form with a position.
- **A Defender rule on Defender XDR data is checked against the fixed schedule** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)). `analyze_queries` warns `microsoft_defender_xdr_schedule` on `schedule.frequency` when the query names a Defender XDR table and it is not `NRT`, `1H`, `3H`, `12H` or `24H`, and on `schedule.lookback` when it is not the one Defender applies to that frequency.
- **`lint_owned` claims `microsoft_defender_xdr_schedule`** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)), so `opentide lint` reports it and `validate` does not.
- **Conditions and message templates have semantic tokens** ([opentide#1919](https://github.com/opentidehq/opentide/issues/1919)). A new hook of the platform model, `platform_field_syntax`, names the fields of a block that have a syntax of their own and no query language, by path, as `platform_field_language` names a query: Graylog's `aggregation.condition`, Datadog's `cases[].condition` and Datadog's `message`. The editor colours their keywords, functions, fields, query names, numbers and comparisons, and a message's variables, attributes, conditionals and helpers, where it coloured the whole value as a string before. Exabeam's block has no such field.
  - `opentide-schema` exposes the condition lexers (`graylog::condition::lex`, `datadog::condition::lex`); `opentide_datadog::template::tokens` reads a message with the template-variable catalogue as its vocabulary.
- **A continuous Defender query is checked against the NRT rules** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)). `analyze_queries` warns `microsoft_defender_nrt_query` on a `frequency: NRT` block whose query reads more than one table or a table off the NRT list, joins, unions, uses `externaldata`, has a comment, or reads `EmailEvents`' `LatestDeliveryLocation` or `LatestDeliveryAction`. It is `lint`'s, not `validate`'s.

#### `opentide-datadog`

- **The Datadog log search syntax** (`datadog`, `.datadog` files): the queries of Datadog Cloud SIEM detection rules, checked, highlighted, hovered and completed as you type ([`docs/engine/DATADOG.md`](../docs/engine/DATADOG.md)). The new crate `opentide-datadog` parses it in pure Rust, with AND (written or implied) binding tighter than OR, as VRL reads it. It reports the 16 `datadog_*` codes (`opentide explain datadog_mixed_boolean`, …), under the profiles `rule` and `search`; a `.datadog` file is a search. Hover and completion know Datadog's reserved and standard attributes. No Tide block embeds the language yet: the `datadog` platform is the RFC's next phase.
- **API:** the `datadog_*` codes in `opentide_core::codes`, and the `opentide-datadog` crate.
- **`highlights/generated/datadog.tmLanguage.json`** (`source.datadog`), and the `datadog` language in the Helix, Neovim and Zed samples and `@opentide/lsp-client`'s `LANGUAGES`.
- **Datadog completion knows the integration pipelines** ([opentide#1919](https://github.com/opentidehq/opentide/issues/1919)). A new catalog of the 204 pipelines of DataDog/integrations-core (their `source:` values and the attribute paths they set) completes the value after `source:`, also inside `source:(a OR b)`, and, after `@`, the attributes of the sources the query names.
  - A second catalog holds the template and conditional variables of Datadog's notification messages (`{{severity}}`, `{{#is_match}}`, `{{eval}}`); nothing reads it yet.

#### `opentide-schema`

- **Sentinel schedules are checked against the bounds Microsoft documents** ([opentide#1916](https://github.com/opentidehq/opentide/issues/1916)). A scheduled rule's frequency and lookback are each 5 minutes to 14 days, the lookback at least the frequency; outside them, `SentinelScheduling` reports an error typed by its code at the key. A near-real-time rule is not checked.
  - `sentinel_frequency` on `scheduling.frequency`, `sentinel_lookback` on `scheduling.lookback`
  - API: `sentinel::schedule_findings`, `ScheduleFinding`, `CONSTRAINT_CODES`, `FREQUENCY`, `LOOKBACK`, `SCHEDULE_MIN_SECONDS`, `SCHEDULE_MAX_SECONDS`; `platform::constraint_codes` lists the two codes
- **Defender blocks are checked against Microsoft's documented limits** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)). Two advisories, warnings on the block's `alert`:
  - `microsoft_defender_custom_details_limit`: more than 20 custom details, or names past 4 KB
  - `microsoft_defender_placeholder_limit`: more than three `{{Column}}` columns in `alert.title` or `alert.description`
  - API: `microsoft_defender::CUSTOM_DETAILS_LIMIT`, `PLACEHOLDER_LIMIT`, `MAX_CUSTOM_DETAILS`, `MAX_CUSTOM_DETAILS_BYTES`, `MAX_PLACEHOLDER_COLUMNS`, `placeholder_columns`; `ADVISORY_CODES` is now `[&str; 4]`
- **`constraint_codes` lists every platform model's own error codes** ([opentide#1893](https://github.com/opentidehq/opentide/issues/1893)). It reads Bitdefender's, Graylog's, Exabeam's, Microsoft Defender's and Google SecOps' lists, so a host can tell a model's finding from the query engine's.
  - API: `opentide_schema::objects::platform::constraint_codes`

#### `opentide-kql`

- **A KQL rule profile: Sentinel's analytics-rule limits** ([opentide#1915](https://github.com/opentidehq/opentide/issues/1915)). `Profile::{Rule, Search}` (a query's use, chosen by position: a block's query is a rule, a hunt's search a search). Under `Dialect::Sentinel` and `Profile::Rule`, `search *`, `union *` and a query over 10,000 characters are errors; `apply_profile` adds them in place of the scope warnings at the same place. `opentide-tide` checks a `configurations.*` KQL query as a rule.
  - API: `Profile`, `rule_findings`, `apply_profile`, `SENTINEL_RULE_MAX_CHARS`; `opentide_core::codes::KQL_RULE_SEARCH_STAR`, `KQL_RULE_UNION_STAR`, `KQL_RULE_TOO_LONG`
- **Defender's advanced hunting functions are in the Defender dialect's catalog** ([opentide#1914](https://github.com/opentidehq/opentide/issues/1914)). `FileProfile`, `DeviceFromIP`, `SeenBy` and `AssignedIPAddresses` get hover, completion and signature help under `Profile::Defender`, from their Learn pages (`data/catalogs/kql/defender/functions.toml`, `scripts/engine/sync_defender_functions.py`). Under `Profile::Sentinel`, an exact call to one is the warning `kql_function_unavailable`, unless the workspace declares a log source of exactly that name.
  - API: `opentide_kql::defender_functions`, `Catalog::unavailable_function`, `FunctionRow::profile`; `opentide_core::codes::KQL_FUNCTION_UNAVAILABLE`
- **`Dialect::for_platform` is the one map from a platform to a KQL dialect** ([opentide#1912](https://github.com/opentidehq/opentide/issues/1912), ADR 0015 §3): `microsoft_defender` is `Dialect::Defender`, every other platform `Dialect::Sentinel`. `opentide-analysis` and `opentide-tide` call it instead of keeping copies.
  - API: `Dialect::for_platform`, `Dialect::platform` (the platform whose `visibility.toml` declarations a dialect reads)
- **`opentide_kql::shape` lists what a query reads and the constructs it uses** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)): its tables, joins, unions, `externaldata` sources, comments and the columns it names, from the tree `analyze` builds.
  - API: `shape::shape`, `shape::Shape`

#### `opentide-core`

- **Three Defender codes with their explanations** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)): `codes::MICROSOFT_DEFENDER_CUSTOM_DETAILS_LIMIT`, `MICROSOFT_DEFENDER_PLACEHOLDER_LIMIT` and `MICROSOFT_DEFENDER_NRT_QUERY`.
- **`opentide_core::tree` reads and builds the YAML node tree through handles.** `tree::Node` is a `Copy` borrowed handle (`value()`, `items()`, `entries()`, `get`, `start`, `end`, `text`), `NodeRef` an owning one, and `Builder` makes a tree by hand; `Document::root_node` and `root_ref` return them. Behind them, each document is one arena (ADR 0019) ([#1595](https://github.com/opentidehq/opentide/issues/1595)).
- **A `Json` value is a serde `Deserializer`** ([opentide#1951](https://github.com/opentidehq/opentide/issues/1951)). `&Json` implements `Deserializer` and `IntoDeserializer`, and `Json::deserialize_as::<T>()` reads a typed value from one already parsed, as `serde_json::from_slice` reads it from its text, without writing the text out. `opentide::connectors::Json` is this type.
  - a whole number above `u64::MAX` is a float, as the parser gives it, so an `i128` or `u128` field given one is refused

#### `opentide-highlight`

- **The Tide YAML grammar embeds Elastic queries** ([opentide#1809](https://github.com/opentidehq/opentide/issues/1809)). `generate_tm_language` for `TideYaml` makes `configurations.elastic.query` a `meta.embedded.block.esql|eql|kuery|lucene` region chosen by the block's `type` and `language` when they come first, and `generate_package_contributions` maps those regions. The public `ELASTIC_QUERY_LANGUAGES` lists the selectors; the event query types read Kibana KQL until `language` says otherwise, as `elastic_query_language` does.
- **The Tide TextMate grammar colours the query inside a list item** ([opentide#1919](https://github.com/opentidehq/opentide/issues/1919)). Exabeam's `sequences[].query` and Datadog's `queries[].query` are embedded regions of their own language, as a block scalar or an inline value, with the item's other keys left as YAML. `EMBEDDED_LIST_QUERIES` names each list, so one table serves every platform; `package-contributions.json` maps `meta.embedded.block.exabeam` and `meta.embedded.block.datadog` to their language ids.

#### `opentide-workspace`

- **`Workspace::links` is public** ([opentide#2565](https://github.com/opentidehq/opentide/issues/2565)): each object file that is a symbolic link and what it resolves to, as the last listing found them.

### Changed

#### `opentide-workspace`

- **`validate --strict` spares the two Defender limit advisories** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)). `opentide_workspace::validate::STRICT_EXEMPT_WARNINGS` holds `microsoft_defender_custom_details_limit` and `microsoft_defender_placeholder_limit`, and is now `[&str; 4]`; `VALIDATION_CODES` holds both.
- **`Workspace::validate_releasing`** runs `validate` for a caller that reads no more of the workspace afterwards, and frees the parsed files before the queries check ([#1071](https://github.com/opentidehq/opentide/issues/1071)). The findings are `validate`'s; the command line uses it.

#### `opentide-analysis`

- **`analyze_query` takes the profile from the file, not from `QueryRequest.platform`** ([opentide#1912](https://github.com/opentidehq/opentide/issues/1912)), as the `opentide` entry under Breaking says. A valid `.exabeam` search, `SELECT DISTINCT user, src_ip WHERE vendor:"Microsoft"`, no longer reports `exabeam_advanced_in_rule` under `platform: exabeam`.
- **`lint_owned` claims `microsoft_defender_nrt_query`** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)), so `opentide lint` reports it and `validate` does not.
- **`queries::engine_help(code, suggestion)` words the help from `codes::suggestion_kind` alone** ([opentide#1950](https://github.com/opentidehq/opentide/issues/1950)) and no longer takes the message: drop the second argument. The `opentide` facade does not re-export it. One rule sets each code's kind: a near miss of a known name is a `Replacement` (`did you mean …?`), text the user should write is a `Step` (`try: …`). `kql_table_misspelt`, `kql_unknown_column`, `spl_unknown_datamodel`, `spl_unknown_datamodel_field`, `ecs_unknown_field`, `esql_unknown_type`, `cbc_unknown_field`, `falco_unknown_field`, `falco_unknown_macro`, `falco_unknown_rule`, `cql_unknown_event` and `cql_unknown_parameter` are now replacements; `esql_parse_error` and `esql_unavailable` now declare `Step`. `analysis::codes::suggestion_kind` returns these kinds.

#### `opentide-compile`

- **A compile failure's code is a `CompileCode`, and a dry run's usage failure's a `dry_run::UsageCode`** ([opentide#1950](https://github.com/opentidehq/opentide/issues/1950)). `CompileError.code`, `CompileError::new` and `bitdefender::target_error` take a `CompileCode` (`MissingField`, `Failed`, `DatadogTag`, ...) where they took a `&'static str`, and `dry_run::Usage.code` is a `UsageCode`; `as_str()` gives the code as before. The codes reports carry are unchanged. The `opentide` facade re-exports neither.
- **Deploy compile's helpers return `thiserror` errors, not `String`** ([opentide#1950](https://github.com/opentidehq/opentide/issues/1950)): `duration::{sentinel_seconds, sentinel, elastic_seconds, elastic_amount, elastic_date_math}` return a `duration::DurationError`, `deploy::setup_switch` a `deploy::SwitchError`, `strategy::parse_strategies` a `strategy::StrategyError`, `rule_query::rule_queries` a `rule_query::RuleQueryError`, `promotion::name_error` a `promotion::NameError` and `ci::user_region` a `ci::RegionError`. Each error's text is the message it returned before; call `to_string()` where you need it.
- **Generation's helpers return typed errors too** ([opentide#1950](https://github.com/opentidehq/opentide/issues/1950)): `generate::docs::render::Pages::{rule, objective, threat, folder_index, root_index}` return a `RenderError` (`WrongKind`, `Relation { uuid, cause }`), `generate::docs::catalog::check_model` a `generate::PhaseError`, and `generate::visibility::declared` a `VisibilityError { at, message }`; `generate::inflight::vet` takes a check that returns a `PhaseError`. The texts are unchanged.

#### `opentide-core`

- **`node::load` writes each document into one arena** ([#1595](https://github.com/opentidehq/opentide/issues/1595), ADR 0019). A tree of the bench workspace (1,100 files) is three allocations instead of about 140: the loaded trees hold 7,704 live allocations instead of 155,750 and 11.6 MB instead of 17.6 MB, load 22% to 26% faster, and free in under a millisecond instead of 21 ms. `tree::Node::detach` copies a subtree into a tree of its own, for a subtree kept after its document is dropped.

#### `opentide-exabeam`

- **The Exabeam tree reads a query as the reference checker does** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). The rowan tree that highlights was a port of the tree-sitter grammar, beside a second parse of the text for the checks; it now reads each token where exabeam-1.0's reference checker reads it, and stops at the same first error, with the same message and offset (`tree_has_error`, `debug_parse`). The highlighting follows: a lone `*` is an error, an exact value on a time field a constant, the fields after an aggregation's first are not highlighted, and the text after the first error highlights only its strings, brackets and operators. Groups, `NOT`s and `FOREACH`s nest 200 levels in the tree, as in the checks (it was 512). The diagnostics do not change.

#### `opentide-lsp`

- **A completion, hover or signature help sent as a workspace pull begins is answered first.** A pull that finds a message already waiting stands aside before it reads the disk or checks a file; before, it yielded only after running 20 ms, by which time a pull at 5,000 rules was nearly done, so the completion waited for all of it ([#2502](https://github.com/opentidehq/opentide/issues/2502)).
- **A `workspace/diagnostic` pull of an unchanged workspace visits no file.** At 5,000 rules the server kept each closed file's report but still walked every file to find out nothing changed, after a keystroke too; it now keeps the whole report with what it was made from, and a pull after an edit of an open document answers `unchanged` for the others without visiting them. `cleared` no longer compares every result id as a path when the client spells the URIs as the server does ([#2502](https://github.com/opentidehq/opentide/issues/2502)).

### Fixed

#### `opentide-kql`

- **The column pass follows a `project`, `extend` or `summarize` list of several items** ([opentide#1386](https://github.com/opentidehq/opentide/issues/1386)). `analyze` left the schema open after such a list (it counted the commas as items it could not name), so no `kql_unknown_column` followed it. It now keeps exactly the columns the list names, as `output` already did; a column the list dropped is reported.
- **A run of adjacent string literals is one `Literal`** ([opentide#1374](https://github.com/opentidehq/opentide/issues/1374)). The parser took a single `string` token, so `"a" 'b'` was a syntax error where Kusto reads one string. `primary` now bumps every string token of the run into one `LITERAL` node (lossless, trivia between the tokens kept); the `.ungram` rule is `Literal = value:(...) more:'string'*`, so `Literal::more()` yields the tokens after `value()`. `table("a" 'b')` reads the concatenated name. An unterminated literal after the run is an error token as before.
- **KQL accepts four forms Kusto parses** ([opentide#1650](https://github.com/opentidehq/opentide/issues/1650)). `analyze` reported `kql_parse_error` on them:
  - a signed `take` or `limit` count: `T | take -1`
  - one `;` after the query: `T | take 1 ;`
  - a view: `let v = view() { T };`
  - a call on a member: `T | extend y = a.b()`
- **KQL rejects a `hint.*` name Kusto does not know** ([opentide#1650](https://github.com/opentidehq/opentide/issues/1650)). `T | distinct hint.x=1 a` passed, though Kusto rejects it; `distinct`, `sample-distinct`, `summarize`, `partition` and `evaluate` now take only the hints Kusto knows (`hint.strategy`, `hint.shufflekey`, `hint.concurrency` and the others), spelt in lower case.
- **KQL accepts five more forms Kusto parses** ([opentide#1650](https://github.com/opentidehq/opentide/issues/1650)). `analyze` reported `kql_parse_error` on them:
  - several queries, each but the last ended by a `;`: `T | take 1; let n = 2; U | take n`
  - an expression as the query: `2 * 3`, `T + 1`, `(-1)`, a new `ScalarSource` node under `TabularSource`
  - an expression as the count of `take`, `limit` and `top`: `take 1 + 1`, `top -1 by x` (`count()` is an `Expr`)
  - `find` after a pipe: `T | find in (U) where x == 1 project a`, a `FindOperator` with the grammar of the `find` source (it was a `KeywordOperator`)
  - a table in another scope in a `search` or `find` `in (...)` list: `search in (cluster("c").database("d").T*) "x"`, a `QualifiedTable` there
  - `search *` and `make-graph ... with T on k` already parsed; they get probes
- **KQL rejects a `top` without `by`** ([opentide#1650](https://github.com/opentidehq/opentide/issues/1650)), as Kusto does: `T | top 10` passed.
- **KQL rejects what Kusto's parser rejects around names, types and `find`** ([opentide#1650](https://github.com/opentidehq/opentide/issues/1650)). `analyze` passed these, and now reports `kql_parse_error` on them:
  - a word Kusto keeps, used as a bare name in an expression: `T | project long`, `T | where where`, `T | summarize count() by string`. A call (`long(1)`), a bracketed name (`['long']`) and the arguments of `typeof(...)` are still read.
  - the same words as a `find … project` column, and also `kind`, `withsource` and the booleans there
  - a type Kusto does not know where a column or parameter declares one: `datatable(a:foo)[]`, `(a: Long) { … }`, `parse … with a:foo`. `find … project a:type` also takes `float`, `int16` and the unsigned types, as Kusto does, and `mv-expand … to typeof(t)` takes any name.
  - a `find` with an option or an `in (...)` list but no `where`, a `find` option Kusto does not know (`find foo=1`), a `datascope` after another option, and a `datascope` other than `all` or `hotcache`
- **`analyze` no longer panics on a named `arg_max` with no columns** ([opentide#2272](https://github.com/opentidehq/opentide/issues/2272)). `T | summarize a = arg_max()`, `a = arg_min(`, `(a) = arg_max()` and `a = arg_max(*)` over an input with no known column indexed an empty list. The pass now leaves the `summarize` output open, as for an `arg_max` whose columns it cannot work out.
- **`arg_max(T, *)` leaves out the column an aliased `by` key renames** ([opentide#1892](https://github.com/opentidehq/opentide/issues/1892)). `summarize arg_max(Timestamp, *) by Dev = DeviceId` returns `Dev, Timestamp, DeviceName, ...` as Microsoft's KQL parser does, also for `by Dev = (DeviceId)` and `by Dev = tostring(DeviceId)`, not `Dev, Timestamp, DeviceId, ...`, so the Defender output checks no longer count `DeviceId` among the columns returned. A key computed from a column (`by Hour = bin(Timestamp, 1h)`) still leaves none out.
- **A KQL `union` of many tables is analysed in linear time** ([#2402](https://github.com/opentidehq/opentide/issues/2402)). The table check read the union's options again for each leg, so 4,000 legs took twelve times as long as 1,000; it reads each union's options once. The diagnostics are unchanged.

#### `opentide-spl`

- **`analyze` no longer overflows the stack on a deeply grouped `tstats ... where`** ([opentide#2255](https://github.com/opentidehq/opentide/pull/2255)). A `| tstats count where` clause nested about 950 parentheses deep aborted the process on a 1 MB stack, the browser (WASM) module's. It takes the 1,000 levels the parser accepts, and deeper nesting is one syntax error.
- **`analyze` takes linear time on a query of many argumentless commands** ([opentide#2285](https://github.com/opentidehq/opentide/pull/2285)). Each empty `where`, `search`, `fields`, `lookup`, `inputlookup` or `stats` re-read the whole query or subsearch it was in: 8,000 `| where` stages took 8.8 s in a debug build. They take 0.13 s.
- **Checking an SPL search with a long run of macros no longer stalls** ([#2384](https://github.com/opentidehq/opentide/issues/2384)). A search made of many backtick macros with no space between them (`` `x``x``x`… ``) took seconds at 24 KB and grew with the square of the size, because each macro measured the rest of the text. Each macro now reads its own length.

#### `opentide-workspace`

- **`validate`'s `schema` check fails on a platform block's constraint codes** ([opentide#1893](https://github.com/opentidehq/opentide/issues/1893)). A report whose only errors were codes such as `microsoft_defender_severity`, `graylog_priority` or `exabeam_name_duplicate` had `checks.schema.status` `passed`; it is `failed`, and `VALIDATION_CODES` holds `exabeam_name_duplicate`.
- **`Workspace::invalidate` reports a nested file that came, went or changed** ([opentide#1777](https://github.com/opentidehq/opentide/issues/1777)). A file below a family's folder (`Index::nested`) has no parse, so it was never in `Invalidation::changed`, and `identity_changed` stayed false: a host that keeps findings by file and checks only `changed` again (the language server) kept a stale `nested_object_file`, or never showed a new one. Such a file is now in `changed`, and `identity_changed` is set.
- **`Workspace::invalidate` follows a file that became, stopped being or retargeted a symbolic link** ([opentide#1777](https://github.com/opentidehq/opentide/issues/1777)). An edit of a file the index held took the in-place path even when the file had become a link, or now pointed elsewhere, so the workspace kept the old link record: a later change reported through the new target did not read the link again. Such a change now lists the folders again, which records the link, and sets `identity_changed`.
- **`validate::sort_errors` puts errors in the order a run reports them** ([opentide#1777](https://github.com/opentidehq/opentide/issues/1777)): by file, line, field path, object, code and message, for a host that merges the errors of two runs (the language server's kept findings and an open rule's shard finding).
- **`Workspace::editor_lint` lists a linked file's findings once** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). Findings filed under a symbolic link are dropped when the file it names is linted too, and asked for a resolved file it prefers the file's own path over a link's.
- **`Workspace::rule_shard_findings` finds a rule that a link stands for** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). When two paths name one file, the index holds the rule at the link, which was not matched against the file asked for. Known links are looked up, and no file is resolved.
- **`validate` narrowed to a displaced rule file reports `exabeam_name_duplicate`** ([opentide#2317](https://github.com/opentidehq/opentide/issues/2317)). With two rule files of one UUID, a run narrowed to the first file found nothing, though a run over every object reports the clash there. The two runs now agree.

#### `opentide-lsp`

- **A watcher's change to a symbolic link reaches the workspace as the link** ([opentide#1777](https://github.com/opentidehq/opentide/issues/1777)). `RootChecks::changed` resolved each path through its links before handing it to `Workspace::invalidate`, so a file replaced by a link (or a retargeted link) was named by a file the workspace never read, and its old text stayed. It now resolves the folder only, and the workspace matches the link and what it points at itself.
- **An open rule's shard finding is among its errors** ([opentide#1777](https://github.com/opentidehq/opentide/issues/1777)). Read from the kept findings of every object, an open rule's `deployment_state_*` finding was appended after its warnings; a run narrowed to the rule lists it among the errors, in `validate`'s order. It is now inserted there.
- **A file the watcher reports while the server starts is read again** ([opentide#1777](https://github.com/opentidehq/opentide/issues/1777)). The workspace the server loads on a thread of its own at start skipped a change to a file whose open buffer held what the disk did, assuming the load had read those bytes. A file changed on disk after the load read it, then opened, kept the old findings. A change the watcher reports is now never skipped.
- **A workspace pull clears every closed file it no longer reports** ([opentide#1777](https://github.com/opentidehq/opentide/issues/1777)). `workspace/diagnostic` sent an empty report for a file of `previousResultIds` it had no entry for only when the file was a deployment state shard. An object file deleted, renamed, or no longer an object (no UUID, YAML that does not load) kept the findings the client held. Any such closed file now gets the empty report.
- **A watcher's event for a linked object file reads the file it links to, and the links to it** ([opentide#2266](https://github.com/opentidehq/opentide/issues/2266)). `DiskObjects::refresh_path` read the reported path alone, so a link under `objects/` to another object file, or that file, kept its old text and engine analysis (a closed file's entry in `workspace/diagnostic`) after a write through the other one. The entries that name one file are read again together, found by the target each link resolved to when it was read: an event costs one resolve of the reported path, not one per file. A chain of links (`a` to `b` to `c`) whose middle link is retargeted is read again from the reported file only.
- **`workspace/didChangeWatchedFiles` for an open object file that now leads to another file is not ignored** ([opentide#2267](https://github.com/opentidehq/opentide/issues/2267)). The event was dropped for every open document, so a file replaced by a link, or a link pointed elsewhere, kept its old findings. A save is still dropped. Of two open documents that name one file, the workspace reads the buffer of the one whose path sorts first (byte-wise), under every name an open document gives the file. Folders replaced by links are not covered.
- **`workspace_root` stops where `opentide validate` stops** ([opentide#2311](https://github.com/opentidehq/opentide/issues/2311)). It looked above `GIT_CEILING_DIRECTORIES` and above the git work tree that holds the file. It now stops at both, so `analyze` and a document outside every workspace folder get the command line's root.
- **A client with no file watcher gets `visibility.toml` changes** ([opentide#2314](https://github.com/opentidehq/opentide/issues/2314)). Closed files kept the declared datasets of the last install, so `kql_table_not_declared` stayed missing. The server now installs them again when the file's text changes.
- **`workspace/didChangeWatchedFiles` for an open file refreshes links to it** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). The event was dropped for open documents, so a symbolic link to the file, which reads the disk, kept its old findings. Links whose text changed or whose file is gone are read again.
- **A client with no file watcher gets links that change** ([opentide#2316](https://github.com/opentidehq/opentide/issues/2316)). A file that stopped being a link, or a link pointed elsewhere, with the same text kept its old findings. A change of link now counts as a change of the file.
- **`workspace/didChangeWatchedFiles` refreshes every link that leads to the file** ([opentide#2318](https://github.com/opentidehq/opentide/issues/2318)). Links to a link that was pointed elsewhere, and links whose target returns, are read again. Each event resolves the links again.
- **No-watcher clients get changes made while the workspace loads** ([opentide#2320](https://github.com/opentidehq/opentide/issues/2320)). A file written or deleted just after start could stay unseen until the next change reported to the server. On first use the workspace reads again the configuration and each file that differs.
- **`didChangeWatchedFiles` reads links to an open file again** ([opentide#2345](https://github.com/opentidehq/opentide/issues/2345)). A link whose file became a link, was deleted or came back is read again though its text did not change, and every open document that leads to the file the event is for is checked for the file it names now.
- **No-watcher clients see links and nested files made while the workspace loads** ([opentide#2565](https://github.com/opentidehq/opentide/issues/2565)). The catch-up on first use compared only the text of each object file and the list of direct children: a file that became, stopped being or retargeted a symbolic link with the same text, or a file that came or went below a family's folder (`nested_object_file`), stayed unseen. It now compares the folders' links and nested files too.

#### `opentide-exabeam`

- **A deeply nested `FOREACH` is a parse error, no longer a crash** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). A `FOREACH` in the body of another nested without limit, so thousands of them (`FOREACH a [FOREACH a [ …`) overflowed the stack and aborted the process. Each `FOREACH` now counts as one level of nesting, as a group or a `NOT` does: past 200 levels the query reports `exabeam_parse_error`.

#### `opentide-falco`

- **Falco's tree refuses a quoted string with an escape libsinsp cannot read** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). `'\"'`, `"\'"`, `"\("`, `"\x4"` and the like are errors in the tree, in a value, a list, a field's argument and a transformer's arguments, as `unescape_str` refuses them in libsinsp. The one place libsinsp accepts them stays accepted: a list whose only item is such a string, with the `)` right after it (`proc.name in ('a\q')`), which libsinsp reads as an empty list because it catches the failure of a list's first item. `tree_has_error` and the highlighting agree with the analysis on them.
- **Falco's tree refuses a field's argument with a blank inside its brackets** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). `evt.arg[ 0]`, `evt.arg[0 ]` and `getopt(...)[t ]` are errors in the tree as they are in libsinsp's parser: `[`, the argument and `]` must touch. The highlighting and `tree_has_error` no longer read them as a field with an argument, and a `[` with no argument recovers at the `[` instead of swallowing the rest of the condition: in `proc.name[ = bash` the `=` is highlighted as an operator and `bash` as a string.
- **Falco's tree gives libsinsp's message and cursor where libsinsp refuses a condition** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). The parse follows libsinsp's parser to its first failure: its message, its cursor, its last token, its depth limit of 100 frames. A syntax error is reported from the one parse of the condition, as before word for word. The tree also refuses what libsinsp refuses after `or(...)` (`a or(b) and c`: libsinsp's `or` loop reads no `and` there), reads `in`, `intersects`, `pmatch` and `exists` glued to a dotted name or a number as libsinsp lexes them (`a.b inx.y`, `a.b in1`), stops at a vertical tab or a form feed where libsinsp does, and keeps backspaces in a bare string as libsinsp does: `tree_has_error` and the highlighting agree with the analysis there.
- **Falco's tree reads a string operator's modifier as libsinsp does** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). A word after a value is a modifier only when it is `oneof`, `anyof` or `allof`, with a blank before and after it and a list or a list's name that is no `and`, `or` or `not` after that. Any other word (`proc.name = v alue`, `= anyof(a)`) is a stray token, so the highlighting and `tree_has_error` agree with libsinsp's parser on about 3,800 more texts of the corpus's neighbourhood.
- **Falco's tree refuses a number operator's value that is not one number** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). After `<`, `<=`, `>` and `>=` the tree takes one number or a transformer, as libsinsp does: `test.num < +`, `<= 0aB00AB`, `< 5abc`, `< 1e5` and `< "5"` are errors in the highlighting and in `tree_has_error`.
- **Falco's tree lexes the operator after a field as libsinsp does** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). `exists` and the list operators `in`, `intersects` and `pmatch` are read as the start of the word that follows a field or a transformer (`existsand macro`, `a.a inv`, `inval(x.y)`), and `<` and `>` take a transformer that touches them (`<b64(x.y)`). With the other fixes of this series, the tree has an error on exactly the texts libsinsp's parser refuses, over the more than 550,000 texts of `tests/tree_verdicts.rs`.
- **Falco's tree reads a `not` with nothing after it as a macro** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). As in libsinsp, `not` is the keyword only with a blank or a `(` right after it; `a and not` and `(a and not)` name a macro called `not`, so the highlighting and `tree_has_error` no longer report an error on them, and highlight the `not` as a macro. Likewise a condition that is only `and` or `or` is a macro's name, not a tuning's fragment: a fragment starts with `and` or `or` and a blank or a `(`.
- **Falco's tree reads a word operator only with a blank after it** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). `contains'x'`, `icontains'bla'`, `contains/bin` and a `contains` at the end of the text are errors in the highlighting and in `tree_has_error`, as libsinsp refuses them; `=x` still reads.
- **Checking a Falco condition with an unterminated string no longer stalls** ([#2377](https://github.com/opentidehq/opentide/issues/2377)). A condition that opens a quote and fills the rest of the text with escaped quotes (`"\"\"\"…`) took about a second at 16 KB and over a minute at 1 MB, because every quote searched the rest of the text for its closing one. The text is now read once.

#### `opentide-esql`

- **Checking an ES|QL query with an unterminated string that ends in a backslash no longer stalls** ([#2381](https://github.com/opentidehq/opentide/issues/2381)). A query that opens a quote, fills the rest with escaped quotes (`"\"\"\"…`) and ends in a backslash took about two seconds at 16 KB and grew with the square of the size, because every quote searched the rest of the text for its closing one. The text is now read once.

#### `opentide-yaral`

- **Checking a YARA-L rule with a run of unclosed strings, regular expressions or comments no longer stalls** ([#2388](https://github.com/opentidehq/opentide/issues/2388)). A text such as `"\"\"\"…` or `/\/\/\…` with no closing quote or slash took about seven seconds at 32 KB and grew with the square of the size, because every opener searched the rest of the line for its close. Each is now read once.

## [1.1.0] - 2026-11-26

The KQL engine infers the columns a query returns, and Microsoft Defender blocks are checked against them, with quick fixes in the editor.

### Upgrade

#### `opentide`

- If you deploy Microsoft Defender rules through `opentide::Workspace` or `opentide::connectors`, delete in the Defender portal the rules 1.0.0 created under their bare uuid, or rename both their name and their alert title, before the next deploy: Graph refuses to create `opentide-<uuid>` while another rule holds either, even a disabled one.

### Breaking

#### `opentide`

- **Microsoft Defender rules are addressed as `opentide-<uuid>`** ([opentide#1886](https://github.com/opentidehq/opentide/issues/1886)). Graph refuses a rule id that begins with a digit, so most rules 1.0.0 deployed under their bare uuid failed with HTTP 400. Deploy, disable, delete, retirement and the dry run's `api_request` use the new id; a create another rule's name or alert title blocks fails with `microsoft_defender_rule_conflict`.
  - API: `opentide_compile::microsoft_defender::rule_id_of`, `uuid_of_rule_id`, `RULE_ID_PREFIX`
  - API: `opentide_connectors::microsoft_defender::RULE_CONFLICT`

#### `opentide-tide`

- **A Defender block is checked against what its query returns** ([opentide#1885](https://github.com/opentidehq/opentide/issues/1885)). `analyze_queries` reports two errors on a `microsoft_defender` block's `query`, at its last operator, and nothing when the output cannot be inferred:
  - `microsoft_defender_column_not_in_output`: an entity field, action column, custom detail or alert `{{Column}}` the output lacks, with the column it most likely means as the suggestion
  - `microsoft_defender_required_columns`: the output lacks `Timestamp`, `DeviceId`, `ReportId` or another column a custom detection needs for the Defender XDR tables the query reads

#### `opentide-schema`

- **A Defender `registry_values` mapping without `key` is an error** ([opentide#1884](https://github.com/opentidehq/opentide/issues/1884)). Graph refuses it at deploy ("does not include a required identifier"); the block's checks report `microsoft_defender_entity_identifier` on `entities.registry_values.<N>`, which `opentide-lsp` publishes.

### Added

#### `opentide-lsp`

- **Quick fixes for the Defender output findings** ([opentide#1885](https://github.com/opentidehq/opentide/issues/1885)). `microsoft_defender_column_not_in_output` takes "Apply suggestion", the column the query most likely returns. `microsoft_defender_unprojected_output` gets "Append | project …", inserted after the query's last operator on its own line, so a block scalar's indentation stays. `source.fixAll.opentide` applies the first, never the `| project`.

#### `opentide-tide`

- **A warning and a note on a Defender query's output** ([opentide#1885](https://github.com/opentidehq/opentide/issues/1885)). Both are `lint`'s, not `validate`'s:
  - `microsoft_defender_column_type` (warning): an entity or action mapped from a `dynamic`, `datetime`, `bool` or `timespan` column
  - `microsoft_defender_unprojected_output` (note): output columns nothing in the block uses, from which Defender derives entity mappings of its own; the suggestion is the `| project` to end the query with

#### `opentide-schema`

- **`microsoft_defender_impacted_asset_identifier` warns on a device or user with no strong identifier** ([opentide#1884](https://github.com/opentidehq/opentide/issues/1884)). A `hosts` or `accounts` mapping without `device_id` or `name`, or `aad_user_id`, `sid` or `upn`, and without a strong combination such as `name` with `nt_domain`, gets the warning.
- **Defender's required output columns live in `opentide-schema`** ([opentide#1885](https://github.com/opentidehq/opentide/issues/1885)), so the offline checks and `validate query --live` read one table. `opentide_connectors::microsoft_defender` re-exports them, and `opentide_connectors::connector::kql_code` is this module's.
  - API: `opentide_schema::objects::platform::microsoft_defender::required_columns` (`DEFENDER_XDR_TABLES`, `defender_xdr_tables_in_query`, `required_column_groups`, `missing_required_column_groups`, `kql_code`)

#### `opentide-kql`

- **`opentide_kql::output` infers the columns a query returns** ([opentide#1885](https://github.com/opentidehq/opentide/issues/1885)). `output(source, profile)` follows the column pass to the last operator of the query's one tabular statement. It answers `None` when the query does not parse, has several statements, or reads something the pass cannot follow (an unknown table, `evaluate`, `mv-apply`). `docs/engine/kql/columns.md` has the details.
  - API: `output::output`, `output::Output` (`columns`, `complete`, `last_operator`, `column`, `lacks`), `output::OutputColumn` (`name`, `type_name`)

#### `opentide-core`

- **Six Microsoft Defender diagnostic codes** ([opentide#1884](https://github.com/opentidehq/opentide/issues/1884), [opentide#1885](https://github.com/opentidehq/opentide/issues/1885)), each described by `codes::describe`:
  - API: `codes::MICROSOFT_DEFENDER_ENTITY_IDENTIFIER`, `MICROSOFT_DEFENDER_IMPACTED_ASSET_IDENTIFIER`
  - API: `codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT`, `MICROSOFT_DEFENDER_REQUIRED_COLUMNS`, `MICROSOFT_DEFENDER_COLUMN_TYPE`, `MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT`

### Changed

#### `opentide-workspace`

- **`validate --strict` spares `microsoft_defender_impacted_asset_identifier`** ([opentide#1884](https://github.com/opentidehq/opentide/issues/1884)). `opentide_workspace::validate::STRICT_EXEMPT_WARNINGS` holds it beside `platform_not_enabled`, and is now `[&str; 2]`.

### Fixed

#### `opentide-kql`

- **Defender tables no longer list Log Analytics columns** ([opentide#1885](https://github.com/opentidehq/opentide/issues/1885)). Under `Profile::Defender`, a table's reference columns leave out `TimeGenerated`, `TenantId`, `Type`, `_BilledSize` and the other standard columns of its Log Analytics copy, which advanced hunting does not have; completion and hover no longer offer them. `Timestamp` stays.
- **The column pass follows `project-keep` and `arg_max(T, *)` as Kusto does** ([opentide#1885](https://github.com/opentidehq/opentide/issues/1885)). `project-keep` without a pattern keeps a name the table's reference does not list, and `arg_max(T, *) by K` and `arg_min` no longer repeat the `by` keys.

## [1.0.0] - 2026-11-25

From 1.0.0 the language server and engine ship in lockstep with opentide: one version, one tag, `v1.0.0`. The `engine-v*` series ended at 0.16.1.

### Upgrade

#### `opentide`

- If you call `opentide::connectors::block_on` (or `opentide_connectors::runtime::block_on`) on a thread of a tokio runtime of your own, a `spawn_blocking` thread included, await the operation there instead: the call now runs on the process's one runtime and answers the code `runtime_unavailable` on a thread that has a runtime's handle, where it used to start a runtime of its own.
- If you match on the error of `opentide::connectors::Connection::deploy`, match `Error::Deploy(failed)` (its `scope`, `status` and `fields`); an interrupt is still `Error::Connector` with the code `interrupted`.
- If you call `opentide::Workspace::tenants`, handle its `Result`: `ws.tenants(platform)?` ([#1669](https://github.com/opentidehq/opentide/issues/1669)).
- If you build an `opentide::Validation` (or `opentide_workspace::validate::Validation`) with a struct literal, get one from `Workspace::validate` instead: it is `#[non_exhaustive]` ([#1669](https://github.com/opentidehq/opentide/issues/1669)).

#### `opentide-lsp`

- If your editor downloads the engine's assets (`opentide-lsp-vX.Y.Z-<target>`, `highlights-vX.Y.Z.zip`, `opentide-wasm-web-vX.Y.Z.zip`), take them from opentide's release, `https://github.com/opentidehq/opentide/releases/download/v1.0.0/<asset>`: no `engine-v*` tag follows 0.16.1.
- If your client reads `capabilities.experimental.opentide.catalog`, accept `models`: the server generates its Tide field catalogs and no longer reports `workspace` or `bundled`.
- If you called `opentide_lsp::server::install_workspace_catalog` or read `opentide_lsp::WORKSPACE_CATALOGS`, drop it: the server installs the catalogs it generates for each root.
- If you pinned an `opentide-lsp-*-unknown-linux-musl` binary, build `opentide-lsp` with `cargo install opentide-lsp` instead: no musl binary ships.

#### `opentide-connectors`

- If you build an `opentide_connectors::splunk::SavedSearch` with a struct literal, set its new `content` field (`Vec::new()` when you have no settings to compare).
- If you call `opentide_connectors::plugin::with_plugins(host)`, pass the environment the built-in connectors read too: `with_plugins(host, &environment)` (`&Environment::process()` for the process's).
- If you build an `opentide_connectors::google_secops::deploy::RuleDeploy` with a `recreate_refusal`, pass its code as a `&'static str`; if you read `RuleFailure::code`, it is a `&'static str` too.
- If you use `opentide_connectors::graylog::Graylog` as a value, call `Graylog::new()` (or `Graylog::default()`): it is a struct with a private field now. `Graylog::on_version(version)` makes one for a tenant whose version you read, which sends no `GET /api/system`.
- If you build an `opentide_connectors::exabeam::RuleDeploy` with a `recreate_refusal`, pass its code as a `&'static str` (`Some(("deployment_state_ignored", message))`); if you read `exabeam::Event::code`, it is a `&'static str` too.
- If you implement `opentide_connectors::connector::Deployer` (or `opentide::plugins::Deployer`), return `Result<DeployOutcome, DeployError>`: a `?` on a `ConnectorError` converts it, and `deploying(async move { .. })` adapts a future that fails with one. Build your own failure with `DeployError::rule(DeployFailure::new(code, message))` or `DeployError::tenant(..)`, adding `.with_status(..)` and `.with_field(..)`. If you call `Deployer::deploy`, read `error.scope` and `error.failure`, or `error.into_connector()` for the old `ConnectorError`.
- If you build an `opentide_connectors::connector::DeployRequest` (or `opentide::connectors::DeployRequest`) with a struct literal, call `DeployRequest::new(rule_id, operation, body)` instead, `DeployRequest::delete(rule_id)` for a deletion, and `.with_policies(Some(..))` for a Sysdig rule's own policies: the struct is `#[non_exhaustive]`.
- If you build an `opentide_connectors::connector::DeployOutcome` (or `opentide::connectors::DeployOutcome`) with a struct literal, in a `Deployer` of your own, call `DeployOutcome::new(remote_id, operation)` instead, and `.with_warnings(..)` for what the deploy raised. Read `warnings` where you want what `opentide deploy` would have warned of.

#### `opentide-workspace`

- If you build an `opentide_workspace::validate::Options` with a struct literal, set its new `compile_check` field: `Some(&opentide_compile::validate::Compilers)` to compile rules as `opentide validate` does, or `None`.

#### `opentide-analysis`

- If you build an `opentide_analysis::QueryReport` with a struct literal, set its new `placeholder` field (`false` for a query you checked).
- If you called `opentide_analysis::install_configuration_schemas`, build an `opentide_analysis::ConfigurationSchemas` (`ConfigurationSchemas::parse(router, &schemas)`) and pass it to `configuration_hover` and `configuration_completions`.

#### `opentide-compile`

- If you call `opentide_compile::splunk::create_query(rule, block)`, call `create_query(block)`: the search is the block's `query`, trimmed, with no `MDR_UUID` `eval` and no mapping macro. If you deploy to Splunk through `Deployer::deploy` and do not want a write to delete the rule's other saved searches, send a body whose `description` does not end with `opentide rule <uuid>`.
- If you build a HarfangLab `DeployRequest`, send the body `opentide_compile::harfanglab::request_body(kind, Some(&rule))` (`{"kind": .., "rule": ..}`), and `request_body(kind, None)` for a delete: the HarfangLab `Deployer` reads the kind from it and fails a body without one with `harfanglab::REQUEST_INVALID`.
- If you build or read an `opentide_compile::Json`, note it is now `opentide_core::json::Json` and its `Object` is `opentide_core::json::Object` (an ordered map behind a pointer, not an `IndexMap` alias): build one with `Object::from(map)` or `.collect()`, and read the map with `Object::into_map`. `Json::from_node`, `is_true`, `is_filled` and `is_name` moved to opentide-core with it; the path `opentide_compile::json::{Json, Object}` still works.
- If you read `opentide_compile::promotion::LOGGER`, drop it: it named the Python module that logged a promotion, and no log line carries it.

#### `opentide-tide`

- If you pass or read the YAML values of `opentide-tide` (`IndexedObject::body`, `IndexedObject::from_body`, `index_value`, `object_refs`, `TideObject`), use `Arc<opentide_core::node::Node>` where you used `serde_yaml::Value`, and read a document with `opentide_core::node::load` (or `TideObject::parse`) where you called `serde_yaml::from_str`.

#### `opentide-schema`

- If you build `opentide-schema` with `--features wasm`, drop the flag: the crate builds for `wasm32-unknown-unknown` without it.
- If you use `opentide_schema::generate::json::{Json, Object}`, they are now `opentide_core::json::{Json, Object}`: match `Json::Str` where you matched `Json::String`, `Json::Int`, `Json::UInt` and `Json::Float` where you matched `Json::Number`, build an empty object with `Json::Object(Object::new())` (`Json::object` now takes the members), and treat `Object` as an ordered map behind a pointer rather than an `IndexMap` alias (`Object::from(map)`, `Object::into_map`). `Json::to_text()` is now the free function `generate::json::to_text(&Json)`: call `generate::json::to_text(&document)` where you called `document.to_text()`.

#### `opentide-highlight`

- If you read `opentide_highlight::highlights_scm` or a `*_HIGHLIGHTS_SCM` constant of a query language, read `opentide_highlight::keywords(language)` instead: the queries are gone. If you unpacked a `queries/<lang>/highlights.scm` from `highlights-vX.Y.Z.zip`, drop it: the zip has no `queries/` folder. Tide's `TIDE_HIGHLIGHTS_SCM` is gone too, and with it `scm_captures` and `assert_scm_subset_of_spec`: nothing read the Tide query, and the language server colours Tide YAML by path.

#### `opentide-cql`

- If you called `opentide_cql::check::diagnostics`, call `opentide_cql::analyze_with` and keep the diagnostics after its `cql_parse_error`.

#### `opentide-kql`

- If you read `opentide_kql::schema::Schema::columns` (from `opentide_kql::columns`), it is an `Arc<Vec<Arc<Column>>>`: iterate it with `.iter()` (each item derefs to a `Column`), or take the columns with `Arc::unwrap_or_clone` and `Arc::unwrap_or_clone` again on each. If you match `opentide_kql::schema::Origin`, `Table`'s name and `Asim`'s `schema` and `class` are `Arc<str>`: compare them through `&*`.

#### `opentide-yara`

- If you read `opentide_yara::catalog::Member::{libyara, yara_x, yara_x_kind}`, `Overload::{libyara, yara_x, yara_x_ret}` or call `Catalog::has_libyara_declarations`, drop them: every member is YARA-X's, and `kind` and `ret` are YARA-X's types.

#### `opentide-core`

- If you build or match `opentide_core::node::Value::Str` or `Value::Datetime` (also through `opentide_schema::node`), they hold an `opentide_core::node::CompactString` where they held a `String`: build one with `.into()` from a `&str` or a `String`, read it as a `&str` (it derefs; `as_str()`), and call `.to_string()` where you need an owned `String`.
- If you read or build an `opentide_core::node::Mark` (or `opentide_schema::node::Mark`), call `mark.index()`, `mark.line()` and `mark.column()` where you read its fields, and `Mark::new(index, line, column)` where you wrote a struct literal: its fields are private `u32`s.

#### Across crates

- If you read `opentide_schema::configuration::models::HarfangLabSetup::r#type` or call `opentide_connectors::harfanglab::Client::kind`, drop it: a HarfangLab tenant takes both kinds (platform-harfanglab 1.6), and each rule's block names its own (`opentide_compile::harfanglab::Kind::of`). `opentide_connectors::harfanglab::Kind` is now a re-export of `opentide_compile::harfanglab::Kind`.
- If you called `opentide_connectors::defender::strip_kql_literals_and_comments` or `opentide_kql::defender_required_column_groups`, use `opentide_connectors::connector::kql_code` to mask a query and `opentide_connectors::defender::missing_required_column_groups` to check its columns.
- If you called `opentide_tide::completions_for` or `opentide_highlight::generated_artifacts_stale`, drop the call: both are removed.
- If you called `opentide_tide::slugify`, call `opentide_workspace::lint::slugify`: the lint's file stem, which also puts a `_` before a stem Windows reserves for a device (`CON` is `_con`). Filter `IndexedObject`s by `object_type` where you listed completions, and call `opentide_highlight::generated_artifacts_stale_for(spec, LanguageId::Kql, tm, monaco, helix)` where you checked the generated artifacts.
- If you depend on `opentide-syntax`, drop it: the crate is gone, and no engine crate parses with tree-sitter. Each language crate parses its own queries (`opentide_<lang>::analyze`); `opentide_highlight::keywords(language)` gives what a `highlights.scm` listed.
- If you build the engine crates from source, use Rust 1.95 or later: `rust-version` is 1.95, which the YARA parser crates (`yara-x-parser`, `yara-x-fmt`) need.
- If you read `opentide_highlight::SPEC_TOML`, `opentide_highlight::TIDE_FIELDS_JSON` or `opentide_tide::DEPRECATIONS_JSON` (and the three templates), call `spec_toml()`, `tide_fields_json()`, `deprecations_json()` and the template functions instead: the datasets are compiled in compressed and decoded on first use, so each is a function returning the `&'static str`. If you read `opentide_schema::vocab::bundled::FILES`, `pins::FILES` or `configuration::bundled::FILES`, each entry holds a `fn() -> &'static str` (`opentide_dataset::TextFn`) where it held the text, and a bundled vocabulary's text is the document without its entries' descriptions, which `bundled::DESCRIPTIONS` holds. `Vocabulary::from_bundled_file` takes the descriptions too. A new crate, `opentide-dataset`, is a dependency of every crate that embeds a dataset.
- If you build an `opentide_core::CompletionItem`, an `opentide_highlight::TideField` or an `opentide_schema::vocab::offer::Offer` with a struct literal, set their new fields: `label_detail` and `filter_text` (`None` when the item has neither), `vocab` and `vocab_scoped` (empty and `false` for a field that names no vocabulary), `names` and `search` (one per value, or empty).

### Breaking

#### `opentide`

- **`opentide::Workspace::tenants` returns a `Result`** ([#1669](https://github.com/opentidehq/opentide/issues/1669)). It refuses a platform the command line's `--platform` refuses (neither built in nor a loaded plugin's) with `Error::Usage` (`usage_invalid_choice`), where it returned no tenant. `Workspace::validate` keeps its signature: an unknown object type checks nothing, and its `refused` holds the usage failure (exit code 2). `opentide_workspace::validate` gains `OBJECT_TYPES`, `Refusal`, `unknown_types` and `Validation::refused`, and `Validation` (also `opentide::Validation`) is `#[non_exhaustive]`, so it can gain fields without breaking callers, and `opentide_connectors::connector::MAX_QUERY_LIMIT` (5000) is the limit `Connection::query` and `opentide query --limit` share.

#### `opentide-lsp`

- **`opentide-lsp` generates its Tide field catalogs from the models** ([opentide#926](https://github.com/opentidehq/opentide/issues/926)). Each root's `fields.json` and `deprecations.json` come from `opentide-schema` and the root's resolved configuration, on a thread of their own, and are handed to the engine; `.opentide/lsp/catalogs/generated/` is not read or watched, `install_workspace_catalog` and `WORKSPACE_CATALOGS` are gone, and `catalog` is `models` (or `host`, for a host that supplies its own).
- **No musl `opentide-lsp` binary** ([opentide#840](https://github.com/opentidehq/opentide/issues/840)). The `x86_64` and `aarch64` `unknown-linux-musl` builds no longer ship; on Alpine and other musl distributions, build `opentide-lsp` with `cargo install`. glibc Linux, macOS and Windows keep their binaries.

#### `opentide-connectors`

- **Splunk's `Deployer` deletes a renamed rule's old saved searches** ([#1657](https://github.com/opentidehq/opentide/issues/1657)). When a deploy request's body has a `description` whose last line is `opentide rule <uuid>` (`opentide_compile::splunk::described`), `opentide_connectors::splunk::Splunk`'s `Deployer::deploy` follows the write, or the delete, with one `GET saved/searches?search=<uuid>` and a `DELETE` of each other saved search of the tenant's app, owned by `nobody` or by the user the token signs in as (read once per tenant from `GET /services/authentication/current-context`, only when a copy of another owner is listed; `nobody` alone if that fails, [#1727](https://github.com/opentidehq/opentide/issues/1727)), whose description ends with that line; each is reported as an unraised `DeployWarning` with the code `splunk::RENAMED_DELETED` (`splunk_renamed_search_deleted`). A failed listing or delete fails the rule with `splunk::RENAMED_CLEANUP_FAILED` (`splunk_renamed_search_not_deleted`), keeping the warnings of the deletes before it in `DeployError::partial`. `opentide_compile::splunk::compile` writes the block's `query` as the search with nothing appended, an empty `alert.managedBy` and the marked description; `create_query` takes the block alone, and `described`, `marked_rule`, `retired_description` (the body a retirement sends), `RULE_MARKER` and `Splunk::other_saved_searches` are new.
- **`opentide_connectors::splunk::SavedSearch` has a `content` field** ([opentide#1711](https://github.com/opentidehq/opentide/issues/1711)). It holds the saved search's settings as the tenant answered them, which `SavedSearch::holds` compares; a struct literal must set it (`content: Vec::new()` for none).
- **A HarfangLab deploy body names its kind** ([opentidehq/specifications#95](https://github.com/opentidehq/specifications/pull/95)). The HarfangLab `Deployer` (and `opentide::connectors::Connection::deploy`) reads `{"kind": "Sigma" | "YARA", "rule": ..}` and sends the rule to that kind's endpoint; a bare compiled rule, or an empty delete, fails the rule with `harfanglab_request_invalid`. `HarfangLabSetup::r#type` and `Client::kind` are removed, and `Tenant::from_setup` fails a HarfangLab tenant that sets `type`. See Upgrade.
- **A failed deploy is a `DeployError`, with what it stops** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `Deployer::deploy` returns `Result<DeployOutcome, DeployError>`. `DeployError` carries its `scope` (`DeployScope::Rule`: the tenant refused or could not take this rule, its other rules can deploy; `DeployScope::Tenant`: unreachable, refused credentials, a setup it cannot use) and a `DeployFailure` (`code`, `message`, the HTTP `status` when the tenant gave one, and the `fields` that locate it), with the `ConnectorError` it came from. A rule's failure is never a `DeployOutcome`. The facade's `Connection::deploy` fails with the new `Error::Deploy` (a boxed `DeployFailed`, with `FailureScope`); see Upgrade.
- **`DeployRequest` is `#[non_exhaustive]`** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). A struct literal no longer builds one outside `opentide-connectors`, so fields can be added without breaking callers again; build it with the constructors (Added, below). See Upgrade.
- **`DeployOutcome` carries the deploy's warnings, and is `#[non_exhaustive]`** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `opentide_connectors::connector::DeployOutcome` has a new `warnings: Vec<DeployWarning>` (`code`, `message`; `#[non_exhaustive]`, built with `DeployWarning::new`): what a deploy raised without failing, which `Deployer::deploy` dropped. Sysdig and Bitdefender report a rule created again because the tenant lost it, Graylog a definition created again or forgotten, its query validation's warnings and `graylog_version_vulnerable` (a version that does not revoke access tokens reliably), Google SecOps and Exabeam their deploy warnings, and Defender for Endpoint a rule created with the safer configuration (`opentide_connectors::defender::PARTIAL_DEPLOYMENT`). Each `code` is the event `opentide deploy` logs. A struct literal no longer builds one outside the crate: see Upgrade.

#### `opentide-analysis`

- **Configuration hover and completion take their schemas as an argument** ([opentide#926](https://github.com/opentidehq/opentide/issues/926)). `configuration_hover` and `configuration_completions` take a `ConfigurationSchemas`; `install_configuration_schemas` and `has_configuration_schemas` are gone. `opentide-lsp` generates the schemas from `opentide-schema` in every host, so `configurationSchemas` is always `true`.
- **`opentide_analysis::QueryReport` has a public `placeholder` field** ([opentide#820](https://github.com/opentidehq/opentide/issues/820)). `analyze_queries` says which query is still the stand-in `opentide new` wrote, so a host need not read the file again to skip it. A struct literal of `QueryReport` without the field no longer compiles.

#### `opentide-tide`

- **`opentide-tide` reads Tide YAML with `opentide_core::node`, and its YAML values are node trees** ([opentide#850](https://github.com/opentidehq/opentide/issues/850)). `IndexedObject::body` is an `Arc<Node>`, `index_value` and `IndexedObject::from_body` take one, `object_refs` takes a `&Node`, and `TideObject` (no longer `serde::Deserialize`) is read with `TideObject::parse` or `TideObject::from_node`. `serde_yaml` is no longer a dependency of any crate: the engine's Tide findings, outline, links, lens and index read the documents `validate` reads, on the same loader. On every corpus of the repository (`crates/testdata`, the `tide_corpus` workspaces, `tests/fixtures`, the golden cases' workspaces, the fuzz seeds) the findings, their ranges, the outline, links, lens, inlay hints, hover and completion are the same. Where the parsers disagreed: a document the loader refuses (a tag outside the core schema, a repeated key, a key that is a collection, an integer past 64 bits) has no query findings, symbols or index entry, as a YAML syntax error had none; a document nested past serde_yaml's 128 levels (and within the loader's 512) is analysed; and the language server checks a standalone buffer the loader refuses as an object of the family its `schema:` line names, so `validate` reports its `yaml_parse`.
- **`opentide_tide::slugify` is removed.** Nothing in the workspace, the bindings or the editors called it, and it had drifted from the lint's rule: `opentide_workspace::lint::slugify` is the one file stem opentide derives from a name.

#### `opentide-schema`

- **`opentide-schema`'s Splunk switches are plain types** ([opentide#1140](https://github.com/opentidehq/opentide/issues/1140)). `SplunkSetup::enterprise_security` is a `bool` and `SplunkSetup::schedule_offset` an `i64` (both default to `false` and `0`), where they were `BoolOrPlaceholder` and `IntOrPlaceholder`: `deploy` never resolves a `$NAME` placeholder in either, so the model refuses one as `deploy` does. `IntOrPlaceholder` is removed; match on the plain value.
- **`opentide-schema` has no `wasm` feature.** It enabled nothing: the crate builds for `wasm32-unknown-unknown` as it is, and the `schema` workflow builds it so. Unused dependencies are gone too (`gix-fs` from `opentide-compile`, `opentide-kql` and `opentide-spl` from `opentide-lsp`, `tree-sitter` from `opentide-exabeam`, `serde` from `opentide-analysis` and `opentide-wasm`, `thiserror` from `opentide-cassette`), with no change to any API.

#### `opentide-cql`

- **`opentide_cql::check::diagnostics` is crate-private** ([opentide#1226](https://github.com/opentidehq/opentide/issues/1226)). It took a tree-sitter `Node`, and the crate no longer parses with tree-sitter. Call `opentide_cql::analyze` or `analyze_with`, which report the syntax error and then the checks.

#### `opentide-kql`

- **`opentide_kql::schema::Schema::columns` is an `Arc<Vec<Arc<Column>>>`, and `Origin`'s names are `Arc<str>`.** They were a `Vec<Column>` and `String`s: the stages of a pipeline share their columns until one changes them, and a change copies the list, not each column's strings. Code that moved the columns out, changed them in place, or matched an `Origin` name as a `String` no longer compiles.

#### `opentide-yara`

- **`opentide-yara` checks YARA-X, with no dialect** ([opentide#1225](https://github.com/opentidehq/opentide/issues/1225)). `Dialect` and `Context::dialect` are gone: build a `Context` from `profile` and `yara_x_syntax` alone. `opentide_core::codes::YARA_X_INCOMPATIBLE` is gone: nothing reports it, and `opentide explain` keeps its page as a retired code. `regexp::Check::yara_x` is `refused` (YARA-X's refusals, errors now), and `regexp::Check::yara_x_only` lists what only YARA-X takes. The tree-sitter pre-pass for libyara's forms (`syntax.rs`) is removed.

#### `opentide-core`

- **`opentide_core::node::Value::Str` and `Value::Datetime` hold a `CompactString`.** It keeps a string of up to 24 bytes inline (12 on 32-bit targets) in the space a `String` takes, so most of a document's scalars allocate nothing (#1071).
- **`opentide_core::node::Mark`'s fields are private.** A position is three `u32`s, read through `index()`, `line()` and `column()` and made with `Mark::new`, which saturates past 4 Gi: every YAML node holds two, and a `Node` is 72 bytes where it was 96 (#1071).

#### Across crates

- **tree-sitter is gone: `opentide-syntax`, the grammars and the C build** ([opentide#1231](https://github.com/opentidehq/opentide/issues/1231)). Every query language parses in Rust (ADR 0012), so the `opentide-syntax` crate (its last version is 0.11.0), `grammars/` and every `highlights/queries/<lang>/highlights.scm` (Tide's too, which `cargo xtask codegen` no longer writes) are deleted, and with them the engine's C compiler (`cc`) and its `unsafe`. `opentide_highlight::highlights_scm` and the `KQL_`, `SPL_`, `ESQL_`, `EQL_`, `KUERY_`, `LUCENE_`, `FALCO_`, `CQL_`, `YARA_`, `EXABEAM_`, `YARAL_` and `TIDE_HIGHLIGHTS_SCM` constants, `scm_captures` and `assert_scm_subset_of_spec` are removed, and the release's `highlights-vX.Y.Z.zip` has no `queries/` folder any more; the TextMate, Monaco and Helix grammars are generated from the `KEYWORDS` tables, byte for byte as before.
- **Two unused public functions are removed.** `opentide_tide::completions_for` (the names and UUIDs of a workspace's objects of one type) and `opentide_highlight::generated_artifacts_stale` (`generated_artifacts_stale_for` with the KQL language) had no caller in the workspace, the bindings or the editors.
- **Two copies of the Defender KQL masker are removed.** `opentide_connectors::defender::strip_kql_literals_and_comments` and `opentide_kql::defender_required_column_groups` (an unused copy of Defender's column check) are gone; both masked `//` before strings. Nothing in the workspace called them outside their own tests. Use `opentide_connectors::connector::kql_code` and `opentide_connectors::defender::missing_required_column_groups`.

### Added

#### `opentide`

- **`opentide`'s `analysis`, `plugins`, `python` and `stubs` features, and `cli::main_with_version`: every binding wraps the facade alone** ([opentide#836](https://github.com/opentidehq/opentide/issues/836)). `analysis` adds `opentide::analysis` (`analyze_query`, `highlight`, `legend`, `VERSION` and their types: one query checked, or a text highlighted, without a workspace); `plugins` adds `opentide::plugins` (`set_host`, `configurations`, and the connectors' traits a platform plugin implements); `python` adds `opentide::python` (`register`, `models`: the Tide models as Python classes), and `stubs` its PyO3 introspection data; `connectors::Json` names a `Row`'s values; `cli::main_with_version` runs the command line reporting the caller's version. `opentide-analysis` gains `legend()`. The Python binding (`opentide-native`) and the browser build (`opentide-wasm`) now depend on `opentide` and no other workspace crate, as `opentide-node` does, and `cargo xtask check-layers` fails a binding that depends on any other workspace crate (`may_depend_on` in `xtask/layers.toml`). `opentide-cli`, `opentide-lsp`, `opentide-connectors` and `opentide-analysis` say they are internal in their descriptions, READMEs and crate docs.
- **`opentide::Workspace::validate_with_platforms`, `opentide_workspace::state::stores_ids` and `opentide_compile::plan::enabled_with`: platform plugins in validate, deployment state and the deploy plan** ([opentide#835](https://github.com/opentidehq/opentide/issues/835)). `validate_with_platforms` runs `validate` with a `validate::PlatformConfigurations` (now re-exported with `PlatformFinding`) that checks the plugins' blocks; `validate` is unchanged. A deployment state shard may hold a platform plugin's ids: `stores_ids` accepts the four built-in platforms that keep ids and any identifier no built-in platform has, and the shard readers, `validate`'s state check and `plan::action` (a plugin's change is a `create` or an `update`) follow it. `dry_run::Request` gains `plugins`, the plugins a plan may include when the configuration enables them (`enabled_with`).
- **`opentide`'s `connectors` feature: tenant operations through the facade** ([opentide#836](https://github.com/opentidehq/opentide/issues/836)). `Workspace::tenants`, `connectors::{TenantConfig, ConnectOptions, Connection, Canceller, Capabilities}`, `Connection::{open, query, validate_query, deploy, canceller, capabilities}` (async, on tokio), `connectors::{block_on, platforms, capabilities}`, the re-exported query and deploy types of `opentide-connectors` (`QueryRequest`, `QueryOutcome`, `TimeWindow`, `LiveCheck`, `DeployRequest`, `DeployOutcome`, `Operation`, ...) and `jiff::Timestamp`, and `Error::Connector` with its codes. `opentide-connectors` gains `http_settings(platform, timeout)` (each platform's client settings) and `tenant::configured(config, platform)` (a configuration's tenants as setup tables), which the facade calls.
- **`opentide::Workspace::rules`, `objectives` and `threats`** ([opentide#837](https://github.com/opentidehq/opentide/issues/837)). Each returns its family's rows of the catalogue (`catalog::ObjectRow`), in the order the index met them: what the Python SDK's `Workspace.rules()` returns.
- **`opentide`, the facade crate: the Rust SDK** ([opentide#836](https://github.com/opentidehq/opentide/issues/836)). The only crate of the workspace with a stability promise (ADR 0005): `Workspace` (`open`, `from_files`, `root`, `validate`, `lint`, `info`, `catalog`, `coverage`, `deploy_plan`), `Options`, `ValidateOptions`, `LintOptions`, `DeployPlanOptions`, `Strategy`, `DeployPlan`, `Document` (a JSON document with its key order), `Error` (`#[non_exhaustive]`, `Error::code`), and curated re-exports in `opentide::{models, validate, lint, catalog}`. Features `schema`, `workspace` and `compile` (default), `queries`, `cli` (`cli::main`, `cli::exit`, `cli::run_json` and the `opentide` binary) and `lsp` (`lsp::run_stdio`, `lsp::serve`, `lsp::MessageSession`). `missing_docs` holds, the examples `validate`, `catalog` and `deploy_plan` run with the tests, and CI's `facade` job runs every feature, rustdoc as docs.rs builds it and `cargo semver-checks`. `publish = false` until the crates it wraps are published.

#### `opentide-cli`

- **`opentide-cli` builds for `wasm32-wasip1`** (ADR 0007's amendment). A `terminal` feature (default) holds the terminal UI and the `setup` wizard's prompts; without it `tui` refuses with `usage_tui_needs_tty` and a wizard's question stops with a reason. `threads::run_apart` runs work on a thread natively and inline on WASI; `serve::Server::read_inline` and `Server::pump` read the client's input on the serving loop where there are no threads. On WASI the command line takes its working directory from `PWD` and its terminal's width from `OPENTIDE_TERMINAL_WIDTH`. `opentide-workspace`'s `Watcher::run` polls on WebAssembly, where `notify` is not built. `scripts/engine/build-wasm.sh cli` builds `opentide.wasm` and holds its compressed size to 15 MiB; `cargo xtask golden check --runner wasi` runs the goldens through it. `opentide_compile::git::checkout` reads a checkout's top level, origin's default branch and the current branch with gix (`doctor` on WASI). The workspace patches `memmap2` and `filetime` with WASI backends (`vendor/`, `[patch.crates-io]`): gix reads objects, packs and the index through them, and their upstream WASI paths refuse or panic; native builds are upstream's code.

#### `opentide-connectors`

- **A deploy that finds the rule already there writes nothing, and says so** ([opentide#1711](https://github.com/opentidehq/opentide/issues/1711)). Elastic's and Splunk's `Deployer::deploy` compare what they would write with the lookup they already make, and write nothing when the tenant holds it: the outcome carries the event `connector::RULE_UNCHANGED` (`rule_unchanged`), which `DeployOutcome::unchanged()` reads. `opentide_connectors::elastic::holds(remote, compiled)` is Elastic's comparison (the replace a deploy would send against Kibana's rule), and `splunk::SavedSearch::holds(settings)` Splunk's (each setting an update sends, against the saved search's `content`, Splunk's `1`/`0` as booleans); `Splunk::apply_saved_search` answers `Some(false)` when it wrote nothing. `opentide_compile::splunk::rule_minute_and_hour(uuid)` is the minute and hour a drawn (`random`) Splunk schedule runs at, from a hash of the rule's whole UUID, and `splunk::Clock::for_rule(uuid, now)` the clock a deploy compiles with; `splunk::compile` without a clock (a dry run) writes a drawn schedule with the rule's own minute and hour, and only a `current` one with `<send-time:…>` placeholders.
- **`Deployer::open`: a tenant made ready before its first rule, and counts of what reached it** ([opentide#1701](https://github.com/opentidehq/opentide/issues/1701)). `opentide_connectors::connector::Deployer::open` resolves a tenant's credentials and setup and signs in where the platform has a token of its own to get (Sentinel, Defender for Endpoint, Exabeam, Google SecOps), once, before `deploy`; a failure there is `DeployScope::Tenant`. Its default does nothing, so a `Deployer` of your own keeps working; `connector::opening(future)` adapts a future that fails with a `ConnectorError` into one whose every failure is the tenant's. `HttpClient::requests_sent` counts the requests that left (all but a refused connection or certificate), and `HttpClient::writes_taken` the writes the tenant may have taken (sent, and not answered with a `4xx`: a timeout, a dropped connection and a `5xx` count), both shared by the client's clones. `Request::is_read_only`, `Request::set_read_only` and `RequestBuilder::read_only` mark a `POST` that changes nothing (a sign-in, a query check), which `writes_taken` leaves out. `opentide deploy` reads them to tell a tenant that failed before any rule from one that failed on a rule.
- **Elastic has a `Deployer`** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `opentide_connectors::elastic::Elastic::deployer()` is `Some`: a `DeployRequest`'s body is `{"payload", "block"}` (the Kibana rule and the rule's `elastic` block), checked against Elasticsearch with the tenant's `index` as the fallback source, then written as `deploy_rule` writes it; a bare Kibana rule skips the checks with the unraised warning `elastic::CHECKS_SKIPPED`. A Kibana rule whose `rule_id` is not the request's fails before anything is sent. Failures carry their event as the code (`elastic::FAILURE_EVENTS`), the checks' findings are `elastic::CHECK_WARNING`s, and the events are `elastic_rule_created`, `_updated`, `_recreated` and `_deleted`, each with its `rule_id`. `opentide deploy` deploys Elastic rules through it.
- **A plan and `info` look credentials up in the caller's environment; an `Environment` never prints a value** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). The facade's `DeployPlanOptions::environment(vars)` and `Workspace::info_in(vars)` say which tenant variables are unset in `vars`, as `ConnectOptions::environment` names the one a connection reads; without them, the process's. `opentide_connectors::Environment`'s `Debug` names the variables only. `plugin::with_plugins` takes the environment its built-in connectors read (see Upgrade).
- **`opentide_connectors::builtin_with(&Environment)`: the built-in connectors reading a given environment** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). Google SecOps reads its Application Default Credentials (`GOOGLE_APPLICATION_CREDENTIALS`, gcloud's well-known file, the metadata server) from it; `builtin()` is `builtin_with(&Environment::process())`. The facade's `Connection::open` builds its registry with `ConnectOptions::environment`, where Google SecOps read the process's environment whatever the options said.
- **A deploy that failed more than once keeps every failure** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `DeployError::more` (built with `.with_more(Vec<DeployFailure>)`) lists the rule's failures after the first, in order (`opentide deploy` logs each of a Google SecOps rule's); `DeployRequest::refused_recreate` keeps them, and the facade's `DeployFailed::more_failures` carries them. Empty for most failures; Google SecOps fills it.
- **A failed deploy keeps what it did before failing** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `DeployError::partial` (built with `.with_partial(DeployOutcome)`) holds what a deploy did before it failed, when the caller must keep it: its `remote_id` is an id the tenant gave the rule, which deployment state should record (a Sysdig rule created, then refused its runtime policies), with the warnings and events raised first; record the id yourself. `DeployRequest::refused_recreate` keeps it, and the facade's `DeployFailed::partial` carries it. Sysdig, Exabeam, Bitdefender, Graylog and Google SecOps fill it, and `opentide deploy` reads it; the other platforms do as their deploy moves onto their `Deployer`. `DeployOutcome` is now `Eq`.
- **A deploy request carries its clock and its recreate refusal; an outcome its events; a warning whether it is raised** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `DeployRequest::at(now)` fixes the time a platform stamps on what it writes (Carbon Black Cloud's report `timestamp`; `time()` reads it, now by default). `DeployRequest::refusing_recreate(DeployFailure)` makes Sysdig, Bitdefender, Graylog, Exabeam and Google SecOps fail a rule the tenant lost with that failure, its code kept, instead of creating it again (Sysdig's, Exabeam's, Graylog's and Google SecOps's failure keeps their `*_recreated` warning in `DeployError::partial`). `DeployOutcome::events` (`DeployEvent`: a name and its fields, in order) says what the deploy did, as `opentide deploy` logs it at info level; Bitdefender's, Sysdig's, Exabeam's, Graylog's (`graylog_definition_created`, `_updated`, `_deleted`, with the `definition_id`) and Google SecOps's `Deployer`s fill it; the other built-in ones leave it empty for now. `DeployWarning::raised` says whether the warning raises the run's warnings (`unraised()`); Splunk's `splunk_alert_deleted` does not. `deploying_for(request, ..)` is `deploying` keeping the request's refusal.
- **`DeployRequest::new`, `DeployRequest::delete` and `DeployRequest::with_policies`** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). Build a request with `DeployRequest::new(rule_id, operation, body)`, a deletion, which takes no body, with `DeployRequest::delete(rule_id)`, and a Sysdig rule's own runtime policies with `.with_policies(Some(..))`.

#### `opentide-workspace`

- **The language server reports lint's `filename_mismatch` and `metadata_recommended`** ([opentide#926](https://github.com/opentidehq/opentide/issues/926)). Open objects, and closed ones for a client that pulls, get them as `opentide lint` reports them with the root's `lint.toml`; `filename_mismatch`'s suggestion is the file name, which the rename quick fix uses. `opentide_workspace::Workspace::editor_lint` runs them over the workspace's own parse, and `cargo xtask lsp parity` compares them too.

#### `opentide-analysis`

- **`opentide_analysis::Datasets`: a run's declared datasets as a value** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `Datasets::of_workspace(visibility_toml)` reads a workspace's declarations (the host's, from `set_default_catalog`, when it has no file); `Datasets::scope(run)` and `enter()` (a `DatasetsScope` guard) make them the ones every check on the calling thread uses, whatever is installed, and put the thread's own back after. A check that spreads over a thread pool enters them in each job. Built on the new `opentide_core::datasets::scope_shared`, `scope_thread` with an `Arc` already made.
- **`opentide_analysis::save_visibility` and `standalone_datasets`.** `save_visibility` returns a `RestoreVisibility` guard that installs the workspace's declared datasets in use before when it drops, so a run leaves the process as it found it. `standalone_datasets` scopes the calling thread to the host's datasets, ignoring a workspace's, with no lock; it is built on `opentide_core::datasets::scope_thread` (`ThreadScope`), which `datasets::current` honours.

#### `opentide-compile`

- **`opentide_compile::preview::elastic_request`: the Elastic deploy body** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `elastic_request(rule, payload)` builds `{"payload": <the Kibana rule>, "block": <the rule's elastic block, as `config_dump` writes it>}`, the body `opentide deploy` sends and the Elastic `Deployer` takes; `preview::preview_on` (the dry run's `api_request`) returns it for an Elastic rule that compiles, where it returned the Kibana rule alone, compiled for the first of the run's tenants with that tenant's modifiers and setup, and names the `tenant`, as it does for Graylog and Exabeam; `preview::preview` compiles it without a tenant. New `modifiers::of_platform` and `modifiers::rule_for_tenant` give a rule as a deploy to one tenant sends it.
- **`google_secops::compile_deployment`: what a Google SecOps deploy reads** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `opentide_compile::google_secops::compile_deployment(cx, rule)` is the plan payload: the `rules.create` text with the rule's `name`, its `sections` (`key`, `label_line`, `lines`, `dropped`), the `run_state` of its status strategy (`mask`, `body`) and its `run_frequency`; the dry run's `api_request` (`preview::preview`, `compile_tenant`) is it. The Google SecOps `Deployer` reads each, falling back to RELEASE's run state for a body with the text alone, where it ran every rule under RELEASE; a `Operation::Disable` always disables, and a `run_state` it cannot read fails the tenant's setup.
- **`opentide_compile::bitdefender::YARA_RULE_LIMIT`, `YARA_RULE_LIMIT_CODE`, `is_yara` and `yara_rule_limit`** ([opentide#1252](https://github.com/opentidehq/opentide/issues/1252)). GravityZone's maximum of 50 YARA rules per company, the code `bitdefender_yara_rule_limit`, whether a rule's block deploys a YARA rule, and the message for a deploy that would pass the limit (recorded and created YARA rules). `deploy` refuses a tenant's YARA creates with it before anything is sent.

#### `opentide-tide`

- **`opentide_tide::platform_field_language`: the language of a block field, by platform** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `platform_field_language(PlatformId, field)` gives the query language a field of a built-in platform's block holds when its path alone says it (a `query`, Splunk's `search`, Sysdig's `condition`, a YARA `signature`, a Google SecOps section, an Exabeam sequence's `query`). A key that is no built-in platform holds no query.
- **The Exabeam block's sequence filters and `system: exabeam` hunts are queries** (exabeam-1.0). `opentide_tide::extract_injections` returns each `configurations.exabeam.sequences.<n>.query` as an Exabeam Query Language injection on the `exabeam` platform, and `language_for_field_path` names that path; `hunt_query_language("exabeam", _)` is `LanguageId::Exabeam`. `analyze_queries` checks a sequence filter under `opentide_exabeam::Context::RULE` and a hunt under `Context::SEARCH`, so the server reports and highlights both.
- **YARA in HarfangLab's `yara` block, and `InjectedQuery::parts`** ([opentide#790](https://github.com/opentidehq/opentide/issues/790)). `opentide_tide::extract_injections` assembles HarfangLab's decomposed form (`yara.imports`, `strings` and `condition`) into the one rule deploy writes, the generated `import` lines, rule header and meta marked as `InjectionPart { synthetic: true }`, and maps each body back to its scalar; `configurations.{harfanglab,bitdefender}.yara.signature` is YARA under the platform's profile. A finding lands in the field that wrote it (`field_path` `configurations.harfanglab.yara.strings`, `condition` or `imports.<n>`), definition, references and rename (`opentide_analysis::{definition, references, rename}`) work across `strings` and `condition`, and generated text gets no token. `InjectedQuery` has a new field `parts` (empty for a query read from one scalar) and the methods `part_at`, `is_synthetic` and `host_spans`. `opentide_tide::block_diagnostics` reports `harfanglab_yara_section_header`, `harfanglab_yara_import` and `harfanglab_yara_rule_name`. The YAML a loader gives deploy is read with `opentide_core::node`, not `serde_yaml`.
- **`opentide_tide::index_value`** ([opentide#926](https://github.com/opentidehq/opentide/issues/926)) indexes an object a host has already parsed. The server's index (hover, completion, references, `opentide/catalog`, `opentide/catalogChanged`) reads the parse `opentide-workspace` made of each file instead of a second serde_yaml parse.

#### `opentide-schema`

- **`opentide_schema::platforms::PlatformId`**. An enum of the thirteen built-in platforms, in `PLATFORMS`' order: `ALL`, `spec()` (its row), `as_str()` (the identifier), `parse(id)` (`None` for a plugin's identifier or any other text) and `Display`. A row of `PLATFORMS` moved or added without the enum following fails the build. `deploy` chooses each platform's path by an exhaustive match on it, so a new built-in platform must be given one; its inner matches and other code still have fallbacks. `opentide_cli::tree::Platform`, the `--platform` choice, is now a struct wrapping it (`Platform(PlatformId)`) instead of an enum of its own.
- **`opentide_schema::objects::platform::harfanglab::yara`: harfanglab-1.0 1.2 and 1.3** ([opentide#899](https://github.com/opentidehq/opentide/issues/899)). `HarfangLabYara` takes `signature` (a whole YARA text) or the decomposed `meta`, `strings`, `condition` and `imports`, and the named check `harfanglab_rule_shape` (`block_codes`) reports `harfanglab_rule_kind`, `harfanglab_yara_form`, `_section_header`, `_import`, `yara_include`, `yara_empty_signature` and `yara_duplicate_rule`; `DetectionRule` reports `harfanglab_yara_rule_name`. The module also has the texts deploy sends (`deployed_signature`, `derived_rule_name`, `decomposed_context`), the lint advisories (`advisories`, `decomposed_advisory`) and `signature_is_aliased`. `#[derive(FromNode)]` takes a struct-level `after = "path"`, a `mode="after"` model validator run once the fields validated.
- **`opentide_schema::node::load_keeping_repeated_keys`** ([opentide#928](https://github.com/opentidehq/opentide/issues/928)). It and `load_bytes_keeping_repeated_keys` read a document as `load` does but keep every entry of a mapping that repeats a key, in the order written, for a tool that edits values over their spans (`migrate vocab-scope`); `load` still refuses a repeated key.

#### `opentide-highlight`

- **`opentide_highlight::HighlightSpec::shared`: the compiled-in spec, borrowed.** `load` still returns a copy; the language crates now borrow it for each analysis.

#### `opentide-yara`

- **`opentide_yara::analyze_document`: the analysis and the outline of a `.yar` file from one parse** ([#1571](https://github.com/opentidehq/opentide/issues/1571)). It returns `analyze`'s result and `editor::symbols`, which each parsed the file; `opentide_analysis::analyze` uses it.
- **`opentide_yara::WARNING_CODES` and `always_warning`: the YARA codes the engine only ever reports as warnings** ([opentide#1015](https://github.com/opentidehq/opentide/pull/1015)). `harfanglab_yara_context`, `yara_entrypoint_deprecated`, `yara_meta_missing`, `yara_module_unconfirmed`, `yara_slow_pattern` and `yara_suspicious_expression` are warnings in every dialect and profile, and a debug build asserts it on every analysis. `opentide explain` reads them to describe those codes as warnings that `opentide validate` does not fail on.

#### `opentide-core`

- **`opentide_core::suggest::bag_distance`: a lower bound of the edit distance, cheap to measure.** The characters one string has that the other lacks, counting repeats; `suggest::Candidates` uses it to skip candidates before measuring their distance.
- **`opentide_core::with_line_index`** ([opentide#1231](https://github.com/opentidehq/opentide/issues/1231)). `with_line_index(source, run)` installs the line table of `source` while `run` runs: `span_to_range` and `offset_to_position` on that very text (the same address and length) then search it instead of scanning from the start, and the table that was installed before is put back afterwards, even on a panic. An engine wraps the analysis of a query in it so that converting many findings stays linear. `LineIndex` is unchanged.
- **`opentide_core::suggest`: one "did you mean" rule for the engine** ([#812](https://github.com/opentidehq/opentide/issues/812)). The same word without case, whitespace, `-` or `_` wins outright; otherwise the candidate with the fewest edits (strsim's optimal string alignment distance: a transposition is one edit), within a third of the value's length and of the words that hold the part that differs, so two edits side by side or two characters cut from a long name are found (`SecurityEve` → `SecurityEvent`) while a phrase that shares words with a choice is not a typo of it (`Big incident` is not `Minor incident`). It uses an edit distance rather than a port of Python's `difflib`: an edit distance suggests what a typo meant, where a ratio of shared letters also suggests unrelated words.
- **`opentide_core::falco` and `opentide_core::duration`: Falco's terms and the Elastic duration grammar, written once** ([#810](https://github.com/opentidehq/opentide/issues/810)). Falco's operators, modifiers, priorities and keywords, the macro and list name rule, `resolve_list`, and the list expansion `sysdig_list_in_value` is judged on, and the Elastic `d`/`h`/`m`/`s` and ISO 8601 duration grammar, are shared by `opentide-tide` (the language server's Sysdig findings and `eql_maxspan_*` advisories) and `opentide-schema` (the model `opentide validate` checks), so the editor and the CLI judge a block by the same rules. `duration_millis` keeps its signature and results.

#### Across crates

- **`opentide_compile::harfanglab::{Kind, request_body}` and `opentide_connectors::harfanglab::REQUEST_INVALID`** ([opentidehq/specifications#95](https://github.com/opentidehq/specifications/pull/95)). `Kind::of(rule)` is a rule's kind from its block; `request_body` builds the HarfangLab deploy body. `opentide_schema::configuration::models::REMOVED_HARFANGLAB_KEYS` holds the removed setup keys and their messages.
- **`opentide_analysis::enter_catalog` and `opentide_highlight::scope_tide_fields`: a workspace catalog for one thread** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `enter_catalog(&catalog)` checks a catalog as `install_catalog` does and makes its Tide fields and declared datasets the ones the calling thread uses until the returned `CatalogScope` drops, leaving the process's as they are; `scope_tide_fields(json)` (a `TideFieldsScope`) does it for the field catalog alone, `None` meaning the host's or the bundled one. `tide_catalog_is_workspace` counts a thread's scoped catalog.
- **Bitdefender GravityZone blocks: completion and hover from the criteria catalogue, and `validate`'s YARA and advisory findings** ([opentide#790](https://github.com/opentidehq/opentide/issues/790)). In `configurations.bitdefender`, the editor completes and hovers `detection.target`, each target's criteria fields, the relations `is`, `contains` and `any`, enumerated values and the automatic actions the block's kind and target allow, from `data/catalogs/bitdefender/criteria.toml` through `opentide_schema::objects::platform::bitdefender`, so it offers what `validate` accepts (`checks::action_allowed`). `opentide_workspace::validate` reports `yara_empty_signature` on a signature with no text, `yara_signature_alias` on a `yara.signature` that is a YAML alias (`checks::signature_aliases`), and the warnings `bitdefender_registry_full_hive`, `bitdefender_contains_no_wildcard` and `bitdefender_severity_collapsed`, which `opentide_schema::objects::platform::block_advisories` now returns; the language server reports them as `validate` does.
- **`opentide_workspace::validate::CompileCheck` and `opentide_compile::validate::Compilers`: `validate`'s compile check** ([opentide#817](https://github.com/opentidehq/opentide/issues/817)). `Options::compile_check` takes the platforms' offline compilers, which sit above `opentide-workspace`; with them the `schema` check compiles each rule a deploy would compile once nothing else failed and reports `compile_missing_field`, `compile_invalid_value`, `compile_empty_block`, `compile_invalid_rule` or `compile_failed` at the key at fault, as `opentide validate` does. `opentide::Workspace::validate` passes them with the `compile` feature.
- **`opentide-node`: the napi-rs binding of the facade, compiled into the npm package `@opentide/opentide`** ([opentide#838](https://github.com/opentidehq/opentide/issues/838)). It exports `Workspace` (`open`, `fromFiles`, `root`, `validate`, `lint`, `info`, `catalog`, `coverage`, `deployPlan`), `runJson(argv)`, `main(argv)` and `VERSION`; `open`, `deployPlan`, `runJson` and `main` return promises, their work run on the binding's runtime off Node's event loop, and every exported function is `#[napi(catch_unwind)]`, so a panic throws instead of aborting Node ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). It comes with TypeScript declarations napi-derive generates (`bindings/node/index.d.ts`, checked against each build in CI). The crate is not published; it copies the workspace's lints with `unsafe_code = "deny"`, for napi-derive's registration, and writes no `unsafe`. `cargo xtask golden check --runner node` runs the golden cases through the package's `opentide` bin.
- **`LineStarts` and `opentide_tide::is_placeholder_query`** ([opentide#820](https://github.com/opentidehq/opentide/issues/820)). `opentide_analysis::LineStarts` converts the engine's LSP ranges to the CLI's 1-based code-point positions for every host, the Python binding included, and `is_placeholder_query`, now public, tells the stand-in query `opentide new` writes from a real one.
- **Each release carries CycloneDX SBOMs** ([#843](https://github.com/opentidehq/opentide/issues/843)). `opentide-lsp.cdx.json` (the binaries and the WASI build), `opentide-wasm.cdx.json` (the browser build, with the wasi-libc it links), `opentide-lsp-client.cdx.json` and `opentide-lsp-worker.cdx.json` (the npm packages) are release assets, listed in `SHA256SUMS` and checked against the CycloneDX 1.5 schema before they ship. The other assets keep their names.

### Changed

#### `opentide`

- **The `opentide` crate's `queries` feature no longer builds the command line** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). The queries checks of `validate` and `lint` (`EngineQueries`, `EngineLintQueries`, `Profiles`, `ENGINE`) moved from `opentide-cli` to `opentide_analysis::queries`, behind `opentide-analysis`'s new `queries` feature, so `opentide` with `queries` depends on `opentide-analysis` and `opentide-workspace` and not on `opentide-cli`; `cli` still builds the command line. `opentide_cli::queries` re-exports the module, so its paths still resolve.
- **`opentide`'s `queries` and `plugins` features no longer build the terminal UI.** They brought the command line's `terminal` feature (ratatui, crossterm, the `setup` wizard's prompts) along, which a host that only checks queries or runs platform plugins never uses. Only the `cli` feature enables it, so the `opentide` binary and the bindings are unchanged. A crate that depends on `opentide-cli` directly keeps its default features ([#1180](https://github.com/opentidehq/opentide/issues/1180)).

#### `opentide-lsp`

- **The language server reports what `opentide validate` reports** ([opentide#821](https://github.com/opentidehq/opentide/issues/821)). `opentide-lsp` loads each root with `opentide-workspace`, keeps it current through its invalidation API (an edit, a watched file, `opentide/didChangeWorkspace`), and publishes `validate`'s findings with UTF-16 ranges; `opentide-tide`'s object checks (schema, vocabularies, UUIDs, references, chaining, deprecated fields, file names, metadata) are gone, and with them `filename_slug`, `filename_pattern`, `missing_author`, `missing_organisation` and `recommended_field_missing` from `codes::ALL`, the `lint.toml` settings (`install_lint`, `LintSettings`) and the deprecations overlay. Configuration buffers are checked natively with `opentide-schema` in every host, the bare binary and WebAssembly included: `set_configuration_checker` and `ConfigRequest` are gone, `place_configuration_issues` places a host's findings, and `configurationChecks` is always `true`. `opentide-lsp` and `opentide-wasm` are `publish = false` while `opentide-workspace` and `opentide-schema` are; their binaries and builds still ship as release assets. On start-up the server loads a folder's workspace on a thread of its own as soon as the folder is known, and indexes the object files for hover, completion and the catalog in parallel on the first request that reads them rather than before the first diagnostics: an Elastic rule's first diagnostics index only the objects its advisories read (the objective `detection_model` names and its threats). `opentide-workspace`'s `validate` with a `--file` selection resolves each object folder once instead of every object's path, and `validate::objects::warm_up` parses the vocabularies an object revision's fields name ahead of the first check. A Tide document outside every root and `objects/` folder (an `untitled:` buffer, an `opentide/analyze` text, `opentide-lsp analyze` on a file no workspace holds) is validated as a file of its family's folder in the virtual root, with what the host supplied; every path the server hands the workspace (a root, a buffer, a watched file) is resolved as the workspace resolves its own, so a folder named through a symbolic link, macOS's `/var` or a Windows short name keeps its buffers checked.

#### `opentide-connectors`

- **A Splunk or HarfangLab `401` is the tenant's failure** ([opentide#1701](https://github.com/opentidehq/opentide/issues/1701)). `opentide_connectors::splunk::Splunk`'s and `opentide_connectors::harfanglab::HarfangLab`'s `Deployer::deploy` answer a `401` with `ConnectorError::Authentication`, so `DeployScope::Tenant` (`scope: tenant` in the SDKs' `deploy`), where it was `ConnectorError::Refused` and the rule's. A token the tenant refuses refuses every rule: stop sending that tenant's rules on it. A `403` and any other refusal stay the rule's.
- **Google SecOps's `Deployer` keeps every failure with its code, scopes tenant failures, and `opentide deploy` sends Google SecOps through it** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). A rule's failures are a `DeployError` with each `RuleFailure`'s code, the first in `failure` and the rest in `more`, or the request's recreate refusal; `partial` keeps the id of a rule created before its run state was refused, the warnings and the `google_secops::RULE_CREATED` event. Every error of `deploy_rule` fails the tenant, with Google SecOps's code when it names one (`google_secops_tenant_unauthorized`, `_credentials_missing`), else the connector error's. `deploy::RuleFailure::code` and the code of `RuleDeploy::recreate_refusal` are now `&'static str` (see Upgrade). The command line builds each rule's request from `compile_deployment`, keeps its per-tenant credential check and deploys through the `Deployer`; what it sends, logs and records is unchanged, but for a `deletion` given as `$VARIABLE`, now resolved.
- **Bitdefender's `Deployer` keeps each failure's code and `detail`, scopes tenant failures, and `opentide deploy` sends Bitdefender through it** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). A rule's failure is a `DeployError` with the `bitdefender::Failure`'s code and `detail`, or the request's recreate refusal, with the warnings before it in `partial`; a tenant's (`bitdefender::TENANT_UNAUTHORIZED`, `INCIDENTS_API_UNAVAILABLE`, `TENANT_UNREACHABLE`) fails the tenant with that code. What was done is the outcome's event (`bitdefender::RULE_CREATED`, `RULE_DELETED`), and a create retried an unraised warning rather than an event. A delete takes an empty body; a body that wraps its params with `"actions_unsupported": true` raises `bitdefender_actions_unsupported`. The command line deploys each rule through it; what it sends, logs and records is unchanged.
- **Exabeam's `Deployer` keeps each failure's code and fields, scopes tenant failures, and `opentide deploy` sends Exabeam through it** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). A rule's failure is a `DeployError` with the `exabeam::Event`'s code and fields, or the request's recreate refusal with the `exabeam_rule_recreated` warning in `partial`; a `TenantFailure` fails the tenant with its own code (`exabeam::UNAUTHORIZED`, `FEATURE_UNAVAILABLE`, `UNREACHABLE`) and keeps the connector error that interrupts carry. What was done is the outcome's event. A delete takes an empty body, and a recreate refusal with an empty message is ignored, as `DeployRequest::refused_recreate` documents. `exabeam::Event::code` and the code of `RuleDeploy::recreate_refusal` are now `&'static str` (see Upgrade). The command line deploys each rule through it; what it sends, logs and records is unchanged.
- **Sysdig's `Deployer` keeps what a failed deploy did, scopes each failure, and `opentide deploy` sends Sysdig through it** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). A rule Sysdig refuses fails with `sysdig::REQUEST_FAILED` (`sysdig_request_failed`) and Sysdig's status, or the request's recreate refusal, with `DeployError::partial` holding the id of a rule created before the failure, the warnings raised (`sysdig_rule_recreated` before a refused recreate) and the `sysdig::RULE_CREATED` event; every error of `deploy_rule` (refused credentials, an unreachable tenant) fails the tenant, where a refused token was one rule's `tenant_refused`. The command line deploys each rule through it; what it sends, logs and records is unchanged.
- **SentinelOne's `Deployer` keeps each kind of the console's refusal, and `opentide deploy` sends SentinelOne through it** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `SentinelOneError::into_deploy` (new) gives each kind its code, scope and status (`sentinel_one_rule_invalid` 400, `sentinel_one_unauthorized` 401 the tenant's, `sentinel_one_rule_not_found` 404, `sentinel_one_request_failed`, `tenant_answer_invalid`, `deployment_id_invalid`), the console's answer as `detail`; the `Deployer` returned all of them as one rule's `Answer`. The command line deploys each rule through it and logs its `received_code_400_invalid_user_input_received`, `received_code_401_unauthorized_access` and `fatal_error` events from those codes, unchanged.
- **Defender for Endpoint's `Deployer` keeps Graph's refusal and Entra ID's, and `opentide deploy` sends Defender through it** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). The `Deployer` maps its errors as the command line does (`DefenderError::into_connector`): a refused rule call is `Refused` with Graph's answer as its detail (a rule's failure), a token Entra ID did not issue is `Authentication` (the tenant's), where both were one rule's `Answer`. The command line signs in once per tenant, as before, and deploys each rule through that `Defender`'s `Deployer`; its `fatal_error` events, wording, partial-deployment warning and recorded ids are unchanged.
- **`opentide deploy` sends CrowdStrike through its `Deployer`, and `Crowdstrike::sign_in` signs in before the first rule** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). The command line signs in to each tenant once, through a `Crowdstrike` of the tenant's own (`sign_in`, new: a tenant that refuses the credentials fails before any rule is sent), then deploys each rule through that platform's `Deployer`: the stored id addresses an update (the one-rule list) or a delete. What it sends and prints is unchanged.
- **Carbon Black Cloud's `Deployer` says when a retirement deletes the report, and `opentide deploy` sends Carbon Black through it** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). A report the retirement deletes comes back as an unraised `DeployWarning`: `report_deleted_with_rule` when the report was the rule's own, `report_auto_deleted` when the rule's IOC was its last, each naming the report, as `opentide deploy` logs them. The report is stamped with the request's time (`DeployRequest::at`). The command line builds the report's fields as the body and sends it through the `Deployer`; what it sends and prints is unchanged.
- **Splunk's `Deployer` warns when it deletes a saved search** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). A delete through `opentide_connectors::splunk::Splunk`'s `Deployer::deploy` looks the saved search up and deletes it when the tenant has it, returning the warning `splunk_alert_deleted` (its message the search's name) in `DeployOutcome::warnings`; one already gone is no request beyond the lookup and no warning, as before. `opentide deploy` now deploys to Splunk through `Deployer`, as the SDKs do: the same requests, and the same `splunk_alert_deleted` log line.
- **`opentide_connectors::transport::BuildError` shows its whole text** ([opentide#1180](https://github.com/opentidehq/opentide/issues/1180)). Its `Display` was reqwest's bare `builder error`; it is now `builder error: <reason>` (for example `builder error: relative URL without a base`), as `describe()` already gave. `RequestBuilder` parses with `url` and `http` on every target and refuses a URL with no host (`mailto:`, `file:`, `data:`) as before.

#### `opentide-cql`

- **`opentide-cql` parses CQL in Rust** ([opentide#1226](https://github.com/opentidehq/opentide/issues/1226), ADR 0012). A logos lexer and a hand-written parser on `opentide-parse` build a lossless rowan tree. `analyze`, `hover`, `completions`, `signature_help` and the highlight tokens read it.
  - On valid input every surface is the same: diagnostics as a hunt and as a correlation rule, highlight tokens, hover, completions and signature help.
  - On broken input `cql_parse_error` says what was expected (``near `|`: expected a filter``) or what is never closed (a string, a regular expression, a block comment), its range is the token that does not fit (empty where a `missing …` closer was due), and a check finding inside the broken construct is not reported.
  - Nesting past 1,000 parser levels (a parenthesis, call, subquery, `case` or `match` each; `join({` is two) is one `cql_parse_error`, where tree-sitter took 10,000; deep queries are checked and highlighted in linear time.

#### `opentide-eql`

- **`eql_parse_error` names operators by class** ([opentide#1509](https://github.com/opentidehq/opentide/pull/1509)). `opentide_eql::analyze`'s syntax error listed up to 27 expected tokens; it says ``a comparison operator such as `==` ``, ``an arithmetic operator such as `+` ``, ``a match operator such as `in` ``, and `an expression` where every first token of one could come. Broken input only.
- **`opentide-eql` parses with a hand-written parser on `opentide-parse`** ([opentide#1224](https://github.com/opentidehq/opentide/issues/1224)). `analyze`, `ecs_diagnostics`, `sequences`, `hover`, `completions` and `signature_help` give the same results on valid EQL. On broken EQL, the `eql_parse_error` range is the token the parser stopped at, and the message names what it expected (``EQL syntax error near `wehre`; expected `where` ``); an unclosed `/*`, string or quoted name is named. Nesting past 1,024 levels is one error where tree-sitter went on. A 3,000-term arithmetic run no longer overflows a 1 MB stack in `analyze`, and typing its operands is linear. The crate no longer depends on `tree-sitter` or `opentide-syntax`; the grammar in `grammars/tree-sitter-opentide-eql` and the highlight query stay until every language has moved.

#### `opentide-exabeam`

- **`opentide-exabeam` no longer depends on tree-sitter** ([opentide#1223](https://github.com/opentidehq/opentide/issues/1223)). `highlight` and `analyze_with`'s tokens read the crate's own parser (on `opentide-parse`), which gives the same spans as `highlights.scm` on every query the grammar parsed without an error. Diagnostics still come from `check` and are unchanged.

#### `opentide-falco`

- **`opentide-falco` no longer depends on tree-sitter** ([opentide#1223](https://github.com/opentidehq/opentide/issues/1223)). `analyze_with`'s highlight tokens, `fields` and `hover` read the crate's own parser (on `opentide-parse`), which gave the same spans and fields as the grammar on every valid condition the differential test compared, and the same hover targets at the offsets it sampled; on a condition with a syntax error, highlight, `fields` and `hover` can differ. Diagnostics still come from the libsinsp port and are unchanged.

#### `opentide-yara`

- **The YARA module catalogue is generated from YARA-X's reflection of its default modules** ([opentide#1225](https://github.com/opentidehq/opentide/issues/1225)). `cargo xtask codegen` writes `data/catalogs/yara/modules.toml` from `data/catalogs/yara/yara-x-modules.json` less the excluded `vt`; `--check` compares. `scripts/engine/sync_yara_modules.py` and libyara as an input are gone. `opentide_yara::catalog::Member` and `Overload` lose `libyara`, `yara_x`, `yara_x_kind` and `yara_x_ret` (the kind and return type are YARA-X's), `Catalog::has_libyara_declarations` is gone, and `Catalog::unsupported` gives why a refused module is refused. `known_modules` comes from the catalogue, not `language.toml`. `opentide_schema`'s HarfangLab `YARA_MODULES` follows.
- **A YARA buffer is parsed once for highlighting, folding and diagnostics** ([opentide#1225](https://github.com/opentidehq/opentide/issues/1225)). `opentide-yara` keeps the last concrete syntax tree it built on each thread and reuses it while the text is the same, so semantic tokens, folding ranges and the checks' parenthesis pairs of one version of a document share a parse.
- **YARA is YARA-X 1.x** ([opentide#1225](https://github.com/opentidehq/opentide/issues/1225)). What YARA-X refuses is an error with the code of the problem (`yara_regexp`, `yara_type`, `yara_hex_string`, `yara_number_out_of_range`, `yara_parse_error`, `yara_rule_identifier_conflict`, `yara_undefined_identifier`), where libyara's dialect warned `yara_x_incompatible`; libyara-only refusals (128-character identifiers, 2^31 jump bounds, a shadowed loop variable, `0%`, constant division by zero, floats in an enumeration, the jump limits inside a hex alternative) are gone; a regexp nested past 250 levels is `yara_regexp`, and the regexp parser stops there instead of recursing on. `editor::completions`, `signature_help` and `hover` follow YARA-X's module members and return types, and constant folding is memoised per node (a 4 KB nested condition took 1.6 s). YARA-X's readers (`int64`, `uint64`, `float32`, `float64` and their `be` forms), `(?` regexp groups, an empty first regexp alternative and two `base64` alphabets are new `yara_x_only_syntax` constructs. `conformance.rs` and `scripts/engine/oracles/yara/oracle.py` hold the engine to YARA-X's verdicts alone.

#### `opentide-dataset`

- **The embedded datasets are compressed at build time and decoded on first use** ([#1743](https://github.com/opentidehq/opentide/issues/1743)). `opentide-dataset` holds the container (one zstd frame per dataset, level 19, no XOR and no packer), the pure-Rust `ruzstd` decoder and the encoder a `build.rs` uses (libzstd, a host build dependency only), so every crate that embedded a catalog or vocabulary as plain text now embeds a blob, and `wasm32-unknown-unknown` and `wasm32-wasip1` still build with no C. The Tide vocabularies, the Tide field catalog, the KQL Azure Monitor reference and ASIM schemas and the CQL, Falco, Exabeam, ES|QL, SPL, YARA and YARA-L catalogs are parsed at build time (postcard; each crate's `catalog_model.rs`), and a bundled vocabulary's descriptions are decoded only when one is asked for. Each binary is 9 to 10 MB smaller and none carries `moneropool`, `sekurlsa`, `Login Data`, `Invoke-Mimikatz` or `jndi:ldap` in plain text. `docs/internal/datasets.md` has the format and the measurements.

#### `opentide-core`

- **The YAML node tree is `opentide_core::node`** ([opentide#850](https://github.com/opentidehq/opentide/issues/850)). The loader (`load`, `load_bytes`, `load_keeping_repeated_keys`, `Document`, `Node`, `Value`, `LoadError`, `Locator`, `Span`) moved down from `opentide-schema` to `opentide-core`, so `opentide-tide` (published) reads YAML with it; `opentide_schema::node` re-exports it with the writer, `to_yaml`, and every path through it keeps working. `opentide-core` depends on `saphyr` and `saphyr-parser` 0.3, which `opentide-schema` no longer names.

#### Across crates

- **Every analyzer gives the same results for fewer instructions** ([#1571](https://github.com/opentidehq/opentide/issues/1571), ADR 0014). Catalog lookups use indexes built once, suggestions rank against candidates prepared once, and most languages' checks and highlight share one walk of their tree. Instructions per analysis on the throughput bench, corpus and real rules:
  - Falco −94% on its default rules; SPL −45 to −56%; ES\|QL −29 to −33%; YARA −31%
  - Exabeam −15 to −35%; KQL −7 to −27%; Lucene −15 to −26%; Kibana KQL −10 to −20%
  - YARA-L −15 to −20%; EQL −13 to −15%; CQL −5 to −6%
  - YARA checks and outlines a rule of many strings in linear time: 16,000 strings in 0.03 s, not 2.7 s
  - KQL and Falco also drop the per-call setup that made a short query cost hundreds of microseconds
  - API: `opentide_parse::walk_once` and `Ancestors`, one walk for a language's checks and highlight; `opentide_esql::CommandRow::lifecycle` and `FunctionRow::lifecycle` return a row's parsed `stack`, and `Lifecycle` is `Copy`
- **The engine is pure Rust: no C compiler, no `unsafe`** ([opentide#1231](https://github.com/opentidehq/opentide/issues/1231)). With tree-sitter gone (Breaking, above), `opentide-lsp` and every query engine build without a C toolchain, and no crate holds `unsafe` (`forbid` everywhere but the napi binding's `deny`). The browser build (`opentide-wasm`, the `opentide-wasm-web` zip) links no libc and needs no wasi-sdk: `scripts/engine/build-wasm.sh browser` builds it with rustup's `wasm32-unknown-unknown` target alone, and its SBOM no longer lists wasi-libc. The WASI language server needs none either; only the WASI command line still builds C (`ring`) with wasi-sdk.
- **language-server 0.12.1 to 0.16.1 are in these crates, without their Tide block checks** ([opentide#790](https://github.com/opentidehq/opentide/issues/790)). The YARA (`opentide-yara`), YARA-L (`opentide-yaral`) and Exabeam Query Language (`opentide-exabeam`) engines, the Lucene Graylog dialect (`--platform graylog`), their codes, grammars, catalogs and highlighting, and `.yar`/`.yara`, `.yaral`/`.yl2` and `.exabeam` files with rename, formatting and signature help came in with their history (`docs/engine/IMPORT.md`). The checks, completion and hover of `configurations.{harfanglab,bitdefender,graylog,exabeam,google_secops}` blocks and of Exabeam, Graylog and Google SecOps hunts were written on `serde_yaml`, which these crates no longer use (#850): they are not in this release, and come back on `opentide_core::node`. 0.16.1's information severity for `missing_author`, `missing_organisation` and `recommended_field_missing` does not apply: these crates retired those codes for `opentide lint`'s `metadata_recommended` and `filename_mismatch` (#926).
- **The engine crates are internal: depend on `opentide`** ([opentide#836](https://github.com/opentidehq/opentide/issues/836)). Every component crate's README (`COMPONENT.md`), description and crate documentation, and `opentide-analysis`'s, say so: their APIs change with the engine at the same version and carry no stability promise, which only the `opentide` crate gives.
- **Every engine crate suggests through `opentide_core::suggest`** ([opentide#790](https://github.com/opentidehq/opentide/issues/790)). The hand-written edit distances of `opentide-cql`, `opentide-ecs`, `opentide-eql`, `opentide-esql`, `opentide-falco`, `opentide-kql`, `opentide-lucene`, `opentide-spl` and `opentide-tide` are gone: suggestions come from `suggest::closest` (or `closest_within` where a crate keeps a tighter bound: one edit for CrowdStrike events, two for a `detection_model` UUID, wherever they are), and a check that reports only near misses keeps its threshold, measured with strsim, and picks among them with the new `suggest::best`. A name far from every choice no longer gets an unrelated suggestion; codes, severities and ranges are unchanged. `Vocab::suggest` follows the same rule. `spl_unknown_command`, an error when the name is one typo from a command, suggests the best of those commands (`tsast` → `stats`).
- **Releases come from opentidehq/opentide, at opentide's version** ([opentide#801](https://github.com/opentidehq/opentide/issues/801), [opentide#840](https://github.com/opentidehq/opentide/issues/840)). The engine moved there with its history, and releases with opentide: its assets keep their names (`highlights-vX.Y.Z.zip`, `opentide-wasm-web-vX.Y.Z.zip`, `opentide-lsp-vX.Y.Z-<target>`, the licences and `SHA256SUMS`) on opentide's GitHub Release, so an editor that pins them changes the URL to `https://github.com/opentidehq/opentide/releases/download/vX.Y.Z/<asset>`. Their build provenance is signed by `opentidehq/opentide/.github/workflows/publish.yml`: verify with `gh attestation verify <asset> --repo opentidehq/opentide` and the identity in `crates/opentide-lsp/README.md`. Releases up to 0.12.0 stay on opentidehq/language-server.

### Fixed

#### `opentide-lsp`

- **A vocabulary value is one completion item, named, and documented on resolve** ([#1745](https://github.com/opentidehq/opentide/issues/1745), item 2). A field whose vocabulary is keyed by id (ATT&CK, actors) offered each value twice, the value and its search hint (`T1548 #Abuse Elevation Control Mechanism`), and `completionItem/resolve` gave neither documentation: the field catalog keeps no `enum_docs` for an enum past 40 values. A catalog row now names the vocabularies of its field (`vocab`, `vocab_scoped`, read from `tide.vocab`, which `unrecomposed_revision_schema` keeps; the bundled catalog stores them apart from its rows, read through `opentide_highlight::tide_field_vocab`, so its first decode costs what it did) and leaves the search hints out of its `enum`; `opentide_tide` sets an item's `label_detail` (the entry's name) and `filter_text` (the value, name and aliases) from the bundled offer (`opentide_schema::vocab::bundled_value`, a lookup by value in a lean dataset of each offer's values, names and aliases, `OfferNames`, so a list never decodes the descriptions; `bundled_markdown` reads the full offer, for resolve) and keeps a value whose name or alias has a word the typed prefix starts. `opentide-lsp` sends them as `labelDetails.description` (to a client with `completionItem.labelDetailsSupport`; as the `detail` to any other) and `filterText`, inserts the bare value, and answers `completionItem/resolve` for a vocabulary value with the entry's Markdown (name, identifier, vocabulary, stages, link, description) and its name as the detail; the list leaves the Markdown out for a client that resolves documentation.
- **`textDocument/diagnostic` for a document the server has not seen opened is answered from the file on disk, or refused for a retry.** A pull that overtook its `didOpen` (a client's replay of its open documents after a restart) was answered with an empty `full` report, which the client keeps: a rule with errors showed none until it was edited. `opentide-lsp` now answers a pull for an unopened object file under a workspace folder from the closed-file analysis, with the findings and `resultId` of the workspace pull (`Session::closed_entries` takes an `only` file for it); refuses any other with `ServerCancelled` (-32802) and `data.retriggerRequest: true`, once for a document until it is opened (`vscode-languageclient` reschedules a refused pull with no delay, so a document that never opens would be a loop; the second pull is answered, empty); and, for a client that advertised `workspace.diagnostics.refreshSupport`, sends `workspace/diagnostic/refresh` once when a document it answered that way is opened, since the open text may not be the file's.
- **`workspace/diagnostic` and `textDocument/diagnostic` no longer hold up completions and hovers.** vscode-languageclient pulls `workspace/diagnostic` again two seconds after each answer, and the server analysed every closed object file on each pull before it read the next request: half a second on 1,200 objects, longer for richer rules. For a client that declares `workspace.didChangeWatchedFiles`, a closed file's analysis is now kept until its text, the configuration or the catalogs change (typing in an object file leaves the others' alone), and a repeat pull with nothing changed is answered from the last report (`resultId`s unchanged); a client that does not watch files gets neither, since nothing tells the server what changed on disk. The server now also watches what it reads beyond `objects/` and `.opentide/configurations/`: it registers `**/.opentide/states/deployment/*.json` and the two folders above it when `initialized`, and a second `workspace/didChangeWatchedFiles` registration for the configuration folder layered in from the root's parent (at once, whether or not the configuration resolves: the file that mends it is what is waited for) and for each object folder `paths.toml` moved outside `objects/` (once the workspace has loaded; the last ones are kept while the configuration does not resolve); nothing is registered before the client has said `initialized`. The layered folder is the resolved root's parent's, compared with the workspace's resolved paths (a root named through a symbolic link, macOS's `/var` or a Windows short name), and is not registered when it is another root's own configuration folder (nested roots). Folders are named as the editor spells the root (a `RelativePattern` when the client declares `relativePatternSupport`, a glob on the path otherwise, with `[`, `*` and `?` escaped). A glob cannot escape a brace: a folder with one is watched by the folder above it, never above the root's parent, and one whose only such folder is the filesystem's root, a drive or anything else above the workspace is not watched, with a warning in the log. Registrations are replaced by an `unregisterCapability` and a new one when `paths.toml` changes. A moved folder's event re-checks the workspace's findings, a layered configuration's event also the analyses (and the outer root's, when it is that root's own configuration folder), a state shard's (or a deleted `states/` folder's) the findings only; `visibility.toml` is the datasets' only for the root whose own it is, a parent's is a layered configuration file, and a nested root that layers the file's folder in is told too. An event is told only to the roots that read the file: a configuration file under no folder of another root no longer reopens the first root's workspace. A batch now answers `textDocument/hover`, `textDocument/completion` and the rest before the two diagnostics requests that arrived with them. Their order changes only inside one batch: they are answered before `shutdown` or `exit` of that batch, and `ContentModified` answers a pull for a document the batch edits or closes later. A completion sent 2 ms after a pull waits 5 ms on the benchmark workspace (0.53 s before). The KQL catalogs load on a start-up thread beside the models. Set `OPENTIDE_LSP_TIMING=1` for a per-request and per-phase trace on stderr (stdout stays protocol).
- **A keystroke checks the file it changed.** `Workspace::invalidate` lists no folder again for an edit of a file it holds, and its `Invalidation` says which files changed (`changed`), whether what other objects' checks read of them changed (`identity_changed`: a UUID, a name, a signal, a UUID another file now shares) and whether a platform block the cross-rule checks compare did (`cross_changed`); `affected` is now the objects in those files and those that reference or are referenced by them, found without comparing two indexes. `opentide-lsp` keeps the findings of every object and checks only `changed` when neither flag is set (`opentide/__stats` counts `validations.full` and `.partial`), reads the open file's findings from them, and keeps each closed file's workspace-pull entry for as long as its findings stay the same. `Workspace::editor_lint` names its files as the index does (`LintOptions::selected`, which a host that holds the workspace uses in place of `files`), keeps the records of the files it does not report on, the object folders' listing and the expected stems (`RecordCache`), and `opentide_schema::generate::catalog::recommended_fields` is made once for each identifier. `Vocabularies::memoized` keeps what is made of a set of vocabularies until one is added; the field catalog's generator uses it for each reference's offer. `LintOptions` has a new field, `selected`. `Invalidation::identity_changed` is also set for a workspace with a duplicate UUID, a path that is a source in one index and not the other (a rename), and a path the index holds as a source or a load error but not as an object. A completion item whose value is not a field of the Tide models (an ECS value, a Bitdefender target, `configurations.elastic.type`) keeps its documentation and detail when the client resolves documentation; `completionItem/resolve` documents an item from the field its `data` names, from that field's own documentation of the value, and no other; an item that names no field is documented from none (`opentide_tide::resolve_completion`, which searched every field, is no longer called by the server). The offers of the bundled vocabularies are made by `opentide-schema`'s build script (`vocab::offer::offer_of`, which the script compiles in with the documents and the Markdown clean-up it reads) for each reference the schemas ask for, and read by `vocab::bundled_offer`; `Vocabularies::uses_bundled` says whether a field is a bundled vocabulary no document of the workspace replaces. `Offer`'s values are strings. `VocabError` is in `vocab::error` (still `vocab::VocabError`). `opentide-kql`'s build script also pre-parses the core and the hand-written Sentinel and Defender catalog rows into `rows_model` (`OperatorRow`, `FunctionRow`, `ScalarOperatorRow`, `PluginRow`, `OperatorOption`, `TableRow`, `ColumnRow`, `ParamRow` now derive `Serialize` and live in that module, still re-exported from the crate root), and `Catalog::core` and `Catalog::with_profile` read them from there. `Cargo.toml` has `[profile.wasi-lsp]` (opt-level `s`), which `scripts/engine/build-wasm.sh wasi` builds `opentide-lsp-wasm32-wasip1.wasm` with; the module is at `target/wasm32-wasip1/wasi-lsp/opentide-lsp.wasm`. The timing trace works under WASI. `opentide-kql`'s catalog reads a table's reference columns when asked for: `tables::azure_monitor_heads()` (the tables without their columns) and `tables::azure_monitor_columns(ColumnsAt)` (a table's columns, its shard of 32 tables decoded once) replace the whole-reference decode for the catalog (`tables::azure_monitor()` still decodes every shard, for tools and tests); `AzureMonitorHead` and `ColumnsAt` are new. `Catalog::columns` holds the hand-written rows and the declared ones; a table's reference columns come from `Catalog::columns_for_table`, which a caller that read `Catalog::columns` for a table's columns must use, and `Catalog::tables` lists the same tables as before.
- **A completion list of one field's values is labels.** For a client that declares `completionList.itemDefaults` with `data` and `editRange`, the `textDocument/completion` result is a list whose `itemDefaults` hold the `data` and the range the items share; an item then has no `data`, `textEdit`, `insertText` or `filterText` of its own (`textEditText` when its text is not its label). An item's `detail` is left to `completionItem/resolve` when the client resolves `detail` and `documentation`. A client that declares neither gets the array of items it got.
- **A root's catalog that equals the installed one is not a catalog that changed.** `CatalogSightings::saw` takes the catalog the engine has installed: a root first seen with that catalog changes no analysis, so the next workspace pull does not make them again.
- **"Apply suggestion" keeps a pipe stage's arguments** ([opentide#887](https://github.com/opentidehq/opentide/issues/887)). `kql_unknown_operator` and `spl_unknown_command` cover the whole pipe stage, and the quick fix (and `source.fixAll.opentide`) replaced it all with the suggestion: `index=main | stast count by host` became `index=main | stats`. The edit now replaces only the word the stage starts with (`index=main | stats count by host`); the diagnostics' ranges do not change.
- **A typed space completes inside a rule's query** ([#1668](https://github.com/opentidehq/opentide/issues/1668)). Typing `| ` in a rule's `query: |` block sent `triggerCharacter: " "`, which the server answered with nothing anywhere in Tide YAML; inside an embedded query it now lists the operators, as in a `.kql` file. A space in the YAML around it still opens no list.
- **`opentide/analyze` and `opentide/highlight` refuse a `language` they do not know** ([#1668](https://github.com/opentidehq/opentide/issues/1668)). `language: "sql"` (or a typo) was read as the default and answered no diagnostics, as if the query were clean; it is now `InvalidParams` (`-32602`), naming the languages.
- **`opentide/fs/read` reads a path relative to a workspace folder** ([#1668](https://github.com/opentidehq/opentide/issues/1668)). `{ path: "objects/rules/a.yaml" }` answered `""`; each workspace folder is now tried in order, as for an absolute path.

#### `opentide-connectors`

- **Defender's custom-detection column check reads a string before a comment.** `opentide_connectors::defender::defender_xdr_tables_in_query` (and `required_column_groups`, `missing_required_column_groups`) masked `//` comments before strings, so `let u = "http://x"; DeviceNetworkEvents | …` named no table; they mask with `opentide_connectors::connector::kql_code` now, which now also reads a doubled quote inside a verbatim string (`@"a""b"`) as part of it and blanks multi-line strings (```` ```…``` ````, `~~~…~~~`). As Kusto has no `/* */` comments, a table named inside one is read as code and its columns are required. `kql_with_limit` and SentinelOne's stage check read these strings the same way.

#### `opentide-analysis`

- **A queries check run from a thread pool's jobs no longer hangs** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `opentide validate`'s and `lint`'s queries checks installed a workspace's declared datasets for the whole process under a lock (`opentide_analysis::queries::ENGINE`), then spread over rayon: a pool thread that held the lock and waited for one of its jobs ran the next queued check, took the lock again on the same thread and never returned. A run also put back, when it ended, the datasets it had found, over what a language server in the same process installed meanwhile. Each run now carries its workspace's datasets to its own jobs (`opentide_analysis::Datasets`) and takes no lock; the facade's `Workspace::validate` and `lint` take none either.

#### `opentide-schema`

- **A search hint keeps every word.** `HINT_ABBREVIATIONS` replaced substrings, so `Use`, `used`, `Using`, ` a `, ` an `, ` to ` and ` of ` were deleted from a hint past 60 characters, inside other words too (`Bypass  r Account Control`). Only the whole words `and`, `with` and `without` are abbreviated now; a test holds every hint of the bundled ATT&CK and actor vocabularies to the words of its entry.
- **`sysdig_list_in_value` sees a value through the block's lists** ([#810](https://github.com/opentidehq/opentide/issues/810)). An exception value that names a block list is that list's items, and a list naming an earlier list is that list's items too, as Falco's loader expands them; an item holding another block list's name inside it (`items: ['x l0']`) is now reported, as `opentide validate` reports it, where the editor said nothing.

#### `opentide-cql`

- **The CQL lexer reads a character above U+FFFF as a field character, in linear time** ([opentide#1231](https://github.com/opentidehq/opentide/issues/1231)). Appendix C's `FieldChar` ("other Unicode up to U+FFFF", UTF-16 units) stopped a word at U+FFFF, while the scanner read on: at each such character the scanner re-read the whole run (quadratic), and `#tag=😀` was a `cql_parse_error`. A word and the scanner agree now; `opentide_cql::analyze` reports nothing on such a word. The scanner also stops at a second colon when it reads for an assignment or a call (after `:=`), where it read on to the end of the run and re-read it at each colon.

#### `opentide-eql`

- **`opentide-eql`'s analysis reads the typed AST, in linear time on broken input** ([opentide#1435](https://github.com/opentidehq/opentide/issues/1435)). `analyze`, `ecs_diagnostics`, `sequences`, `hover` and `completions` no longer build the tree-sitter-shaped view of the parse tree. On broken input with a problem at every step (a call with 20,000 empty arguments, a run of doubled `or`s), each took ten seconds or more and now takes well under a second. A broken `or`/`and` run no longer reports a finding or highlights a token twice, and an error region is no longer read as a pipe's name or argument or as a join key.

#### `opentide-esql`

- **`opentide_esql::output_columns` returns `None` for a query cut short** ([opentide#1498](https://github.com/opentidehq/opentide/issues/1498)). A syntax error at the very end (`ROW a = 1 | EVAL b =`) was not counted: the query got columns `["a", "b"]`. Any syntax error now gives `None`, as the docs say, from `source_indices`, `ecs_diagnostics` and the dataset findings too.

#### `opentide-kql`

- **`kql_table_not_declared` carries no suggestion, so a quick fix or `fixAll` can no longer rename a query's table to a declared display name.** A log source named `Azure Activity` made `AzureActivity | take 1` offer `Azure Activity` as the preferred `quickfix` and in `source.fixAll`, which broke the query. `kql_unknown_table`'s suggestion is now a declared or catalog table written as a bare KQL identifier (`[A-Za-z_][A-Za-z0-9_]*`); the *Declare a dataset* action is unchanged. `opentide_kql::Catalog` gains no public item.
- **KQL lexes obfuscated strings and hexadecimal integers** ([opentide#1640](https://github.com/opentidehq/opentide/pull/1640)). `h` or `H` right before any string form (`h"x"`, `H@'x'`, ```` h```x``` ````, `h~~~x~~~`) is one `string` token with its prefix, and `0x1F`, `0X1f` and a bare `0x` are one `number`, typed `long`. They were a `kql_parse_error`, although Kusto.Language accepts them. `table(h"T")` names the table `T`.
- **Checks of several workspaces that declare columns, run at once, no longer rebuild each other's KQL catalog, nor get each other's** ([opentide#1142](https://github.com/opentidehq/opentide/issues/1142)). `opentide_kql::Catalog::for_workspace` kept one catalog per profile built from a workspace's declared columns; two workspaces checked at once (which #1142 allows) replaced it in turn, and the copy of the whole catalog was made under its lock. It now keeps the four most recent per profile (two of the per-query copies), builds outside the lock, and keys each on every declared name too: two workspaces declaring the same pattern with columns, one also naming a table it covers, were served one catalog, so the other's suggestions listed that table or missed it.
- **`opentide-kql`'s table check keeps a layer per function, not a copy of the scope** ([opentide#1424](https://github.com/opentidehq/opentide/issues/1424)). `analyze` copied every `let` name into the scope of each function with a tabular parameter and kept the copies: quadratic in time and memory in the number of such functions (a 20,000-function chain ran out of memory). Each function's layer now holds its own parameters, over the scope it is in. The performance checks look pipelines up by span in an index, where each lookup scanned every pipeline (`Analysis::pipeline` is unchanged).
- **`opentide-kql` adds an operator's columns in one pass and memoises the column pass for hover** ([opentide#1424](https://github.com/opentidehq/opentide/issues/1424)). `join`, `lookup` and `summarize` named each column they add against a scan of the schema: cubic in the depth of nested joins, and in the items of a `summarize` of same-named aggregates. Each operator now adds all its columns in one batch, with one set of the names taken, giving the same names. `hover` and `columns` reuse the last text's column pass while the catalog is the same one (a profile's bundled catalog, or the workspace catalog `Catalog::for_workspace` keeps while the declared columns stay the same), as the parse already was.
- **`opentide-kql`'s column pass reads each `let` function's body once** ([opentide#1424](https://github.com/opentidehq/opentide/issues/1424)). `analyze`, `columns`, `hover` and `completions` re-read a function's body at every call: quadratic on a chain of functions, exponential when each calls the one before more than once. Nested function definitions were exponential as well. The body is read where the function is defined, with that scope (Kusto's lexical binding), and a function body's scope is a layer over its outer scope rather than a copy. A chain longer than about 20 functions, where the re-reads ran out of the pass's depth budget and left the schema open, now carries its columns to the last call, so `kql_unknown_column` can report there.

#### `opentide-lucene`

- **`opentide_lucene::regexp` no longer overflows the stack.** `check` and `elasticsearch_problems` (which `opentide-eql`'s `regex` and `opentide-esql`'s `RLIKE` call) parse, build automata from and drop a body's tree in loops, so they fit a 1 MB stack at any length. A body whose operators (each group, `~`, repetition and `&`, and each `|` or concatenation chain) nest deeper than the new `regexp::MAX_DEPTH` (250) levels is `Verdict::TooDeep`, a new variant, and `elasticsearch_problems` returns one warning for it, or the syntax error one stack stopped on first. Up to that depth every verdict and problem is the same as before.

#### `opentide-spl`

- **SPL eval and where expressions whose operands nest no longer abort a 1 MB stack** ([opentide#1487](https://github.com/opentidehq/opentide/pull/1487)). An operator's operand recursed into the tighter precedences without a level of `max_depth`. So a call nested in an operand at every level overflowed the browser module's stack and aborted the process: `| eval z=a + b * f(…)` 903 levels deep, or `f(a OR b AND NOT c == d + e * -(` 449. An operand that has operators of its own is now a level, and these shapes stop with one `spl_parse_error` (`nesting deeper than 1024 levels`): the second past 170 levels, the first past 512. Parenthesised nesting, calls, subsearches and long chains keep their limits on their own. Mixed with operator operands they share the 1,024 levels, so a subsearch inside such a chain at every level now stops at 128 levels where it stopped at 256.

#### `opentide-core`

- **`opentide_core::json::Json` reads every float back exactly** ([opentide#1505](https://github.com/opentidehq/opentide/pull/1505)). The workspace's `serde_json` turns on `float_roundtrip`, so `Json::parse` and `serde_json::from_slice::<Json>` return the float `to_compact` wrote, bit for bit: `123456789.12345679` came back `123456789.1234568`. The feature is in the published manifests, so a program that depends on an opentide crate parses floats exactly in its own `serde_json` too, at about 15 ns more per float.

#### Across crates

- **EQL, CQL and Falco findings are converted to ranges in linear time** ([opentide#1231](https://github.com/opentidehq/opentide/issues/1231)). `opentide_eql::analyze` and `ecs_diagnostics`, `opentide_cql::analyze_with`, `opentide_falco::analyze_with` and `analyze_output`, `opentide_tide::analyze`, `analyze_queries` and `inlay_hints` (a Falco exception's finding, a referenced UUID's hint), and `opentide_analysis::place_configuration_issues` called `span_to_range` or `offset_to_position` once per finding, each a scan of the text from its start: quadratic in a query with many findings. They run inside `with_line_index` now; the ranges are the same.

### Security

#### `opentide-parse`

- **`opentide_parse::build` resists names crafted to collide in its token cache** ([opentide#1616](https://github.com/opentidehq/opentide/issues/1616)). It built every green tree with rowan 0.17's `GreenNodeBuilder`, whose `NodeCache` hashes tokens, and small nodes, with FxHash: names chosen to share their low hash bits made a parse quadratic (70,000 of them in a 980 KB KQL query: 2.06 s, 24× ordinary names). `build` now uses a builder of its own over rowan's `GreenToken::new` and `GreenNode::new`, whose caches hash with foldhash's per-map seed (ADR 0014 §5b) and hold at most 4,096 tokens and 4,096 nodes each, sized up front from the input's lexemes. A full cache is no longer consulted: later tokens and nodes are built without interning, so even a predictable seed bounds a build to the cap's square in probes. The same query parses in about the time of ordinary names (0.8–1.2× over runs), and the parse benchmarks run up to 8% fewer instructions and fewer allocations than with rowan's builder. Trees are the same text and shape; below the cap they share tokens and small nodes as before. The API is unchanged.

#### Across crates

- **`unsafe-libyaml` (RUSTSEC-2024-0449, unmaintained) is out of the dependency tree** ([opentide#850](https://github.com/opentidehq/opentide/issues/850)). It came in through `serde_yaml` 0.9, archived, which `opentide-tide` and `opentide-lsp` read Tide YAML with; neither crate depends on it now, and `deny.toml` no longer excepts the advisory. It was never a vulnerability report: nothing to upgrade for.

## [0.16.1] - 2026-11-13

Missing optional fields such as `author` are information, not warnings. Exabeam activity types, subjects and outcomes are checked against the CIM.

### Upgrade

- To keep a missing `author` or `organisation` as a warning, set `severity = "warning"` under `[metadata]` in `.opentide/configurations/lint.toml`. For a rule's missing `configurations` or `response`, set it under `[recommended]`; that table needs opentide 0.28.1 or later, since older ones reject an unknown table.

### Breaking

- **A missing optional field is information, not a warning.** `missing_author`, `missing_organisation` and `recommended_field_missing` (a rule without `configurations` or `response`) now default to information, so editors stop warning about fields `opentide validate` does not require. A host or CI that counts warnings no longer counts them. `opentide lint` already reports a missing author or organisation as a note, and reports `configurations` and `response` the same way from 0.28.1 ([#249](https://github.com/opentidehq/language-server/issues/249)).

### Added

- **lint.toml `[recommended]`.** `enabled` and `severity` decide `recommended_field_missing`, as `[metadata]` decides `missing_author` and `missing_organisation` ([#249](https://github.com/opentidehq/language-server/issues/249)).
- **API: `opentide_core::Diagnostic::information` and `Diagnostic::with_severity`**, next to `error`, `warning` and `with_field_path`.
- **Exabeam `activity_type`, `subject` and `outcome` values are checked against the CIM.** A value Exabeam's Common Information Model does not list is the warning `exabeam_unknown_value`, with a near miss or the subject's activity types: `activity_type:"network-connection"` suggests `network-session`, `network-traffic` and the rest. Wildcards, functions such as `WLD` and `RGX`, values between slashes, `null`, empty values, unquoted numbers and IP addresses, `@field`s and earlier `AS` names are never reported. When an `activity_type` is a subject (`activity_type:"dns"`), or a `subject` an activity type, the message says so.

## [0.16.0] - 2026-11-12

Google Security Operations support: YARA-L 2.0 rules, searches and `configurations.google_secops` blocks are checked, completed and highlighted as you type.

### Added

- **`.yaral` and `.yl2` files are YARA-L 2.0, language id `yaral`.** Google Security Operations rules and searches are checked offline as yara-l-1.0 1.1 defines them; keywords are case-insensitive in any mix (`and`, `AND`, `aNd`), and Google's own examples for each form are fixtures (`testdata/conformance/google-yaral/`); Google publishes no compiler, so `verifyRuleText` in a tenant stays the live check. `docs/YARAL.md` maps each code to Google's page, and `opentide explain` describes it.
  - Errors: `yaral_parse_error`, `yaral_section_*`, `yaral_meta_duplicate`, `yaral_reserved_identifier`, `yaral_undefined_variable`, `yaral_multi_event_match`, `yaral_match_*`, `yaral_condition_shape`, `yaral_outcome_*`, `yaral_unknown_function`, `yaral_function_unavailable`, `yaral_unknown_udm_field`, `yaral_enum_value`, `yaral_type`, `yaral_regex`, `yaral_export_value` (in a rule, a `write_row` value that is not an outcome variable; in a search, a `match` variable), `yaral_window_bound` (`window_start`/`window_end` without a window, or in `events`), and the other limits of the spec
  - Warnings: `yaral_deprecated_field`, `yaral_unfiltered_event`, `yaral_leading_wildcard_regex`, `yaral_reference_list_deprecated`, `yaral_string_escape` (an escape Google does not document, which its own rules use)
- **Field paths and calls are checked against Google's UDM and function list.** Every event, entity (`graph`) and detection (`detection`) field with its type and enum values, and every function with its arity and where it is available (rules or search), generated from Google's pages: all 22 `metrics.*` functions with their `filter:` expressions and `*` grouping values, `math.round` with one or two arguments, and the `window.*` functions in searches too. Reference lists, data tables and map keys are never reported unknown.
- **Google SecOps blocks (`configurations.google_secops`) are checked as the one rule deploy assembles.** `setup`, `events`, `outcome`, `condition` and `export` are one YARA-L rule with `match` and `options` rendered from YAML, each finding on its own line in the YAML; the block's codes are reported at the spec's field paths.
  - Errors: `google_secops_rule_name`, `google_secops_severity`, `google_secops_run_frequency`, `google_secops_schedule`, `google_secops_meta_key`, and `yaral_section_header`, `yaral_section_empty`, `yaral_section_alias`, `yaral_match_shape` on the YAML
  - Warnings: `google_secops_risk_score_missing`, `google_secops_rule_id_literal`, `google_secops_live_frequency_unavailable`
- **Google SecOps hunts are YARA-L searches.** `response.procedure.searches[].query` with `system: google_secops` is checked under the `search` profile: bare UDM paths, grouped fields (`ip`, `hostname`, ...), `raw = /.../`, `labels["k"]`, `dedup`, `order`, `limit`, `select`, `unselect`, multi-stage `stage` blocks and `cross join`. A stage reading only earlier stages needs no `events`, `meta` is ignored, and match windows are bound as Google documents for search (hop and sliding to 48h, tumbling to 30d, 48h with a join).
- **YARA-L editing: hover, completion and signature help.** Hover shows a UDM field's type, description and enum values, and a function's signature and availability; completion offers UDM fields after `$e.`, enum values after `metadata.event_type =`, and a namespace's functions after `strings.`.
- **YARA-L is highlighted.** Semantic tokens use the existing HighlightSpec captures; `highlights/generated/yaral.tmLanguage.json` (`source.yaral`) is the TextMate grammar, the Tide grammar embeds a Google SecOps block's section texts as `meta.embedded.block.yaral`, and the Neovim, Helix, Zed and `@opentide/lsp-client` samples map `.yaral` and `.yl2` to `yaral`.
- **API: `opentide_core::LanguageId::Yaral`** and the `opentide-yaral` crate.
- **The Tide catalog knows `configurations.google_secops`.** Regenerated with opentide's generator from the opentide branch that adds the block, so editors complete and validate its keys and nested `match`, `options` and `schedule` objects.

## [0.15.0] - 2026-11-12

Exabeam support: Exabeam queries and `configurations.exabeam` correlation rules are checked and highlighted as you type.

### Added

- **`.exabeam` files are the Exabeam Query Language, language id `exabeam`.** The search language of Exabeam's New-Scale SIEM, which Exabeam's guides call "EQL" (`eql` stays Elastic's), is checked as the specification exabeam-1.0 defines it: the filter and the advanced operators (`SELECT`, `WHERE`, `GROUP-BY`, `ORDER-BY`, `LIMIT`, pipes, `FOREACH`, the aggregations, `RGX_EXTRACT`), every `exabeam_*` error and warning of the spec, and `RGX` patterns as RE2 reads them. A `.exabeam` file is a search. `opentide explain` describes each code; `docs/EXABEAM.md` lists them with the conformance results ([specifications RFC 0018](https://github.com/opentidehq/specifications/blob/main/rfcs/0018-exabeam-platform.md)) ([#243](https://github.com/opentidehq/language-server/pull/243)).
- **Exabeam correlation rules and hunts are checked.** `configurations.exabeam.sequences[].query` is analysed under the spec's `rule` profile, where the advanced operators are `exabeam_advanced_in_rule`, and hunts with `system: exabeam` under `search`; `analyze_query` with `platform: exabeam` is the `rule` profile. On Exabeam's 2,371 published correlation rules the engine agrees with the specification's reference checker on every rule: 75 of the 2,294 Sigma conversions have errors, and none of Exabeam's 77 own rules ([#243](https://github.com/opentidehq/language-server/pull/243)).
- **Exabeam fields come from Exabeam's Common Information Model.** Hover and completion know its 1,130 fields, subjects, activity types and outcomes (`catalogs/exabeam/`, `scripts/sync_exabeam_catalog.py`). A field it lacks is the warning `exabeam_unknown_field` (never for `c_` and `m_` fields or an earlier `AS` name), and an unquoted number on a string field (`event_code:4625`) the warning `exabeam_string_field_number` ([#243](https://github.com/opentidehq/language-server/pull/243)).
- **The `configurations.exabeam` block is checked as exabeam-1.0 says.** Its constraint codes and advisories are reported on their fields, from the YAML itself, and the bundled Tide catalog, regenerated from the opentide that models the block, knows `configurations.exabeam` (its keys, `status`, and the threshold and outcome values) ([#243](https://github.com/opentidehq/language-server/pull/243)):
  - Errors: `exabeam_sequences`, `exabeam_correlation`, `exabeam_threshold_function`, `exabeam_threshold_operator`, `exabeam_threshold_value`, `exabeam_group_by`, `exabeam_duration`, `exabeam_severity`, `exabeam_outcome`, `exabeam_email`, `exabeam_schedule`, `exabeam_name_length`, `exabeam_context_table_trigger`, and `exabeam_name_duplicate` across the workspace
  - Warnings: `exabeam_outcome_silent`, `exabeam_correlation_window`
- **Exabeam queries are highlighted.** Semantic tokens follow the spec's highlight table with the existing captures; `highlights/generated/exabeam.tmLanguage.json` (`source.exabeam`) is the TextMate grammar, and the Neovim, Helix, Zed and `@opentide/lsp-client` samples map `.exabeam` to `exabeam` ([#243](https://github.com/opentidehq/language-server/pull/243)).

## [0.14.0] - 2026-11-12

Graylog support: Graylog queries and `configurations.graylog` blocks are checked as you type.

### Added

- **Graylog queries are checked in a Graylog dialect of Lucene.** `configurations.graylog.query`, hunts with `system: graylog` and `opentide-lsp analyze --platform graylog` get Elastic's Lucene checks without the ECS and Kibana KQL advice, plus graylog-1.1's seven codes. Hover and completion offer Graylog's message fields and `_exists_` (`docs/LANGUAGE.md`) ([#242](https://github.com/opentidehq/language-server/pull/242)).
  - Errors: `graylog_leading_wildcard` (opentide drops it for a tenant that allows leading wildcards), `graylog_regex_unsupported`, `graylog_open_range` (a `*` range bound, which Graylog's validator refuses)
  - Warnings: `graylog_regex_operator`, `graylog_regex_quote`, `graylog_double_backslash`, `graylog_analyzed_field`
- **The bundled Tide catalog knows the `configurations.graylog` block.** It is regenerated from opentide's Graylog models, so `opentide-lsp` run on its own and `opentide validate` agree on Graylog blocks, and the Tide TextMate grammar highlights their keys ([#242](https://github.com/opentidehq/language-server/pull/242)).
- **Graylog blocks (`configurations.graylog`) are checked as graylog-1.0 says.** The block's constraint codes and `graylog_overlapping_window` (warning) are reported on their fields, so the editor and `opentide validate` agree; `aggregation.condition` gets completion and hover for Graylog's 12 aggregation functions. `graylog_all_streams` and `graylog_title_duplicate` stay opentide's ([#242](https://github.com/opentidehq/language-server/pull/242)).
  - Errors: `graylog_query_blank`, `graylog_list_shape`, `graylog_schedule` (a Quartz cron as Graylog reads it, an IANA `timezone`), `graylog_event_limit`, `graylog_aggregation` (the condition grammar, nesting at most 32 deep), `graylog_event_field`, `graylog_event_key`, `graylog_priority`, `graylog_field_name`
  - `opentide_tide::graylog::compile_condition` compiles a condition into Graylog's series and condition tree

## [0.13.0] - 2026-11-11

YARA support: `.yar` files and the YARA in HarfangLab and Bitdefender rules are checked as you type. Bitdefender GravityZone rules are checked too.

### Upgrade

- If you build the engine crates or `opentide-lsp` from source, use Rust 1.95 or later: `rust-version` is 1.95, which the YARA parser crates need ([#165](https://github.com/opentidehq/language-server/issues/165)).

### Added

- **`.yar` and `.yara` files are YARA, language id `yara`.** `opentide explain` knows every code of the YARA language spec and its HarfangLab and Bitdefender profiles, listed in `docs/YARA.md`, and describes each as yara-1.0 1.3 defines it: `yara_rule_identifier_conflict` is a rule named like a keyword or matching an earlier rule wildcard, not one named like an imported module, which is `yara_x_incompatible` ([#165](https://github.com/opentidehq/language-server/issues/165)).
- **YARA signatures are checked as libyara 4.5 compiles them.** Every error and warning of the YARA language spec is reported: undefined and unreferenced strings, unknown and unimported modules, module members and function arguments against a catalogue of the 13 modules, types, regular expressions, hex strings, string modifiers and numeric limits, and libyara's own warnings (slow strings, `entrypoint`, suspicious expressions). What only YARA-X refuses is the warning `yara_x_incompatible`, and YARA-X-only syntax is an error that names the feature. `docs/YARA.md` maps each code to its libyara source ([#165](https://github.com/opentidehq/language-server/issues/165)).
- **YARA in HarfangLab and Bitdefender blocks is checked.** `configurations.harfanglab.yara.signature` and `configurations.bitdefender.yara.signature` are analysed under each platform's profile, and HarfangLab's `strings`, `condition` and `imports` as the one rule deploy assembles, each finding at the line it is written. The block's codes are reported: `harfanglab_rule_kind`, `harfanglab_yara_form`, `harfanglab_yara_section_header`, `harfanglab_yara_import`, `harfanglab_yara_rule_name` and `yara_signature_alias` ([#165](https://github.com/opentidehq/language-server/issues/165)).
- **YARA editing: hover, completion, signature help, outline, folding, go to definition, references, rename and formatting.** Hover and completion know every member of the 13 modules; definition, references and rename follow strings within a rule and rules across a signature, and a rename in a HarfangLab block edits `strings` and `condition` together. `.yar` files format with `yara-x-fmt`. The server advertises `renameProvider` (with `prepareRename`) and `documentFormattingProvider` ([#165](https://github.com/opentidehq/language-server/issues/165)).
- **YARA is highlighted.** Semantic tokens colour rules, tags, meta keys, strings and their counts and offsets, modules and their functions; `highlights/generated/yara.tmLanguage.json` (`source.opentide.yara`) is the TextMate grammar, and the Neovim, Helix, Zed and `@opentide/lsp-client` samples map `.yar` and `.yara` to `yara` ([#165](https://github.com/opentidehq/language-server/issues/165)).
- **HarfangLab's decomposed YARA is checked as deploy writes it, and no finding is lost.** The rule is assembled with every meta line `compile_yara_deployment` writes, so a `"` in a value deploy writes raw (`references`, `tags`, `arch`, `context`, `os`) or a context HarfangLab does not know is reported on that value. A condition or strings cut short (`$a and`, an unclosed hex string, `condition: ""`) is an error in its field, where it was silently dropped. A `rule` inside a comment is not a section header. Tags, contexts and imports are read as deploy's YAML loader reads them: comments in a flow list, a plain item over two lines, an empty item and a block-scalar item. Any identifier but a string's past libyara's 128 characters, a module used above its `import`, `.len()` (YARA-X only) and invariant comparisons (`1 == 1`, `filesize < 0`) are reported, and a rule named like an imported module is `yara_x_incompatible`, as libyara accepts it. A module predicate YARA-X types as boolean (`pe.is_dll()`) is no longer a non-boolean condition; where YARA-X needs a number (arithmetic, an ordering, `!=`, a float comparison, an offset, an index, a range bound, a quantifier, an enumeration among integers, a function argument no YARA-X overload takes a boolean for) one is `yara_x_incompatible`. A finding on an expression covers it as written, from the module of a method call (`pe.is_dll() == 1`), with its parentheses. A loop variable an enclosing loop already binds, or one a loop names twice (`for any k, k in …`), is `yara_undefined_identifier`, as libyara refuses it. An integer compared with a boolean, or a non-boolean operand of `and`, `or`, `not` or a `for` body, is `yara_suspicious_expression`; the operand of `defined` is not. A module field called as a function (`pe.number_of_sections(0)`) and a module function used without a call (`pe.imphash`) are `yara_undefined_identifier`, as libyara refuses them. A jump bound of 2^63 or more is refused as libyara refuses it, and `pe.signatures[0].valid_on(0)` is no longer an undefined identifier ([#165](https://github.com/opentidehq/language-server/issues/165)).
- **YARA verdicts are held to libyara and YARA-X.** 1,762 cases from both projects' own test suites, 50 public rule files from ReversingLabs and signature-base with a broken twin each, and a CI oracle against `yara-python` 4.5.4 and the `yara-x` 1.23.0 wheel: an error exactly where libyara refuses, and `yara_x_incompatible` exactly where YARA-X refuses what libyara compiles. Four known differences are listed in `docs/YARA.md`. Neither reference ships ([#165](https://github.com/opentidehq/language-server/issues/165)).
- **Bitdefender GravityZone rules (`configurations.bitdefender`) are checked as bitdefender-1.0 says.** The block's constraint codes and advisories are reported on their fields, so the editor and `opentide validate` agree; `bitdefender_name_duplicate` stays a workspace check in opentide ([#226](https://github.com/opentidehq/language-server/issues/226)).
  - Errors: `bitdefender_rule_kind`, `bitdefender_target`, `bitdefender_criterion_shape`, `bitdefender_criterion_relation`, `bitdefender_criterion_value`, `bitdefender_criteria_combination`, `bitdefender_action_scope`, `bitdefender_targets_shape`, `bitdefender_severity` (`bitdefender_yara_ascii` and `bitdefender_yara_size` come from the YARA checks above)
  - `bitdefender_criterion_field`: an error on `process`, `file`, `connection` and `registry`, a warning on the XDR targets
  - Warnings: `bitdefender_registry_full_hive`, `bitdefender_contains_no_wildcard`, `bitdefender_severity_collapsed`
  - Completion and hover for `detection.target`, each target's criteria fields, the relations `is`, `contains` and `any`, enumerated values, and `actions`, from GravityZone's criteria catalogue (`catalogs/bitdefender/criteria.toml`, `scripts/sync_bitdefender_criteria.py`)

### Changed

- **The bundled Tide catalog knows `configurations.harfanglab.yara.signature` and the `configurations.bitdefender` block.** It is regenerated from opentide's models, so `opentide-lsp` run on its own and `opentide validate` agree on HarfangLab and Bitdefender blocks, and the Tide TextMate grammar highlights their keys ([#236](https://github.com/opentidehq/language-server/pull/236), [#239](https://github.com/opentidehq/language-server/pull/239)).

### Fixed

- **A large injected query no longer takes time in the square of its size.** Every semantic token and finding of a query in a Tide object, and every symbol of a `.yar` file, was positioned by scanning the text from its start: a rule with a 1 MB YARA signature took about 280 s to analyse and now takes about 1 s, with the same output. KQL, SPL, Falco and every other injected language share the path ([#238](https://github.com/opentidehq/language-server/pull/238)).

## [0.12.1] - 2026-11-09

Fixes a false unknown-key warning on a Splunk block's `advanced` table.

### Fixed

- **`configurations.splunk.advanced` is a field again.** The Tide catalog follows opentide, which accepts again the table of raw `savedsearches.conf` keys (a custom alert action's `action.<name>.param.*`) that opentide 0.21.0 refused, so `opentide-lsp` run on its own no longer reports it as an unknown key. As in opentide 0.20.1, it is accepted, not completed.

## [0.12.0] - 2026-11-08

CrowdStrike queries are checked: the CrowdStrike Query Language (CQL) of Falcon LogScale and Next-Gen SIEM is a language, with diagnostics, hover, completion and highlighting for correlation rules, hunts and `.cql` files.

### Upgrade

- If you match or suppress `crowdstrike_unsupported`, match the `cql_*` codes instead (`docs/CQL.md`).

### Breaking

- **CrowdStrike queries are checked as CQL, and `crowdstrike_unsupported` is gone.** `configurations.crowdstrike.query` and hunts with `system: crowdstrike` used to get one `crowdstrike_unsupported` warning; they now get the `cql_*` diagnostics below, so a query LogScale would refuse is an error where it was not before. `docs/CQL.md` has the language and every code ([#221](https://github.com/opentidehq/language-server/pull/221)).

### Added

- **The CrowdStrike Query Language (CQL), Falcon LogScale's and Next-Gen SIEM's, is a language: id `cql`, files `*.cql`.** It follows CrowdStrike's published grammar and function reference (`docs/CQL.md`): 2,786 of the 2,812 blocks labelled CQL in CrowdStrike's public content parse, and 475 of the 490 queries on its function pages are clean (the rest are templates and documentation typos).
  - Errors: `cql_parse_error`, `cql_unknown_function`, `cql_removed_function`, `cql_unknown_parameter`, `cql_duplicate_parameter`, `cql_unnamed_argument`, `cql_missing_parameter`, `cql_parameter_value`, `cql_regex_flag`, `cql_free_text_after_aggregate`, `cql_event_function_after_aggregate`, `cql_assignment_as`, `cql_link_outside_correlate`, `cql_correlate_placement` (`correlate()` where its reference forbids it), `cql_match_guard`
  - In a correlation rule (`configurations.crowdstrike.query`, or `analyze_query` with `platform: crowdstrike`), `cql_correlate_aggregate`: `correlate()` with another aggregate
  - Warnings: `cql_deprecated_function`, `cql_string_escape`, `cql_unknown_event` (a `#event_simpleName` no Falcon event has, with a near match), `cql_regex_group_under_or`
  - A field, saved search, lookup file or repository is never reported unknown: they live in the tenant
  - Hover, completion and signature help for the 196 functions, their parameters and allowed values, LogScale, Falcon and CPS fields and tags, and 395 Falcon events (`catalogs/cql/`, `scripts/sync_cql_catalog.py`)
  - Highlighting: `highlights/generated/cql.tmLanguage.json`, scope `source.opentide.cql` (Cassandra's CQL extensions own `source.cql`), and the CrowdStrike block's query as an embedded region of Tide YAML
  - Editors: the Helix, Neovim and Zed samples and `@opentide/lsp-client` map `*.cql` to `cql`

### Fixed

- **A huge `Content-Length` no longer crashes the server.** `serve`, `--stdio` and `--listen` allocated the length a header named before the body arrived (`lsp-server` sizes its buffer first), so one header could exhaust memory and abort; the body is read as it arrives, and a length longer than the input ends the session with the short-body error it always gave ([#843](https://github.com/opentidehq/opentide/issues/843), found by the new `framing` fuzz target).

## [0.11.0] - 2026-11-06

Filename and metadata warnings now follow the workspace's `lint.toml` as `opentide lint` does, a `detection_model` naming a signal is no longer an `invalid_ref`, and hover and findings point at the exact value they are about.

### Added

- **`opentide/didChangeWorkspace` updates the workspace a host supplied on `initialize`.** A host with no filesystem, such as a browser worker, sends it when files change outside the editor, without a restart; the server re-indexes, re-checks open documents and sends `opentide/catalogChanged` for a catalog the client got that changed. `docs/EDITORS.md` (Custom RPCs) has the shape.
  - `documents` and `objects`: added or changed
  - `removed`: the URIs of files that are gone
  - `visibility`: the text of `visibility.toml`, or `null` when it is gone
  - `capabilities.experimental.opentide.workspaceUpdates` is `true`, so a client can tell this server from an older one
  - `@opentide/lsp-client`: `OpentideClient.updateWorkspace(change)` sends it
- **`filename_pattern` reports a file name `[filenames] pattern` does not match.** A warning on the `name` value, as `opentide lint` reports it; a pattern the Rust `regex` crate cannot compile is left to `opentide lint` ([#214](https://github.com/opentidehq/language-server/issues/214)).
- **Hosts install a root's `lint.toml` with `opentide_analysis::install_lint`.** For a host other than `opentide-lsp`, which reads the file itself; `opentide_analysis::check_lint` parses one without installing it ([#214](https://github.com/opentidehq/language-server/issues/214)).

### Changed

- **A supplied document belongs to the folder that holds it.** With several workspace folders, each supplied file is in its own folder's root only, as a file on disk is; supplied files used to be in every root's index. `docs/EDITORS.md` (TypeScript client) has the rules.
  - A reference to an object only another folder supplied is an `invalid_ref`, as the CLI reports it
  - Each root's `opentide/catalog` lists its own objects
  - An object supplied with no `uri`, or outside every folder, is still every root's
  - A root's `.opentide/configurations/visibility.toml` among the supplied documents declares its datasets, in place of the `visibility` the host supplies for every root
- **Reference findings are on the value, not its key.** `invalid_ref` is on the UUID it is about in these fields, and `filename_slug` on the `name` value ([#215](https://github.com/opentidehq/language-server/issues/215)).
  - `detection_model`
  - each `objective.threats` entry, on its own UUID, where all of them shared the `threats` key
  - a `threat.chaining` `vector`

### Fixed

- **A `detection_model` naming a signal is not an `invalid_ref`.** A rule may implement a signal an indexed objective declares, as `opentide validate` accepts; the message says `is not an indexed objective or signal`, and the suggestion is a UUID within two edits of the value, never the first indexed objective ([#213](https://github.com/opentidehq/language-server/issues/213)).
- **The `invalid_ref` quick fix keeps the YAML valid.** It replaces the UUID, where it used to replace the key with one (`<uuid>: <old uuid>`) ([#215](https://github.com/opentidehq/language-server/issues/215)).
- **The `filename_slug` fix renames the file, not the object.** Its suggestion is a `RenameFile` beside the file, for a client that applies one, a `file:` document and a name no other file has; it is never a text edit, and `source.fixAll.opentide` leaves it out ([#215](https://github.com/opentidehq/language-server/issues/215)).
- **Filename and metadata warnings follow `lint.toml`.** `filename_slug`, `missing_author` and `missing_organisation` read the root's `.opentide/configurations/lint.toml` as `opentide lint` does, so a repository with its own naming, or no `organisation` requirement, no longer carries a warning on every object ([OBJECTS.md](../docs/engine/OBJECTS.md#linttoml), [#214](https://github.com/opentidehq/language-server/issues/214)).
  - `[filenames] enabled`, `style` (`slug`, `name`, `none`) and the `[filenames.<kind>]` tables
  - `[metadata] enabled` and `required`
  - each check's `severity`
  - the open buffer, else the file on disk, else a supplied document; editing it re-checks open documents
  - `opentide-lsp analyze` reads the workspace's file too
- **Debug fixtures and unsaved buffers get no false filename warning.** `x.debug.yaml` is compared without its `.debug` infix, and its suggestion keeps it; an `untitled:` document gets no `filename_slug` or `filename_pattern` ([#214](https://github.com/opentidehq/language-server/issues/214)).

## [0.10.0] - 2026-11-04

Editors get the workspace index for their catalogue, graph and search views, following unsaved edits on the desktop and in the browser, and placeholder queries from `opentide new` are no longer reported as errors.

### Upgrade

- If your editor includes the ES|QL grammar by scope, include `source.opentide.esql`.

### Breaking

- **The ES|QL grammar's scope is `source.opentide.esql`.** It was `source.esql`, the scope of Elastic's ES|QL extension, so an editor that loaded both grammars kept only one ([#195](https://github.com/opentidehq/language-server/issues/195)). The other grammars keep `source.<id>` and HighlightSpec captures are unchanged; `docs/EDITORS.md` says why.

### Added

- **`opentide/catalog` and `opentide/catalogChanged` serve the workspace index.** `opentide/catalog {root?}` gives catalogue, graph and search views every object with its references, from the engine's index, so they follow unsaved edits and work in the browser build ([#198](https://github.com/opentidehq/language-server/issues/198)). `docs/EDITORS.md` (Custom RPCs) has the shapes.
  - Objects: `uuid`, `object_type`, `schema`, `name`, `uri`, the name's `range`, `refs`
  - Refs: each value of `detection_model`, `objective.threats`, a signal's `uuid` and `parent`, and `threat.chaining.<i>.vector`, with its `field_path` and `range`
  - A dangling or non-UUID value (a typo, `TODO`) is a ref whose `uuid` no object carries, as `invalid_ref` reports it
  - `opentide/catalogChanged {root}` follows a change of a root's objects, names or references, once the client has asked for that root
  - API: `IndexedObject::{refs, schema, name_range}`, `IndexedObject::from_body`, `opentide_tide::object_refs`
- **`DOCUMENT_SELECTOR` and `LANGUAGES` include `opentide-config`.** A client built from `@opentide/lsp-client`'s selector sends configuration TOML (`**/.opentide/configurations/**/*.toml`) to `opentide lsp start` ([#197](https://github.com/opentidehq/language-server/issues/197)). The client's `analyze` and `highlight` refuse it: only a host checks it.
- **`WEB_DOCUMENT_SELECTOR` selects documents on vscode.dev and github.dev.** It is `DOCUMENT_SELECTOR` with no scheme, since documents there are not `file:` URIs; `DOCUMENT_SELECTOR` keeps `scheme: "file"` for the desktop ([#197](https://github.com/opentidehq/language-server/issues/197)).
- **Each GitHub Release carries `SHA256SUMS` and build provenance attestations.** They cover every asset, and `sha256sum -c SHA256SUMS` and `gh attestation verify <asset> --repo opentidehq/language-server --cert-identity-regex …` check a download; README.md gives the identity ([#196](https://github.com/opentidehq/language-server/issues/196)). A release's assets are never uploaded again, so their digests stay the ones consumers pinned.

### Fixed

- **Placeholder queries that `opentide new` leaves are not checked.** A rule `opentide new` created no longer opens with a `kql_parse_error`, `eql_parse_error`, `esql_unknown_command` or `falco_parse_error` on its `...` query, which `opentide validate` skips as `opentide lint`'s `placeholders` finding ([#207](https://github.com/opentidehq/language-server/issues/207)). The rule is opentide's, for every query language:
  - A placeholder's first line is still `...`, and that line or the one above it (`query: |`) ends in `# opentide:placeholder`
  - `...` without the marker, or a query written under a leftover marker, is checked as before
  - API: `analyze_queries` still reports a placeholder, with no diagnostics
- **Folders deleted, created or moved under `objects/` are re-read.** Their objects leave or join the workspace index, and `invalid_ref` and `opentide/catalogChanged` follow; a deleted folder, which a client reports as one event (VS Code drops its files' events), stayed indexed until the server restarted. The server asks to watch `**/objects` and `**/objects/**` instead of `**/*.{yaml,yml}`.
- **`documentSelector: DOCUMENT_SELECTOR` compiles in vscode-languageclient's `LanguageClientOptions`.** `@opentide/lsp-client`'s `DOCUMENT_SELECTOR` and `WEB_DOCUMENT_SELECTOR` are plain arrays, not `ReadonlyArray`s, which TypeScript does not assign to vscode-languageclient's mutable `DocumentSelector` (TS2322).
- **A workspace folder removed with `workspace/didChangeWorkspaceFolders` stops being a root.** `workspace/diagnostic` and `workspace/symbol` stop covering it, and an open document of that folder reads the `.opentide/` or `objects/` root around it, as one opened outside every folder does.
- **Locations in workspaces not on disk use each document's URI.** On vscode.dev and github.dev (`vscode-vfs://github/org/repo`) and for `untitled:` documents, a location in another document was `file:///vscode-vfs://…`, which the editor could not open, in:
  - `textDocument/definition` and `textDocument/references`
  - `workspace/symbol`
  - document links
  - a `duplicate_id`'s related information

## [0.9.1] - 2026-11-03

`opentide-lsp` on its own reports the unknown keys and platform `schema` values that `opentide validate` reports, as the bundled Tide catalog follows opentide's removal of its CoreTIDE compatibility.

### Changed

- **The bundled Tide catalog follows opentide's removal of CoreTIDE compatibility.** `opentide-lsp` on its own reports what `opentide validate` reports ([opentidehq/opentide#745](https://github.com/opentidehq/opentide/pull/745)):
  - Unknown keys, where they were accepted spellings or deprecations: a Splunk block's splunk::2.x keys (`search`, `cron_schedule`, `advanced`, `security_domain`), a rule's `meta:`, an objective's root `composition`
  - Each platform block's `schema` offers and accepts only its registered `platform::<platform>::1.0`

## [0.9.0] - 2026-11-03

The server runs in a browser Web Worker, and a rebuilt protocol host keeps up with typing and gives each workspace folder its own objects. Editors get an outline, links, lenses and configuration TOML checked by opentide.

### Upgrade

- If you call `opentide_analysis::hover` or `signature_help`, or a language crate's `hover`, pass the byte offset `opentide_core::position_to_offset` gives for the editor's position.
- If your client shows code lenses, register the `opentide.showReferences` command, which the `N rules use this objective` lens runs with `[uri, position, locations]`.

### Breaking

- **`opentide_analysis::hover` and `signature_help` take a byte offset.** They, and each language crate's `hover`, take a `usize` offset as `completions` already did, never an LSP position ([#185](https://github.com/opentidehq/language-server/issues/185)). A byte-order mark at the start counts as bytes.

### Added

#### Protocol host

- **`initialize` says who runs the server.** `capabilities.experimental.opentide` is `{ host, engine, catalog, configurationChecks, configurationSchemas }`, and `opentide-lsp --version --json` prints the same object without starting a session ([#172](https://github.com/opentidehq/language-server/issues/172)).
  - API: `opentide_lsp::set_host_info` names the host
- **Each workspace folder has its own objects, `visibility.toml` and catalogs.** The server reads `workspaceFolders` (else `rootUri`) and follows `workspace/didChangeWorkspaceFolders` ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - One folder causes no `invalid_ref` or `duplicate_id` in another
  - A client that sent only `workspaceFolders` no longer gets a false `invalid_ref` on every rule
  - A document outside every folder belongs to its `.opentide/` or `objects/` ancestor
- **Catalog and `visibility.toml` loads and failures reach the editor's log.** They are `window/logMessage`, and a broken file on disk is shown once per session ([#185](https://github.com/opentidehq/language-server/issues/185)).

#### Browser build

- **The language server runs in a browser Web Worker.** The browser build (`opentide-wasm`) carries the `opentide-lsp` server `--stdio` runs, driven one JSON-RPC message at a time, so a browser editor gets the same diagnostics, hover, completion, code actions and semantic tokens as a native one ([#14](https://github.com/opentidehq/language-server/issues/14)). It still imports nothing but wasm-bindgen's glue.
  - Exports: `LanguageServer`, `version()`
  - API: `opentide_lsp::MessageSession`, the protocol loop with one message to a batch, the same lifecycle and the same answers to a malformed message
- **`@opentide/lsp-worker` serves the server inside a Web Worker.** `serveLanguageServer(port, server)` passes one JSON-RPC message per `postMessage` each way (JSON text, no `Content-Length` header), as `@codemirror/lsp-client`'s `Transport` sends them.
  - `loadLanguageServer` loads the server; it and `loadHighlightModule` take the glue as a URL or as the module a bundler already imported
  - Messages that arrive while the module loads wait for it
  - A module that fails to load answers every request with the reason, so a client's `initialize` fails at once
- **The `worker` transport talks JSON-RPC to the server worker.** `createOpentideClient({ transport: "worker", worker })` speaks to that worker as `stdio` does to the process, so `analyze` works there and gives the CLI's diagnostics. A loaded `module` still highlights in the same thread.
- **A host with no filesystem supplies its workspace on `initialize`.** It goes in `initializationOptions.workspace`, which `createOpentideClient` sends from its `workspace` option.
  - `documents`: object files, indexed as if on disk
  - `objects`: `{ uuid, schema, name }` of objects known by their metadata alone, so a `detection_model` or threat reference to one is not an `invalid_ref`
  - `visibility`: the text of `visibility.toml`
  - An object the client also opens is itself, not a `duplicate_id` of its metadata
- **`@opentide/lsp-client` and `@opentide/lsp-worker` ship as JavaScript with declarations.** Each package's `exports` point at `dist/`, and a pack holds only those files and the licences ([#167](https://github.com/opentidehq/language-server/issues/167)). A release publishes both to npm at its version, with npm trusted publishing, once the repository enables it.

#### Editor features

- **A Tide object's document symbols are an outline tree.** The tree holds the object, each top-level section, each `configurations.<platform>` block and each query with its language ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - API: `opentide_tide::outline`
- **ATT&CK ids and object UUIDs are document links.** Technique and tactic ids (`T1059.001`, `TA0002`) link to attack.mitre.org, and the UUID of another object links to its file ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - API: `opentide_tide::{document_links, attack_url}`
- **Objectives and threats show how many rules use them.** A lens on the UUID says `N rules use this objective` and runs `opentide.showReferences` with `[uri, position, locations]`, which the client registers ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - API: `opentide_tide::reference_lens`
- **`source.fixAll.opentide` applies every suggestion at once.** When the client asks for source actions, every suggestion of the document comes as one edit ([#185](https://github.com/opentidehq/language-server/issues/185)).
- **Inlay hint labels lead to the object they name.** Ctrl-click on a hint opens the object ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - API: `TideInlay` carries the object's `uuid` and `path`
- **`workspace/diagnostic` reports object files nobody has open.** A client that pulls gets the findings of every closed object file, `duplicate_id` and `invalid_ref` among them ([#185](https://github.com/opentidehq/language-server/issues/185)).
- **Diagnostics carry a docs link, tags, related information and version.** Each is for a client that reads it ([#185](https://github.com/opentidehq/language-server/issues/185)):
  - `codeDescription.href`: the code's section of opentide's diagnostics reference
  - The `Deprecated` tag on deprecations
  - `relatedInformation`: the other file of a `duplicate_id`
  - The document `version` on a published set
- **Queries in Tide YAML are embedded regions of their grammar.** The Tide TextMate grammar marks each query whose path fixes its language as `meta.embedded.block.<id>`; Elastic queries, whose language follows sibling keys, are left to semantic tokens ([#171](https://github.com/opentidehq/language-server/issues/171)).
  - KQL: `configurations.{sentinel,defender_for_endpoint}.query`
  - SPL: `configurations.splunk.{query,search}`
  - Lucene: `configurations.carbon_black_cloud.query`
  - Falco: `configurations.sysdig.condition`
  - The highlights zip ships `generated/package-contributions.json` with the `embeddedLanguages` map
  - HighlightSpec is 0.3.0; no capture changed

#### Configuration TOML

- **Configuration TOML is a language, `opentide-config`, checked by opentide.** `.opentide/configurations/**/*.toml`, `visibility.toml` included, is `opentide-config` whatever id the editor sends ([#158](https://github.com/opentidehq/language-server/issues/158)). `opentide lsp start` installs opentide's own check, so the editor reports what `opentide validate` reports ([opentidehq/opentide#730](https://github.com/opentidehq/opentide/issues/730)).
  - Each finding sits on the key its `field_path` names, or on the block's `[[header]]` when the key is missing, and the message names the path
  - Editing one configuration file re-checks the others that are open, so a status added to `deployment.toml` clears `sharing.toml`
  - A checker that fails gives one `config_check_failed` warning
  - `opentide-lsp` on its own has no checker, so it reports nothing for these files
  - There is no TOML highlighting: the editor's TOML grammar stays
  - The editor samples associate the glob and start `opentide lsp start` for it
- **Configuration TOML has hover and completion from the host's schemas.** Hover shows a key's title, type, description, allowed values and default, never the value; completion offers the keys a table may still take, table names and allowed values ([#158](https://github.com/opentidehq/language-server/issues/158)). `opentide-lsp` on its own has no schemas, so it offers neither.
- **Hosts plug configuration checks and schemas into the engine's API.** The engine does not check these files itself: it places what the host's checker finds and reads the host's schemas ([#158](https://github.com/opentidehq/language-server/issues/158)).
  - `opentide_analysis::set_configuration_checker`, `install_configuration_schemas`
  - `opentide_analysis::config`: `ConfigRequest`, `ConfigIssue`, `configuration_diagnostics`, `configuration_hover`, `configuration_completions`, `configuration_path`
  - `LanguageId::Config`, `Severity::parse`, `opentide_lsp::serve`

#### Carbon Black

- **`cbc_unknown_field` warns on a misspelt Carbon Black field.** A field within two edits of a catalog field gets the warning, with that field as the suggestion (`process_nmae` → `process_name`), in `configurations.carbon_black_cloud.query` and `system: carbon_black_cloud` hunts ([#162](https://github.com/opentidehq/language-server/issues/162)). The upper-case regexp hint still fires on every field, tokenized or not.
  - API: `opentide_lucene::carbon_black`, `codes::CBC_UNKNOWN_FIELD`
- **Hover and completion know Carbon Black's process search fields.** `catalogs/carbon_black/fields.toml` lists 76, with their types, descriptions and the values a few allow, each attested by Carbon Black's Python SDK or pySigma's Carbon Black pipeline ([#162](https://github.com/opentidehq/language-server/issues/162)). Completion offers them, or a field's values after `field:`, and no longer offers ECS fields there: they are Elastic's.
  - API: `opentide_lucene::{hover_dialect, completions_dialect}`
- **`opentide-lsp analyze --platform` picks a query file's dialect or schema.** `--platform carbon_black_cloud` checks a raw `.lucene` file in the Carbon Black dialect, and `--platform defender_for_endpoint` checks KQL against the Defender schema ([#162](https://github.com/opentidehq/language-server/issues/162)).

### Changed

- **The protocol host runs on `lsp-server` 0.10 and `lsp-types` 0.97.** It is the stack rust-analyzer uses, with no async runtime, and each method is a typed handler ([#90](https://github.com/opentidehq/language-server/issues/90), [#185](https://github.com/opentidehq/language-server/issues/185)).
  - Params that do not deserialize get `InvalidParams` (-32602)
  - A request with `"id": null` gets `InvalidRequest` (-32600) with `id: null`, where it got `MethodNotFound`
  - The capabilities are built from the client's
  - `positionEncoding` is advertised as `utf-16`
  - On native targets, stdio and `--listen` read on a thread of their own; `serve` and wasip1 read on the caller's

### Fixed

#### Protocol host

- **Edits after a multi-byte character no longer crash the server.** An incremental edit after `日本`, `é` or an emoji read the editor's UTF-16 column as a byte offset and sliced inside the character ([#178](https://github.com/opentidehq/language-server/issues/178)).
- **The server follows the LSP lifecycle** ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - Before `initialize`: a request gets `ServerNotInitialized`, and a notification is dropped
  - After `shutdown`: a request gets `InvalidRequest`, and nothing is published
  - A second `initialize` gets `InvalidRequest`
  - `opentide-lsp --stdio` exits 0 after `shutdown`, and 1 when the client exits or closes the stream without it
  - API: `serve_with_status` and `run_stdio_status` return whether the session ended cleanly; `serve` and `run_stdio` are unchanged
- **Bad frames and failing handlers no longer end the session** ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - A body that is not JSON, or not a message (a batch, for example), gets `-32700` or `-32600` with `id: null`
  - `content-length` is accepted in any case, a message without `jsonrpc` is answered, and `"id": null` is echoed
  - A handler that panics fails its own request with `InternalError`, where the server exited with 101
- **VS Code no longer shows every diagnostic twice.** The server pushed diagnostics and offered them for pulling; a client that pulls (`textDocument.diagnostic`) and can be asked to pull again (`workspace.diagnostics.refreshSupport`) only pulls, and any other client gets them pushed ([#185](https://github.com/opentidehq/language-server/issues/185)). Pulled items carry the same `data` (field path, suggestion) as pushed ones.
- **The server keeps up with typing.** Each document state is analysed once, where a VS Code keystroke ran about ten analyses, and twenty queued edits are analysed and published once ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - Publish, pull, semantic tokens, code actions, symbols, lenses and links share one analysis
  - Messages that arrive while a request runs are handled as one batch
  - A request the batch cancels gets `RequestCanceled`
  - A request for a document a later edit in the batch changes gets `ContentModified`: semantic tokens, code actions, inlay hints, pulled diagnostics, lenses, links
- **The server asks clients to refresh when workspace files change.** After `visibility.toml`, a configuration file, a catalog or an object on disk changes, a client that can refresh gets `workspace/{semanticTokens,inlayHint,codeLens}/refresh`, and one that pulls `workspace/diagnostic/refresh` ([#185](https://github.com/opentidehq/language-server/issues/185)).
- **The server follows what the client can do** ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - Hover and completion documentation is plain text for a client that renders no Markdown
  - A space opens no completion list in Tide YAML
  - An edit whose version is not newer than the document's is ignored

#### Editor features

- **Definition, references and document highlight work after an emoji.** They found no UUID after a multi-byte character on the line; highlight and workspace-symbol ranges and selection-range line ends are in UTF-16 too ([#185](https://github.com/opentidehq/language-server/issues/185)). A closed file's workspace symbol points at its `name`, not at `0:0`.
- **After an emoji, completion and hover use the right column.** Completion and KQL hover counted characters, not the UTF-16 units the editor counts ([#178](https://github.com/opentidehq/language-server/issues/178)). So did SPL hover ([#185](https://github.com/opentidehq/language-server/issues/185)).
- **Definition and references find no UUID past a line's end.**
- **`completionItem/resolve` returns the client's item with documentation added.** It returned another item, without the `textEdit` and `filterText`, so VS Code, which resolves the focused item before inserting it, appended a dotted ES|QL or Kibana field (`process.parent.name`) after the typed prefix ([#185](https://github.com/opentidehq/language-server/issues/185)).
- **Resolved completion documents a Tide value from its own field.** `completionItem/resolve` reads the field from the item's `data`, not the first field with that value ([#185](https://github.com/opentidehq/language-server/issues/185)).
- **Code actions follow the request.** Quick fixes are built from the diagnostics the client sends back (their `data`), name the diagnostic and are preferred, and `context.only` is honoured ([#185](https://github.com/opentidehq/language-server/issues/185)). The fix that creates `visibility.toml` is offered only to a client that can create files.
- **Completion and hover work right after an injected query.** With the cursor after the query's last character, where it sits while the author types, they found no query, in every language.

#### Workspace files

- **Non-Tide YAML is no longer analysed as a Tide object.** Editors send every YAML file as `yaml`, so `.github/workflows/ci.yml` got `schema_validation` and `.pre-commit-config.yaml` got `filename_slug` ([#185](https://github.com/opentidehq/language-server/issues/185)). A YAML document is read when:
  - the editor names it `opentide-yaml`
  - it is under an `objects/` folder
  - its `metadata` names a Tide schema (`schema: rule::1.0`), which covers object folders that `paths.toml` moves
- **A `.toml` file outside `.opentide/configurations/` is no longer read.** The server analysed `Cargo.toml` or `pyproject.toml` as Tide YAML when an editor sent it.
- **The server reads only `<root>/objects`.** A root without `objects/` had every YAML file under it read on each request, so `/tmp` gave false `duplicate_id` errors ([#185](https://github.com/opentidehq/language-server/issues/185)). Symlinked directories are not entered, so a link back up the tree no longer indexes each object many times, and `opentide-lsp analyze` shares the walk.
- **The server watches configuration TOML, generated catalogs and object YAML.** A referenced objective deleted on disk is an `invalid_ref` in the open rule at once ([#185](https://github.com/opentidehq/language-server/issues/185)).
- **Object files are read and indexed once, not per request.** Hover on a 1,000-object workspace takes under 1 ms instead of a 73 ms median ([#181](https://github.com/opentidehq/language-server/issues/181)).
  - A file changed on disk is read again when the client's file watcher reports it, or when the editor closes it
  - The server asks to watch `**/*.{yaml,yml}`
  - Without a file watcher, each request re-reads the files and re-indexes only those whose text changed
  - API: `WorkspaceHost::indexed_objects` lets any host hand the engine an index it keeps
- **Windows: `file:` URIs and walked paths name the same file.** `file:///c%3A/Users/u/det` is `c:\Users\u\det` and `file://server/share/r.yaml` is the UNC path `\\server\share\r.yaml`, where the server gave `c:/Users/...` and dropped the UNC host ([#185](https://github.com/opentidehq/language-server/issues/185)).
  - API: `opentide_lsp::uri::{uri_to_path, path_to_uri}`
- **Windows: a file is not its own `duplicate_id` in `analyze`.** `opentide-lsp analyze` reported one when the file's path mixed `/` and `\`; the language server never did.

#### Query languages

- **SPL analysis no longer hangs on some broken queries.** In an error-recovered tree, the "never closed" message and the previous-token lookup could loop forever, freezing the language server ([#179](https://github.com/opentidehq/language-server/issues/179)).
- **EQL: a backslash before a multi-byte character no longer panics.** The invalid-escape error covers the whole escaped character (`"D:\\日本"`, `"x\\é"`) and names it, not its first byte ([#180](https://github.com/opentidehq/language-server/issues/180)). A wrong span anywhere gives a short range, never a crash.
  - API: `opentide_core::offset_to_position` and `LineIndex::position` count an offset inside a character from its start instead of panicking
- **Signature help and completion no longer panic on wide characters.** In EQL and ES|QL signature help, and in the language server's completion, a character wider than one byte before the name being typed (`wehrEÖndsWith(`, `= Öabs(`, `where éAccount`) caused a panic ([#182](https://github.com/opentidehq/language-server/issues/182)).
- **Query analysis is much faster.** Each highlight query is compiled once per process, not on every analysis, where it cost more than the analysis itself: SPL takes 0.14 ms per query instead of 9.6, and KQL 4 ms instead of 16 ([#181](https://github.com/opentidehq/language-server/issues/181)).

## [0.8.0] - 2026-11-03

Sysdig Secure rules are checked as Falco loads them: a `configurations.sysdig` block's condition, macros, exceptions and output, with Falco highlighting, hover and completion. Sentinel's `alert.techniques` takes ATT&CK v18 ids.

### Added

- **Falco rule conditions get highlighting, hover and completion.** Falco is the language of Sysdig Secure's `configurations.sysdig` block (sysdig-1.0, [RFC 0014](https://github.com/opentidehq/specifications/blob/main/rfcs/0014-sysdig-falco-platform.md), [opentide#143](https://github.com/opentidehq/opentide/issues/143)).
  - Language id: `falco` (`.falco`)
  - Engine crate: `opentide-falco`
  - Highlighting: `falco.tmLanguage.json` and `highlights/queries/falco/`, with no HighlightSpec capture added
- **A Sysdig block is checked as Falco loads it.** `configurations.sysdig.condition`, `macros[].condition`, `output` and `exceptions` are checked with the block's own `macros` and `lists` and the fields of its `source`. Verdicts follow libsinsp's filter parser and compiler and Falco's rule loader, and match `falco --validate` of Falco 0.45.2 except where `docs/FALCO.md`, the conformance matrix, says.
- **What Falco refuses is an error.** `falco_unknown_field` is a field of a catalogued source the catalogue does not know, in the condition, `val()`, transformers, exception fields or the output, and `falco_parse_error` includes an empty condition.
  - `falco_parse_error`, `falco_unknown_field`, `falco_field_argument`
  - `falco_operator_type`, `falco_value_type`, `falco_invalid_regex`
  - `falco_transformer`, `falco_rhs_field`
  - `falco_unknown_event`, `falco_misplaced_list`, `falco_append_condition`
  - `falco_output_syntax`, `falco_exception`
- **What depends on the agent or tenant is a warning.** An undefined macro or list, or a tuning of a rule the Falco default rules lack, may be one Sysdig manages, so the engine warns where Falco OSS refuses it. Advice is a warning too.
  - `falco_unknown_macro`, `falco_unknown_list`, `falco_unknown_rule`
  - `falco_unknown_source`, `falco_newer_syntax`
  - `falco_regex_simple`, `falco_field_as_value`, `falco_transformer_as_value`
  - `falco_deprecated_field`, `falco_unsafe_na_check`, `falco_no_evttype`
- **Sysdig block constraints are reported on their fields.** The engine reports them natively, as opentide names them.
  - `sysdig_rule_shape`, `sysdig_tuning_keys`, `sysdig_priority`, `sysdig_source`
  - `sysdig_exception_shape`, `sysdig_list_in_value`
  - `sysdig_definition_name`, `sysdig_definition_duplicate`
  - `sysdig_definition_order`, for macros
  - `sysdig_list_self_reference` (warning): a list naming itself
- **Field, event and default-rule catalogues come from Falco's own sources.** They are libsinsp's field tables with their types and flags, the driver's event and syscall tables, the plugin READMEs (k8saudit, cloudtrail, okta, github, gcpaudit, json, k8smeta, container) and the Falco default rules' macros and lists.
- **Macros, lists and tunings resolve as Falco loads them.** Block lists follow Falco's load order; default macros, lists and rules come from the first file that defines them (stable, incubating, then sandbox), and hover shows differing later ones. A tuning is judged on the default rule's condition with it appended (`falco_no_evttype`).
- **Falco completion follows the cursor.** Items are filtered by the word typed and carry a `textEdit` over the whole dotted prefix (`proc.ex`), also right after the end of a scalar.
  - at a check: fields, block macros and default macros
  - after a field: the operators, with modifiers, its type accepts
  - after an operator: the values of `evt.type`, `evt.dir`, `fd.type`, `fd.l4proto` and `evt.category`
  - inside `in (`, `pmatch (`, `intersects (` and modified operators' lists: block, then default lists
  - after `%` in the output: fields

### Changed

- **`configurations.sentinel.alert.techniques` takes ATT&CK v18 ids.** Microsoft Sentinel is aligned to ATT&CK 18, so the bundled Tide catalog gives the field the ATT&CK 18.1 techniques rather than ATT&CK 20.0's, and another value, such as `T1685` (ATT&CK v19), is `vocab_unknown` ([opentidehq/opentide#686](https://github.com/opentidehq/opentide/issues/686), specifications `platform-sentinel` 1.2). A rule's own `techniques` and the objective and threat ATT&CK fields are unchanged.
- **The bundled Tide catalog lists `configurations.sysdig`.** The block is `platform::sysdig::1.0`, regenerated from opentide with [opentidehq/opentide#733](https://github.com/opentidehq/opentide/issues/733) and [opentidehq/opentide#732](https://github.com/opentidehq/opentide/issues/732) together.

## [0.7.1] - 2026-11-03

Declared datasets carry their columns: in the corrected `visibility::1.0`, a log source's `name` is its table, sourcetype or index pattern, and the columns it lists feed the query checks, hover and completion.

### Upgrade

- If your `visibility.toml` uses the opentide 0.20.0 keys, write one `[[logsources]]` entry per table, sourcetype or index pattern, with it as the `name`: those keys declare nothing.

### Breaking

- **`visibility.toml` follows the corrected `visibility::1.0`.** A log source's `name` is its dataset: the KQL table for `sentinel` and `defender_for_endpoint`, the sourcetype for `splunk`, the index pattern for `elastic` ([#146](https://github.com/opentidehq/language-server/issues/146), [specifications#63](https://github.com/opentidehq/specifications/issues/63)). Once a workspace has a log source for a platform, an undeclared table, sourcetype or index pattern of that platform is reported.
  - the opentide 0.20.0 keys `tables`, `indexes`, `sourcetypes`, `macros`, `indices`, `data_views` and `ecs` declare nothing
  - Splunk indexes and macros, and Elastic data views, are no longer declarable
  - `ecs = true` no longer makes an index ECS: ECS checks run on `logs-*` data streams
- **The declared-dataset API takes no dataset kind.**
  - `DatasetKind` has `Tables`, `Sourcetypes` and `Indices` only, with `DatasetKind::of_system`
  - `DeclaredDatasets::status`, `names` and `declares` take no kind, and neither does the function `declare_dataset`
  - `DeclaredDatasets::from_names` takes `(platform, names)`
  - `opentide_ecs::data_view_not_declared` is gone

### Added

- **A log source may list its dataset's columns.** `[logsources.columns]` is keyed by column name, each `{ type, description }`; columns on a name with `*` apply to every dataset it matches, merged with an exact entry's, which wins on a same-named column ([#146](https://github.com/opentidehq/language-server/issues/146)). `docs/kql/columns.md` has the details.
  - KQL: a declared table with columns is checked like a documented one (`kql_unknown_column`, `kql_type_mismatch`)
  - KQL: they extend a catalog table's columns, replacing a same-named one's type and description
  - Elastic: fields are mapped for their index pattern, so a declared field is not `ecs_unknown_field` and its type is checked for `ecs_type_mismatch`
  - hover and completion show them, Splunk fields included
  - API: `DeclaredDatasets::sources`; `Catalog::for_workspace` and `opentide_ecs::with_declared_fields` apply them

### Changed

- **The declare-it quick fix appends a `[[logsources]]` entry.** Titled `Add a [[logsources]] entry declaring 'X' to visibility.toml`, it writes `name`, an empty `description` and `system`, and never edits an existing entry.
- **The bundled Tide catalog takes the current ATT&CK group labels.** `threat.actors.name` says `[Enterprise] APT28` where it said `[Mobile] APT28`; the values `threat::1.0` accepts are unchanged, as it still pins `actors::1.1`.

### Fixed

- **KQL `project-away`, `project-keep` and `project-reorder` accept column patterns.** `*`, `User*` and `*Id` are globs over the input columns, as in Kusto, not a `kql_parse_error`, so Sentinel's threat-intelligence idiom `| project-reorder *, IsActive, ...` parses ([#148](https://github.com/opentidehq/language-server/issues/148)). A pattern is never `kql_unknown_column`; `docs/kql/columns.md` says what each operator keeps.
- **A document starting with a UTF-8 byte-order mark is analysed.** Its YAML failed to parse, so no query was checked and the object was missing from the workspace index ([#150](https://github.com/opentidehq/language-server/issues/150)). The engine, server and CLI drop the mark, and positions are those of the text after it; a `visibility.toml` starting with one parses too.
  - engine: `opentide_tide::analyze`, `analyze_queries`, `extract_injections`, `index_object`, hover and completion
  - server: open documents and workspace files
  - CLI: `analyze` and `highlight`
  - API: `opentide_core::strip_bom` and `strip_bom_at`
- **Under declared tables, an unknown table is `kql_unknown_table` again.** It takes the profile's severity (a warning under `sentinel`, an error under `defender_for_endpoint`) and a message naming the declaration (`declare it for sentinel in visibility.toml`); only a catalog table the workspace does not declare is `kql_table_not_declared` ([#147](https://github.com/opentidehq/language-server/issues/147)). Defender's error gets the declare-it quick fix.
- **An undeclared lower-case KQL table is no longer silently accepted.** Once a workspace declares tables for the platform, names are checked whatever their case; without declarations, a lower-case name is checked only when it ends in `_CL`, as others may be workspace functions ([#149](https://github.com/opentidehq/language-server/issues/149)).
  - never tables: `let` bindings and tabular parameters
  - never tables: functions the engine knows (`_GetWatchlist`)
  - never tables: ASIM parsers, including names in their form (`_Im_*`, `im*`)
  - checked like any other: a name starting with `_`

## [0.7.0] - 2026-11-02

Queries are checked against the tables and columns they read: every Azure Monitor Logs, Defender XDR and ASIM table for KQL, the whole CIM for SPL, ECS for Elastic, and the datasets a workspace's `visibility.toml` declares.

### Added

#### KQL

- **The `sentinel` profile knows every Azure Monitor Logs table.** It knows all 943 with their columns, the Defender XDR tables the Defender XDR connector streams into a workspace, and the ASIM parsers and ingest-time `ASim*Logs` tables, so `NTANetAnalytics` or `DeviceProcessEvents` is no longer unknown ([#113](https://github.com/opentidehq/language-server/issues/113)). Attribution is in `NOTICE`.
- **KQL tracks columns through a query.** At every operator the engine knows the columns, their types and the operator that made each one, through `let`, `union`, `join`, `summarize` and the other column operators, and hover on a column shows its type and that operator ([#112](https://github.com/opentidehq/language-server/issues/112)). API: `opentide_kql::columns`; `docs/kql/columns.md` has the details.
- **`kql_unknown_column` (error) for a misspelt or missing column.** It reports a near miss of a documented column (`DstPortNumbr` suggests `DstPortNumber`), a name that is not a column after `project`, `summarize`, `distinct` or `count`, and one `project-away` or `project-rename` removed ([#113](https://github.com/opentidehq/language-server/issues/113)). Below an unknown source, `evaluate` or an unmodelled operator, nothing is reported.
- **`kql_type_mismatch` (error) for an operator a column's type lacks.** Kusto does not define `EventID has "46"`, `TimeGenerated > "2024-01-01"` or `Account between ("a" .. "b")` for those columns' documented types. Equality is not checked: Kusto accepts `EventID == "4688"`.
- **KQL hover and completion show a column's description.** It is the first sentence of the Azure Monitor Logs reference's description; in a `union` or `join`, hover describes a column from its own side's table, and on an ASIM column shows its class and schema with the schema's documentation link ([#139](https://github.com/opentidehq/language-server/issues/139)).
- **KQL function calls take named arguments.** `_Im_NetworkSession(starttime=ago(1d), dstportnumber=22)` parses (part of [#109](https://github.com/opentidehq/language-server/issues/109) A3), and ASIM parser parameters get signature help.
- **`kql_deprecated_operator` (warning) for legacy operator spellings.** `containscs`, `notcontains` and `notcontainscs`, which Kusto still parses, suggest `contains_cs`, `!contains` and `!contains_cs` ([#125](https://github.com/opentidehq/language-server/issues/125)).
- **A `defender_for_endpoint` hunt is checked against Defender's tables.** Each query knows its platform as a `configurations` key, the block's for a rule query and the entry's `system` for a hunt, and the platform picks the KQL profile and Lucene dialect for hover, completion and diagnostics.
  - API: `InjectedQuery::platform` and `QueryReport::platform`
  - API: `opentide_tide::hunt_query_language` maps a hunt's `system` (and Elastic `language`) to its language

#### SPL

- **SPL knows every CIM data model, dataset and field.** After `tstats ... from datamodel=`, `| datamodel`, `| from datamodel:` or `| pivot`, a near miss is an error: `spl_unknown_datamodel_field` for a field (`Processes.proces_name` suggests `Processes.process_name`), `spl_unknown_datamodel` for a data model or dataset ([#115](https://github.com/opentidehq/language-server/issues/115)). Completion offers lineage-prefixed fields and CIM's expected values; fields a site adds, and fields after `drop_dm_object_name`, are not checked.
- **Codes for SPL that Splunk accepts but that does nothing.** `spl_parse_error` means Splunk's own parser rejects the query, and a form it accepts that does nothing, returns nothing or searches for literal words has a code of its own ([#135](https://github.com/opentidehq/language-server/issues/135)). Each was checked against Splunk 10.6.1; `docs/spl/search-syntax.md` lists them.
  - `spl_empty_command`: a command with no arguments; a warning, or an error for `stats` and `| inputlookup`; `head`, `spath`, `fillnull` and `tojson` have defaults and are not reported
  - `spl_empty_stage` (warning): a trailing `|`, which Splunk ignores
  - `spl_command_without_pipe` (error): a query starting with a command but no `|`, which the fix adds; a command word followed by one term or none (`tstats`, `delete user`) is not reported, nor is `search ...`
- **`spl_search_operator` (error) for search comparisons that never match.** `==`, `<>`, `=>`, `=<` or `!~` in a search clause never matches in Splunk, so a detection that uses one never fires; the quick fix rewrites `==`, `<>`, `=>` and `=<` to `=`, `!=`, `>=` and `<=` ([#136](https://github.com/opentidehq/language-server/issues/136)). `=~` is a warning; `docs/spl/search-syntax.md` lists the clauses checked.
- **SPL knows the Machine Learning Toolkit commands.** `fit`, `apply`, `score`, `summary`, `listmodels` and `deletemodel` are in the catalog, marked `app = "MLTK"`, with hover and completion ([#123](https://github.com/opentidehq/language-server/issues/123)).

#### Elastic

- **Elastic queries over ECS indices are checked against ECS.** Where every index a query reads holds ECS documents (`logs-*` data streams, or indices a log source marks `ecs = true`), ES|QL, EQL, Kibana KQL and Lucene fields are checked ([#116](https://github.com/opentidehq/language-server/issues/116)).
  - `ecs_type_mismatch` (error): what Elasticsearch rejects, such as a wildcard on an `ip` field
  - `ecs_unknown_field` (warning): a near miss under an ECS field set, `process.nmae` for `process.name`

#### Declared datasets

- **`visibility.toml` declares a workspace's own datasets.** Each log source names tables, indexes, sourcetypes, macros, index patterns or data views, and a declared table is known ([#114](https://github.com/opentidehq/language-server/issues/114), [opentide#695](https://github.com/opentidehq/opentide/issues/695)). The server reads `.opentide/configurations/visibility.toml` at start-up and on every change, in the editor or on disk (it registers a file watcher), and checks every open document again.
  - `*` in a declared name matches any run of characters
  - text that is not TOML yet keeps the declarations in use
  - API: `opentide_analysis::Catalog.visibility`, `install_visibility` and `opentide_core::datasets`
- **Undeclared datasets warn once the platform has declarations.** Each warning has a code action that declares the dataset in `visibility.toml`, and a workspace that declares nothing sees no change.
  - `kql_table_not_declared`: a table the workspace does not declare ([#114](https://github.com/opentidehq/language-server/issues/114))
  - `spl_dataset_not_declared`: an undeclared `index=`, `sourcetype=` or base-search macro ([#115](https://github.com/opentidehq/language-server/issues/115))
  - `elastic_dataset_not_declared`: a rule's `index`, `threat.index`, `data_view_id` or ES|QL `FROM` no declaration covers, also in `analyze_queries` ([#116](https://github.com/opentidehq/language-server/issues/116))
- **`opentide_core::codes` has the codes for the dataset tiers.**
  - KQL: `kql_table_not_declared`, `kql_unknown_column`, `kql_type_mismatch`
  - SPL: `spl_unknown_datamodel`, `spl_unknown_datamodel_field`, `spl_dataset_not_declared`
  - Elastic: `ecs_type_mismatch`, `ecs_unknown_field`, `elastic_dataset_not_declared`

### Changed

- **Under `sentinel`, an unknown table is a `kql_unknown_table` warning.** The engine cannot see a workspace's tables, so a custom `_CL` or connector table failed every `opentide validate` since opentide 0.19.0 ([#111](https://github.com/opentidehq/language-server/issues/111), part of [#110](https://github.com/opentidehq/language-server/issues/110)). The message suggests declaring it in `visibility.toml`, a misspelt known table (`SigninLog`) keeps its suggestion, and `defender_for_endpoint` still reports an error.
  - API: `opentide_kql::Catalog` has a `profile` field, and its `TableRow` a `documented` one
- **A `union` leg is checked like a pipeline's source.** Under `union isfuzzy=true` it is not.
- **The SPL grammar accepts what Splunk's parser accepts.** A query that does not start with `|` is search terms, as Splunk runs it, while a word after a `|` is still a command, so a leading `tstats count ...` is no longer `spl_unknown_command` or `spl_parse_error` ([#135](https://github.com/opentidehq/language-server/issues/135)). `| | stats` and `| index=a` stay syntax errors, and these parse:
  - `where`, `search`, `fields`, `eventstats`, `streamstats`, `sistats`, `stats` and `lookup` with no arguments
  - `| inputlookup` with no table, as the first command
  - a trailing `|`
- **SPL searches parse comparison operators as Splunk does.** In a base search, `search`, a subsearch and `inputlookup ... where`, `==`, `<>`, `=>`, `=<` and `!~` parse with or without a term on either side and get `spl_search_operator`, a lint rather than a syntax error ([#136](https://github.com/opentidehq/language-server/issues/136)). `tstats ... where` still rejects them, as Splunk does.
- **A `|` inside `TERM(` or `(` ends the SPL stage.** As in Splunk, `TERM(x|y)` runs the command `y)`; a `|` inside quotes, comments, macros or a subsearch's `[ ]` does not ([#136](https://github.com/opentidehq/language-server/issues/136)).
- **`spl_unknown_command` is a warning, unless one edit from a command.** An app on the search head can add commands (DECRYPT2's `decrypt`, MISP42's `mispsearch`), and `opentide validate` failed on searches that run ([#123](https://github.com/opentidehq/language-server/issues/123)). A near miss (`statz`) stays an error with its suggestion, and `stast` suggests `stats`, not `stash`: an adjacent swap counts less than one edit.

### Fixed

#### Tide queries

- **Queries come from the YAML structure, not lines saying `query:`.** A Splunk notable's drilldown search (`configurations.splunk.actions.notable.drilldown.search`, a `$token$` template) is no longer analysed as the rule's `configurations.splunk.search`, nor is a `query:` or `search:` nested anywhere else under a platform block ([#118](https://github.com/opentidehq/language-server/issues/118)).
- **Each response hunt is analysed in its `system`'s language.** Whatever the order of its keys, a hunt in `response.procedure.searches[]` is reported at its own path (`response.procedure.searches.0.query`), not as the rule's `configurations.<system>.query`; a `system` that is not a platform identifier (`Sentinel`, `Splunk ES`) is free text and is not analysed ([#118](https://github.com/opentidehq/language-server/issues/118)).
- **Folded and multi-line queries are analysed as their YAML value.** A folded (`>`, `>-`) or indentation-indicated (`|2`) block scalar, and a plain scalar below its key or over several lines, are analysed as the value, not as the text `>-` ([#118](https://github.com/opentidehq/language-server/issues/118)). Diagnostics map back through the folding to their line and column.
- **A quoted query is analysed as its value.** `query: "SecurityEvent\n| take 1\n"`, as `yaml.safe_dump` writes one, or a single-quoted query over several lines has its escapes decoded and lines folded instead of being analysed as source text ([#105](https://github.com/opentidehq/language-server/issues/105)).

#### KQL

- **`kql_join_summarize_before_project` no longer fires for `summarize`.** `summarize` returns only the columns it names, and projecting before `arg_max(T, *)` would change its result ([#109](https://github.com/opentidehq/language-server/issues/109) B3). A `join` warns only on a wide input: an earlier `summarize`, `distinct` or `count`, or a `let` ending in `project`, `summarize` or `distinct`, narrows it; the code keeps its name.
- **`kql_where_not_first` skips a `where` on a column the source lacks.** That covers a column a `join` brought in from its right side or an earlier operator made ([#109](https://github.com/opentidehq/language-server/issues/109) B2), and a pipeline that starts from a `let` is not a table reference.
- **KQL typed literals such as `datetime(...)` parse as literals.** `datetime(2024-01-01 10:00:00)`, `timespan(1d)`, `time(0s)`, `long(null)`, `double(0)`, `guid(...)` and the other `bool`, `int`, `real` and `decimal` forms were `kql_unknown_function`, and a date with a space or a `T` also a `kql_parse_error` ([#125](https://github.com/opentidehq/language-server/issues/125), [#109](https://github.com/opentidehq/language-server/issues/109)). As in Kusto, the value runs to `)` on the same line.
- **KQL forms Kusto accepts parse.** Their columns are tracked too (part of [#109](https://github.com/opentidehq/language-server/issues/109) A3).
  - a doubled quote in a verbatim string: `@'it''s'`
  - `.[...]` access on a dynamic value: `d.["a.b"]`, `d.[0].n`
  - quoted identifiers wherever a column is read or named: `['c']`, `["Display Name"]`
  - `parse-where`, which makes the same columns as `parse`
  - `distinct` with named expressions and `*`: `distinct b = tolower(a)`, `distinct *`
- **`externaldata` parses wherever a tabular expression may start.** That is a `let` value, a pipeline source and inside `in ((...))`; without its URI list it is still a syntax error ([#125](https://github.com/opentidehq/language-server/issues/125)).
- **A tabular parameter is a table inside its function body.** With `(T:(x:string))` or `(T:(*))`, `T | where ...` was `kql_unknown_table 'T'` ([#125](https://github.com/opentidehq/language-server/issues/125)).
- **`union` takes calls as legs, and `containscs` parses.** A call such as `g("a")` in `union isfuzzy=true g("a"), g("b")` is a leg ([#125](https://github.com/opentidehq/language-server/issues/125)).
- **KQL operators with their own syntax parse.** Each was a `kql_parse_error` ([#125](https://github.com/opentidehq/language-server/issues/125)):
  - `range x from 1 to 3 step 1`, also as a source
  - `project-reorder x asc` and `top-nested 3 of x by count()`
  - `fork (take 1) (take 2)` and `facet by x`
  - `sample-distinct 1 of x` and `partition by x (take 1)`
  - `scan ... with (step s: x == 1;)`

#### SPL

- **SPL search clauses from deployed detections parse.** The base search, `search`, `tstats ... where` and subsearches no longer report `spl_parse_error` on these forms, while upper-case `AND`, `OR` and `NOT` stay reserved ([#120](https://github.com/opentidehq/language-server/issues/120)):
  - `TERM()` and `CASE()` contents, raw, even without the `)`
  - `tstats ... by PREFIX(src=)` and `by _time span=1h` (`PREFIX(src=)` is still an error as a `where` term)
  - a quoted field (`"a.b"=x`) or one holding `-` or `{}`
  - values such as `earliest=-1h@h`, `latest=now()` and `host=S-RC*`
  - `IN` with a space-separated list
  - a search that starts with a quoted phrase or `NOT`
- **SPL `eval` and `where` expressions from deployed detections parse.** They no longer report `spl_parse_error` on these, and `*` stays multiplication ([#121](https://github.com/opentidehq/language-server/issues/121)):
  - `.` concatenates, as in `a."-".b`
  - `true()`, `false()`, lower-case `like` and `!` for negation
  - an assignment to a quoted (`"a.b"=`) or dynamic (`{f}=`) field
  - `foreach` templates as names: `<<FIELD>>`, `r<<MATCHSTR>>`
  - a subsearch or a `$token$` for a value
- **SPL command arguments from deployed detections parse.** A known command is never a syntax error because its arguments are not modelled, while `rename a as`, `stats values(` and `lookup t` with no field still are ([#122](https://github.com/opentidehq/language-server/issues/122)).
  - case-insensitive keywords: `rename a as b`, `stats ... BY`
  - field names with `-`, `{}`, `@` and `$`: `a{}.b`, `t-include.csv`
  - globs and doubled or trailing commas: `values(*) as *`, `rename DNS.* as *`
  - one rule for `stats`, `eventstats`, `streamstats`, `chart`, `timechart`, `geostats` and the `si` forms, reused by `tstats`
  - a macro for a field, table or aggregate, and a quoted name for a by-field
- **An SPL comment may span lines.** It may also open with more than three backticks; a second line was reported as `unknown SPL command`.
- **SPL commands Splunk rejects without arguments are syntax errors again.** `append`, `top`, `rare`, `transaction`, `bin`, `geostats` and 42 other catalogued commands (`xyseries`, `regex`, `iplocation`, `rest`, `metadata`, ...) were accepted with none, and `geostats` with a `by` clause and no aggregate is an error too ([#135](https://github.com/opentidehq/language-server/issues/135)).
- **SPL syntax errors point at the bad token.** Every error ran from the query's first line to its end; `spl_parse_error` marks the first bad token of each error region (`SPL syntax error: unexpected '.'`), an unclosed `(` or `[`, or a missing token, at most five per query ([#119](https://github.com/opentidehq/language-server/issues/119)). Unbalanced parentheses say so, on the parenthesis.
- **`spl_unknown_command` is reported only in command position.** That is after a `|` or first in the query or a subsearch, outside an error region; a word error recovery stranded, such as `dest` in `| lookup t-x.csv key AS dest OUTPUT c AS m`, was reported as an unknown command ([#119](https://github.com/opentidehq/language-server/issues/119)).
- **`spl_wildcard` and `spl_leading_not` look only at the base search.** They describe the cost of reading the index, so a later `| search NOT outcome="Failure"` is no longer flagged, and `field=*`, the existence check, is never `spl_wildcard`, though a bare `*` term still is ([#124](https://github.com/opentidehq/language-server/issues/124)). A leading or mid-token wildcard is flagged only when no `index=`, `sourcetype=`, `source=`, `host=`, `TERM()`, `PREFIX()` or macro narrows the read.

## [0.6.0] - 2026-10-29

A host API lets opentide compile the engine into its Python package, each Tide object is checked against the schema revision it names, and `@opentide/lsp-client` works on stdio, a browser worker and WASI.

### Upgrade

- If you use `@opentide/lsp-client`'s `worker` transport, pass the `opentide-wasm` module you load with `@opentide/lsp-worker` as `module`.

### Breaking

- **The `worker` transport takes `module` instead of reading a global.** `@opentide/lsp-client`'s `worker` transport calls the `opentide-wasm` module it is given ([#14](https://github.com/opentidehq/language-server/issues/14)).

### Added

#### Hosts and crates

- **`opentide-analysis` has a host API for the `opentide` Python package.** opentide drives the engine through it ([opentide#332](https://github.com/opentidehq/opentide/issues/332), [#16](https://github.com/opentidehq/language-server/issues/16)).
  - `analyze_queries`: every query of a Tide object, finding or not, with language, YAML path, place, diagnostics
  - `analyze_query`: one query with its platform's profile (Defender KQL, Carbon Black Lucene, an ES|QL stack)
  - `install_catalog`: a workspace's Tide field and deprecation catalogs in place of the bundled ones
  - `analyze_with_index`: one workspace index across files
  - `VERSION`
- **Hosts control and inspect the engine's Tide catalogs.** A host that generates them from its own models, as opentide does, is never behind the snapshot compiled in, even after `initialize` finds no workspace catalog, and can tell whether the engine it bundles matches its models.
  - `opentide_analysis::set_default_catalog`: replaces the bundled catalogs process-wide while no workspace catalog is installed ([opentide#677](https://github.com/opentidehq/opentide/issues/677))
  - `opentide_lsp::use_host_catalogs()`: keeps `initialize` from replacing them with a committed workspace copy
  - `opentide_analysis::bundled_catalog()`: the compiled-in catalogs, as their files hold them ([#99](https://github.com/opentidehq/language-server/issues/99))
- **`opentide-analysis` re-exports every type its functions use.** A host, such as the `opentide` Python package or an editor, depends on it alone, and its crates.io page shows a usage example.
- **`opentide-lsp` is also a library.** `opentide_lsp::run_stdio` serves the protocol from a host's own process.
- **`opentide_core::codes::ALL` lists every diagnostic code.** `codes::describe` gives each one a sentence, for hosts that explain a code (`opentide explain`).
- **`cargo binstall opentide-lsp` installs the release binary.** It downloads the binary for the target instead of compiling the workspace.

#### Tide objects

- **Each Tide object is checked against its schema revision.** The revision its `metadata.schema` names sets the required fields, so a `rule::1.1` without `description` is reported, and a key the revision does not define is a `schema_validation` error, except legacy spellings opentide accepts ([#98](https://github.com/opentidehq/language-server/issues/98)). Catalogs keyed by family, from an older `opentide generate schemas`, still load.
- **Every catalog field with an enum is checked (`vocab_unknown`).** The check covered a hand-picked few, which left out `response.alert_severity`, `objective.type`, `objective.composition.strategy` and the signals' fields ([#98](https://github.com/opentidehq/language-server/issues/98)).
- **`recommended_field_missing` (warning) for a field the templates ask for.** It reports a missing field `opentide validate` does not require, such as a rule's `configurations` and `response`: the catalog's `required` follows what validation requires, and such fields are `recommended`.
- **The server reads the workspace's generated field catalog.** `.opentide/lsp/catalogs/generated/fields.json`, which `opentide generate schemas` writes, is read with `deprecations.json`, by `opentide-lsp analyze` too, so hover, completion and vocabulary checks follow the workspace's schemas, custom vocabulary included. A catalog that does not parse is reported on stderr, and the bundled one is used.

### Changed

- **The bundled Tide catalogs come from opentide 0.18.0's own generator.** `opentide.generation.lsp_catalog`, which `opentide generate schemas` also runs, generates them instead of a copy of it ([#100](https://github.com/opentidehq/language-server/issues/100)), and hover shows the field descriptions 0.18.0 added.
- **The other library crates point to `opentide-analysis` on crates.io.** Their pages say they are engine components.
- **The workspace deprecation overlay is process-wide.** A host that analyzes on several threads sees the one it installed; it was per thread.

### Fixed

#### Tide objects and queries

- **A rule's `severity: High` is no longer `vocab_unknown`.** Without a generated workspace catalog, the bundled one, from opentide 0.16.1, checked a rule's severity against the threat severity scale; opentide 0.18.0's takes `alert_severity` values.
- **The shape check reads YAML as opentide does.**
  - a `<<` merge key fills the fields it merges instead of being an unknown key
  - a key that is not a string (`1: x`) is not a field
  - a bad enum value in a later list item is reported there, once per item
  - a quoted, non-ASCII or flow-mapping unknown key is placed on its key, not the file's top
- **A quoted query key is still a query.** `"query": |` or `'sentinel':` left the query unchecked.
- **Positions after non-ASCII text in a block-scalar query are correct.** A diagnostic after `é` or an accented comment in a `query: |` pointed too far right and could spill onto the next line, as did semantic tokens and hover. An injected query's span starts at its text, not at its first line's indentation.
- **An indentation-indicated query block no longer panics.** That is a `query: |2` whose later line is indented less than the first and holds a multi-byte character.
- **A KQL query may start with `search` or `find`.** `search "mimikatz"`, `search in (SecurityEvent) "x"` and `find in (T) where ...` were a `kql_parse_error`; only `T | search ...` parsed.

#### Workspaces and clients

- **Workspace paths with a space or a drive letter work.** `rootUri` and document URIs are percent-decoded, and `file:///c%3A/...` becomes `c:/...`, so the server finds the workspace's objects and catalogs; the locations it returns are percent-encoded.
- **One unreadable workspace file no longer drops the object index.** A file that was not UTF-8 or not readable made the stdio server report every reference to another object as `invalid_ref`, and `analyze` on a Tide object fail; that file is left out and the rest of the workspace resolves.
- **`opentide-lsp analyze` on a query file ignores the directories around it.** Outside a workspace, a `.kql`, `.spl`, `.esql`, `.eql`, `.kuery` or `.lucene` file walked its grandparent directory, so one YAML file there that was not UTF-8 failed the command.
- **`@opentide/lsp-client` works on all three transports.** `analyze` returned no diagnostics, `wasi` did nothing and `legend()` lacked `markdown.*` and `macro` ([#14](https://github.com/opentidehq/language-server/issues/14)). A transport that cannot answer rejects, as does an unknown language id.
  - `stdio`: keeps one `opentide-lsp --stdio` running and calls `opentide/analyze` and `opentide/highlight`
  - `worker`: calls the `opentide-wasm` module
  - `wasi`: runs the `wasm32-wasip1` CLI under `node:wasi`, passed as `wasi`

## [0.5.0] - 2026-10-26

ES|QL, EQL, Kibana KQL and Lucene rules get the same editing support as KQL and SPL, and the server installs from crates.io with `cargo install opentide-lsp`.

### Added

- **ES|QL, EQL, Kibana KQL and Lucene get editing support.** Kibana KQL is `kuery`; each has a grammar, with highlighting, diagnostics, hover, completion, signature help, and injection into Tide rule queries ([#88](https://github.com/opentidehq/language-server/pull/88)).
- **An Elastic Common Schema field catalog for the Elastic engines.**
- **Every crate is published to crates.io.** `cargo install opentide-lsp` installs the server.
- **GitHub Releases carry one binary per target, named for it.**

### Changed

- **Every crate's version is the release version.** The internal crates are pinned to it.

### Removed

- **This repository no longer builds a Python wheel.** The Python bindings, and the `opentide` command that wraps the server, live in [opentidehq/opentide](https://github.com/opentidehq/opentide).

## [0.4.0] - 2026-10-23

KQL and SPL close the grammar and catalog gaps that a comparison with Microsoft's Kusto.Language and Splunk's own parser found.

### Added

- **KQL parses named aggregates, `mv-expand`, `make-series`, tabular `let` and more.** Multi-value lists, `between`, dynamic literals, member and index access, `mv-apply`, `evaluate`, `datatable`, operator options, tabular functions, `materialize` and `toscalar` parse too; every Sentinel rule in the corpus parses.
- **The KQL catalog adds 32 functions and 17 plugins.** They come from Microsoft Learn, and 15 deprecated aliases warn `kql_deprecated_function`.
- **SPL parses multiple aggregations, leading macros and boolean groups.** `tstats where` in search syntax and field lists parse too, and SPL knows searchbnf aliases and `Risk.All_Risk`.

### Changed

- **Tide catalogs are generated from opentide 0.16.1** ([#75](https://github.com/opentidehq/language-server/pull/75)).
- **The project is spelled opentide, and Opentide in class names** ([#74](https://github.com/opentidehq/language-server/pull/74)).

### Fixed

- **KQL `evaluate` plugins are checked against the plugin catalog.**
- **KQL `let`-bound names are no longer flagged as unknown.**
- **SPL `dedup` requires a field.**

## [0.3.0] - 2026-09-29

KQL and SPL signatures follow Microsoft Learn and the Splunk Search Reference, and slow query shapes warn, with vendor citations.

### Added

- **Slow KQL and SPL query shapes warn, with vendor citations.** They are a late `where`, unscoped `search` or `union`, wildcard tables, `join` or `summarize` before `project`, leading and mid-token wildcards, and truncating subsearches ([#61](https://github.com/opentidehq/language-server/pull/61)).
- **SPL completion, hover and signature help from Search Reference arguments** ([#60](https://github.com/opentidehq/language-server/pull/60)).
- **Standalone `.kql` and `.spl` files are first-class documents** ([#59](https://github.com/opentidehq/language-server/pull/59)).
- **Tide lists and public KQL and SPL faults are validated** ([#53](https://github.com/opentidehq/language-server/pull/53)).

### Changed

- **KQL signatures and operator options follow Microsoft Learn's syntax.** Each item's syntax comes with its parameter docs ([#62](https://github.com/opentidehq/language-server/pull/62)).

### Fixed

- **Tide YAML keys keep one color at every nesting depth** ([#58](https://github.com/opentidehq/language-server/pull/58)).

## [0.2.0] - 2026-09-24

Tide hover, completion and highlighting come from opentide 0.5.0's schema export, and deprecated fields warn.

### Added

- **Tide fields resolve by schema family and YAML path.** They are generated from opentide 0.5.0.
- **Deprecated Tide fields warn, with a workspace overlay.** The overlay lives at `.opentide/lsp/catalogs/`.
- **KQL columns, SPL macros and CIM models, signature help.** The KQL columns are Sentinel's and Defender's, and SPL also covers `tstats`.
- **Markdown is highlighted inside Tide description, analysis and recommendation blocks.**
- **Six LSP features, from folding to document highlights.**
  - folding
  - selection ranges
  - workspace symbols
  - code actions
  - inlay hints
  - document highlights
- **GitHub Releases carry the highlights zip and native binaries.**

### Fixed

- **Every incremental edit applies.**
- **Closing a document clears its diagnostics.**
- **SPL `tstats` `as` and `where` are highlighted.**

## [0.1.0] - 2026-09-16

The first working server serves KQL, SPL and Tide YAML over stdio and WASM, with the highlighting spec every editor shares.

### Added

- **I/O-free KQL and SPL engines on vendored tree-sitter grammars.** Their catalogs come from Microsoft Learn and the Splunk Search Reference.
- **Tide YAML with the UUID graph.** KQL and SPL are injected into rule queries.
- **A frozen HighlightSpec with generated editor maps.** Semantic tokens use the standard LSP legend.
- **Stdio and WASM hosts, with Zed, Helix and Neovim samples.**

[Unreleased]: https://github.com/opentidehq/opentide/compare/v1.6.0...HEAD
[1.6.0]: https://github.com/opentidehq/opentide/releases/tag/v1.6.0
[1.5.2]: https://github.com/opentidehq/opentide/releases/tag/v1.5.2
[1.5.1]: https://github.com/opentidehq/opentide/releases/tag/v1.5.1
[1.5.0]: https://github.com/opentidehq/opentide/releases/tag/v1.5.0
[1.4.1]: https://github.com/opentidehq/opentide/releases/tag/v1.4.1
[1.4.0]: https://github.com/opentidehq/opentide/releases/tag/v1.4.0
[1.3.1]: https://github.com/opentidehq/opentide/releases/tag/v1.3.1
[1.3.0]: https://github.com/opentidehq/opentide/releases/tag/v1.3.0
[1.2.0]: https://github.com/opentidehq/opentide/releases/tag/v1.2.0
[1.1.0]: https://github.com/opentidehq/opentide/releases/tag/v1.1.0
[1.0.0]: https://github.com/opentidehq/opentide/releases/tag/v1.0.0
[0.16.1]: https://github.com/opentidehq/language-server/compare/v0.16.0...v0.16.1
[0.16.0]: https://github.com/opentidehq/language-server/compare/v0.15.0...v0.16.0
[0.15.0]: https://github.com/opentidehq/language-server/compare/v0.14.0...v0.15.0
[0.14.0]: https://github.com/opentidehq/language-server/compare/v0.13.0...v0.14.0
[0.13.0]: https://github.com/opentidehq/language-server/compare/v0.12.1...v0.13.0
[0.12.1]: https://github.com/opentidehq/language-server/compare/v0.12.0...v0.12.1
[0.12.0]: https://github.com/opentidehq/language-server/compare/v0.11.0...v0.12.0
[0.11.0]: https://github.com/opentidehq/language-server/compare/v0.10.0...v0.11.0
[0.10.0]: https://github.com/opentidehq/language-server/compare/v0.9.1...v0.10.0
[0.9.1]: https://github.com/opentidehq/language-server/compare/v0.9.0...v0.9.1
[0.9.0]: https://github.com/opentidehq/language-server/compare/v0.8.0...v0.9.0
[0.8.0]: https://github.com/opentidehq/language-server/compare/v0.7.1...v0.8.0
[0.7.1]: https://github.com/opentidehq/language-server/compare/v0.7.0...v0.7.1
[0.7.0]: https://github.com/opentidehq/language-server/compare/v0.6.0...v0.7.0
[0.6.0]: https://github.com/opentidehq/language-server/compare/v0.5.0...v0.6.0
[0.5.0]: https://github.com/opentidehq/language-server/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/opentidehq/language-server/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/opentidehq/language-server/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/opentidehq/language-server/compare/v0.1.0...v0.2.0
[0.1.0]: https://github.com/opentidehq/language-server/releases/tag/v0.1.0
