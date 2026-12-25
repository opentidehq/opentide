---
title: "Languages"
description: "The query languages the engine knows, with each language's grammar rules, fixtures and highlight captures."
---

# Languages

SQL is out of scope. There is no `opentide-sql`. (Exabeam's SQL-like advanced operators are part of the specified `exabeam` language, not a SQL dialect: see [Exabeam](#exabeam).)

## KQL

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| kql.let | `let_statement` | `let_statement__valid`, `let_statement__invalid` | `keyword` |
| kql.where | `where_operator` | `where_operator__valid` | `keyword` |
| kql.project | `project_operator` | `project_operator__valid` | `keyword` |
| kql.project-away | `project_away_operator` | `project_away_operator__valid` | `keyword` |
| kql.project-rename | `project_rename_operator` | `project_rename_operator__valid` | `keyword` |
| kql.extend | `extend_operator` | `extend_operator__valid` | `keyword` |
| kql.summarize | `summarize_operator` | `summarize_operator__valid` | `keyword` |
| kql.join | `join_operator` | `join_operator__valid` | `keyword` |
| kql.union | `union_operator` | `union_operator__valid` | `keyword` |
| kql.parse | `parse_operator` | `parse_operator__valid` | `keyword` |
| kql.parse-where | `parse_where_operator` | `parse_where_operator__valid`, `parse_where_operator__invalid` | `keyword` |
| kql.lookup | `lookup_operator` | `lookup_operator__valid` | `keyword` |
| kql.take | `take_operator` | `take_operator__valid` | `keyword` |
| kql.limit | `limit_operator` | `limit_operator__valid` | `keyword` |
| kql.sort | `sort_operator` | `sort_operator__valid` | `keyword` |
| kql.distinct | `distinct_operator` | `distinct_operator__valid` | `keyword` |
| kql.render | `render_operator` | `render_operator__valid` | `keyword` (warning `kql_render_not_valid`) |
| kql.control | `control_command` | `control_command__valid` | `error` (`kql_control_command_unsupported`) |
| kql.pipe | `"\|"` | `take_operator__valid` | `operator.pipe` |
| kql.function | `function_call` | `function_call__valid` | `function` |
| kql.named-argument | `named_argument` | `named_argument__valid` | `variable` |
| kql.quoted-identifier | `quoted_identifier` | `quoted_identifier__valid`, `quoted_identifier__invalid` | `variable` |
| kql.column-pattern | `column_pattern` | `column_pattern__valid` | `variable` |
| kql.string | `string` | `string__valid` | `string` |
| kql.number | `number` | `number__valid` | `number` |
| kql.comment | `comment` | `comment__valid` | `comment` |
| kql.function-definition | `function_definition` | `function_definition__valid` | `variable` (parameters), `type` |
| kql.datatable | `datatable_expression` | `datatable_expression__valid` | `keyword` |
| kql.option | `operator_option` | `operator_option__valid` | `keyword` |
| kql.hint | `hint_option` | `hint_option__valid` | `keyword` |
| kql.mv-apply | `mv_apply_operator` | `mv_apply_operator__valid` | `keyword` |
| kql.make-series | `make_series_operator` | `make_series_operator__valid` | `keyword` |
| kql.evaluate | `evaluate_operator` | `evaluate_operator__valid` | `keyword` |
| kql.search source | `search_source` | `search_source__valid` | `keyword` |
| kql.set | `expression_list` | `expression_list__valid` | `punctuation.bracket` |
| kql.between | `range` | `range__valid` | `operator` |
| kql.member | `member_expression` | `member_expression__valid` | `property` |
| kql.index | `index_expression` | `index_expression__valid` | `punctuation.bracket` |
| kql.dynamic | `dynamic_literal` | `dynamic_literal__valid` | `type` |
| kql.materialize | `materialize_expression` | `materialize_expression__valid` | `function.builtin` |
| kql.toscalar | `toscalar_expression` | `toscalar_expression__valid` | `function.builtin` |
| kql.typed-literal | `typed_literal` | `typed_literal__valid`, `typed_literal__invalid` | `constant` |
| kql.externaldata | `externaldata_expression` | `externaldata_expression__valid`, `externaldata_expression__invalid` | `keyword` |
| kql.range | `range_operator` | `range_operator__valid` | `keyword` |
| kql.top-nested | `top_nested_operator`, `top_nested_clause` | `top_nested_operator__valid` | `keyword` |
| kql.sample-distinct | `sample_distinct_operator` | `sample_distinct_operator__valid` | `keyword` |
| kql.fork | `fork_operator`, `fork_branch` | `fork_operator__valid` | `keyword` |
| kql.facet | `facet_operator` | `facet_operator__valid` | `keyword` |
| kql.partition | `partition_operator` | `partition_operator__valid` | `keyword` |
| kql.scan | `scan_operator`, `scan_step` | `scan_operator__valid` | `keyword` |

Control commands are parsed so the engine can reject them. They are not valid detections.

Names are case-sensitive, as in Kusto ([#3405](https://github.com/opentidehq/opentide/issues/3405)). The catalog matches an operator, function, aggregation, plugin, table or ASIM parser by its exact name. A name that matches one only when case is ignored is an error, and the exact spelling is its suggestion:

- `| WHERE` is `kql_unknown_operator`.
- `ToLower(…)`, `TAKE_ANY(…)`, `DATETIME(…)` and `evaluate BAG_UNPACK(…)` are `kql_unknown_function`.
- `securityevent` and `_im_networksession` are `kql_table_misspelt`.

A name the query binds with `let`, or that the workspace declares exactly in `visibility.toml`, is not reported.

## SPL

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| spl.bare | `bare_search` | `bare_search__valid` | `property` |
| spl.search | `search_command` | `search_command__valid` | `keyword` |
| spl.where | `where_command` | `where_command__valid` | `keyword` |
| spl.eval | `eval_command` | `eval_command__valid` | `keyword` |
| spl.stats | `stats_command` (`stats`, `eventstats`, `streamstats`, `sistats`, `chart`, `timechart`, `sichart`, `sitimechart`, `geostats`) | `stats_command__valid` | `keyword` |
| spl.rex | `rex_command` | `rex_command__valid` | `keyword` |
| spl.table | `table_command` | `table_command__valid` | `keyword` |
| spl.rename | `rename_command` | `rename_command__valid` | `keyword` |
| spl.fields | `fields_command` | `fields_command__valid` | `keyword` |
| spl.dedup | `dedup_command` | `dedup_command__valid` | `keyword` |
| spl.sort | `sort_command` | `sort_command__valid` | `keyword` |
| spl.head | `head_command` | `head_command__valid` | `keyword` |
| spl.tail | `tail_command` | `tail_command__valid` | `keyword` |
| spl.join | `join_command` | `join_command__valid` | `keyword` |
| spl.lookup | `lookup_command` | `lookup_command__valid` | `keyword` |
| spl.makemv | `makemv_command` | `makemv_command__valid` | `keyword` |
| spl.mvexpand | `mvexpand_command` | `mvexpand_command__valid` | `keyword` |
| spl.tstats | `tstats_command` | `tstats_command__valid` | `keyword` |
| spl.unknown | `unknown_command` | `unknown_command__valid` | `error` (`spl_unknown_command`) |
| spl.pipe | `"\|"` | `head_command__valid` | `operator.pipe` |
| spl.search-group | `search_group` | `search_group__valid` | `punctuation.bracket` |
| spl.field-name | `field_name` | `field_name__valid` | `variable` |
| spl.dedup-option | `dedup_option` | `dedup_option__valid` | `keyword` |
| spl.search-expression | `search_expression` | `search_expression__valid` | `operator` (`AND`, `OR`, `NOT`) |
| spl.field-value | `field_value` | `field_value__valid` | `property` |
| spl.search-word | `search_word` | `field_value__valid` | `variable` |
| spl.in | `in_clause` | `in_clause__valid` | `operator` |
| spl.term | `term_clause` | `term_clause__valid` | `function.builtin` |
| spl.case | `case_clause` | `case_clause__valid` | `function.builtin` |
| spl.prefix | `prefix_clause` | `prefix_clause__valid` | `function.builtin` |
| spl.comment | `comment` | `comment__valid` | `comment` |
| spl.fillnull | `fillnull_command` | `fillnull_command__valid` | `keyword` |
| spl.foreach | `foreach_command` | `foreach_command__valid` | `keyword` |
| spl.spath | `spath_command` | `spath_command__valid` | `keyword` |
| spl.tojson | `tojson_command` | `tojson_command__valid` | `keyword` |
| spl.inputlookup | `inputlookup_command` | `inputlookup_command__valid` | `keyword` |
| spl.outputlookup | `outputlookup_command` | `outputlookup_command__valid` | `keyword` |
| spl.chart-where | `chart_where` | `chart_where__valid` | `keyword` |
| spl.by | `by_clause` | `stats_command__valid.eventstats` | `keyword` |
| spl.aggregate | `aggregate_item` | `stats_command__valid.eventstats` | `function` |
| spl.rename-item | `rename_item` | `rename_item__valid` | `keyword` (`as`) |
| spl.lookup-field | `lookup_field` | `lookup_field__valid` | `keyword` (`as`, `output`, `outputnew`) |
| spl.option | `command_option` | `command_option__valid` | `property` |
| spl.comparison | `comparison` | `command_option__valid` | `property` |
| spl.arguments | `argument_list` | `command_option__valid` | `variable` |

Authored text is tokenized as written. An implicit leading `| search` is a Splunk runtime default, not a rewrite of the source.

## ES|QL

Language id `esql` (`.esql`). Commands and keywords are case-insensitive. The catalog in `data/catalogs/esql/` records each command's and function's `applies_to` lifecycle from the pinned Elasticsearch docs. `esql_unavailable` is an error for snapshot-only commands and information for anything an 8.19 cluster lacks or that is still in technical preview.

Each catalog row also lists the release lines (8.19, 9.0 … 9.6) whose own grammar and definitions accept it, and the engine keeps the same sets for forms that are not names (`RENAME new = old`, `LIKE (…)`, `::failures`, `??`, the `m` unit, subqueries, `where(` with no space). `opentide_esql::analyze` checks against every supported line: information when an older line lacks a form, a warning when the newest line does too (the 8.19-only `FROM x [METADATA …]` and `COMPLETION … WITH endpoint`, functions removed after a release). `analyze_with(source, Some(target))` checks one declared line (`StackTarget::parse("9.5")`, `"serverless"`) and warns when it lacks a form. `::type` names no release accepts are `esql_unknown_type` errors. Block comments nest as in Elasticsearch (`src/scanner.c`). `opentide_esql::output_columns` returns the query's column names when `KEEP` or `STATS` fixes them, and `None` when they depend on the index.

`esql_pattern` checks `LIKE` and `RLIKE` patterns: `LIKE` escapes only `\*`, `\?`, and `\\`, and an `RLIKE` pattern gets Lucene's `RegExp` checks (`lucene_regexp` below). `esql_expression_depth` is an error past 400 nested expressions, which every release rejects, and a warning from 301. A `::` selector other than `data` or `failures` is an `esql_parse_error`, and so is an index name in `FROM` or `TS` with a character Elasticsearch refuses in one (`logs/a`); date math names (`<logs-{now/d}>`) are taken, and names on a remote cluster or left out with `-` are not checked.

The string of `KQL("…")` and `QSTR("…")` is a query of its own (`src/embedded.rs`), when it is a literal: a parameter or `CONCAT(…)` is left alone.

- `KQL()` is read as Elasticsearch's KQL (`opentide_kuery::elasticsearch`, "Kibana KQL" below) and `QSTR()` as Elastic Lucene, with their codes (`kuery_*`, `lucene_*`). Findings, their suggestions and the highlight are mapped through the string's escapes.
- `QSTR()` runs leniently, so a regexp Lucene refuses and a value its ECS field cannot hold are warnings (the clause matches nothing); with `{"lenient": false}` they are errors. With `{"default_field": …}` a value without a field is not reported.
- `esql_unavailable`: 8.19 has an older KQL grammar. It refuses a list of values (`a:(1 or 2)`) and searches for `a:not 1` as text. 9.0 has today's grammar from 9.0.7 and 9.1 from 9.1.4.
- The ECS checks read the query's fields where the `FROM` indices hold ECS documents. Hover and completion inside the string are the inner language's, ECS fields included (`opentide_esql::query_at`), also in a string not closed yet.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| esql.change-point | `change_point_command` | `change_point_command__valid`, `change_point_command__invalid` | `keyword` |
| esql.comment | `comment` | `comment__valid`, `comment__invalid` | `comment` |
| esql.completion | `completion_command` | `completion_command__valid`, `completion_command__invalid` | `keyword` |
| esql.dedup | `dedup_command` | `dedup_command__valid`, `dedup_command__invalid` | `keyword` |
| esql.dense-vector | `dense_vector_command` | `dense_vector_command__valid`, `dense_vector_command__invalid` | `keyword` |
| esql.dissect | `dissect_command` | `dissect_command__valid`, `dissect_command__invalid` | `keyword` |
| esql.drop | `drop_command` | `drop_command__valid`, `drop_command__invalid` | `keyword` |
| esql.enrich | `enrich_command` | `enrich_command__valid`, `enrich_command__invalid` | `keyword` |
| esql.eval | `eval_command` | `eval_command__valid`, `eval_command__invalid` | `keyword` |
| esql.explain | `explain_command` | `explain_command__valid`, `explain_command__invalid` | `keyword` |
| esql.fill-null | `fill_null_command` | `fill_null_command__valid`, `fill_null_command__invalid` | `keyword` |
| esql.fork | `fork_command` | `fork_command__valid`, `fork_command__invalid` | `keyword` |
| esql.from | `from_command` | `from_command__valid`, `from_command__invalid` | `keyword` |
| esql.function-call | `function_call` | `function_call__valid`, `function_call__invalid` | `function` |
| esql.fuse | `fuse_command` | `fuse_command__valid`, `fuse_command__invalid` | `keyword` |
| esql.grok | `grok_command` | `grok_command__valid`, `grok_command__invalid` | `keyword` |
| esql.highlight | `highlight_command` | `highlight_command__valid`, `highlight_command__invalid` | `keyword` |
| esql.in-expression | `in_expression` | `in_expression__valid`, `in_expression__invalid` | `keyword` |
| esql.in-tuple | `in_tuple` | `in_tuple__valid`, `in_tuple__invalid` | `punctuation.bracket` |
| esql.inline-cast | `inline_cast` | `inline_cast__valid`, `inline_cast__invalid` | `operator`, `type` |
| esql.inline-stats | `inline_stats_command` | `inline_stats_command__valid`, `inline_stats_command__invalid` | `keyword` |
| esql.ip-location | `ip_location_command` | `ip_location_command__valid`, `ip_location_command__invalid` | `keyword` |
| esql.is-null-expression | `is_null_expression` | `is_null_expression__valid`, `is_null_expression__invalid` | `keyword`, `constant` |
| esql.join | `join_command` | `join_command__valid`, `join_command__invalid` | `keyword` |
| esql.keep | `keep_command` | `keep_command__valid`, `keep_command__invalid` | `keyword` |
| esql.like-expression | `like_expression` | `like_expression__valid`, `like_expression__invalid` | `keyword` |
| esql.limit | `limit_command` | `limit_command__valid`, `limit_command__invalid` | `keyword` |
| esql.map-expression | `map_expression` | `map_expression__valid`, `map_expression__invalid` | `punctuation.bracket` |
| esql.match-expression | `match_expression` | `match_expression__valid`, `match_expression__invalid` | `operator` |
| esql.metadata | `metadata` | `metadata__valid`, `metadata__invalid` | `keyword`, `constant` |
| esql.metrics-info | `metrics_info_command` | `metrics_info_command__valid`, `metrics_info_command__invalid` | `keyword` |
| esql.mmr | `mmr_command` | `mmr_command__valid`, `mmr_command__invalid` | `keyword` |
| esql.mv-expand | `mv_expand_command` | `mv_expand_command__valid`, `mv_expand_command__invalid` | `keyword` |
| esql.number | `number` | `number__valid`, `number__invalid` | `number` |
| esql.parameter | `parameter` | `parameter__valid`, `parameter__invalid` | `constant` |
| esql.promql | `promql_command` | `promql_command__valid`, `promql_command__invalid` | `keyword`, `string` |
| esql.qualified-interval | `qualified_interval` | `qualified_interval__valid`, `qualified_interval__invalid` | `number`, `constant` |
| esql.registered-domain | `registered_domain_command` | `registered_domain_command__valid`, `registered_domain_command__invalid` | `keyword` |
| esql.rename | `rename_command` | `rename_command__valid`, `rename_command__invalid` | `keyword` |
| esql.rerank | `rerank_command` | `rerank_command__valid`, `rerank_command__invalid` | `keyword` |
| esql.row | `row_command` | `row_command__valid`, `row_command__invalid` | `keyword` |
| esql.sample | `sample_command` | `sample_command__valid`, `sample_command__invalid` | `keyword` |
| esql.set | `set_command` | `set_command__valid`, `set_command__invalid` | `keyword` |
| esql.show | `show_command` | `show_command__valid`, `show_command__invalid` | `keyword` |
| esql.sort | `sort_command` | `sort_command__valid`, `sort_command__invalid` | `keyword` |
| esql.source-subquery | `source_subquery` | `source_subquery__valid`, `source_subquery__invalid` | `punctuation.bracket` |
| esql.stats | `stats_command` | `stats_command__valid`, `stats_command__invalid` | `keyword` |
| esql.string | `string` | `string__valid`, `string__invalid` | `string` |
| esql.ts-collapse | `ts_collapse_command` | `ts_collapse_command__valid`, `ts_collapse_command__invalid` | `keyword` |
| esql.ts | `ts_command` | `ts_command__valid`, `ts_command__invalid` | `keyword` |
| esql.ts-info | `ts_info_command` | `ts_info_command__valid`, `ts_info_command__invalid` | `keyword` |
| esql.unknown | `unknown_command` | `unknown_command__valid`, `unknown_command__invalid` | `error` (`esql_unknown_command`) |
| esql.uri-parts | `uri_parts_command` | `uri_parts_command__valid`, `uri_parts_command__invalid` | `keyword` |
| esql.user-agent | `user_agent_command` | `user_agent_command__valid`, `user_agent_command__invalid` | `keyword` |
| esql.where | `where_command` | `where_command__valid`, `where_command__invalid` | `keyword` |

## EQL

Language id `eql` (`.eql`). Keywords are lowercase and reserved. Elastic Security rejects `join` and relationship (`descendant of`, `child of`, `event of`) queries, so they parse and report `eql_unsupported`.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| eql.any | `any` | `any__valid`, `any__invalid` | `type` |
| eql.comment | `comment` | `comment__valid`, `comment__invalid` | `comment` |
| eql.comparison | `comparison` | `comparison__valid`, `comparison__invalid` | `operator` |
| eql.event-query | `event_query` | `event_query__valid`, `event_query__invalid` | `type`, `keyword` |
| eql.field | `field` | `field__valid`, `field__invalid` | `property` |
| eql.function-call | `function_call` | `function_call__valid`, `function_call__invalid` | `function` |
| eql.join | `join` | `join__valid`, `join__invalid` | `keyword` (error `eql_unsupported`) |
| eql.missing-event-open | `missing_event_open` | `missing_event_open__valid`, `missing_event_open__invalid` | `operator` |
| eql.number | `number` | `number__valid`, `number__invalid` | `number` |
| eql.pipe | `pipe` | `pipe__valid`, `pipe__invalid` | `operator.pipe`, `keyword` |
| eql.predicate-expression | `predicate_expression` | `predicate_expression__valid`, `predicate_expression__invalid` | `operator` |
| eql.relationship | `relationship` | `relationship__valid`, `relationship__invalid` | `error` (`eql_unsupported`) |
| eql.sample | `sample` | `sample__valid`, `sample__invalid` | `keyword` |
| eql.sequence | `sequence` | `sequence__valid`, `sequence__invalid` | `keyword` |
| eql.string | `string` | `string__valid`, `string__invalid` | `string` |
| eql.subquery | `subquery` | `subquery__valid`, `subquery__invalid` | `punctuation.bracket` |
| eql.term-option | `term_option` | `term_option__valid`, `term_option__invalid` | `keyword` |
| eql.time-unit | `time_unit` | `time_unit__valid`, `time_unit__invalid` | `constant` |

Elasticsearch's lexer nests `/* */` comments; the grammar ends a comment at the first `*/`. The engine blanks the inner `/` and `*` of a comment Elasticsearch nests before parsing (byte offsets unchanged), so diagnostics, highlighting, and hover follow Elasticsearch, and it warns `eql_nested_comment`. The vendored grammar used on its own does not nest, so there is no `comment` corpus fixture for nesting.

Checks beyond the grammar: `eql_argument_type` (literal types the Verifier rejects on every release: function arguments, `:`/`in~`/`regex` patterns and arithmetic operands, `cidrMatch` ranges, and an `in` list mixing strings and numbers), `eql_not_boolean` (a string or number literal as a condition), `eql_field_comparison` (both sides of a comparison read fields), `eql_expression_depth` (over 250 levels: rejected by 8.19.17+, 9.3.5+, 9.4.3+, and 9.5, a warning), `eql_runs_ignored` (decimal `runs`), `eql_until_term` (`runs` or `![` on `until`), `eql_regex` (Lucene `RegExp` pitfalls), and the hint `eql_maxspan_missing`. `opentide_eql::sequences` gives each sequence's `maxspan` in milliseconds for rule-level scheduling checks.

## Kibana KQL (kuery)

Language id `kuery` (`.kuery`, alias `kibana-kql`). This is the Kibana Query Language Elastic rules call `language: kuery`, not Microsoft KQL. `or`, `and`, and `not` are case-insensitive keywords; everything else is a literal.

`or`, `and`, and `not` are keywords only with whitespace after them: at the very end of the query or before `)` or `}` they are value text, as in Kibana (`f:a or`, `f:(not)`), while `f:a or ` (trailing space) fails. Engine checks below the grammar:

- `kuery_parse_error` messages name the problem (no implicit `and` in `a:1 b:2`, an unclosed `(` or quote, a missing value or operand). They are not Kibana's PEG messages word for word: the parser (`crates/opentide-kuery/src/parser.rs`) recovers at a different point than Kibana's.
- `kuery_question_mark` (hint): `?` is a literal in KQL, not a single-character wildcard. URL query strings (`/path?x=1`) are skipped.
- `kuery_free_text` (hint): a value with no field searches every field; after `f:a and b` the hint suggests `f:(a and b)`.
- `kuery_looks_like_lucene` (warning): two different kinds of Lucene syntax (ranges, `_exists_`, prefixes, `&&`, regexps, fuzzy or boost, text only Lucene parses) suggest `language: lucene`.

Inside ES|QL's `KQL("…")` Elasticsearch parses the text itself, with another grammar (`src/elasticsearch.rs`, held to answers recorded from 8.19.8 and 9.2.0 in `crates/testdata/oracles/elasticsearch/kql-verdicts.tsv`):

- `and` and `or` bind equally and group to the right (to the left in a value list). `kuery_mixed_operators` (warning) marks the operator from which that differs from Kibana's reading: `a:1 and b:2 or c:3` is `a:1 and (b:2 or c:3)`.
- `not(a:1)` and `not not a:1` parse, and an `and`, `or` or `not` with nothing to join is text (`a:1 and`). The rows a chain of such words selects can differ from the tree's in rare cases; whether the query parses does not.
- `\` escapes fewer characters, U+3000 is white space and a no-break space is not, and a `\u` escape in quotes needs four hex digits.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| kuery.and-list | `and_list` | `and_list__valid`, `and_list__invalid` | `keyword` |
| kuery.and-query | `and_query` | `and_query__valid`, `and_query__invalid` | `keyword` |
| kuery.field | `field` | `field__valid`, `field__invalid` | `property` |
| kuery.field-value-expression | `field_value_expression` | `field_value_expression__valid`, `field_value_expression__invalid` | `property`, `operator` |
| kuery.group | `group` | `group__valid`, `group__invalid` | `punctuation.bracket` |
| kuery.nested-query | `nested_query` | `nested_query__valid`, `nested_query__invalid` | `punctuation.bracket` |
| kuery.not-list | `not_list` | `not_list__valid`, `not_list__invalid` | `keyword` |
| kuery.not-query | `not_query` | `not_query__valid`, `not_query__invalid` | `keyword` |
| kuery.or-list | `or_list` | `or_list__valid`, `or_list__invalid` | `keyword` |
| kuery.or-query | `or_query` | `or_query__valid`, `or_query__invalid` | `keyword` |
| kuery.quoted-string | `quoted_string` | `quoted_string__valid`, `quoted_string__invalid` | `string` |
| kuery.range-expression | `range_expression` | `range_expression__valid`, `range_expression__invalid` | `operator` |
| kuery.unquoted-literal | `unquoted_literal` | `unquoted_literal__valid`, `unquoted_literal__invalid` | `string` |
| kuery.value-expression | `value_expression` | `value_expression__valid`, `value_expression__invalid` | `string` |
| kuery.value-list | `value_list` | `value_list__valid`, `value_list__invalid` | `punctuation.bracket` |

## Lucene

Language id `lucene` (`.lucene`). Elastic's `query_string` syntax: `AND`, `OR`, and `NOT` are operators only in upper case, so lowercase `and`/`or` are terms (`lucene_lowercase_operator`).

Engine checks below the grammar (Elastic dialect unless noted):

- `lucene_regexp`: the body of `/regexp/` is Lucene's own regular-expression grammar. A body Lucene's `RegExp` rejects (`\b`, `\n`, an unclosed `"` or `<`, `(a|)`) is an error; so is one whose determinization exceeds `max_determinized_states` (10000) on both Elasticsearch 8.19 (Lucene 9) and 9.x (Lucene 10). When only one stack rejects it, it is a warning naming that stack. A body too large for opentide to check against 9.x's limit (the check stops at a fixed amount of work, 3 million units, about 30 ms of one construction, as for nested repetitions such as `((a+)+)+` from 14 levels) is a warning that 9.x may refuse it; one only 8.19's check cannot finish gets no finding. `(?:`, `(?i)`, `^`, and `$` are literal text in Lucene (warning), and a body over the default `index.max_regex_length` (1000) is a warning. On an index whose `query_string` is lenient (the default when `index.query.default_field` is `*`), Elasticsearch turns a rejected regexp into a clause that matches nothing instead of failing the search; either way the clause never matches.
- `lucene_fuzzy`: Elasticsearch reads `term~N` as a fuzziness and accepts only `0`, `1`, `2`, `AUTO`, or a bare `~` (error otherwise, including `~3` and `~0.5`, which Lucene alone would clamp or read as a similarity). Phrase slop (`"a b"~5`) is not checked.
- `lucene_range_operator` (warning): `f:> 10` searches `f` for `>`; the value must follow the operator (`f:>10`).
- `lucene_unescaped_slash` (warning): `a/b/c` or `path:/var/log` reads `/b/` or `/var/` as a regexp. An unclosed `/` is a `lucene_parse_error` that says so.
- `lucene_bare_term` (hint; warning for Carbon Black): `f:v w` searches `w` in every field.
- `lucene_looks_like_kuery` (warning): two different kinds of KQL syntax (lower-case operators, `f >= 10`, a leading `not`, text only KQL parses) suggest `language: kuery`.
- Carbon Black Cloud (`configurations.carbon_black_cloud.query`): newlines count as spaces (deploy joins lines), `_exists_`, `f:>v`, and `f\*:` are `lucene_elasticsearch_only` warnings, regexp and fuzzy problems are warnings (the Solr version is not known), and upper-case letters in a regexp under a tokenized field get a hint because Carbon Black matches lower-cased tokens.
- Carbon Black fields come from `data/catalogs/carbon_black/fields.toml`: 76 process search fields with their type, whether a process can hold several values, and the values a few take (`device_os`, `process_integrity_level`). The file says where each field is attested (Carbon Black's Python SDK and pySigma's Carbon Black pipeline). In a Carbon Black query:
  - `cbc_unknown_field` (warning) names a field within two edits of a catalog field and suggests it (`process_nmae` → `process_name`). A field far from every catalog field is left alone: the catalog may lack it.
  - Hover shows a field's type and description, and completion offers the catalog's fields, or a field's values after `field:`. ECS fields are never offered: they are Elastic's. A raw `.lucene` file keeps the Elastic behaviour; `opentide-lsp analyze --platform carbon_black_cloud` checks one in the Carbon Black dialect.
  - The catalog's `tokenized` flag says which fields Carbon Black tokenizes, as its [Search Fields](https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-fields/) mark them (command lines, paths, names and domains); the upper-case regexp hint fires on those fields and nowhere else.
- Graylog (`configurations.graylog.query`, [graylog-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/graylog-1.0.md)): Graylog sends the query to OpenSearch or Elasticsearch `query_string` unchanged, so every Elastic check above applies, without the ECS checks and `lucene_looks_like_kuery`. Graylog's validator compiles every regexp, so a regexp Lucene rejects is an error with or without a field. The dialect adds:
  - `graylog_leading_wildcard` (error): a term that starts with `*` or `?` (`Image:*cmd.exe`, `x:*`, `*`). Graylog refuses it while `allow_leading_wildcard_searches` is off, its default; a regexp with a leading `.*` is the portable form, and `_exists_:f` replaces `f:*`. The engine always reports it; opentide drops it for a tenant that sets `allow_leading_wildcard`.
  - `graylog_regex_unsupported` (error): PCRE syntax Lucene does not have: an inline flag or `(?…)` group (`(?i)`, `(?:`), a lookaround, a backreference (`\1`), `\b`, `\B`. Graylog matches nothing, or refuses `\b` and `\B`. It replaces the `(?…)` advice of `lucene_regexp`, so a construct is reported once.
  - `graylog_open_range` (error): `*` as a range bound (`[1 TO *]`, `{* TO 5}`). Graylog's query validator refuses it, so deploy cannot save the definition; the message gives the rewrite (`bytes:>=1`, `bytes:<5`, `_exists_:bytes`).
  - `graylog_regex_operator` (warning): an unescaped `#`, `&`, `@`, `~`, `<`, or `>` in a regexp (`@` is "any string": `/.*@contoso\.com/` also matches `alicecontoso.com`), outside a class, a quoted literal, and a numeric interval `<n-m>`: Lucene reads it as an operator, and Graylog's validator says OK.
  - `graylog_regex_quote` (warning): a quoted literal (`"…"`) in a regexp. An unpaired `"` is the `lucene_regexp` error.
  - `graylog_double_backslash` (warning): four backslashes in a row. `\\` is already one literal backslash in a Graylog query.
  - `graylog_analyzed_field` (warning): a regexp, wildcard, or range on `message`, `full_message`, or a Graylog Schema field of type `text/standard` (`http_url_analyzed`), which Graylog tokenises. A declared field of `visibility.toml` follows its declared type instead: `text` is analysed, any other type is not.
  - `graylog_schema_field` (warning, suggests a replacement): a field name that is a field of the Graylog Schema in another case or one edit from one (`soruce_ip` → `source_ip`), unless it is likely a field of its own: a plural or singular, the field without or with an underscore (`username`), `http_referer`, a digit, or a letter added, removed or replaced in a word of four letters or fewer (`event_id` beside `event_uid`). The fields are `data/catalogs/graylog/fields.toml`: 292 names with their type, entity, origin (`core`, `derived`, `vendor`, `gim`) and analyser markers, generated by `scripts/engine/sync_graylog_schema.py` from Graylog2/graylog-schema (CC BY-SA 4.0, facts only, pinned commit and `NOTICE` in the catalogue). The schema is open, so a name far from every schema field is custom and passes, and so are the built-in message fields, `_exists_`, a name with a wildcard and a field declared in the `columns` of a `graylog` log source in `visibility.toml` (exact, case-sensitive match). The check is offline and distinct from the tenant's `graylog_unknown_field`.
  - Not checked: the schema's `loweronly` fields. Graylog lower-cases the query string for them when it searches, so a term in upper case still matches (hover says so). The GIM fields' enum values (`gim_event_category`, `gim_event_type`) are not in the schema repository, so there is no `graylog_gim_value`.
  - Hover and completion know Graylog's message fields (`message`, `full_message`, `source`, `timestamp`, `streams`, `gl2_source_input`, `gl2_source_node`, `gl2_message_id`), the Graylog Schema's fields (type, entity, origin, `loweronly` and analyser notes, written here) and `_exists_`, and offer no ECS field. A field a `graylog` log source declares in `visibility.toml` is shown as declared (type, log source, description; it wins over a schema field of the same name) and offered by completion once, with the detail `<type> (visibility.toml)`. `opentide-lsp analyze --platform graylog` checks a `.lucene` file in the Graylog dialect.
  - `crates/testdata/oracles/graylog/` holds probes with the verdicts of Graylog 7.2.2 and 6.3.5's `POST /api/search/validate` (`scripts/engine/oracles/graylog/probes.py`); `crates/opentide-lucene/tests/graylog_verdicts.rs` holds the dialect to them: an error exactly where Graylog says ERROR, except the silent failures above and two validator gaps it lists.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| lucene.boolean-query | `boolean_query` | `boolean_query__valid`, `boolean_query__invalid` | `keyword` |
| lucene.boost | `boost` | `boost__valid`, `boost__invalid` | `number` |
| lucene.field-query | `field_query` | `field_query__valid`, `field_query__invalid` | `property` |
| lucene.fuzzy | `fuzzy` | `fuzzy__valid`, `fuzzy__invalid` | `number` |
| lucene.group | `group` | `group__valid`, `group__invalid` | `punctuation.bracket` |
| lucene.modified-clause | `modified_clause` | `modified_clause__valid`, `modified_clause__invalid` | `operator` |
| lucene.phrase-query | `phrase_query` | `phrase_query__valid`, `phrase_query__invalid` | `string` |
| lucene.range-query | `range_query` | `range_query__valid`, `range_query__invalid` | `keyword`, `number` |
| lucene.regexp-query | `regexp_query` | `regexp_query__valid`, `regexp_query__invalid` | `string` |
| lucene.star | `star` | `star__valid`, `star__invalid` | `operator` |
| lucene.term-query | `term_query` | `term_query__valid`, `term_query__invalid` | `string` |
| lucene.wildcard-term | `wildcard_term` | `wildcard_term__valid`, `wildcard_term__invalid` | `string` |

## Falco

Language id `falco` (`.falco`). Falco rule conditions, which Sysdig Secure runs: `configurations.sysdig.condition`, `macros[].condition`, and `output` in Tide (sysdig-1.0). Verdicts follow the sources Falco runs, not documentation; `docs/engine/FALCO.md` is the conformance matrix.

- **Syntax** is a port of libsinsp's filter parser (`crates/opentide-falco/src/parser.rs`, falcosecurity/libs `filter/parser.cpp`): keywords matched as prefixes, word operators (`contains`, `startswith`, ...) that need a blank after them, `not(`, operator modifiers (`= anyof (a, b)`, `startswith oneof (...)`), multi-argument transformers (`join`, `concat`, `getopt`) with transformer lists and a trailing argument (`getopt(proc.args, "nt:")[t]`), hex and exponent numbers, both quote styles with libsinsp's escapes, and its recursion limit. All 571 expressions of libs' parser tests agree, messages included (`crates/testdata/conformance/libsinsp/parser.json`).
- **Compile checks** follow libsinsp's filter compiler (`compile.rs`): field resolution class by class with each field's argument rules, operator and type (`flt_is_comparable`), values parsed as the field's type, transformer types and arity, right-hand side fields, and libsinsp's compile warnings. All 326 filters of libs' compiler tests agree (`compiler.json`).
- **Falco's rule loader** (`loader.rs`, `check.rs`, `event_types.rs`, `exceptions.rs`): lists expand as text before the parse, macros resolve by name, a tuning is appended to the tuned rule's condition, exceptions are validated and compiled as Falco writes them, output templates format as libsinsp's formatter reads them, deprecated fields and `<NA>` checks warn, and a syscall rule that cannot be narrowed to a few event types warns.

The field catalogue is generated from libsinsp's own field tables (types and flags) and the plugin READMEs, and the event and syscall names from the driver tables (`scripts/engine/sync_falco_catalog.py`). The block's `source` picks the fields (`syscall` default; `k8s_audit`, `aws_cloudtrail`, `okta`, `github`, `gcp_auditlog`, and Sysdig's `awscloudtrail`, whose fields are the names a tenant's field reference serves for it, `data/catalogs/sysdig/fields.toml` from `scripts/engine/sync_sysdig_catalog.py`); a Sysdig block's `syscall` reads Sysdig's profile of it, libsinsp's fields plus the agent's, keyed `syscall+sysdig`; its `macros` and `lists` are in scope, as deploy expands them.

Errors are what Falco refuses to load: `falco_parse_error`, `falco_unknown_field`, `falco_field_argument`, `falco_operator_type`, `falco_value_type`, `falco_transformer`, `falco_rhs_field`, `falco_invalid_regex`, `falco_unknown_event`, `falco_misplaced_list`, `falco_append_condition`, `falco_output_syntax`, `falco_exception`, and, in a Sysdig block on every source, `falco_modifier_unsupported`, and, in a Sysdig `k8s_audit` rule, `falco_bare_list_operand` (Sysdig refuses what libsinsp accepts there). Warnings are what depends on the agent or is advice: `falco_unknown_macro`, `falco_unknown_list`, `falco_unknown_rule`, `falco_regex_simple`, `falco_field_as_value`, `falco_transformer_as_value`, `falco_deprecated_field`, `falco_unsafe_na_check`, `falco_no_evttype`, `falco_newer_syntax`, and `falco_unknown_field` in a Sysdig block whose source Sysdig runs no field validator for (`azure_platformlogs`). `falco_unknown_source` is reserved and no longer reported.

Every condition of the Falco default rules (`crates/testdata/conformance/external/falco/`, 241 rules across the six sources) comes out with no finding. Hover explains fields (type, sources, description), macros and lists (the block's, or the default rules' with the defining file), operators, modifiers, transformers, and event types; completion offers the source's fields, macros and transformers in condition position, operators after a field, and lists (and event types after `evt.type`) inside a value list.

The tree (`crates/opentide-falco/src/cst.rs`, on `opentide-parse`) drives highlighting and editor structure; it accepts libsinsp's syntax, but its verdict is not the engine's.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| falco.and-expression | `and_expression` | `and_expression__valid`, `and_expression__invalid` | `keyword` |
| falco.or-expression | `or_expression` | `or_expression__valid`, `or_expression__invalid` | `keyword` |
| falco.not-expression | `not_expression` | `not_expression__valid`, `not_expression__invalid` | `keyword` |
| falco.append-fragment | `append_fragment` | `append_fragment__valid`, `append_fragment__invalid` | `keyword` |
| falco.parenthesized | `parenthesized_expression` | `parenthesized_expression__valid`, `parenthesized_expression__invalid` | `punctuation.bracket` |
| falco.macro | `macro_reference` | `macro_reference__valid`, `macro_reference__invalid` | `macro` |
| falco.comparison | `comparison` | `comparison__valid`, `comparison__invalid` | `operator`, `keyword` |
| falco.field | `field` | `field__valid`, `field__invalid` | `property` |
| falco.field-argument | `field_argument` | `field_argument__valid`, `field_argument__invalid` | `string` |
| falco.field-transformer | `field_transformer` | `field_transformer__valid`, `field_transformer__invalid` | `function.builtin` |
| falco.value-transformer | `value_transformer` | `value_transformer__valid`, `value_transformer__invalid` | `function.builtin` |
| falco.value-list | `value_list` | `value_list__valid`, `value_list__invalid` | `string`, `variable` (a list) |
| falco.list-reference | `list_reference` | `list_reference__valid`, `list_reference__invalid` | `variable` |
| falco.quoted-string | `quoted_string` | `quoted_string__valid`, `quoted_string__invalid` | `string` |
| falco.operator-modifier | `operator_modifier` | `operator_modifier__valid`, `operator_modifier__invalid` | `keyword` |
| falco.transformer-list | `transformer_list` | `transformer_list__valid`, `transformer_list__invalid` | `function.builtin` (inner transformers) |

## Elastic indices and ECS

ES|QL, EQL, kuery, and Lucene know which indices a query reads where it is written down: ES|QL from its `FROM` (or `TS`) command, the others from the Tide rule's elastic block, `index` for `query` and `threat.index` for `threat.query`. A `data_view_id`, an omitted `index` (the tenant's `setup.index`), a hunt, or a raw `.kuery`, `.lucene`, or `.eql` file leaves them unknown.

Where the workspace has `system = "elastic"` log sources in `visibility.toml`, whose `name` is an index pattern or data stream, an index pattern a rule or `FROM` reads that no declared pattern covers or reaches is `elastic_dataset_not_declared` (warning). `logs-*` declared covers `logs-azure.signinlogs-*`; a used `win*` reaches a declared `winlogbeat-x`. Opt-in: a workspace with no elastic log source gets no warning. Data views are not declarable, so a `data_view_id` is not checked. The `columns` a log source lists (Elasticsearch field types) are fields its index pattern maps: on ECS indices (`logs-*`), a declared field is never `ecs_unknown_field`, and its declared type decides `ecs_type_mismatch`.

Where every index is ECS, an integration data stream (`logs-*`), fields are checked against `data/catalogs/ecs/fields.json`:

- `ecs_type_mismatch` (error), only what Elasticsearch rejects on an ECS mapping (`crates/testdata/oracles/elasticsearch`): in kuery and Lucene, a wildcard, regexp, or fuzzy term on a number, date, ip, or boolean field (`source.ip:10.*`) and a value the type cannot parse (`source.port:http`, `process.pid:[a TO b]`); in EQL, `:`, `like`, or `regex` on a field that is not a string, an `in` list of numbers on a string field, a function argument or arithmetic operand of the wrong type, and an object (`host`) used as a value; in ES|QL, `LIKE` or `RLIKE` on a column that is not a string (`FROM logs-* | WHERE source.ip LIKE "10.*"`) and a column passed to a function parameter that takes no type of its kind. A range on an ip field, `==` on a `text` field, and a string compared with an ip or a number with `==` are valid and never reported. ES|QL checks only columns the query reads from the indices: a name `EVAL`, `RENAME`, `DISSECT`, `GROK`, `ENRICH … WITH`, or `INLINE STATS` defines is the query's own, and nothing is checked after `STATS` or a command whose columns the text does not show.
- `ecs_unknown_field` (warning), only a near miss of an ECS field under an ECS field set, with the field as the suggestion (`process.nmae` → `process.name`). ECS allows custom fields, so `labels.*`, children of object, flattened, and nested fields, Elastic Defend's `*.Ext.*`, integration namespaces (`azure.*`, `okta.*`, `winlog.*`), wildcards, and optional EQL fields (`?x`) are never reported. `.text`, `.keyword`, and `.caseless` multi-fields resolve to their parent.
- `ecs_unknown_value` (warning), only a near miss of a value ECS allows for a field with a list (`event.category`, `event.type`, `event.kind`, `event.outcome`, `entity.type`, `vulnerability.status`, 20 fields in `data/catalogs/ecs/fields.json`), with the value as the suggestion (`event.category:proces` → `process`). Elasticsearch matches a keyword exactly, so a literal that differs from an allowed value by case alone is a near miss (`Process`), except where the operator ignores case (EQL `:` and `in~`). The bound is two edits and a third of the value's length; a value of under four characters is a near miss by case or separators only. ECS allows custom values, so anything far from every allowed value, a wildcard, a regexp, a range, `LIKE`, ES|QL's `:`, and a field the workspace declares in `visibility.toml` are never reported. Checked in ES|QL `==`, `!=`, `IN`; EQL `==`, `!=`, `in`, `in~`, `:` and the category an event query is written for (`proces where …`); kuery `field:value` and `field:(a or b)`; Lucene terms and phrases.
- `ecs_unexpected_event_type` (hint), an `event.type` that is an allowed type but is not one ECS expects (`expected_event_types`) with any `event.category` the same query pins with a positive equality: `event.category: process and event.type: connection`, `process where event.type == "connection"`. A pin is an equality or list in the query's top-level `and` chain (every `WHERE` of an ES|QL query; the header category of an EQL event query, unless the rule's `eql.event_category_override` names another field, whose allowed values the header is then checked against); an `or`, a `not`, `!=`, a pattern, a category ECS does not list, or an `event.type` under a `not` means no pin. A custom `event.type` is not hinted.

Corpus lives in `crates/testdata/corpus/{kql,spl,esql,eql,kuery,lucene}/` tagged `prod:<rule>`.

## CQL

Language id `cql` (`.cql`). The CrowdStrike Query Language of Falcon LogScale and Falcon Next-Gen SIEM: `configurations.crowdstrike.query` (platform::crowdstrike::1.0, a correlation rule) and hunts with `system: crowdstrike` in Tide. CQL is closed source, so the grammar follows CrowdStrike's published "CQL Grammar Subset" and reference pages; `docs/engine/CQL.md` has the language, the diagnostics and the conformance results.

- **Syntax** is the parser (`crates/opentide-cql/src/parser.rs` and `cql.ungram`, on `opentide-parse`), whose lexer modes (`src/lexer.rs`) read what CQL lexes by position: a word is a function name only when `(` follows at once, a field name before a filter operator and a pattern elsewhere; `/` is a comment, a regex, a pattern character or division. `or` binds tighter than `and`, juxtaposition is `and`, `|` is loosest. Filter and expression constructs are separate nodes. 2,786 of the 2,812 blocks labelled CQL in CrowdStrike's public content parse, and 475 of the 490 queries on CrowdStrike's function pages are clean; the rest are not valid CQL (non-breaking spaces pasted from the web, prose, SPL, templates, author errors). Steps may follow each other without a pipe, as CrowdStrike's examples write them (`docs/engine/CQL.md`).
- **Checks** run on the tree against `data/catalogs/cql/` (`scripts/engine/sync_cql_catalog.py`): functions (matched without regard to case), parameters, the one omittable argument, enumerated values and bounds, regex flags, string escapes, where free text and `<=>` may appear, and Falcon event names. A correlation rule also refuses `correlate()` with another aggregate.

Errors are what LogScale refuses to compile: `cql_parse_error`, `cql_unknown_function`, `cql_removed_function`, `cql_unknown_parameter`, `cql_duplicate_parameter`, `cql_unnamed_argument`, `cql_missing_parameter`, `cql_parameter_value`, `cql_regex_flag`, `cql_free_text_after_aggregate`, `cql_assignment_as`, `cql_link_outside_correlate`, `cql_event_function_after_aggregate`, `cql_correlate_placement`, `cql_match_guard`, and in a correlation rule `cql_correlate_aggregate`. Warnings: `cql_deprecated_function`, `cql_string_escape`, `cql_unknown_event`, `cql_regex_group_under_or`, and `cql_unknown_field` (a near miss of an ECS field where the query reads CrowdStrike Parsing Standard data); `cql_event_field_near_miss` is a hint (a near miss of a field seen with the pinned Falcon event). No field, saved search, lookup file or repository is ever reported unknown, only a near miss of a known field: they live in the tenant.

Hover explains functions (signature, summary, aggregate, lifecycle, CrowdStrike's page), parameters (type, default, allowed values, bounds), tags and fields (LogScale, Falcon or CPS) and Falcon events; completion offers functions and fields in a step, the parameters a call has not been given, allowed values after `name=`, and Falcon events after `#event_simpleName=`; signature help follows the parameter by name, or the omittable one.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| cql.pipeline | `pipeline` | `pipeline__valid`, `pipeline__invalid` | `operator.pipe` |
| cql.and-filter | `and_filter` | `and_filter__valid`, `and_filter__invalid` | `keyword` |
| cql.or-filter | `or_filter` | `or_filter__valid`, `or_filter__invalid` | `keyword` |
| cql.not-filter | `not_filter` | `not_filter__valid`, `not_filter__invalid` | `keyword`, `operator` |
| cql.parenthesized-filter | `parenthesized_filter` | `parenthesized_filter__valid`, `parenthesized_filter__invalid` | `punctuation.bracket` |
| cql.field-filter | `field_filter` | `field_filter__valid`, `field_filter__invalid` | `property`, `operator` |
| cql.free-text | `free_text` | `free_text__valid`, `free_text__invalid` | `string` |
| cql.regex | `regex` | `regex__valid`, `regex__invalid` | `string`, `constant` (flags) |
| cql.string | `string` | `string__valid`, `string__invalid` | `string` |
| cql.field-name | `field_name` | `field_name__valid`, `field_name__invalid` | `property`, `type` (a `#tag`) |
| cql.function-call | `function_call` | `function_call__valid`, `function_call__invalid` | `function.builtin` (catalogued), `function` |
| cql.negated-function-call | `negated_function_call` | `negated_function_call__valid`, `negated_function_call__invalid` | `operator`, `function.builtin` |
| cql.argument | `argument` | `argument__valid`, `argument__invalid` | by value |
| cql.named-argument | `named_argument` | `named_argument__valid`, `named_argument__invalid` | `variable` (the name) |
| cql.array | `array` | `array__valid`, `array__invalid` | `punctuation.bracket` |
| cql.assignment | `assignment` | `assignment__valid`, `assignment__invalid` | `property`, `operator` |
| cql.field-shorthand | `field_shorthand` | `field_shorthand__valid`, `field_shorthand__invalid` | `property`, `operator` |
| cql.stats-shorthand | `stats_shorthand` | `stats_shorthand__valid`, `stats_shorthand__invalid` | `punctuation.bracket` |
| cql.case-statement | `case_statement` | `case_statement__valid`, `case_statement__invalid` | `keyword` |
| cql.case-branch | `case_branch` | `case_branch__valid`, `case_branch__invalid` | `punctuation.delimiter` |
| cql.match-statement | `match_statement` | `match_statement__valid`, `match_statement__invalid` | `property`, `keyword` |
| cql.match-branch | `match_branch` | `match_branch__valid`, `match_branch__invalid` | `operator` |
| cql.saved-query | `saved_query` | `saved_query__valid`, `saved_query__invalid` | `macro` |
| cql.saved-query-argument | `saved_query_argument` | `saved_query_argument__valid`, `saved_query_argument__invalid` | `variable` |
| cql.query-parameter | `query_parameter` | `query_parameter__valid`, `query_parameter__invalid` | `macro` |
| cql.subquery | `subquery` | `subquery__valid`, `subquery__invalid` | `punctuation.bracket` |
| cql.named-subquery | `named_subquery` | `named_subquery__valid`, `named_subquery__invalid` | `variable` |
| cql.attributed-expression | `attributed_expression` | `attributed_expression__valid`, `attributed_expression__invalid` | by expression |
| cql.expression-attribute | `expression_attribute` | `expression_attribute__valid`, `expression_attribute__invalid` | `variable` |
| cql.binary-expression | `binary_expression` | `binary_expression__valid`, `binary_expression__invalid` | `operator` |
| cql.unary-expression | `unary_expression` | `unary_expression__valid`, `unary_expression__invalid` | `operator` |
| cql.parenthesized-expression | `parenthesized_expression` | `parenthesized_expression__valid`, `parenthesized_expression__invalid` | `punctuation.bracket` |
| cql.link-constraint | `link_constraint` | `link_constraint__valid`, `link_constraint__invalid` | `property`, `operator` |
| cql.line-comment | `line_comment` | `line_comment__valid`, `line_comment__invalid` | `comment` |
| cql.block-comment | `block_comment` | `block_comment__valid`, `block_comment__invalid` | `comment` |


## Exabeam

Language id `exabeam` (`.exabeam`). The Exabeam Query Language of Exabeam's New-Scale SIEM ([exabeam-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/exabeam-1.0.md)): `configurations.exabeam.sequences[].query` (profile `rule`), hunts with `system: exabeam` and `.exabeam` files (profile `search`). Exabeam's guides call it "EQL"; the id is never `eql`, which is Elastic's. `docs/engine/EXABEAM.md` has the profiles, the codes and the conformance results.

- **Verdicts** come from `crates/opentide-exabeam/src/check.rs`, a port of the specification's reference checker, which agrees with it on every conformance query and on Exabeam's 2,371 published rules but for three RE2 differences (`docs/engine/EXABEAM.md`).
- **The tree** (`crates/opentide-exabeam/src/parser.rs`, a parser on `opentide-parse` that accepts what the tree-sitter grammar it replaced accepted) colours the text: the filter (`NOT` > `AND` > `OR`, juxtaposition is `AND`) and the advanced operators, keywords in any case, clauses in any order. Its tokens equal the verdict parser's on every error-free conformance query (`tests/reference.rs`).

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| exabeam.statement | `statement` | `statement__valid`, `statement__invalid` | by clause |
| exabeam.foreach | `foreach_statement` | `foreach_statement__valid`, `foreach_statement__invalid` | `keyword`, `property` |
| exabeam.select | `select_clause` | `select_clause__valid`, `select_clause__invalid` | `keyword` |
| exabeam.column | `column` | `column__valid`, `column__invalid` | `property`, `operator` (`*`), `variable` (alias) |
| exabeam.aggregate | `aggregate` | `aggregate__valid`, `aggregate__invalid` | `function.builtin`, `error` (unknown) |
| exabeam.from | `from_clause` | `from_clause__valid`, `from_clause__invalid` | `keyword`, `type` |
| exabeam.where | `where_clause` | `where_clause__valid`, `where_clause__invalid` | `keyword` |
| exabeam.as | `as_clause` | `as_clause__valid`, `as_clause__invalid` | `keyword`, `type` |
| exabeam.group-by | `group_by_clause` | `group_by_clause__valid`, `group_by_clause__invalid` | `keyword`, `property` |
| exabeam.order-by | `order_by_clause` | `order_by_clause__valid`, `order_by_clause__invalid` | `keyword`, `property` |
| exabeam.limit | `limit_clause` | `limit_clause__valid`, `limit_clause__invalid` | `keyword`, `number` |
| exabeam.or | `or_expression` | `or_expression__valid`, `or_expression__invalid` | `keyword` |
| exabeam.and | `and_expression` | `and_expression__valid`, `and_expression__invalid` | `keyword` |
| exabeam.not | `not_expression` | `not_expression__valid`, `not_expression__invalid` | `keyword` |
| exabeam.group | `group` | `group__valid`, `group__invalid` | `punctuation.bracket` |
| exabeam.field-term | `field_term` | `field_term__valid`, `field_term__invalid` | `property`, `operator`, by value; `error` (`!=`) |
| exabeam.context-term | `context_term` | `context_term__valid`, `context_term__invalid` | `property`, `keyword`, `type`, `punctuation.delimiter` |
| exabeam.call | `call` | `call__valid`, `call__invalid` | `function.builtin`, `error` (unknown, non-string argument) |
| exabeam.free-text | `free_text` | `free_text__valid`, `free_text__invalid` | `string`, `error` (bare `*`) |
| exabeam.list | `list` | `list__valid`, `list__invalid` | `punctuation.bracket`, by value |
| exabeam.range | `range` | `range__valid`, `range__invalid` | `keyword` (`TO`), `number`, `constant` |
| exabeam.pipe | `"\|"` | `foreach_statement__valid` | `operator.pipe` |

## Datadog

Language id `datadog` (`.datadog`). The Datadog log search syntax of Datadog Cloud SIEM detection rules ([rfc-datadog-cloud-siem](../internal/rfc-datadog-cloud-siem.md), §6; [DATADOG.md](DATADOG.md)): `.datadog` files (profile `search`); a detection rule's `queries[].query` (profile `rule`) once the platform lands. A modifier binds tightest, then AND (written or implied), then OR. The language has no comment syntax: each fixture's tag is on a `#` first line the gate drops.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| datadog.or | `or_expr` | `or_expr__valid`, `or_expr__invalid` | keyword (`OR`, `\|\|`) |
| datadog.and | `and_expr` | `and_expr__valid`, `and_expr__invalid` | keyword (`AND`, `&&`) |
| datadog.not | `not_expr` | `not_expr__valid`, `not_expr__invalid` | keyword (`NOT`), operator (`-`, `+`) |
| datadog.group | `group` | `group__valid`, `group__invalid` | punctuation.bracket |
| datadog.match-all | `match_all` | `match_all__valid`, `match_all__invalid` | operator |
| datadog.cidr | `cidr_call` | `cidr_call__valid`, `cidr_call__invalid` | function.builtin, punctuation |
| datadog.cidr-block | `cidr_block` | `cidr_block__valid`, `cidr_block__invalid` | constant |
| datadog.field | `field_clause` | `field_clause__valid`, `field_clause__invalid` | operator (`:`) |
| datadog.attribute | `attribute` | `attribute__valid`, `attribute__invalid` | property |
| datadog.calculated | `calculated_field` | `calculated_field__valid`, `calculated_field__invalid` | variable |
| datadog.tag | `tag_key` | `tag_key__valid`, `tag_key__invalid` | property |
| datadog.all-attributes | `all_attributes` | `all_attributes__valid`, `all_attributes__invalid` | operator |
| datadog.quoted-field | `quoted_field` | `quoted_field__valid`, `quoted_field__invalid` | property |
| datadog.value-group | `value_group` | `value_group__valid`, `value_group__invalid` | punctuation.bracket |
| datadog.value-or | `value_or_expr` | `value_or_expr__valid`, `value_or_expr__invalid` | keyword |
| datadog.value-and | `value_and_expr` | `value_and_expr__valid`, `value_and_expr__invalid` | keyword |
| datadog.value-not | `value_not_expr` | `value_not_expr__valid`, `value_not_expr__invalid` | keyword, operator |
| datadog.term | `term` | `term__valid`, `term__invalid` | string; operator (wildcards); constant (escapes); number |
| datadog.phrase | `phrase` | `phrase__valid`, `phrase__invalid` | string |
| datadog.comparison | `comparison` | `comparison__valid`, `comparison__invalid` | operator, number |
| datadog.range | `range` | `range__valid`, `range__invalid` | punctuation.bracket, keyword (`TO`) |
| datadog.range-bound | `range_bound` | `range_bound__valid`, `range_bound__invalid` | number, string |

## S1QL

Language id `s1ql` (`.s1ql`). S1QL 2.0 as SentinelOne's STAR custom rules read it ([s1ql-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/s1ql-1.0.md); `crates/opentide-s1ql`): a rule body is one filter expression, no pipe. `.s1ql` files and the single-event and correlation sub-query bodies of `configurations.sentinel_one` (profile `rule`). A comment is `//` to the end of the line, so each fixture's tag is that comment, on its first line, which the gate drops. Precedence, tightest first: a prefix (`!`, `not`, unary `-`), `*` `/` `%`, `+` `-`, a comparison, AND (written, `&&` or implied), OR, the ternary; a run of one operator is one flat node.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| s1ql.or | `or_expr` | `or_expr__valid`, `or_expr__invalid` | keyword (`or`, `\|\|`) |
| s1ql.and | `and_expr` | `and_expr__valid`, `and_expr__invalid` | keyword (`and`, `&&`) |
| s1ql.ternary | `ternary_expr` | `ternary_expr__valid`, `ternary_expr__invalid` | operator (`?`, `:`) |
| s1ql.comparison | `comparison` | `comparison__valid`, `comparison__invalid` | operator, keyword (word operators and their modifiers) |
| s1ql.add | `add_expr` | `add_expr__valid`, `add_expr__invalid` | operator |
| s1ql.mul | `mul_expr` | `mul_expr__valid`, `mul_expr__invalid` | operator |
| s1ql.prefix | `prefix_expr` | `prefix_expr__valid`, `prefix_expr__invalid` | operator (`!`, `-`), keyword (`not`) |
| s1ql.paren | `paren_expr` | `paren_expr__valid`, `paren_expr__invalid` | punctuation.bracket |
| s1ql.field-set | `field_set` | `field_set__valid`, `field_set__invalid` | function.builtin (`any`, `all`), property |
| s1ql.call | `call` | `call__valid`, `call__invalid` | function.builtin (a function of the catalogue), function |
| s1ql.arguments | `arg_list` | `arg_list__valid`, `arg_list__invalid` | punctuation.bracket, punctuation.delimiter |
| s1ql.all-fields | `all_fields` | `all_fields__valid`, `all_fields__invalid` | operator (`*`) |
| s1ql.shortcut | `shortcut_field` | `shortcut_field__valid`, `shortcut_field__invalid` | variable |
| s1ql.regex | `regex_shorthand` | `regex_shorthand__valid`, `regex_shorthand__invalid` | string |
| s1ql.field | `field` | `field__valid`, `field__invalid` | property |
| s1ql.accessor | `accessor` | `accessor__valid`, `accessor__invalid` | punctuation.bracket, operator (`*`), number |
| s1ql.list | `list` | `list__valid`, `list__invalid` | punctuation.bracket, punctuation.delimiter |
| s1ql.literal | `literal` | `literal__valid`, `literal__invalid` | string, number, boolean, constant (`null`) |

An invalid fixture of a production that is one token (`all_fields`, `literal`, `regex_shorthand`, `shortcut_field`) fails in the node around it: the gate lists those as unlocated.

### A hunt (profile `search`)

A hunt (`response.procedure.searches[].query` with `system: sentinel_one`) is a PowerQuery pipeline: a filter, then stages after `|`. The parser takes the profile as an input, so the nodes below stand in a hunt's tree only, and a rule body's tree never holds one. A fixture cannot say its profile, so they have a directory of their own, `crates/testdata/corpus/s1ql-search/*.powerquery`, with the same `//` tag. The words of a stage are names the parser re-kinds where the stage reads them (`by`, `from`, `on`), so a field may be called `by`. A command the engine does not know keeps its body unread, and the next `|` starts afresh.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| s1ql.filter-stage | `filter_stage` | `filter_stage__valid`, `filter_stage__invalid` | keyword (the command) |
| s1ql.columns-stage | `columns_stage` | `columns_stage__valid`, `columns_stage__invalid` | keyword |
| s1ql.let-stage | `let_stage` | `let_stage__valid`, `let_stage__invalid` | keyword |
| s1ql.group-stage | `group_stage` | `group_stage__valid`, `group_stage__invalid` | keyword; an aggregate function.builtin |
| s1ql.sort-stage | `sort_stage` | `sort_stage__valid`, `sort_stage__invalid` | keyword |
| s1ql.sort-key | `sort_key` | `sort_key__valid`, `sort_key__invalid` | operator (`+`, `-`), property |
| s1ql.limit-stage | `limit_stage` | `limit_stage__valid`, `limit_stage__invalid` | keyword, number |
| s1ql.nolimit-stage | `nolimit_stage` | `nolimit_stage__valid`, `nolimit_stage__invalid` | keyword |
| s1ql.parse-stage | `parse_stage` | `parse_stage__valid`, `parse_stage__invalid` | keyword, string (the format) |
| s1ql.from-clause | `from_clause` | `from_clause__valid`, `from_clause__invalid` | keyword (`from`), property |
| s1ql.lookup-stage | `lookup_stage` | `lookup_stage__valid`, `lookup_stage__invalid` | keyword |
| s1ql.lookup-column | `lookup_column` | `lookup_column__valid`, `lookup_column__invalid` | property |
| s1ql.lookup-by | `lookup_by` | `lookup_by__valid`, `lookup_by__invalid` | keyword (`by`) |
| s1ql.lookup-key | `lookup_key` | `lookup_key__valid`, `lookup_key__invalid` | property, operator (`=`), keyword (`:cidr`) |
| s1ql.dataset-stage | `dataset_stage` | `dataset_stage__valid`, `dataset_stage__invalid` | keyword |
| s1ql.savelookup-stage | `savelookup_stage` | `savelookup_stage__valid`, `savelookup_stage__invalid` | keyword |
| s1ql.datasource-stage | `datasource_stage` | `datasource_stage__valid`, `datasource_stage__invalid` | keyword |
| s1ql.source-name | `source_name` | `source_name__valid`, `source_name__invalid` | type, string |
| s1ql.join-stage | `join_stage` | `join_stage__valid`, `join_stage__invalid` | keyword (`left join`, `sql inner join`) |
| s1ql.union-stage | `union_stage` | `union_stage__valid`, `union_stage__invalid` | keyword |
| s1ql.branch | `branch` | `branch__valid`, `branch__invalid` | punctuation.bracket, property (its name) |
| s1ql.on-clause | `on_clause` | `on_clause__valid`, `on_clause__invalid` | keyword (`on`) |
| s1ql.transpose-stage | `transpose_stage` | `transpose_stage__valid`, `transpose_stage__invalid` | keyword |
| s1ql.compare-stage | `compare_stage` | `compare_stage__valid`, `compare_stage__invalid` | keyword |
| s1ql.top-stage | `top_stage` | `top_stage__valid`, `top_stage__invalid` | keyword, number |
| s1ql.unknown-stage | `unknown_stage` | `unknown_stage__valid`, `unknown_stage__invalid` | error (the word that is no command) |
| s1ql.assignment | `assignment` | `assignment__valid`, `assignment__invalid` | property (the name), operator (`=`) |
| s1ql.by-clause | `by_clause` | `by_clause__valid`, `by_clause__invalid` | keyword (`by`) |
| s1ql.where-clause | `where_clause` | `where_clause__valid`, `where_clause__invalid` | keyword (`where`) |
| s1ql.subquery | `subquery` | `subquery__valid`, `subquery__invalid` | punctuation.bracket |
| s1ql.lambda | `lambda` | `lambda__valid`, `lambda__invalid` | keyword (`func`), variable (a parameter), operator (`->`) |
| s1ql.method-call | `method_call` | `method_call__valid`, `method_call__invalid` | function.builtin, function |
| s1ql.quoted-key | `quoted_key` | `quoted_key__valid`, `quoted_key__invalid` | string |

`quoted_key` and `source_name` are listed as unlocated: what is wrong stands after them.

## Sigma

Language id `sigma` (`.sigma`). Sigma, the open detection-rule format, as [sigma-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/sigma-1.0.md) reads it, under a dialect (`standard`, `harfanglab`): `.sigma` files, a YAML document the language server reads as Sigma, and a HarfangLab `sigma` block. `docs/engine/SIGMA.md` has the dialects, the catalogues and the codes.

- **The parser** is a hand-written YAML reader on `opentide-parse` (`crates/opentide-sigma/src/lexer.rs`, `parser.rs`, `sigma.ungram`): block and flow collections by column, scalars typed as PyYAML types them, and Sigma's structure laid on it by key path (`logsource`, `detection`, `correlation`, `filter`, a search identifier's field keys cut into field name and modifiers, a condition cut into its grammar). A file holds several documents. Broken input is an `error` node in place; the file's diagnostic is its first error.
- **No comment syntax of its own**: `#` is YAML's comment, so each fixture's tag is that comment on the first line, which the gate drops.
- **Invalid fixtures** are rejected by the parser or, for a rule that parses and means something Sigma refuses, by the checks under the standard dialect. Where a fault falls in the node around the production (a scalar or a key is whatever its token is, and the block that cannot place a line wraps it in an error of its own), the gate lists the fixture as unlocated with its reason.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| sigma.document | `document` | `document__valid`, `document__invalid` | delimiter (`---`, `...`, `%` directives) |
| sigma.block-mapping | `block_mapping` | `block_mapping__valid`, `block_mapping__invalid` | none (the tokens inside carry it) |
| sigma.block-sequence | `block_sequence` | `block_sequence__valid`, `block_sequence__invalid` | delimiter (`-`) |
| sigma.flow-mapping | `flow_mapping` | `flow_mapping__valid`, `flow_mapping__invalid` | punctuation.bracket, delimiter |
| sigma.flow-sequence | `flow_sequence` | `flow_sequence__valid`, `flow_sequence__invalid` | punctuation.bracket, delimiter |
| sigma.mapping-entry | `mapping_entry` | `mapping_entry__valid`, `mapping_entry__invalid` | delimiter (`:`) |
| sigma.sequence-entry | `sequence_entry` | `sequence_entry__valid`, `sequence_entry__invalid` | delimiter (`-`) |
| sigma.key | `key` | `key__valid`, `key__invalid` | property; constant (a search identifier's name) |
| sigma.scalar | `scalar` | `scalar__valid`, `scalar__invalid` | string, number, boolean, constant (`null`) |
| sigma.block-scalar | `block_scalar` | `block_scalar__valid`, `block_scalar__invalid` | operator (the header), string (the body) |
| sigma.alias-ref | `alias_ref` | `alias_ref__valid`, `alias_ref__invalid` | type |
| sigma.logsource | `logsource` | `logsource__valid`, `logsource__invalid` | property (its keys) |
| sigma.detection | `detection` | `detection__valid`, `detection__invalid` | property (its keys) |
| sigma.search-identifier | `search_identifier` | `search_identifier__valid`, `search_identifier__invalid` | constant (its name) |
| sigma.field-key | `field_key` | `field_key__valid`, `field_key__invalid` | variable (the field), function (a modifier), pipe |
| sigma.correlation | `correlation` | `correlation__valid`, `correlation__invalid` | property (its keys) |
| sigma.correlation-condition | `correlation_condition` | `correlation_condition__valid`, `correlation_condition__invalid` | property (its keys), number |
| sigma.filter | `filter` | `filter__valid`, `filter__invalid` | property (its keys) |
| sigma.condition | `condition` | `condition__valid`, `condition__invalid` | constant (a name), string (its quotes) |
| sigma.or-expr | `or_expr` | `or_expr__valid`, `or_expr__invalid` | keyword |
| sigma.and-expr | `and_expr` | `and_expr__valid`, `and_expr__invalid` | keyword |
| sigma.not-expr | `not_expr` | `not_expr__valid`, `not_expr__invalid` | keyword |
| sigma.of-expr | `of_expr` | `of_expr__valid`, `of_expr__invalid` | keyword (`1 of`, `all of`), constant (the pattern) |
| sigma.paren-expr | `paren_expr` | `paren_expr__valid`, `paren_expr__invalid` | punctuation.bracket |
| sigma.name-ref | `name_ref` | `name_ref__valid`, `name_ref__invalid` | constant |
| sigma.aggregation | `aggregation` | `aggregation__valid`, `aggregation__invalid` | function.builtin (`count`), keyword (`by`, `near`), operator, number |

## YARA

Language id `yara` (`.yar`, `.yara`). YARA signatures as YARA-X 1.x compiles them ([yara-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/yara-1.0.md), its YARA-X revision language-yara 1.6 in [opentidehq/specifications#94](https://github.com/opentidehq/specifications/pull/94); #1225): HarfangLab and Bitdefender `yara` blocks, whose profiles refuse YARA-X-only syntax (the setting `yara_x_syntax`, the error `yara_x_only_syntax`). `docs/engine/YARA.md` has the codes.

- **Verdicts** come from VirusTotal's `yara-x-parser` (`crates/opentide-yara`), not from this grammar.
- **`yara-x-parser`'s CST** (`crates/opentide-yara/src/cst.rs`, its tokens coloured by `src/highlight.rs`) colours and structures the text, folding and bracket pairs included; its AST gives the verdict.
- **Corpus**: `crates/opentide-yara/tests/corpus_names.rs` holds every corpus fixture to its name (`__valid` parses with YARA-X, `__invalid` does not), but one listed with its reason: libyara's rule wildcards in `of` (`any of (base*)`), which YARA-X refuses.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| yara.comment | `comment` | `comment__valid`, `comment__invalid` | `comment` |
| yara.import | `import` | `import__valid`, `import__invalid` | `keyword`, `string` |
| yara.include | `include` | `include__valid`, `include__invalid` | `keyword`, `string` |
| yara.rule | `rule` | `rule__valid`, `rule__invalid` | `keyword`, `type` |
| yara.rule-modifier | `rule_modifier` | `rule_modifier__valid`, `rule_modifier__invalid` | `keyword` |
| yara.tags | `tags` | `tags__valid`, `tags__invalid` | `punctuation.delimiter`, `constant` |
| yara.meta-section | `meta_section` | `meta_section__valid`, `meta_section__invalid` | `keyword` |
| yara.meta-definition | `meta_definition` | `meta_definition__valid`, `meta_definition__invalid` | `property`, `operator` |
| yara.negative-integer | `negative_integer` | `negative_integer__valid`, `negative_integer__invalid` | `operator`, `number` |
| yara.strings-section | `strings_section` | `strings_section__valid`, `strings_section__invalid` | `keyword` |
| yara.string-definition | `string_definition` | `string_definition__valid`, `string_definition__invalid` | `variable`, `operator` |
| yara.string-modifier | `string_modifier` | `string_modifier__valid`, `string_modifier__invalid` | `keyword` |
| yara.xor-modifier | `xor_modifier` | `xor_modifier__valid`, `xor_modifier__invalid` | `keyword`, `number` |
| yara.base64-modifier | `base64_modifier` | `base64_modifier__valid`, `base64_modifier__invalid` | `keyword`, `string` |
| yara.hex-string | `hex_string` | `hex_string__valid`, `hex_string__invalid` | `punctuation.bracket`, `number` |
| yara.hex-not | `hex_not` | `hex_not__valid`, `hex_not__invalid` | `operator`, `number` |
| yara.hex-jump | `hex_jump` | `hex_jump__valid`, `hex_jump__invalid` | `punctuation.bracket`, `number` |
| yara.hex-alternative | `hex_alternative` | `hex_alternative__valid`, `hex_alternative__invalid` | `punctuation.bracket`, `operator` |
| yara.condition-section | `condition_section` | `condition_section__valid`, `condition_section__invalid` | `keyword` |
| yara.filesize | `filesize` | `filesize__valid`, `filesize__invalid` | `constant` |
| yara.entrypoint | `entrypoint` | `entrypoint__valid`, `entrypoint__invalid` | `constant` |
| yara.parenthesized-expression | `parenthesized_expression` | `parenthesized_expression__valid`, `parenthesized_expression__invalid` | `punctuation.bracket` |
| yara.parenthesized-primary | `parenthesized_primary` | `parenthesized_primary__valid`, `parenthesized_primary__invalid` | `punctuation.bracket` |
| yara.not-expression | `not_expression` | `not_expression__valid`, `not_expression__invalid` | `keyword` |
| yara.and-expression | `and_expression` | `and_expression__valid`, `and_expression__invalid` | `keyword` |
| yara.or-expression | `or_expression` | `or_expression__valid`, `or_expression__invalid` | `keyword` |
| yara.comparison | `comparison` | `comparison__valid`, `comparison__invalid` | `operator`, `keyword` |
| yara.unary-expression | `unary_expression` | `unary_expression__valid`, `unary_expression__invalid` | `operator` |
| yara.arithmetic-expression | `arithmetic_expression` | `arithmetic_expression__valid`, `arithmetic_expression__invalid` | `operator` |
| yara.string-count-in-range | `string_count_in_range` | `string_count_in_range__valid`, `string_count_in_range__invalid` | `variable`, `keyword` |
| yara.indexed-string | `indexed_string` | `indexed_string__valid`, `indexed_string__invalid` | `variable`, `punctuation.bracket` |
| yara.member-expression | `member_expression` | `member_expression__valid`, `member_expression__invalid` | `type` (module), `property` |
| yara.index-expression | `index_expression` | `index_expression__valid`, `index_expression__invalid` | `punctuation.bracket` |
| yara.call-expression | `call_expression` | `call_expression__valid`, `call_expression__invalid` | `function.builtin` (`uint16`…), `function` |
| yara.string-match | `string_match` | `string_match__valid`, `string_match__invalid` | `variable`, `keyword` |
| yara.range | `range` | `range__valid`, `range__invalid` | `punctuation.bracket`, `operator` |
| yara.of-expression | `of_expression` | `of_expression__valid`, `of_expression__invalid` | `keyword` |
| yara.percent-quantifier | `percent_quantifier` | `percent_quantifier__valid`, `percent_quantifier__invalid` | `number`, `operator` |
| yara.string-set | `string_set` | `string_set__valid`, `string_set__invalid` | `variable` |
| yara.rule-set | `rule_set` | `rule_set__valid`, `rule_set__invalid` | `type` |
| yara.for-expression | `for_expression` | `for_expression__valid`, `for_expression__invalid` | `keyword`, `variable` |
| yara.integer-enumeration | `integer_enumeration` | `integer_enumeration__valid`, `integer_enumeration__invalid` | `number` |
| yara.rule-wildcard | `rule_wildcard` | `rule_wildcard__valid`, `rule_wildcard__invalid` | `type` |
| yara.string-wildcard | `string_wildcard` | `string_wildcard__valid`, `string_wildcard__invalid` | `variable` |
| yara.string-count | `string_count` | `string_count__valid`, `string_count__invalid` | `variable` |
| yara.string-offset | `string_offset` | `string_offset__valid`, `string_offset__invalid` | `variable` |
| yara.string-length | `string_length` | `string_length__valid`, `string_length__invalid` | `variable` |
| yara.float | `float` | `float__valid`, `float__invalid` | `number` |
| yara.regexp | `regexp` | `regexp__valid`, `regexp__invalid` | `string` |

## YARA-L

Language id `yaral` (`.yaral`, `.yl2`). YARA-L 2.0, Google Security Operations ([yara-l-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/yara-l-1.0.md)): `configurations.google_secops` sections, Google SecOps hunts, and rule files. `docs/engine/YARAL.md` has the codes.

- **The parser is the verdict parser** (`crates/opentide-yaral/src/parser/` and `yaral.ungram`, on `opentide-parse`, written for the spec: Google publishes none). It parses a rule or a search: sections in any order (the engine reports order and profile), newline-separated predicates as juxtaposed statements, field paths whose `.segment` and `[index]` accessors follow without blanks, so a UDM segment named like a keyword (`network.dhcp.options`) stays a name.
- **Keywords** are case-insensitive in any mix (`and`, `AND`, `aNd`): each is a token rule matching every spelling (`_kw_and`), aliased to the lower-case node, and the language's keywords are a `reserved` set, so `word` extraction keeps `metadata` an identifier and a keyword is never a name.
- **Coverage**: every rule of chronicle/detection-rules' `rules/community` (410) parses; `crates/testdata/conformance/external/yaral/` holds 79 of them with fault twins.

| id | grammar rule | fixture ids | capture |
| --- | --- | --- | --- |
| yaral.rule | `rule_declaration` | `rule_declaration__valid`, `rule_declaration__invalid` | `keyword`, `type` |
| yaral.meta | `meta_section` | `meta_section__valid`, `meta_section__invalid` | `keyword`, `property` |
| yaral.setup | `setup_section` | `setup_section__valid`, `setup_section__invalid` | `keyword` |
| yaral.graph-operation | `graph_operation` | `graph_operation__valid`, `graph_operation__invalid` | `keyword` |
| yaral.events | `events_section` | `events_section__valid`, `events_section__invalid` | `keyword` |
| yaral.search-events | `search_events` | `search_events__valid`, `search_events__invalid` | `property`, `string` |
| yaral.search | `search_query` | `search_query__valid`, `search_query__invalid` | `keyword` |
| yaral.stage | `stage` | `stage__valid`, `stage__invalid` | `keyword`, `type` |
| yaral.cross-join | `cross_join` | `cross_join__valid`, `cross_join__invalid` | `keyword`, `variable` |
| yaral.outer-join | `outer_join` | `outer_join__valid`, `outer_join__invalid` | `keyword`, `property` |
| yaral.match | `match_section` | `match_section__valid`, `match_section__invalid` | `keyword`, `variable` |
| yaral.match-window | `match_window` | `match_window__valid`, `match_window__invalid` | `keyword`, `number` |
| yaral.duration | `duration` | `duration__valid`, `duration__invalid` | `number` |
| yaral.outcome | `outcome_section` | `outcome_section__valid`, `outcome_section__invalid` | `keyword`, `constant` |
| yaral.condition | `condition_section` | `condition_section__valid`, `condition_section__invalid` | `keyword`, `variable` |
| yaral.options | `options_section` | `options_section__valid`, `options_section__invalid` | `keyword`, `property` |
| yaral.export | `export_section` | `export_section__valid`, `export_section__invalid` | `keyword` |
| yaral.table-call | `table_call` | `table_call__valid`, `table_call__invalid` | `constant`, `function.builtin` |
| yaral.named-argument | `named_argument` | `named_argument__valid`, `named_argument__invalid` | `property` |
| yaral.dedup | `dedup_section` | `dedup_section__valid`, `dedup_section__invalid` | `keyword` |
| yaral.order | `order_section` | `order_section__valid`, `order_section__invalid` | `keyword` |
| yaral.limit | `limit_section` | `limit_section__valid`, `limit_section__invalid` | `keyword`, `number` |
| yaral.select | `select_section` | `select_section__valid`, `select_section__invalid` | `keyword` |
| yaral.unselect | `unselect_section` | `unselect_section__valid`, `unselect_section__invalid` | `keyword` |
| yaral.or | `or_expression` | `or_expression__valid`, `or_expression__invalid` | `keyword` |
| yaral.and | `and_expression` | `and_expression__valid`, `and_expression__invalid` | `keyword` |
| yaral.not | `not_expression` | `not_expression__valid`, `not_expression__invalid` | `keyword` |
| yaral.comparison | `comparison` | `comparison__valid`, `comparison__invalid` | `operator`, `keyword` (`nocase`) |
| yaral.in | `in_expression` | `in_expression__valid`, `in_expression__invalid` | `keyword`, `constant` |
| yaral.binary | `binary_expression` | `binary_expression__valid`, `binary_expression__invalid` | `operator` |
| yaral.unary | `unary_expression` | `unary_expression__valid`, `unary_expression__invalid` | `operator` |
| yaral.of | `of_expression` | `of_expression__valid`, `of_expression__invalid` | `keyword` |
| yaral.parenthesized | `parenthesized_expression` | `parenthesized_expression__valid`, `parenthesized_expression__invalid` | `punctuation.bracket` |
| yaral.quantified-field | `quantified_field` | `quantified_field__valid`, `quantified_field__invalid` | `keyword` |
| yaral.udm-field | `udm_field` | `udm_field__valid`, `udm_field__invalid` | `variable`, `property` |
| yaral.bare-field | `bare_field` | `bare_field__valid`, `bare_field__invalid` | `property` |
| yaral.index | `index` | `index__valid`, `index__invalid` | `punctuation.bracket`, `string` |
| yaral.function-call | `function_call` | `function_call__valid`, `function_call__invalid` | `type`, `function.builtin` |
| yaral.if | `if_expression` | `if_expression__valid`, `if_expression__invalid` | `keyword` |
| yaral.array | `array` | `array__valid`, `array__invalid` | `punctuation.bracket` |
| yaral.reference-list | `reference_list` | `reference_list__valid`, `reference_list__invalid` | `constant` |
| yaral.data-table-column | `data_table_column` | `data_table_column__valid`, `data_table_column__invalid` | `constant`, `property` |
| yaral.raw-string | `raw_string` | `raw_string__valid`, `raw_string__invalid` | `string` |
| yaral.regex | `regex` | `regex__valid`, `regex__invalid` | `string` |
| yaral.comment | `comment` | `comment__valid`, `comment__invalid` | `comment` |
