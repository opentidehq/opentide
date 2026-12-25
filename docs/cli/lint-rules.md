---
title: Lint rules
description: Every lint opentide reports, why it matters, how to fix it and when to ignore it.
---

<!-- Generated from data/catalogs/lints/ by `cargo xtask codegen`. Edit the pages there. -->

# Lint rules

A lint is a finding about an object that is valid and still worth a second look. [`opentide lint`](./lint.md), your editor and the MCP server report them, and `opentide explain <code>` prints the same page. Your team decides which ones matter: [Configure lints](./lint-toml.md).

Each group asks one question:

- `reliability`: can the rule fire, on every event it should?
- `evasion`: could an attacker slip past it?
- `performance`: does it do more work than it needs?
- `noise`: does it match more than its author meant?
- `triage`: does the alert help whoever gets it?
- `tests`: does the rule have tests?
- `hygiene`: is the file complete, current and in its place?
- `portability`: will it still mean the same elsewhere, or after an upgrade?

The evasion lints build on the [Adversarial Detection Engineering framework](https://github.com/Adversarial-Detection-Engineering/Adversarial-Detection-Engineering-Framework) by Nikolas Bielski and Daniel Koifman (MIT licence). A lint that comes from one of its classes says so on its page.

| Lint | Group | Level | Platforms | What it finds |
|------|-------|-------|-----------|---------------|
| [`allow_code_unknown`](#allow_code_unknown) | hygiene | warning | All | An allow comment names a code that does not exist. |
| [`allow_reason_missing`](#allow_reason_missing) | hygiene | warning | All | An allow comment gives no reason. |
| [`allow_unused`](#allow_unused) | hygiene | info | All | An allow comment matches no finding. |
| [`bitdefender_contains_no_wildcard`](#bitdefender_contains_no_wildcard) | reliability | warning | Bitdefender GravityZone | A `contains` value has neither `*` nor `?`, so GravityZone matches it as written; the author most likely meant `*value*`. |
| [`bitdefender_criterion_field`](#bitdefender_criterion_field) | reliability | warning | Bitdefender GravityZone | The criterion's field is not a field of the rule's target in the GravityZone criteria catalogue (a warning for a target bitdefender-1.0 does not list). |
| [`bitdefender_registry_full_hive`](#bitdefender_registry_full_hive) | reliability | warning | Bitdefender GravityZone | A `Registry.Key` value starts with a full hive name: GravityZone accepts it, and the rule never triggers. Write `HKLM`, `HKCU`, `HKU`, `HKCR`, `HKCC`, or `HKLU`. |
| [`bitdefender_severity_collapsed`](#bitdefender_severity_collapsed) | triage | warning | Bitdefender GravityZone | `response.alert_severity` is `Critical` or `Informational` and the block sets no `severity`: GravityZone has three levels, so it is sent as `High` or `Low`. |
| [`cbc_unknown_field`](#cbc_unknown_field) | reliability | warning | Carbon Black Cloud | A field in a Carbon Black Cloud query is a near miss of a process search field. |
| [`cql_deprecated_function`](#cql_deprecated_function) | portability | warning | CrowdStrike Falcon | CrowdStrike's reference marks the CQL function deprecated. |
| [`cql_event_field_near_miss`](#cql_event_field_near_miss) | reliability | info | CrowdStrike Falcon | A CQL field is a near miss of a field seen with the Falcon event the query pins with #event_simpleName. |
| [`cql_regex_group_under_or`](#cql_regex_group_under_or) | reliability | warning | CrowdStrike Falcon | A CQL regex with named groups is an operand of or, where LogScale extracts none of its fields. |
| [`cql_string_escape`](#cql_string_escape) | reliability | warning | CrowdStrike Falcon | A CQL string has an escape LogScale does not translate; it keeps the backslash and the character. |
| [`cql_unknown_event`](#cql_unknown_event) | reliability | warning | CrowdStrike Falcon | The #event_simpleName value is not a Falcon sensor event the engine knows. |
| [`cql_unknown_field`](#cql_unknown_field) | reliability | warning | CrowdStrike Falcon | A CQL field is a near miss of an ECS field, in a query for third-party data parsed to the CrowdStrike Parsing Standard. |
| [`datadog_calculated_field_in_rule`](#datadog_calculated_field_in_rule) | reliability | warning | Datadog Cloud SIEM | A detection rule's query names a calculated field (`#name`): real-time detection rules have none, so the clause never matches. |
| [`datadog_cidr_as_value`](#datadog_cidr_as_value) | reliability | warning | Datadog Cloud SIEM | A detection rule's query writes a CIDR block as a value (`@ip:10.0.0.0/8`), which is compared as text and never matches an address: use `CIDR(@ip, 10.0.0.0/8)`. |
| [`datadog_condition_mixed`](#datadog_condition_mixed) | reliability | warning | Datadog Cloud SIEM | A Datadog case condition mixes && and \|\| in one group without parentheses, whose precedence Datadog does not document. |
| [`datadog_curly_quote`](#datadog_curly_quote) | reliability | warning | Datadog Cloud SIEM | A Datadog search holds a curly quote, which is not a quote: the words around it are searched as separate terms. |
| [`datadog_detached_operator`](#datadog_detached_operator) | reliability | warning | Datadog Cloud SIEM | A Datadog exclusion `-` is followed by a space. |
| [`datadog_duration_in_rule`](#datadog_duration_in_rule) | reliability | warning | Datadog Cloud SIEM | A detection rule's comparison carries a duration unit (`@duration:>1s`): a rule never matches it; write the number in the attribute's own unit. |
| [`datadog_lowercase_operator`](#datadog_lowercase_operator) | reliability | warning | Datadog Cloud SIEM | A lower-case `and`, `or` or `not` stands between field clauses or in a value group, where Datadog reads it as a search term, not an operator. |
| [`datadog_message_template`](#datadog_message_template) | triage | warning | Datadog Cloud SIEM | A Datadog signal message holds a tag that is a conditional or a helper by its form (`{{#is_mtach ...}}`, `{{evl "..."}}`) which Datadog's notification pages do not list. |
| [`datadog_mixed_boolean`](#datadog_mixed_boolean) | reliability | warning | Datadog Cloud SIEM | A Datadog search puts OR beside an AND, written or implied, without parentheses: AND binds tighter, so the AND group is one operand of the OR. |
| [`datadog_ocsf_attribute`](#datadog_ocsf_attribute) | reliability | warning | Datadog Cloud SIEM | An `@ocsf.*` attribute is not an attribute of the Open Cybersecurity Schema Framework: OCSF fixes its attribute names, so a misspelling never matches an event. |
| [`datadog_ocsf_value`](#datadog_ocsf_value) | reliability | warning | Datadog Cloud SIEM | A literal compared with an OCSF enum attribute (`@ocsf.class_uid`, `@ocsf.severity_id`, any `*_id`) is not one of the values OCSF defines for it, so it never matches an event. |
| [`datadog_or_free_text`](#datadog_or_free_text) | noise | warning | Datadog Cloud SIEM | A bare word follows `OR` right after a field clause (`@a:x OR y`): it is searched as free text, not as a value of the field; write `@a:(x OR y)`. |
| [`datadog_pipelines_only`](#datadog_pipelines_only) | reliability | warning | Datadog Cloud SIEM | A Datadog search uses Observability Pipelines syntax (`_exists_:`, `_missing_:`, a quoted field name), which log search does not read the same way. |
| [`datadog_range`](#datadog_range) | reliability | warning | Datadog Cloud SIEM | A Datadog range is malformed (a missing bound, a lower-case `to`), has an open bound (`*`) in a Logs Search, or mixes an inclusive and an exclusive bound. |
| [`datadog_slash_regex`](#datadog_slash_regex) | reliability | warning | Datadog Cloud SIEM | A Datadog search value is written as a regular expression (`/ab+c/`): the search syntax has none, so it is searched as that literal text. |
| [`datadog_symbol_operator`](#datadog_symbol_operator) | portability | warning | Datadog Cloud SIEM | `&&`, `\|\|` or `!` stands as a Datadog search operator: Datadog reads them as AND, OR and NOT, but its docs list them as characters to escape; write AND, OR or NOT. |
| [`datadog_unknown_attribute`](#datadog_unknown_attribute) | reliability | info | Datadog Cloud SIEM | A Datadog search field is a dotted bare key, searched as a tag, where an `@attribute` was probably meant. |
| [`datadog_wildcard_in_phrase`](#datadog_wildcard_in_phrase) | reliability | warning | Datadog Cloud SIEM | A `*` or `?` touches a word inside a quoted phrase, where it is a literal character, not a wildcard: the phrase never matches what it seems to. |
| [`ecs_type_mismatch`](#ecs_type_mismatch) | reliability | warning | Elastic Security | The operation cannot apply to the field's type, from ECS or from the columns visibility.toml declares for the index. |
| [`ecs_unexpected_event_type`](#ecs_unexpected_event_type) | reliability | info | Elastic Security | The `event.type` value is not one the Elastic Common Schema expects for the `event.category` the same query selects. |
| [`ecs_unknown_field`](#ecs_unknown_field) | reliability | warning | Elastic Security | The field is not in the Elastic Common Schema, on indices that use it, nor declared for the index in visibility.toml; ECS allows custom fields. |
| [`ecs_unknown_value`](#ecs_unknown_value) | reliability | warning | Elastic Security | The value is a near miss of one the Elastic Common Schema allows for the field, such as `event.category`, on indices that use it. |
| [`elastic_dataset_not_declared`](#elastic_dataset_not_declared) | reliability | warning | Elastic Security | A known Elastic dataset is not declared in visibility.toml. |
| [`eql_argument_type`](#eql_argument_type) | reliability | info | Elastic Security | A literal has a type the EQL verifier rejects in this position. |
| [`eql_case_sensitive`](#eql_case_sensitive) | evasion | info | Elastic Security | EQL: the comparison heeds letter case, and the form that ignores it may be meant. |
| [`eql_expression_depth`](#eql_expression_depth) | reliability | warning | Elastic Security | The expression nests deeper than Elasticsearch accepts. |
| [`eql_field_comparison`](#eql_field_comparison) | reliability | warning | Elastic Security | Both sides of a comparison read fields, which EQL does not support. |
| [`eql_literal_wildcard`](#eql_literal_wildcard) | reliability | warning | Elastic Security | A wildcard character is compared literally; use : or like for a pattern. |
| [`eql_maxspan_lookback`](#eql_maxspan_lookback) | reliability | warning | Elastic Security | Elastic: a sequence is longer than the look-back. |
| [`eql_maxspan_missing`](#eql_maxspan_missing) | performance | info | Elastic Security | A sequence has no maxspan, so partial sequences are held until they expire. |
| [`eql_maxspan_window`](#eql_maxspan_window) | reliability | warning | Elastic Security | Elastic: a sequence is longer than the interval plus the look-back. |
| [`eql_nested_comment`](#eql_nested_comment) | hygiene | warning | Elastic Security | Elasticsearch nests /* */ comments; the comment ends later than it looks. |
| [`eql_regex`](#eql_regex) | reliability | warning | Elastic Security | The regular expression trips a Lucene RegExp pitfall. |
| [`eql_runs_ignored`](#eql_runs_ignored) | reliability | warning | Elastic Security | A decimal runs count is truncated by Elasticsearch. |
| [`eql_until_term`](#eql_until_term) | reliability | warning | Elastic Security | runs or a missing-event term ![ ] is not allowed on until. |
| [`esql_expression_depth`](#esql_expression_depth) | reliability | warning | Elastic Security | The expression nests deeper than Elasticsearch accepts. |
| [`esql_group_by_column`](#esql_group_by_column) | reliability | warning | Elastic Security | A suppression group_by field is not a column the ES\|QL query returns. |
| [`esql_metadata_id`](#esql_metadata_id) | noise | warning | Elastic Security | A non-aggregating ES\|QL rule query has no METADATA _id, so alerts cannot be deduplicated. |
| [`esql_parse_error`](#esql_parse_error) | reliability | warning | Elastic Security | The ES\|QL query does not parse. |
| [`esql_pattern`](#esql_pattern) | reliability | warning | Elastic Security | A LIKE or RLIKE pattern escapes or matches differently than it reads. |
| [`esql_unavailable`](#esql_unavailable) | portability | warning | Elastic Security | The command, function or form is missing or in preview on a targeted stack version. |
| [`exabeam_correlation_window`](#exabeam_correlation_window) | reliability | warning | Exabeam New-Scale SIEM | An Exabeam correlation window is shorter than the longest sequence threshold window. |
| [`exabeam_implicit_and`](#exabeam_implicit_and) | reliability | warning | Exabeam New-Scale SIEM | Two Exabeam terms, not both free text, stand side by side and are read as AND; write AND. |
| [`exabeam_legacy_regex`](#exabeam_legacy_regex) | reliability | warning | Exabeam New-Scale SIEM | An Exabeam value between slashes may be read as a regular expression; write RGX("...") for a pattern, or drop the slashes for a path. |
| [`exabeam_mixed_boolean`](#exabeam_mixed_boolean) | reliability | warning | Exabeam New-Scale SIEM | Exabeam AND and OR are mixed at one level without parentheses; Exabeam does not document their precedence. |
| [`exabeam_outcome_silent`](#exabeam_outcome_silent) | triage | warning | Exabeam New-Scale SIEM | An Exabeam rule's outcome is none and it sends no email, so it only writes a rule-trigger event. |
| [`exabeam_pipe_misuse`](#exabeam_pipe_misuse) | reliability | warning | Exabeam New-Scale SIEM | An Exabeam statement after a pipe follows no SELECT or uses none of its columns; write one query with AND or WHERE. |
| [`exabeam_single_group`](#exabeam_single_group) | hygiene | warning | Exabeam New-Scale SIEM | Parentheses hold a single Exabeam expression, which the Search guide calls an error; drop them. |
| [`exabeam_string_field_number`](#exabeam_string_field_number) | reliability | warning | Exabeam New-Scale SIEM | An unquoted number is matched against a field the Exabeam Common Information Model types as a string; Exabeam requires the number in double quotes. |
| [`exabeam_unknown_field`](#exabeam_unknown_field) | reliability | warning | Exabeam New-Scale SIEM | The field is not in Exabeam's Common Information Model, a platform field, a c_ or m_ field, or an AS name defined earlier in the query; a tenant's parsers may still define it. |
| [`exabeam_unknown_value`](#exabeam_unknown_value) | reliability | warning | Exabeam New-Scale SIEM | An Exabeam activity_type, subject or outcome value is not one the Common Information Model lists; a tenant's parsers may still emit it. |
| [`exabeam_unquoted_value`](#exabeam_unquoted_value) | reliability | warning | Exabeam New-Scale SIEM | An Exabeam field value is a bare word that is not a number, boolean, null, IP address or @field; Exabeam documents string values in double quotes. |
| [`exabeam_wildcard_in_phrase`](#exabeam_wildcard_in_phrase) | reliability | warning | Exabeam New-Scale SIEM | A quoted Exabeam value with a space holds * or ?, which Exabeam does not expand inside a phrase. |
| [`falco_deprecated_field`](#falco_deprecated_field) | portability | warning | Sysdig Secure | A field Falco deprecates (`evt.dir`, `evt.latency`): it no longer carries the value it used to. |
| [`falco_exception`](#falco_exception) | reliability | warning | Sysdig Secure | A rule exception Falco refuses: comparison operators, field and value counts, or a value the field's type cannot hold. |
| [`falco_field_as_value`](#falco_field_as_value) | reliability | warning | Sysdig Secure | A constant value that is a field name: compare with `val(field)` to read the field. |
| [`falco_newer_syntax`](#falco_newer_syntax) | portability | warning | Sysdig Secure | Syntax that only recent libsinsp releases parse (operator modifiers, `join`, `concat`, `getopt`, transformer arguments); an older Falco or Sysdig agent refuses the rule. |
| [`falco_no_evttype`](#falco_no_evttype) | performance | warning | Sysdig Secure | The rule cannot be narrowed to a few event types (`evt.type`), so it runs on every event; Falco and Sysdig warn about the performance penalty. |
| [`falco_output_syntax`](#falco_output_syntax) | reliability | warning | Sysdig Secure | The output template does not format: a `%` at the end, a length with no field, or a token that is no field or transformer. |
| [`falco_regex_simple`](#falco_regex_simple) | performance | warning | Sysdig Secure | A `regex` check a plain operator (`=`, `contains`, `startswith`, `endswith`) could make, which libsinsp warns about: regex is the slowest check. |
| [`falco_transformer_as_value`](#falco_transformer_as_value) | reliability | warning | Sysdig Secure | A constant value that looks like a transformer call, compared as text. |
| [`falco_unknown_event`](#falco_unknown_event) | reliability | warning | Sysdig Secure | The event type is not in the driver's event table nor a syscall name; libsinsp refuses it. |
| [`falco_unknown_field`](#falco_unknown_field) | reliability | warning | Sysdig Secure | The field is not one Falco or its plugins define for the rule's event source; in a Sysdig rule, not one Sysdig serves for the block's source. A warning where Sysdig runs no field validator for the source (`azure_platformlogs`). |
| [`falco_unknown_list`](#falco_unknown_list) | reliability | warning | Sysdig Secure | The name after a list operator, without parentheses, is not a list of the block or of the Falco default rules, so it is compared as a single value. With a committed Sysdig snapshot (`opentide sync sysdig`) a list name, bare or inside parentheses, must be a list of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it. |
| [`falco_unknown_macro`](#falco_unknown_macro) | reliability | warning | Sysdig Secure | The name is not a macro of the block or of the Falco default rules; the tenant may define it, as Sysdig does for its managed macros. With a committed Sysdig snapshot (`opentide sync sysdig`) the name must be a macro of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it. |
| [`falco_unknown_rule`](#falco_unknown_rule) | reliability | warning | Sysdig Secure | A tuning (`append_to_rule`) names a rule the Falco default rules do not define: Falco refuses the append, and on Sysdig the tenant must have that rule. |
| [`falco_unsafe_na_check`](#falco_unsafe_na_check) | reliability | warning | Sysdig Secure | A `ka.` or `jevt.` field compared with `<NA>`, which Falco warns about: the field may hold that text. |
| [`falco_value_type`](#falco_value_type) | reliability | warning | Sysdig Secure | The value cannot be parsed as the field's type (a number, `true` or `false`, an IP address or network, a hex string for `bcontains`); Falco refuses to load the rule. |
| [`false_positives_empty`](#false_positives_empty) | triage | info | Elastic Security, HarfangLab | The rule says nothing about its false alarms. |
| [`filename_mismatch`](#filename_mismatch) | hygiene | warning | All | The file name does not follow the convention. |
| [`filename_pattern`](#filename_pattern) | hygiene | warning | All | The file name does not match the configured pattern. |
| [`google_secops_live_frequency_unavailable`](#google_secops_live_frequency_unavailable) | portability | warning | Google Security Operations | `run_frequency` is `LIVE` on a multi-event rule: Google stores `LIVE_CUSTOMIZABLE`, so the block differs from the tenant on every deploy. |
| [`google_secops_risk_score_missing`](#google_secops_risk_score_missing) | triage | warning | Google Security Operations | Google SecOps: the outcome assigns no risk score. |
| [`google_secops_rule_id_literal`](#google_secops_rule_id_literal) | portability | warning | Google Security Operations | The rule compares `detection.detection.rule_id` with a literal `ru_` id, which differs per tenant: match `detection.detection.rule_name` instead. |
| [`graylog_all_streams`](#graylog_all_streams) | noise | warning | Graylog | Graylog: no stream narrows the rule. |
| [`graylog_analyzed_field`](#graylog_analyzed_field) | reliability | warning | Graylog | A regex, wildcard, or range applies to an analysed Graylog field (`message`, `full_message`, or a Graylog Schema `text/standard` field), so it matches single lower-cased tokens, never the whole value. |
| [`graylog_double_backslash`](#graylog_double_backslash) | reliability | warning | Graylog | A Graylog query holds four backslashes in a row: `\\` is already one literal backslash, so `\\\\` matches two. |
| [`graylog_overlapping_window`](#graylog_overlapping_window) | noise | warning | Graylog | Graylog: overlapping windows alert once per run. |
| [`graylog_regex_operator`](#graylog_regex_operator) | reliability | warning | Graylog | A Graylog regex holds an unescaped `#`, `&`, `@`, `~`, `<`, or `>`, which Lucene reads as a regex operator, not the character. |
| [`graylog_regex_quote`](#graylog_regex_quote) | reliability | warning | Graylog | A Graylog regex holds an unescaped `"`, which Lucene reads as a quoted literal, not the character: escape it as `\"`. |
| [`graylog_schema_field`](#graylog_schema_field) | reliability | warning | Graylog | A field in a Graylog query is a near miss of a Graylog Schema field (the model Graylog Illuminate normalises to), so it likely misspells it and matches nothing; a field the schema lacks is custom and passes. |
| [`harfanglab_block_not_stable`](#harfanglab_block_not_stable) | reliability | warning | HarfangLab | A HarfangLab rule blocks or quarantines but its maturity is not Stable, so the agent only alerts. |
| [`harfanglab_unknown_setting`](#harfanglab_unknown_setting) | reliability | warning | HarfangLab | A HarfangLab action, maturity or confidence is none of the words opentide knows, so the rule deploys as Alert, Experimental or Moderate instead. |
| [`harfanglab_yara_context`](#harfanglab_yara_context) | reliability | warning | HarfangLab | A HarfangLab YARA rule's meta context is not a comma-joined list, without blanks, of file, memory, file.pe, file.elf, file.macho, file.pdf, process and thread. |
| [`kql_deprecated_function`](#kql_deprecated_function) | portability | warning | Microsoft Sentinel, Microsoft Defender | KQL: a function has a newer name. |
| [`kql_deprecated_operator`](#kql_deprecated_operator) | portability | warning | Microsoft Sentinel, Microsoft Defender | KQL: an operator has a newer spelling. |
| [`kql_function_unavailable`](#kql_function_unavailable) | reliability | warning | Microsoft Sentinel | The KQL function is another dialect's: a Microsoft Defender advanced hunting function in a Microsoft Sentinel query. |
| [`kql_join_summarize_before_project`](#kql_join_summarize_before_project) | performance | warning | Microsoft Sentinel, Microsoft Defender | KQL: a join carries every column. |
| [`kql_render_not_valid`](#kql_render_not_valid) | hygiene | warning | Microsoft Sentinel, Microsoft Defender | render draws a chart; it has no effect in a detection rule. |
| [`kql_table_not_declared`](#kql_table_not_declared) | reliability | warning | Microsoft Sentinel, Microsoft Defender | A known table is not declared in visibility.toml. |
| [`kql_unknown_table`](#kql_unknown_table) | reliability | warning | Microsoft Sentinel | A table is neither known to the engine nor declared in visibility.toml. |
| [`kql_unknown_value`](#kql_unknown_value) | reliability | warning | Microsoft Sentinel | A string compared with an ASIM column that has enumerated values is not one of them. |
| [`kql_unscoped_search`](#kql_unscoped_search) | performance | warning | Microsoft Sentinel, Microsoft Defender | KQL: search without a table scans the workspace. |
| [`kql_unscoped_union`](#kql_unscoped_union) | performance | warning | Microsoft Defender | KQL: an unscoped union reads every table. |
| [`kql_where_not_first`](#kql_where_not_first) | performance | warning | Microsoft Sentinel, Microsoft Defender | A filter comes after a more expensive operator; filtering first scans fewer rows. |
| [`kql_wildcard_table`](#kql_wildcard_table) | performance | warning | Microsoft Sentinel, Microsoft Defender | KQL: a wildcard table name reads every matching table. |
| [`kuery_escape`](#kuery_escape) | reliability | warning | Elastic Security | A character needs escaping in Kibana KQL (kuery). |
| [`kuery_free_text`](#kuery_free_text) | performance | info | Elastic Security | A value with no field searches every field. |
| [`kuery_looks_like_lucene`](#kuery_looks_like_lucene) | reliability | warning | Elastic Security | The query reads like Lucene; language: lucene may be meant. |
| [`kuery_lucene_syntax`](#kuery_lucene_syntax) | reliability | warning | Elastic Security | Lucene syntax inside a Kibana KQL (kuery) query. |
| [`kuery_mixed_operators`](#kuery_mixed_operators) | portability | warning | Elastic Security | and and or mixed without parentheses in an ES\|QL KQL() string, where Elasticsearch gives them the same precedence. |
| [`kuery_parse_error`](#kuery_parse_error) | reliability | warning | Elastic Security | The Kibana KQL (kuery) query does not parse. |
| [`kuery_question_mark`](#kuery_question_mark) | reliability | info | Elastic Security | ? is a literal in Kibana KQL (kuery), not a single-character wildcard. |
| [`kuery_quoted_wildcard`](#kuery_quoted_wildcard) | reliability | info | Elastic Security | A wildcard inside quotes is a literal * in Kibana KQL (kuery). |
| [`kuery_range_type`](#kuery_range_type) | reliability | info | Elastic Security | A range compares a value of the wrong type. |
| [`lookback_long`](#lookback_long) | noise | warning | Elastic Security | Elastic: the overlap added to the interval is longer than an hour, so alerts repeat. |
| [`lookback_zero`](#lookback_zero) | reliability | warning | Elastic Security | Elastic: the look-back is zero. |
| [`lucene_bare_term`](#lucene_bare_term) | noise | warning | Elastic Security, Graylog, Carbon Black Cloud | A term with no field searches every field. |
| [`lucene_elasticsearch_only`](#lucene_elasticsearch_only) | reliability | warning | Carbon Black Cloud | The syntax works in Elasticsearch but not in Carbon Black Cloud. |
| [`lucene_escape`](#lucene_escape) | reliability | warning | Elastic Security, Graylog, Carbon Black Cloud | A character needs escaping in Lucene. |
| [`lucene_fuzzy`](#lucene_fuzzy) | reliability | warning | Elastic Security, Graylog, Carbon Black Cloud | Elasticsearch accepts only 0, 1, 2 or AUTO as a fuzziness. |
| [`lucene_kuery_syntax`](#lucene_kuery_syntax) | reliability | warning | Elastic Security, Graylog, Carbon Black Cloud | Kibana KQL (kuery) syntax inside a Lucene query. |
| [`lucene_looks_like_kuery`](#lucene_looks_like_kuery) | reliability | warning | Elastic Security | The query reads like Kibana KQL (kuery); language: kuery may be meant. |
| [`lucene_lowercase_operator`](#lucene_lowercase_operator) | reliability | warning | Elastic Security, Graylog, Carbon Black Cloud | Lucene operators are upper case; lowercase and/or/not are search terms. |
| [`lucene_mixed_operators`](#lucene_mixed_operators) | reliability | warning | Elastic Security, Graylog, Carbon Black Cloud | AND and OR mixed without parentheses do not bind as they read. |
| [`lucene_range_operator`](#lucene_range_operator) | reliability | warning | Elastic Security, Graylog | f:> 10 searches f for the text >; the value must follow the operator. |
| [`lucene_regexp`](#lucene_regexp) | reliability | warning | Elastic Security, Graylog, Carbon Black Cloud | The /regexp/ body is rejected by, or too costly for, Lucene's RegExp. |
| [`lucene_unescaped_slash`](#lucene_unescaped_slash) | reliability | warning | Elastic Security, Graylog, Carbon Black Cloud | An unescaped / starts a regular expression. |
| [`metadata_recommended`](#metadata_recommended) | hygiene | info | All | A recommended metadata key is empty. |
| [`microsoft_defender_column_not_in_output`](#microsoft_defender_column_not_in_output) | reliability | error | Microsoft Defender | Microsoft Defender: a mapped column is not in the query's output. |
| [`microsoft_defender_column_type`](#microsoft_defender_column_type) | reliability | warning | Microsoft Defender | An entity field or action column is mapped from an output column whose type is `dynamic`, `datetime`, `bool` or `timespan`. |
| [`microsoft_defender_impacted_asset_identifier`](#microsoft_defender_impacted_asset_identifier) | triage | warning | Microsoft Defender | A device or user mapping sets no strong identifier of its impacted asset. |
| [`microsoft_defender_no_entities`](#microsoft_defender_no_entities) | triage | warning | Microsoft Defender | Microsoft Defender: the block maps no entity. |
| [`microsoft_defender_nrt_query`](#microsoft_defender_nrt_query) | reliability | warning | Microsoft Defender | A `frequency: NRT` rule's query is one Defender documents it cannot run continuously: it reads more than one table or a table outside the NRT list, joins, unions, uses externaldata, has a comment, or reads `EmailEvents`' `LatestDeliveryLocation` or `LatestDeliveryAction`. |
| [`microsoft_defender_unprojected_output`](#microsoft_defender_unprojected_output) | triage | info | Microsoft Defender | The query returns columns no entity, action, custom detail or alert placeholder uses, from which Defender derives entity mappings of its own. |
| [`name_missing`](#name_missing) | hygiene | error | All | The object has no name. |
| [`name_unused`](#name_unused) | reliability | info | Microsoft Sentinel, Microsoft Defender | The query defines a name that nothing reads. |
| [`nested_object_file`](#nested_object_file) | hygiene | warning | All | An object file is in a subfolder. |
| [`placeholder`](#placeholder) | hygiene | warning | All | A value opentide new filled in is still there. |
| [`query_copied`](#query_copied) | hygiene | warning | All | Two rules on one platform run the same query. |
| [`query_slow_measured`](#query_slow_measured) | performance | advisory | Microsoft Sentinel, Splunk Enterprise Security, CrowdStrike Falcon, Elastic Security, Datadog Cloud SIEM | The platform measured a run longer than the budget. |
| [`recommended_field_missing`](#recommended_field_missing) | hygiene | info | All | A field the templates ask for is missing. |
| [`reviewed_before_modified`](#reviewed_before_modified) | hygiene | warning | All | The review is older than the last change. |
| [`risk_band`](#risk_band) | triage | warning | Elastic Security | Elastic: the risk score is outside its severity's band. |
| [`s1ql_all_field_search`](#s1ql_all_field_search) | performance | warning | SentinelOne | `* contains …` or `* matches …` in an S1QL query: valid, but it searches every field, which is slow in a rule body. |
| [`s1ql_event_type_case`](#s1ql_event_type_case) | reliability | warning | SentinelOne | An S1QL `event.type` or `event.category` compared to a value that equals a documented one only without regard to case: `event.type` is matched exactly, so the rule matches nothing. |
| [`s1ql_field_near_miss`](#s1ql_field_near_miss) | reliability | info | SentinelOne | A field in an S1QL query that SentinelOne's documented schema does not list but is one edit (two for names of 16 characters or more) from one it does: a hint, since third-party sources carry fields of their own. |
| [`s1ql_hyphen_field`](#s1ql_hyphen_field) | reliability | warning | SentinelOne | A hyphen without spaces joins two dotted field names into one name in an S1QL query (`a.b-c.d`), which is null when no such field exists: write `a.b - c.d` to subtract. |
| [`s1ql_legacy_operator`](#s1ql_legacy_operator) | portability | warning | SentinelOne | An S1QL 1.0 operator (`ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains`, `In AnyCase`) in a 2.0 rule body, which SentinelOne accepts and never matches; `In (` is the 1.0 spelling of `in (` (warning). |
| [`s1ql_literal_backslash`](#s1ql_literal_backslash) | reliability | warning | SentinelOne | A single backslash in an S1QL string literal that is not a `matches` pattern: the engine reads a backslash as an escape and drops it, so the value is not the path written. Double it, or use a raw string `r'…'`. |
| [`s1ql_ocsf_field`](#s1ql_ocsf_field) | reliability | info | SentinelOne | A field path in an S1QL query that is not an OCSF attribute path but is one edit (two for names of 16 characters or more) from one, in the one segment that fails to resolve (`src_endpiont.ip` for `src_endpoint.ip`): a hint. SentinelOne AI SIEM stores OCSF-normalised events with the OCSF attributes at the event root, and OCSF fixes its names, so a misspelling never matches such an event. |
| [`s1ql_ocsf_value`](#s1ql_ocsf_value) | reliability | info | SentinelOne | A literal compared with an OCSF enum attribute in an S1QL query (`severity_id = 7`, `class_uid in (3002, 9999)`) is not a number OCSF gives that attribute, so no OCSF-normalised event carries it: a hint, since other sources may have a field of that name. A caption written where its number goes (`severity_id = 'High'`) has the number as its suggestion. |
| [`s1ql_regex_backslash`](#s1ql_regex_backslash) | reliability | warning | SentinelOne | A single backslash in the pattern of an S1QL `matches`: the string drops it before the regex sees it (`\d` reaches the regex as `d`). Error before a letter, a digit, a regex operator or at the end; warning before a dot or other punctuation. Double the backslash. |
| [`s1ql_regex_dot`](#s1ql_regex_dot) | noise | warning | SentinelOne | An unescaped dot between two word characters in the pattern of an S1QL `matches`, which matches any character. |
| [`s1ql_subquery_leading_not`](#s1ql_subquery_leading_not) | reliability | warning | SentinelOne | A SentinelOne correlation sub-query starts with `!`: the API accepts it and the rule misbehaves. Start with a positive term. |
| [`sigma_aggregation`](#sigma_aggregation) | portability | warning | HarfangLab | A Sigma condition uses the Sigma 1 aggregation (`\| count(field) by group > 5`) or `near`, which Sigma 2 removed: an error under the standard dialect; under HarfangLab's, an error for `count()`, which the tenant refuses, and a warning for the others, whose support is not documented. |
| [`sigma_all_of_them`](#sigma_all_of_them) | hygiene | info | HarfangLab | A Sigma condition says `all of them`, which the specification discourages: downstream users cannot filter unwanted matches; use `all of <pattern>`. |
| [`sigma_attribute_type`](#sigma_attribute_type) | hygiene | warning | HarfangLab | A Sigma attribute has the wrong type or value: a `status`, `level` or correlation `type` outside its enumeration, an `id` that is not a UUID, a `date` or `modified` that is not YYYY-MM-DD, a `logsource` that is not a mapping, a `related` entry without its `id` or `type`, a `condition` that is null or not a string (a filter's cannot be a list), a field value that is an unquoted date, `.inf`, `.nan`, a number too large for a float or `!!binary` data, a `timespan` that is not `<n>[smhdMy]`, or, anywhere in the file, what YAML cannot load: a date the calendar does not have, or a tag it does not know or that does not fit its value. |
| [`sigma_invalid_regex`](#sigma_invalid_regex) | reliability | warning | HarfangLab | A Sigma `re` value is not a regular expression that compiles (an error), or uses metacharacters the specification calls unsupported (a warning). |
| [`sigma_missing_attribute`](#sigma_missing_attribute) | hygiene | warning | HarfangLab | A required key of a Sigma rule, correlation rule or filter is missing: `title`, `logsource` (with a `category`, a `product` or a `service`), `detection` and its `condition`, or the correlation and filter keys the specification marks mandatory. |
| [`sigma_modifier_combination`](#sigma_modifier_combination) | reliability | warning | HarfangLab | A Sigma field's modifiers do not combine or do not suit the value: `i`, `m` or `s` without `re`, `utf16*` or `wide` without `base64` or `base64offset`, `all` on a single value, `exists` with a non-boolean, a numeric modifier on a non-number, a text modifier (`contains`, `cidr`, `base64`) on a number, a boolean or null, two value-type modifiers that conflict, or HarfangLab's `version` alone (an error the tenant refuses), beside a modifier other than `lt`/`lte`/`gt`/`gte`, or on a value that is not a quoted version (`'3.10'`). |
| [`sigma_unknown_attribute`](#sigma_unknown_attribute) | hygiene | info | HarfangLab | A Sigma rule has a top-level key the specification does not define (custom attributes are allowed). |
| [`sigma_unknown_field`](#sigma_unknown_field) | reliability | warning | HarfangLab | A Sigma field is not among the fields of its log source (under HarfangLab's catalogue: an error for one its tenant refuses, such as a field of another category, and a warning for a name not known to have been tried; a hint under the standard taxonomy, only where it lists that log source's fields). |
| [`sigma_unknown_logsource`](#sigma_unknown_logsource) | reliability | warning | HarfangLab | A Sigma log source's product, category or service is outside the dialect's catalogue (under HarfangLab's, which also needs a `product`, and a `category` or a listed `service`: an error where its tenant refuses the log source, and a warning where that is not known; a hint under the standard taxonomy). |
| [`sigma_unused_identifier`](#sigma_unused_identifier) | hygiene | warning | HarfangLab | A Sigma search identifier is defined but no condition reaches it: not named, not covered by `them` or a pattern, and not prefixed with an underscore. |
| [`spl_datamodel_value`](#spl_datamodel_value) | reliability | info | Splunk Enterprise Security | The value is not one the CIM data model lists for the field (a hint: add-ons emit others). |
| [`spl_dataset_not_declared`](#spl_dataset_not_declared) | reliability | warning | Splunk Enterprise Security | A known Splunk dataset is not declared in visibility.toml. |
| [`spl_empty_command`](#spl_empty_command) | reliability | warning | Splunk Enterprise Security | A command with no arguments: Splunk runs it, but it does nothing, returns no results, or fails at run time. |
| [`spl_empty_stage`](#spl_empty_stage) | hygiene | warning | Splunk Enterprise Security | A trailing \| with no command; Splunk ignores it. |
| [`spl_leading_not`](#spl_leading_not) | performance | warning | Splunk Enterprise Security | SPL: a base search starts with NOT. |
| [`spl_search_operator`](#spl_search_operator) | reliability | warning | Splunk Enterprise Security | A search clause compares with an operator search does not have (`==`, `<>`, `=>`, `=<`, `!~`): Splunk accepts it but the comparison never matches, or `=~`, which compares with a value that starts with `~`. |
| [`spl_subsearch_truncation`](#spl_subsearch_truncation) | evasion | warning | Splunk Enterprise Security | SPL: a subsearch is cut at its result or time limit without a word. |
| [`spl_unknown_command`](#spl_unknown_command) | reliability | warning | Splunk Enterprise Security | The SPL command is not in the Splunk Search Reference or a catalogued app such as MLTK: a warning, since an app on the search head can add commands, or an error when the name is one edit from a known command or a subsearch starts with search terms. |
| [`spl_unknown_datamodel_field`](#spl_unknown_datamodel_field) | reliability | warning | Splunk Enterprise Security | The field is not in the CIM data model the search reads. |
| [`spl_unknown_function`](#spl_unknown_function) | reliability | warning | Splunk Enterprise Security | A function Splunk's eval and where do not have. |
| [`spl_wildcard`](#spl_wildcard) | performance | warning | Splunk Enterprise Security | SPL: a wildcard in a base search that nothing else narrows. |
| [`splunk_frequency_uneven`](#splunk_frequency_uneven) | noise | warning | Splunk Enterprise Security | Splunk: the runs are not the frequency apart. |
| [`splunk_real_time_bounds`](#splunk_real_time_bounds) | reliability | warning | Splunk Enterprise Security | Splunk: a real-time rule with an ordinary time never runs. |
| [`sysdig_list_self_reference`](#sysdig_list_self_reference) | reliability | warning | Sysdig Secure | A block list names itself: Falco keeps the name as a literal item, which on Sysdig resolves against a tenant list of that name, not this one. |
| [`technique_not_enterprise`](#technique_not_enterprise) | portability | warning | Elastic Security | Elastic: the technique is not in the Enterprise matrix, so deploy skips it. |
| [`technique_removed`](#technique_removed) | hygiene | advisory | All | The rule names an ATT&CK technique that has been removed. |
| [`threshold_lookback`](#threshold_lookback) | noise | warning | Elastic Security | Elastic: a threshold rule's windows overlap, so alerts repeat. |
| [`yaml_parse`](#yaml_parse) | hygiene | error | All | The file does not parse. |
| [`yara_engine_version`](#yara_engine_version) | portability | warning | HarfangLab | This YARA uses a feature newer than the YARA engine the platform's oldest agents run: those agents do not load the rule. |
| [`yara_entrypoint_deprecated`](#yara_entrypoint_deprecated) | portability | warning | HarfangLab, Bitdefender GravityZone | entrypoint is deprecated in libyara and refused by YARA-X (yara_undefined_identifier); use pe.entry_point or elf.entry_point. |
| [`yara_meta_missing`](#yara_meta_missing) | hygiene | warning | HarfangLab | A non-private YARA rule lacks a meta key the platform profile recommends. |
| [`yara_module_unconfirmed`](#yara_module_unconfirmed) | portability | warning | HarfangLab, Bitdefender GravityZone | The YARA module is known but not confirmed on the platform's agents. |
| [`yara_slow_pattern`](#yara_slow_pattern) | performance | warning | HarfangLab, Bitdefender GravityZone | libyara warns that this YARA string or loop may slow scanning down. |
| [`yara_suspicious_expression`](#yara_suspicious_expression) | reliability | warning | HarfangLab, Bitdefender GravityZone | A YARA condition is invariant, unsatisfiable or not boolean, or compares an integer with a boolean. |
| [`yaral_deprecated_field`](#yaral_deprecated_field) | portability | warning | Google Security Operations | The UDM field is deprecated. |
| [`yaral_leading_wildcard_regex`](#yaral_leading_wildcard_regex) | performance | warning | Google Security Operations | The regular expression starts with `.*` without an anchor: RE2 matches anywhere already, and the prefix only costs time. |
| [`yaral_reference_list_deprecated`](#yaral_reference_list_deprecated) | portability | warning | Google Security Operations | Reference lists are deprecated from May 2027 and migrate to data tables by July 2027: use a data table (`%table.column`). |
| [`yaral_string_escape`](#yaral_string_escape) | portability | warning | Google Security Operations | A double-quoted string holds an escape Google does not document (only backslash, double quote, n, r and t); the tenant decides whether it compiles. |
| [`yaral_unfiltered_event`](#yaral_unfiltered_event) | performance | warning | Google Security Operations | An event variable has no equality on `metadata.event_type`, `metadata.log_type` or `metadata.product_name`, so the rule scans every event. |

## allow_code_unknown

An allow comment names a code that does not exist.

Severity: warning. Group: hygiene. Platforms: all.

**A code that is no lint.** The comment does not cover the finding you meant, so the finding is still reported.

### Reported

The code has a typo.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
configurations:
  sentinel:
    status: PRODUCTION
    query: |  # opentide:allow kql_unscoped_serach -- the host can appear in any table
      search "HOST-0042" | where TimeGenerated > ago(1h)
```

### Not reported

The code is the one the finding shows.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
configurations:
  sentinel:
    status: PRODUCTION
    query: |  # opentide:allow kql_unscoped_search -- the host can appear in any table
      search "HOST-0042" | where TimeGenerated > ago(1h)
```

### How to fix

Write the code as the finding shows it, one for each lint: `# opentide:allow kql_unscoped_search, kql_where_not_first -- <reason>`.

### How it is found

A `# opentide:allow` comment names something that is not the code of a lint. The name is misspelt, is a group such as `performance`, is retired, or is a code that only `opentide validate` reports: no comment allows an error. The other codes of the comment still count.

### When to ignore it

Never. Correct the name or delete it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
allow_code_unknown = "off"
```

## allow_reason_missing

An allow comment gives no reason.

Severity: warning. Group: hygiene. Platforms: all.

**No reason given.** The comment allows nothing, so the finding is still reported. Without a reason, nobody can judge later whether the exception still holds.

### Reported

The comment says what it allows, not why.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
configurations:
  sentinel:
    status: PRODUCTION
    query: |  # opentide:allow kql_unscoped_search
      search "HOST-0042" | where TimeGenerated > ago(1h)
```

### Not reported

The reason follows two dashes.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
configurations:
  sentinel:
    status: PRODUCTION
    query: |  # opentide:allow kql_unscoped_search -- the host can appear in any table
      search "HOST-0042" | where TimeGenerated > ago(1h)
```

### How to fix

End the comment with two dashes and why the finding is fine here: `# opentide:allow kql_unscoped_search -- the host can appear in any table`. If there is no reason, change the rule and delete the comment.

### How it is found

A `# opentide:allow` comment names no code, or has no text after `--`. It is reported at the comment.

### When to ignore it

Never. The comment does nothing as it is.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
allow_reason_missing = "off"
```

## allow_unused

An allow comment matches no finding.

Severity: info. Group: hygiene. Platforms: all.

**A comment with nothing to allow.** A comment left behind hides the next finding of that lint, one that nobody has looked at.

### Reported

The query names one table, so nothing is left to allow.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
configurations:
  sentinel:
    status: PRODUCTION
    query: |  # opentide:allow kql_unscoped_search -- the host can appear in any table
      SecurityEvent | where EventID == 4688
```

### Not reported

The comment covers a finding.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
configurations:
  sentinel:
    status: PRODUCTION
    query: |  # opentide:allow kql_unscoped_search -- the host can appear in any table
      search "HOST-0042" | where TimeGenerated > ago(1h)
```

### How to fix

Delete the code from the comment, or the whole comment when it names no other. If the finding is still there, move the comment to its line, or for a query to the key that holds it (`query: |`).

### How it is found

A `# opentide:allow` comment covers no finding of a code it names: the finding is gone, or the comment is on another line. Not reported when the lint did not run there, because it is `off`, `--check` left it out, or the query has an error, which `opentide validate` reports. It is a note, and prints only with `--verbose`.

### When to ignore it

The finding comes and goes, for example with the tables that `visibility.toml` declares.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
allow_unused = "off"
```

## bitdefender_contains_no_wildcard

A `contains` value has neither `*` nor `?`, so GravityZone matches it as written; the author most likely meant `*value*`.

Severity: warning. Group: reliability. Platforms: Bitdefender GravityZone.

**Contains without a wildcard.** GravityZone compares the whole value, so the rule matches only an exact value and misses the longer ones.

### Reported

Only a command line that is exactly `-enc` matches.

```yaml
bitdefender:
  status: PRODUCTION
  detection:
    target: process
    criteria:
      - field: Process.CommandLine
        contains: -enc
```

### Not reported

The wildcards make it a substring search.

```yaml
bitdefender:
  status: PRODUCTION
  detection:
    target: process
    criteria:
      - field: Process.CommandLine
        contains: '*-enc*'
```

### How to fix

Add the wildcards you mean, such as `*-enc*`, or use `is` for an exact match.

### How it is found

The first value of a `contains` criterion has no `*` and no `?`.

### When to ignore it

You want an exact match. Writing it as `is` is clearer.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
bitdefender_contains_no_wildcard = "off"
```

### Sources

- [https://www.bitdefender.com/business/support/en/77209-1486297-detection-and-exclusion-criteria.html](https://www.bitdefender.com/business/support/en/77209-1486297-detection-and-exclusion-criteria.html)

## bitdefender_criterion_field

The criterion's field is not a field of the rule's target in the GravityZone criteria catalogue (a warning for a target bitdefender-1.0 does not list).

Severity: warning. Group: reliability. Platforms: Bitdefender GravityZone.

**A field the target may not have.** GravityZone may refuse the rule, because the criteria list has no such field for its target.

### Reported

The list has no `UserLogin.Nme` field.

```yaml
bitdefender:
  status: PRODUCTION
  detection:
    target: user connection
    criteria:
      - field: UserLogin.Nme
        is: admin
```

### Not reported

The field is in the list.

```yaml
bitdefender:
  status: PRODUCTION
  detection:
    target: user connection
    criteria:
      - field: UserLogin.Name
        is: admin
```

### How to fix

Use a field of the target, spelled as the Bitdefender catalogue spells it, or change the target.

### How it is found

`opentide lint` reports a criterion whose `field` is not listed for the block's `target`, on targets whose list is not complete, such as `user connection`. It is a warning. On `process`, `file`, `connection` and `registry` the same code is an error that `opentide validate` reports, because GravityZone refuses the field.

### When to ignore it

You have checked that GravityZone accepts the field for this target.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
bitdefender_criterion_field = "off"
```

### Sources

- [https://www.bitdefender.com/business/support/en/77209-1486297-detection-and-exclusion-criteria.html](https://www.bitdefender.com/business/support/en/77209-1486297-detection-and-exclusion-criteria.html)

## bitdefender_registry_full_hive

A `Registry.Key` value starts with a full hive name: GravityZone accepts it, and the rule never triggers. Write `HKLM`, `HKCU`, `HKU`, `HKCR`, `HKCC`, or `HKLU`.

Severity: warning. Group: reliability. Platforms: Bitdefender GravityZone.

**A long registry hive name.** GravityZone accepts the rule but it never matches, because registry keys are stored with short hive names.

### Reported

The long hive name never matches.

```yaml
bitdefender:
  status: PRODUCTION
  detection:
    target: registry
    criteria:
      - field: Registry.Key
        contains: 'HKEY_LOCAL_MACHINE\Software\Microsoft\Windows\CurrentVersion\Run*'
```

### Not reported

The short hive name matches.

```yaml
bitdefender:
  status: PRODUCTION
  detection:
    target: registry
    criteria:
      - field: Registry.Key
        contains: 'HKLM\Software\Microsoft\Windows\CurrentVersion\Run*'
```

### How to fix

Write the short name: `HKLM`, `HKCU`, `HKCR`, `HKCC`, `HKU` for a user's hive, or `HKLU` for other keys under `HKEY_USERS`.

### How it is found

A `Registry.Key` criterion has a value that starts with a long name such as `HKEY_LOCAL_MACHINE`. Case does not matter.

### When to ignore it

Never. The criterion cannot match.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
bitdefender_registry_full_hive = "off"
```

### Sources

- [https://www.bitdefender.com/business/support/en/77209-1486297-detection-and-exclusion-criteria.html](https://www.bitdefender.com/business/support/en/77209-1486297-detection-and-exclusion-criteria.html)

## bitdefender_severity_collapsed

`response.alert_severity` is `Critical` or `Informational` and the block sets no `severity`: GravityZone has three levels, so it is sent as `High` or `Low`.

Severity: warning. Group: triage. Platforms: Bitdefender GravityZone.

**A severity GravityZone lacks.** Analysts see a different severity than the rule states: `Critical` arrives as `High`, and `Informational` as `Low`.

### Reported

`Critical` is sent as `High`.

```yaml
response:
  alert_severity: Critical
configurations:
  bitdefender:
    status: PRODUCTION
    detection:
      target: process
      criteria:
        - field: Process.CommandLine
          contains: '*-enc*'
```

### Not reported

The block chooses the level.

```yaml
response:
  alert_severity: Critical
configurations:
  bitdefender:
    status: PRODUCTION
    severity: High
    detection:
      target: process
      criteria:
        - field: Process.CommandLine
          contains: '*-enc*'
```

### How to fix

Set `configurations.bitdefender.severity` to `Low`, `Medium` or `High` to choose the level.

### How it is found

`response.alert_severity` is `Critical` or `Informational` and the `bitdefender` block sets no `severity`.

### When to ignore it

The level that GravityZone receives is the one you want.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
bitdefender_severity_collapsed = "off"
```

## cbc_unknown_field

A field in a Carbon Black Cloud query is a near miss of a process search field.

Severity: warning. Group: reliability. Platforms: Carbon Black Cloud.

**The field name looks misspelt.** A field that Carbon Black does not have matches nothing, so the rule misses what it should find.

### Reported

`process_nmae` swaps two letters of `process_name`.

```lucene
process_nmae:cmd.exe
```

### Not reported

The field name is a known one.

```lucene
process_name:cmd.exe
```

### How to fix

Use the suggested field name.

### How it is found

A field name of four characters or more is one or two edits from a Carbon Black Cloud process search field, and is not a field itself. Not reported: names far from every known field, names with `*`.

### When to ignore it

Carbon Black accepts the field. Check it with `opentide validate query --live`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
cbc_unknown_field = "off"
```

### Sources

- [https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-fields/](https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-fields/)

## cql_deprecated_function

CrowdStrike's reference marks the CQL function deprecated.

Severity: warning. Group: portability. Platforms: CrowdStrike Falcon.

**A deprecated function.** CrowdStrike can remove a deprecated function. The rule then stops working.

### Reported

`lowercase` is meant for parsers.

```cql
#event_simpleName=ProcessRollup2
| lowercase(FileName)
```

### Not reported

`lower` does the same in a query.

```cql
#event_simpleName=ProcessRollup2
| name := lower(FileName)
```

### How to fix

Use the replacement, when the message names one. In a query, `lower()` replaces `lowercase()`.

### How it is found

The query calls a function that is marked deprecated and still works. A function that was already removed is a different finding, an error.

### When to ignore it

The function has no replacement yet and you follow CrowdStrike's release notes.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
cql_deprecated_function = "off"
```

### Sources

- [https://library.humio.com/crowdstrike-query-language/functions-lowercase.html](https://library.humio.com/crowdstrike-query-language/functions-lowercase.html)

## cql_event_field_near_miss

A CQL field is a near miss of a field seen with the Falcon event the query pins with #event_simpleName.

Severity: info. Group: reliability. Platforms: CrowdStrike Falcon.

**A field name close to a field of the event.** Field names are case-sensitive. A misspelled field is empty, so the filter matches nothing.

### Reported

`CommandLin` misses its last letter.

```cql
#event_simpleName=ProcessRollup2
| CommandLin=/mimikatz/i
```

### Not reported

The field name is complete.

```cql
#event_simpleName=ProcessRollup2
| CommandLine=/mimikatz/i
```

### How to fix

Use the field name that the message suggests.

### How it is found

The query names its events with `#event_simpleName`, and a field name is not known for them but is very close to one that is. Not reported: names with a dot, names shorter than four characters, names the query makes itself, names read after a step that brings in fields, names known for any other event, and names that are close to nothing. The list holds the fields that public queries read, not the full event schema.

### When to ignore it

The field exists in your events: the list is not complete.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
cql_event_field_near_miss = "off"
```

### Sources

- [https://library.humio.com/crowdstrike-query-language/](https://library.humio.com/crowdstrike-query-language/)

## cql_regex_group_under_or

A CQL regex with named groups is an operand of or, where LogScale extracts none of its fields.

Severity: warning. Group: reliability. Platforms: CrowdStrike Falcon.

**A named group under or extracts nothing.** The field you expect from the named group is never made. Later steps that read it get nothing.

### Reported

The group `space` is under `or`.

```cql
type=FOO or /disk_free=(?<space>[0-9]+)/
```

### Not reported

The expression is a step of its own.

```cql
type=FOO
| /disk_free=(?<space>[0-9]+)/
```

### How to fix

Run the regular expression as its own step, or remove the named group if you do not need the field.

### How it is found

A regular expression with a named group stands on its own, with no field before it, as one side of `or`. Not reported: a regular expression compared to a field, one with no named group, and one that is a step of its own.

### When to ignore it

You only filter with it and no step reads the group.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
cql_regex_group_under_or = "off"
```

### Sources

- [https://library.humio.com/crowdstrike-query-language/](https://library.humio.com/crowdstrike-query-language/)

## cql_string_escape

A CQL string has an escape LogScale does not translate; it keeps the backslash and the character.

Severity: warning. Group: reliability. Platforms: CrowdStrike Falcon.

**A backslash that is not an escape.** The string may not hold the text you meant, so the rule can miss events. A Windows path with single backslashes is the usual case.

### Reported

The backslashes of the path are not escaped.

```cql
#event_simpleName=ProcessRollup2
| ImageFileName="\Windows\System32\cmd.exe"
```

### Not reported

Each literal backslash is doubled.

```cql
#event_simpleName=ProcessRollup2
| ImageFileName="\\Windows\\System32\\cmd.exe"
```

### How to fix

Write `\\` for each literal backslash.

### How it is found

A quoted string holds a `\` before a character other than `"`, `\`, `n`, `t`, `u` or `x`. Not reported: a `/regex/`, and a string given to a function that reads it as a regular expression, such as `regex` or `replace`. A string given to a function that opentide does not know is not reported either.

### When to ignore it

You tested the query in your tenant and the string matches what you expect.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
cql_string_escape = "off"
```

### Sources

- [https://library.humio.com/crowdstrike-query-language/](https://library.humio.com/crowdstrike-query-language/)

## cql_unknown_event

The #event_simpleName value is not a Falcon sensor event the engine knows.

Severity: warning. Group: reliability. Platforms: CrowdStrike Falcon.

**An event name that is not known.** Event names are case-sensitive. A misspelled name matches no event, so the rule never fires.

### Reported

The name is written in the wrong case.

```cql
#event_simpleName=processrollup2
```

### Not reported

The name is written as Falcon sends it.

```cql
#event_simpleName=ProcessRollup2
```

### How to fix

Correct the name. The message suggests the closest known one.

### How it is found

`#event_simpleName` or `event_simpleName` is compared, with `=` or `!=`, to one name that is not in the list of Falcon events that opentide knows. Not reported: a value with a `*`, a regular expression, and a name given to a function such as `in()`.

### When to ignore it

The event is real and newer than the list: you can see it in your tenant.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
cql_unknown_event = "off"
```

### Sources

- [https://library.humio.com/crowdstrike-query-language/](https://library.humio.com/crowdstrike-query-language/)

## cql_unknown_field

A CQL field is a near miss of an ECS field, in a query for third-party data parsed to the CrowdStrike Parsing Standard.

Severity: warning. Group: reliability. Platforms: CrowdStrike Falcon.

**A field name close to an ECS field.** A misspelled field is empty on every event, so the filter matches nothing and the rule never fires.

### Reported

`process.nmae` is a typing error.

```cql
#Vendor=okta
| process.nmae="cmd.exe"
```

### Not reported

The field name is the ECS one.

```cql
#Vendor=okta
| process.name="cmd.exe"
```

### How to fix

Use the ECS field that the message suggests. Put a field of the vendor under `Vendor.`.

### How it is found

The query reads data parsed to the CrowdStrike Parsing Standard, which it says with `#Vendor`, `#event.module` or a third-party `#repo`, and a field name is close to an ECS field but is not one. Not reported: queries on Falcon events, names under `Vendor.`, names with a capital letter after a dot, names the query makes itself, names read after a step that brings in fields such as `parseJson()`, and names that are close to no ECS field.

### When to ignore it

Your parser really does make a field with this name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
cql_unknown_field = "off"
```

### Sources

- [https://library.humio.com/crowdstrike-query-language/](https://library.humio.com/crowdstrike-query-language/)

## datadog_calculated_field_in_rule

A detection rule's query names a calculated field (`#name`): real-time detection rules have none, so the clause never matches.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A rule uses a calculated field.** Calculated fields (`#name`) exist only in the Log Explorer. In a real-time detection rule the clause never matches.

### Reported

The rule has no `duration_ms` calculated field.

```datadog
service:api #duration_ms:>500
```

### Not reported

The query reads the log's own attribute.

```datadog
service:api @duration:>500000000
```

### How to fix

Search the attribute that the calculated field is made from. For a tag, write it without `#`, such as `env:prod`.

### How it is found

Reported for a `#name` field in the query of a detection rule. Not reported: `.datadog` files and hunts, where Log Explorer syntax is allowed.

### When to ignore it

Never for a real-time detection rule, because the clause cannot match there.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_calculated_field_in_rule = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/calculated_fields/](https://docs.datadoghq.com/logs/explorer/calculated_fields/)

## datadog_cidr_as_value

A detection rule's query writes a CIDR block as a value (`@ip:10.0.0.0/8`), which is compared as text and never matches an address: use `CIDR(@ip, 10.0.0.0/8)`.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A network block is written as a value.** The block is compared as plain text, so the rule never matches an address inside it.

### Reported

No address is equal to this text.

```datadog
source:vpc @network.client.ip:192.168.0.0/16
```

### Not reported

The function tests whether the address is in the block.

```datadog
source:vpc CIDR(@network.client.ip, 192.168.0.0/16)
```

### How to fix

Use the function: `CIDR(@network.client.ip, 10.0.0.0/8)`. It takes more than one block.

### How it is found

Reported when a field's value in a detection rule query is an IPv4 or IPv6 block with a prefix length, such as `10.0.0.0/8`. Not reported: single addresses, the `CIDR()` function, and `.datadog` files and hunts.

### When to ignore it

Only when the attribute holds the block itself as text, such as a firewall rule's source range.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_cidr_as_value = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_condition_mixed

A Datadog case condition mixes && and || in one group without parentheses, whose precedence Datadog does not document.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A condition mixes && and ||.** Datadog does not document which of `&&` and `||` binds tighter in a case condition. The case may trigger at other counts than you expect.

### Reported

It is not clear which parts belong together.

```yaml
datadog:
  status: PRODUCTION
  queries:
    - name: a
      query: source:okta
    - name: b
      query: source:auth0
    - name: c
      query: source:cloudtrail
  cases:
    - condition: a > 1 || b > 1 && c > 1
```

### Not reported

The parentheses settle the order.

```yaml
datadog:
  status: PRODUCTION
  queries:
    - name: a
      query: source:okta
    - name: b
      query: source:auth0
    - name: c
      query: source:cloudtrail
  cases:
    - condition: (a > 1 || b > 1) && c > 1
```

### How to fix

Add parentheses, or split the condition into two cases.

### How it is found

Reported when a case `condition` uses `&&` and `||` together with no parentheses to group them. Not reported: parentheses around one part, one operator only, or two sides of `THEN` that each use one.

### When to ignore it

Only when you have tested in your tenant how the condition is read. Parentheses are cheaper.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_condition_mixed = "off"
```

### Sources

- [https://docs.datadoghq.com/security/cloud_siem/detect_and_monitor/custom_detection_rules/create_rule/](https://docs.datadoghq.com/security/cloud_siem/detect_and_monitor/custom_detection_rules/create_rule/)

## datadog_curly_quote

A Datadog search holds a curly quote, which is not a quote: the words around it are searched as separate terms.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A curly quote is used.** A curly quote does not start or end a phrase. Datadog searches the words separately, so the query does not find the text you meant.

### Reported

The quotes come from a text editor.

```datadog
@evt.name:“Console Login”
```

### Not reported

Straight quotes make one phrase.

```datadog
@evt.name:"Console Login"
```

### How to fix

Replace the curly quotes with straight double quotes (`"`). Text pasted from a document or a chat often has curly ones.

### How it is found

Reported for `“` or `”` in a word of the query, once for each pair. Not reported: a curly quote inside a phrase that already has straight quotes, and single curly quotes.

### When to ignore it

When the data holds a curly quote and you search for it. Put the text inside straight quotes, which also removes the finding.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_curly_quote = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_detached_operator

A Datadog exclusion `-` is followed by a space.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A space follows the minus sign.** A reader cannot see at once what the `-` excludes. Datadog's documentation always writes it against the term.

### Reported

There is a space after the `-`.

```datadog
source:okta - @evt.outcome:SUCCESS
```

### Not reported

The `-` touches the clause it excludes.

```datadog
source:okta -@evt.outcome:SUCCESS
```

### How to fix

Remove the space, or write `NOT`.

### How it is found

Reported when the exclusion `-` is followed by a space. Not reported: `-` written against a term, and the word `NOT`.

### When to ignore it

Only when you have checked that the query excludes what you expect. Removing the space is simpler.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_detached_operator = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_duration_in_rule

A detection rule's comparison carries a duration unit (`@duration:>1s`): a rule never matches it; write the number in the attribute's own unit.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A rule compares with a time unit.** A detection rule never matches a comparison or range that has a time unit such as `1s`. The same query works in the Log Explorer, so the test there misleads you.

### Reported

The rule never finds a slow request.

```datadog
service:api @duration:>1s
```

### Not reported

One second is written in nanoseconds.

```datadog
service:api @duration:>1000000000
```

### How to fix

Write the number in the unit of the attribute. The standard `@duration` is in nanoseconds, so one second is `1000000000`.

### How it is found

Reported for a comparison or a range with a duration unit in the query of a detection rule. Not reported: plain numbers, and `.datadog` files and hunts, where the unit is converted.

### When to ignore it

Never for a detection rule, because the clause cannot match.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_duration_in_rule = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_lowercase_operator

A lower-case `and`, `or` or `not` stands between field clauses or in a value group, where Datadog reads it as a search term, not an operator.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**An operator is in lower case.** Datadog searches for the word `and`, `or` or `not` instead of using it as an operator. The query then matches the wrong events, or none.

### Reported

`or` is read as one more value.

```datadog
@evt.name:(ConsoleLogin or AssumeRole)
```

`or` is searched as text.

```datadog
source:okta or source:auth0
```

### Not reported

The operator is in capitals.

```datadog
@evt.name:(ConsoleLogin OR AssumeRole)
```

### How to fix

Write `AND`, `OR` or `NOT` in capitals.

### How it is found

Reported for `and`, `or` or `not`, not in all capitals, between two clauses that are not free text, or anywhere in a value group. Not reported: the same word between plain search words, or before the first clause.

### When to ignore it

When a value group really searches for the word `and`, `or` or `not`. Quote the word to say so.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_lowercase_operator = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_message_template

A Datadog signal message holds a tag that is a conditional or a helper by its form (`{{#is_mtach ...}}`, `{{evl "..."}}`) which Datadog's notification pages do not list.

Severity: warning. Group: triage. Platforms: Datadog Cloud SIEM.

**A message tag looks misspelled.** Datadog may show a misspelled conditional or helper as written. The analyst then reads braces in the signal, or text that should be hidden.

### Reported

`is_mtach` is a typo of `is_match`.

```yaml
datadog:
  status: PRODUCTION
  queries:
    - name: a
      query: source:okta
  cases:
    - condition: a > 0
  message: |
    {{#is_mtach "@evt.name" "login"}}A login{{/is_mtach}}
```

### Not reported

The conditional is spelled correctly.

```yaml
datadog:
  status: PRODUCTION
  queries:
    - name: a
      query: source:okta
  cases:
    - condition: a > 0
  message: |
    {{#is_match "@evt.name" "login"}}A login{{/is_match}}
```

### How to fix

Spell the conditional or helper as Datadog's notification pages do. To show braces on purpose, use a raw block.

### How it is found

Reported for a tag in the `message` that looks like a conditional or helper (it starts with `#`, `^` or `/`, or has quoted arguments) and is not one Datadog lists. Not reported: variables such as `{{service.name}}`, escaped tags, and text in a raw block.

### When to ignore it

When Datadog has added a conditional or helper that opentide does not know yet, and you have seen it render.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_message_template = "off"
```

## datadog_mixed_boolean

A Datadog search puts OR beside an AND, written or implied, without parentheses: AND binds tighter, so the AND group is one operand of the OR.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**OR and AND are mixed without parentheses.** The query can match far more events than you expect. `AND`, also when written as a space, binds tighter than `OR`.

### Reported

Any log with the word `warning` matches, from every service.

```datadog
service:azure-service-bus status:error OR warning
```

### Not reported

The parentheses keep both statuses inside the service.

```datadog
service:azure-service-bus status:(error OR warning)
```

### How to fix

Add parentheses that say which parts belong together.

### How it is found

Reported when an `OR` has an `AND`, written or implied, on one of its sides without parentheses, between clauses or inside a value group. Not reported: a query with only `AND` or only `OR`, or one where parentheses group the parts.

### When to ignore it

When you really mean that the `AND` part is one side of the `OR`. Parentheses say the same and remove the finding, so add them.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_mixed_boolean = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_ocsf_attribute

An `@ocsf.*` attribute is not an attribute of the Open Cybersecurity Schema Framework: OCSF fixes its attribute names, so a misspelling never matches an event.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**An OCSF attribute does not exist.** OCSF fixes its attribute names. A misspelled name matches no event, and the rule stays silent.

### Reported

`ipp` is not an attribute of the source endpoint.

```datadog
@ocsf.src_endpoint.ipp:10.0.0.1
```

### Not reported

The attribute is in the schema.

```datadog
@ocsf.src_endpoint.ip:10.0.0.1
```

### How to fix

Write the name from the OCSF schema; the message suggests one when it is close. Put your own fields under `@ocsf.unmapped`.

### How it is found

Reported for an `@ocsf.` path that no OCSF class or object has. Not reported: anything under `@ocsf.unmapped`, paths that Datadog's own integrations write, and paths with a wildcard or an escape.

### When to ignore it

When a pipeline or integration of yours really writes this attribute, or a vendor's OCSF extension defines it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_ocsf_attribute = "off"
```

### Sources

- [https://docs.datadoghq.com/security/cloud_siem/ingest_and_enrich/open_cybersecurity_schema_framework/](https://docs.datadoghq.com/security/cloud_siem/ingest_and_enrich/open_cybersecurity_schema_framework/)

## datadog_ocsf_value

A literal compared with an OCSF enum attribute (`@ocsf.class_uid`, `@ocsf.severity_id`, any `*_id`) is not one of the values OCSF defines for it, so it never matches an event.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**An OCSF value does not exist.** An OCSF `*_id` attribute holds a number from a fixed list. Any other value matches no event.

### Reported

OCSF has no severity 7.

```datadog
@ocsf.severity_id:7
```

### Not reported

4 and 5 are High and Critical.

```datadog
@ocsf.severity_id:(4 OR 5)
```

### How to fix

Use a number that OCSF lists. Write a label such as High as its number, `4`.

### How it is found

Reported for a literal that an OCSF `*_id` attribute, `class_uid`, `type_uid`, `class_name` or `category_name` cannot have. Not reported: wildcards, comparisons, ranges, the uids of a vendor's own extension, and free labels such as `@ocsf.severity`.

### When to ignore it

When your pipeline writes its own values into this attribute.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_ocsf_value = "off"
```

### Sources

- [https://docs.datadoghq.com/security/cloud_siem/ingest_and_enrich/open_cybersecurity_schema_framework/](https://docs.datadoghq.com/security/cloud_siem/ingest_and_enrich/open_cybersecurity_schema_framework/)

## datadog_or_free_text

A bare word follows `OR` right after a field clause (`@a:x OR y`): it is searched as free text, not as a value of the field; write `@a:(x OR y)`.

Severity: warning. Group: noise. Platforms: Datadog Cloud SIEM.

**A word after OR has no field.** `OR` does not carry the field over to the next word. The word is searched as free text, so events with that value in the field can be missed and unrelated events can match.

### Reported

`DeleteTrail` is not tied to `@evt.name`.

```datadog
@evt.name:StopLogging OR DeleteTrail
```

### Not reported

Both values belong to the field.

```datadog
@evt.name:(StopLogging OR DeleteTrail)
```

### How to fix

Put the values in a group, such as `@evt.name:(StopLogging OR DeleteTrail)`.

### How it is found

Reported when a plain word or number follows `OR` directly after a field with one value or one phrase. Not reported: words with wildcards or quotes, values inside a group, and `OR` between plain search words.

### When to ignore it

When you really mean a free-text search for the second word.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_or_free_text = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_pipelines_only

A Datadog search uses Observability Pipelines syntax (`_exists_:`, `_missing_:`, a quoted field name), which log search does not read the same way.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**Observability Pipelines syntax is used.** `_exists_:`, `_missing_:` and quoted field names belong to Observability Pipelines. Log search does not read them the same way, so the query can match nothing.

### Reported

This asks for a field in the pipeline syntax.

```datadog
source:okta _exists_:@usr.email
```

### Not reported

Log search asks for any value.

```datadog
source:okta @usr.email:*
```

### How to fix

Write `@attribute:*` for a field that exists and `-@attribute:*` for one that is missing. Write field names without quotes.

### How it is found

Reported for a `_exists_:` or `_missing_:` clause and for a field name written in quotes. Not reported: quoted values.

### When to ignore it

When the file is meant for Observability Pipelines and is never run as a log search or a detection rule.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_pipelines_only = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_range

A Datadog range is malformed (a missing bound, a lower-case `to`), has an open bound (`*`) in a Logs Search, or mixes an inclusive and an exclusive bound.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A range is written wrongly.** Datadog refuses a range it cannot read, so the rule or search does not run. A range with two kinds of bracket is not documented, so you cannot be sure which ends it includes.

### Reported

The range opens with one kind of bracket and closes with the other.

```datadog
@http.status_code:[400 TO 499}
```

The brackets do not match.

```datadog
@http.status_code:[400 TO 499}
```

`TO` is in lower case.

```datadog
@http.status_code:[400 to 499]
```

### Not reported

Both ends use the same bracket.

```datadog
@http.status_code:[400 TO 499]
```

### How to fix

Write `[low TO high]` to include both ends, or `{low TO high}` to exclude them. For an open end, write a comparison such as `@network.destination.port:>=443`.

### How it is found

Reported for a range with a missing bound or closing bracket, a `to` that is not upper case, or one `[ ]` bracket with one `{ }` bracket. In a `.datadog` file or a hunt, an open bound (`*`) is also reported, because Logs Search refuses it; a detection rule accepts it, so it is not reported there. Only the mixed brackets are a warning. The other cases are errors, which `opentide validate` reports too.

### When to ignore it

Never for an error, because Datadog refuses the query. For mixed brackets, only when you have checked in your tenant which ends are matched.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_range = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_slash_regex

A Datadog search value is written as a regular expression (`/ab+c/`): the search syntax has none, so it is searched as that literal text.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A regular expression is written.** Datadog log search has no regular expressions. The value is searched as literal text, slashes included, so the rule does not match what the pattern describes.

### Reported

Datadog looks for the slashes and dots themselves.

```datadog
@http.url_details.path:/admin.*/
```

### Not reported

A wildcard matches the start of the path.

```datadog
@http.url_details.path:\/admin*
```

### How to fix

Use the wildcards `*` and `?`, or list the values in a group.

### How it is found

Reported for a field value that starts and ends with `/` and has a pattern part such as `+`, `|`, `$`, `.*` or `\d`. Not reported: paths such as `/var/log/`, and values inside quotes.

### When to ignore it

When the log really holds this text with its slashes, such as a logged pattern. Quote the value to say so.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_slash_regex = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_symbol_operator

`&&`, `||` or `!` stands as a Datadog search operator: Datadog reads them as AND, OR and NOT, but its docs list them as characters to escape; write AND, OR or NOT.

Severity: warning. Group: portability. Platforms: Datadog Cloud SIEM.

**A symbol is used as an operator.** Datadog's documentation lists `&`, `|` and `!` as characters to escape, not as operators. When `&&` or `||` touches a word, it may not work as an operator at all.

### Reported

`&&` is used in place of `AND`.

```datadog
source:okta && @evt.outcome:FAILURE
```

This searches for the value `y&&x`.

```datadog
@pa:y&&x
```

### Not reported

The operator is written as a word.

```datadog
source:okta AND @evt.outcome:FAILURE
```

### How to fix

Write `AND`, `OR`, `NOT` or `-`. To search for the characters, escape them.

### How it is found

Reported for `&&`, `||` or `!` used as an operator, and for `&&` or `||` that touches a word. Not reported: the words `AND`, `OR`, `NOT`, the `-` exclusion, and escaped or quoted symbols.

### When to ignore it

Only when the query does what you expect in your tenant. The words are always safer.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_symbol_operator = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_unknown_attribute

A Datadog search field is a dotted bare key, searched as a tag, where an `@attribute` was probably meant.

Severity: info. Group: reliability. Platforms: Datadog Cloud SIEM.

**An attribute may be missing its @.** A field without `@` is searched as a tag or a reserved attribute. If you meant a log attribute, the query does not find it.

### Reported

This searches a tag called `evt.name`.

```datadog
source:cloudtrail evt.name:ConsoleLogin
```

### Not reported

The `@` searches the attribute.

```datadog
source:cloudtrail @evt.name:ConsoleLogin
```

### How to fix

Add `@` before the name.

### How it is found

Reported as a hint for a field name that has a dot and no `@`, such as `evt.name:`. Not reported: names without a dot, such as `service` or `env`, names with an escaped dot, and plain search words.

### When to ignore it

When you really search a tag whose name has a dot. Escape the dot (`evt\.name`) to say so.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_unknown_attribute = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## datadog_wildcard_in_phrase

A `*` or `?` touches a word inside a quoted phrase, where it is a literal character, not a wildcard: the phrase never matches what it seems to.

Severity: warning. Group: reliability. Platforms: Datadog Cloud SIEM.

**A wildcard is inside quotes.** Inside quotes, `*` and `?` are plain characters. A rule that expects a wildcard there never matches.

### Reported

This looks only for text that has the asterisks.

```datadog
@process.command_line:"*mimikatz*"
```

### Not reported

The wildcards are outside quotes.

```datadog
@process.command_line:*mimikatz*
```

### How to fix

Take the wildcard out of the quotes, and escape each space with a backslash, such as `*my\ test*`.

### How it is found

Reported when a quoted phrase has `*` or `?` directly next to a letter or a digit. Not reported: a `*` or `?` that stands alone, such as `"SELECT * FROM"`, and wildcards outside quotes.

### When to ignore it

When you search for a real `*` or `?` next to a word, such as in a file pattern on a command line.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
datadog_wildcard_in_phrase = "off"
```

### Sources

- [https://docs.datadoghq.com/logs/explorer/search_syntax/](https://docs.datadoghq.com/logs/explorer/search_syntax/)

## ecs_type_mismatch

The operation cannot apply to the field's type, from ECS or from the columns visibility.toml declares for the index.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Field cannot take this value.** Elasticsearch rejects the query, or the condition never matches.

### Reported

A word is no address. `QSTR()` skips the condition without an error.

```esql
FROM logs-* METADATA _id
| WHERE QSTR("source.ip:internal")
```

`source.ip` is an IP field, so `LIKE` does not work on it.

```esql
FROM logs-* METADATA _id
| WHERE source.ip LIKE "10.*"
```

### Not reported

A network block matches the addresses.

```esql
FROM logs-* METADATA _id
| WHERE CIDR_MATCH(source.ip, "10.0.0.0/8")
```

### How to fix

Use a value that fits the type, or use a text field.

### How it is found

Reported when a query uses a field in a way its type does not allow, such as `LIKE` on an IP field or a word compared with a number. The type comes from ECS or from `visibility.toml`, and only for `logs-*` indices. It is usually an error that `opentide validate` reports too. In `QSTR()` it is a warning, and the condition matches nothing.

### When to ignore it

Your mapping differs from ECS. Declare the field and its type in `visibility.toml`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
ecs_type_mismatch = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/ecs/ecs-field-reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference)

## ecs_unexpected_event_type

The `event.type` value is not one the Elastic Common Schema expects for the `event.category` the same query selects.

Severity: info. Group: reliability. Platforms: Elastic Security.

**Event type does not fit the category.** Data that follows ECS does not use this pair, so the rule may find nothing.

### Reported

`process` events are not `connection` events.

```esql
FROM logs-* METADATA _id
| WHERE event.category == "process" AND event.type == "connection"
```

### Not reported

`start` is expected for `process`.

```esql
FROM logs-* METADATA _id
| WHERE event.category == "process" AND event.type == "start"
```

### How to fix

Use one of the event types that the finding lists.

### How it is found

Reported for a query on `logs-*` indices that asks for an `event.category` and also for an `event.type` that ECS does not expect with it. Not reported for custom categories or types, or when `visibility.toml` declares these fields.

### When to ignore it

Your data source uses this pair. Check a sample of events first.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
ecs_unexpected_event_type = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/ecs/ecs-field-reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference)

## ecs_unknown_field

The field is not in the Elastic Common Schema, on indices that use it, nor declared for the index in visibility.toml; ECS allows custom fields.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Field name looks mistyped.** A field that does not exist is empty, so the condition never matches and the rule stays silent.

### Reported

`process.nmae` is one swap from `process.name`.

```esql
FROM logs-* METADATA _id
| WHERE process.nmae == "cmd.exe"
```

### Not reported

The ECS name.

```esql
FROM logs-* METADATA _id
| WHERE process.name == "cmd.exe"
```

### How to fix

Use the suggested name.

### How it is found

Reported for a query on `logs-*` indices, when a field is not in ECS but is very close to an ECS field, such as `process.nmae`. Not reported for your own fields, fields declared in `visibility.toml`, integration fields such as `winlog.*`, or `Ext` fields.

### When to ignore it

The field really exists in your data. Declare it in `visibility.toml`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
ecs_unknown_field = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/ecs/ecs-field-reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference)

## ecs_unknown_value

The value is a near miss of one the Elastic Common Schema allows for the field, such as `event.category`, on indices that use it.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Value looks mistyped.** The comparison is exact, so a mistyped or wrongly capitalised value matches nothing.

### Reported

ECS writes `process` in lower case.

```esql
FROM logs-* METADATA _id
| WHERE event.category == "Process"
```

### Not reported

The allowed value.

```esql
FROM logs-* METADATA _id
| WHERE event.category == "process"
```

### How to fix

Use the suggested value.

### How it is found

Reported for a query on `logs-*` indices, when a value is very close to one of the values ECS allows for the field. Not reported for other values, for wildcards, for fields declared in `visibility.toml`, or when the comparison ignores case. A difference of case is not reported when the query also lists the correct spelling.

### When to ignore it

Your data really holds this spelling.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
ecs_unknown_value = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/ecs/ecs-field-reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference)

## elastic_dataset_not_declared

A known Elastic dataset is not declared in visibility.toml.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Index pattern is not declared.** The rule reads an index that your workspace does not list, so it may be a typing error or data that you do not collect. Then the rule finds nothing.

### Reported

The workspace declares only the endpoint data, and the rule reads Winlogbeat.

```esql
// declared: logs-endpoint.events.*
FROM winlogbeat-* METADATA _id
| WHERE process.name == "powershell.exe"
```

### Not reported

The declared pattern covers the index that the rule reads.

```esql
// declared: logs-endpoint.events.*
FROM logs-endpoint.events.process-* METADATA _id
| WHERE process.name == "powershell.exe"
```

### How to fix

Correct the pattern, or add an `elastic` log source in `visibility.toml` whose `name` is the pattern.

### How it is found

Reported for an index pattern in the rule's `index`, in a threat match's `index`, or in an ES|QL `FROM`, when no `elastic` log source in `visibility.toml` names it or a pattern that covers it (`logs-*` covers `logs-azure.*`). Only reported when `visibility.toml` has at least one `elastic` log source. Not reported for data views or for patterns that start with `-`. `opentide validate` does not fail on it. `opentide lint` reports a pattern once, with every rule that reads it; the editor shows it in each rule.

### When to ignore it

The data is collected and you do not want to list it. It is usually better to add the log source.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
elastic_dataset_not_declared = "off"
```

## eql_argument_type

A literal has a type the EQL verifier rejects in this position.

Severity: info. Group: reliability. Platforms: Elastic Security.

**Wrong type of value.** Elasticsearch rejects the query, or the function cannot match.

### Reported

`cidrMatch` reads a field that holds a name.

```eql
network where cidrMatch(host.name, "10.0.0.0/8")
```

`:` compares strings, not numbers.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.name : 4624
```

### Not reported

A number is compared with `==`.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.pid == 4624
```

### How to fix

Pass the type that is asked for. Use `==` to compare numbers, and quote a field name that contains `-` with backticks.

### How it is found

Reported when a value or field given to a function or operator has the wrong type, for example a number where `:` needs a string. These are errors that `opentide validate` reports too. A softer note is given when `cidrMatch` reads an ECS field that is not an IP field.

### When to ignore it

Only for the `cidrMatch` note, when your own mapping makes the field an IP field. Declare it in `visibility.toml` if you can.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_argument_type = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_case_sensitive

EQL: the comparison heeds letter case, and the form that ignores it may be meant.

Severity: info. Group: evasion. Platforms: Elastic Security.

**Upper case where EQL wants lower case.** The rule may match nothing. EQL keywords are lower case, and event categories are compared with their case.

### Reported

`Process` does not match the category `process`.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    Process where process.name == "cmd.exe"
```

### Not reported

The category is lower case.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.name == "cmd.exe"
```

### How to fix

Write the keyword or the category in lower case.

### How it is found

Reported when a keyword such as `true` or `null` is written with capitals, so that EQL reads it as a field name. Also reported when the event category before `where` has a capital letter, such as `Process`. Values in strings are not reported.

### When to ignore it

You really have a field or a category with capitals in your own data.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_case_sensitive = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax#eql-syntax-comparison-operators](https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax#eql-syntax-comparison-operators)

## eql_expression_depth

The expression nests deeper than Elasticsearch accepts.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**EQL condition nested too deeply.** Recent Elasticsearch versions reject the query, so the rule stops working when you upgrade.

### Reported

251 brackets around one condition.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((process.name == "a")))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
```

### Not reported

A list keeps the condition flat.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.name in ("cmd.exe", "powershell.exe")
```

### How to fix

Remove the extra brackets, or use `in` or a list after `:` instead of a long condition.

### How it is found

Reported when brackets plus chains of `not`, `-` or `+` nest more than 250 levels. Elasticsearch 8.19.17 and later, 9.3.5 and later, 9.4.3 and later, and 9.5 reject it. Older versions accept it.

### When to ignore it

All your clusters are on a version that accepts it, and you do not plan to upgrade.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_expression_depth = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_field_comparison

Both sides of a comparison read fields, which EQL does not support.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Two fields are compared.** Elasticsearch EQL cannot compare one field with another, so the query fails.

### Reported

The `?` hides the error only while the field does not exist.

```eql
process where user.name == ?user.target.name
```

A user is compared with another field.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where user.name == user.target.name
```

### Not reported

The field is compared with a constant.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where user.name == "root"
```

### How to fix

Compare with a constant. To link events by a shared value, use `sequence by`.

### How it is found

Reported when both sides of a comparison, or a value in an `in` list, read a field. It is an error that `opentide validate` reports too. With an optional field (`?field`) it is a warning, because it only works while that field does not exist.

### When to ignore it

Never. The query only works by accident.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_field_comparison = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax#eql-syntax-comparison-operators](https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax#eql-syntax-comparison-operators)

## eql_literal_wildcard

A wildcard character is compared literally; use : or like for a pattern.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Wildcard compared as a plain asterisk.** `==`, `!=` and `in` search for the `*` character itself. The rule misses what you meant to match, or with `!=` lets it through.

### Reported

No file is named `*.ps1`, so nothing matches.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.name == "*.ps1"
```

### Not reported

`like` reads the wildcard.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.name like "*.ps1"
```

### How to fix

Use `:` or `like` for a wildcard. For `!=`, write `not ... like`.

### How it is found

Reported when a string with `*` follows `==`, `!=`, `in` or `in~`. Not reported with `:` or `like`, which read wildcards, or when the `*` stands next to a backslash.

### When to ignore it

You search for a real asterisk.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_literal_wildcard = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax#eql-syntax-comparison-operators](https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax#eql-syntax-comparison-operators)

## eql_maxspan_lookback

Elastic: a sequence is longer than the look-back.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Sequence longer than the look-back.** A sequence that starts near the end of one run and ends in the next can be missed by both.

### Reported

The sequence may take 8 minutes, and the look-back is 1 minute.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  scheduling:
    interval: 10m
    lookback: 1m
  query: |
    sequence by host.id with maxspan=8m
      [process where process.name == "cmd.exe"]
      [network where destination.port == 445]
```

### Not reported

The look-back is longer than the sequence.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  scheduling:
    interval: 10m
    lookback: 10m
  query: |
    sequence by host.id with maxspan=8m
      [process where process.name == "cmd.exe"]
      [network where destination.port == 445]
```

### How to fix

Raise `lookback` to at least the `maxspan`, or make `maxspan` shorter.

### How it is found

Reported for an EQL `sequence` whose `maxspan` is longer than `scheduling.lookback` (default `1m`) but not longer than the interval plus the look-back. A longer one is reported as `eql_maxspan_window` instead.

### When to ignore it

You accept that some slow sequences are missed to save search load.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_maxspan_lookback = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_maxspan_missing

A sequence has no maxspan, so partial sequences are held until they expire.

Severity: info. Group: performance. Platforms: Elastic Security.

**Sequence has no time limit.** The events can be hours apart, so unrelated events are joined. Elasticsearch also keeps more half-finished sequences in memory.

### Reported

No `maxspan`.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    sequence by host.id
      [process where process.name == "cmd.exe"]
      [network where destination.port == 445]
```

### Not reported

The two events must be close.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    sequence by host.id with maxspan=1m
      [process where process.name == "cmd.exe"]
      [network where destination.port == 445]
```

### How to fix

Add `with maxspan=` with the longest time the attack can take.

### How it is found

Reported for a `sequence` without `with maxspan=`. A sequence with a missing event (`![`) needs `maxspan`, and that is reported as a parse error instead.

### When to ignore it

The events really can be any time apart within the search window.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_maxspan_missing = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_maxspan_window

Elastic: a sequence is longer than the interval plus the look-back.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Sequence longer than the time searched.** A run searches only the interval plus the look-back. A sequence that may take longer does not fit in one run, so the slower attacks are missed.

### Reported

A 30 minute sequence in a run that searches 10 minutes.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  scheduling:
    interval: 5m
    lookback: 5m
  query: |
    sequence by host.id with maxspan=30m
      [process where process.name == "cmd.exe"]
      [network where destination.port == 445]
```

### Not reported

The look-back is as long as the sequence.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  scheduling:
    interval: 5m
    lookback: 10m
  query: |
    sequence by host.id with maxspan=10m
      [process where process.name == "cmd.exe"]
      [network where destination.port == 445]
```

### How to fix

Make `maxspan` shorter, or raise the look-back until it is at least as long as `maxspan`.

### How it is found

Reported for an EQL `sequence` whose `maxspan` is longer than `scheduling.interval` plus `scheduling.lookback`. The defaults are `5m` and `1m`. A `maxspan` that fits in that time but is longer than the look-back is reported as `eql_maxspan_lookback` instead.

### When to ignore it

Never. The rule says it looks for something that a run cannot see.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_maxspan_window = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_nested_comment

Elasticsearch nests /* */ comments; the comment ends later than it looks.

Severity: warning. Group: hygiene. Platforms: Elastic Security.

**Comment inside a comment.** Elasticsearch nests block comments, so more of your query can be commented out than you think.

### Reported

The comment holds a second `/*`.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    /* match /* shells */ here */
    process where process.name == "cmd.exe"
```

### Not reported

A line comment.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    // match shells
    process where process.name == "cmd.exe"
```

### How to fix

Remove the inner `/*`, or use `//` line comments.

### How it is found

Reported when `/*` appears inside a block comment that is still closed somewhere later. When it is never closed, a parse error is reported instead.

### When to ignore it

You know where the comment ends and the query is as you want it. Removing the inner `/*` is still safer.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_nested_comment = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_regex

The regular expression trips a Lucene RegExp pitfall.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Regular expression does not mean what it says.** Elasticsearch reads a regular expression differently from most tools, so the rule can miss events or fail.

### Reported

`^` and `$` are searched as plain characters.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.name regex "^cmd\\.exe$"
```

### Not reported

The pattern matches the whole value without anchors.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    process where process.name regex "cmd\\.exe"
```

### How to fix

Remove the anchors, escape the special characters, and use `regex~` to ignore case.

### How it is found

Reported for a `regex` pattern that uses `^` or `$` as anchors (the whole value must match anyway), that uses `@`, `#`, `&` or `~`, which are operators here, that uses `(?i)` or other `(?...)` groups, or that Elasticsearch rejects. A rejected pattern is an error that `opentide validate` reports too.

### When to ignore it

You use one of the operators on purpose.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_regex = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_runs_ignored

A decimal runs count is truncated by Elasticsearch.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**`runs` with a decimal is ignored.** The step must happen only once, not the number of times you meant. The rule alerts far more often.

### Reported

The five failures become one.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    sequence by user.name with maxspan=5m
      [authentication where event.outcome == "failure"] with runs=5.0
      [authentication where event.outcome == "success"]
```

### Not reported

A whole number repeats the step.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    sequence by user.name with maxspan=5m
      [authentication where event.outcome == "failure"] with runs=5
      [authentication where event.outcome == "success"]
```

### How to fix

Write a whole number from 1 to 100.

### How it is found

Reported when `with runs=` has a value that is not a whole number, such as `5.0`. Elasticsearch ignores it. A value of 0 or above 100 is a parse error instead.

### When to ignore it

Never. The value has no effect.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_runs_ignored = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## eql_until_term

runs or a missing-event term ![ ] is not allowed on until.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**`until` does not work as written.** The sequence does not end where you think, so the rule gives wrong results.

### Reported

`runs` on `until` adds an extra step.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    sequence by process.entity_id with maxspan=5m
      [process where event.type == "start"]
      [network where destination.port == 445]
      until [process where event.type == "end"] with runs=2
```

### Not reported

A plain `until` step ends the sequence.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  index:
    - logs-endpoint.events.*
  query: |
    sequence by process.entity_id with maxspan=5m
      [process where event.type == "start"]
      [network where destination.port == 445]
      until [process where event.type == "end"]
```

### How to fix

Remove `with runs` from the `until` step, and write it with `[`, not `![`.

### How it is found

Reported when `until` has `with runs` above 1, which adds copies of it as normal steps. Also reported when `until` is a missing event (`![`), for which Elasticsearch documents no behaviour.

### When to ignore it

Never. Neither form does what it says.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
eql_until_term = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/eql](https://www.elastic.co/docs/reference/query-languages/eql)

## esql_expression_depth

The expression nests deeper than Elasticsearch accepts.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Condition nested too deeply.** Elasticsearch rejects the query on some or all versions, so the rule does not run.

### Reported

301 brackets around one condition.

```esql
FROM logs-* METADATA _id
| WHERE (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((process.name == "a")))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
```

### Not reported

A list with `IN` does not nest.

```esql
FROM logs-* METADATA _id
| WHERE process.name IN ("cmd.exe", "powershell.exe")
```

### How to fix

Split the condition into several `WHERE` steps, or use `IN` for a long list of values.

### How it is found

Reported when an ES|QL expression nests more than 300 levels, counting brackets and long chains of `AND` or `OR`. Recent versions reject more than 300. Above 400 every version rejects it, and it is an error that `opentide validate` reports too.

### When to ignore it

All your clusters are on a version that allows up to 400, and you do not plan to upgrade.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
esql_expression_depth = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/esql](https://www.elastic.co/docs/reference/query-languages/esql)

## esql_group_by_column

A suppression group_by field is not a column the ES|QL query returns.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Suppression field is not in the result.** Deploy rejects the rule, because it cannot group alerts by a column that the query does not return.

### Reported

The query returns `source.ip` but not `user.name`.

```yaml
elastic:
  status: PRODUCTION
  type: esql
  suppression:
    group_by:
      - user.name
  query: |
    FROM logs-*
    | STATS failures = COUNT(*) BY source.ip
    | WHERE failures > 20
```

### Not reported

The field is a column of the result.

```yaml
elastic:
  status: PRODUCTION
  type: esql
  suppression:
    group_by:
      - source.ip
  query: |
    FROM logs-*
    | STATS failures = COUNT(*) BY source.ip
    | WHERE failures > 20
```

### How to fix

Add the field to `STATS ... BY` or `KEEP`, or group by a column that the query returns.

### How it is found

Reported for an `esql` rule when a field in `suppression.group_by` is not an output column of the query. Not reported when the columns cannot be known from the text alone.

### When to ignore it

Never. Deploy checks the columns and refuses the rule.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
esql_group_by_column = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/esql](https://www.elastic.co/docs/reference/query-languages/esql)

## esql_metadata_id

A non-aggregating ES|QL rule query has no METADATA _id, so alerts cannot be deduplicated.

Severity: warning. Group: noise. Platforms: Elastic Security.

**Query does not ask for the document id.** Before Kibana 9.4, Elastic Security cannot tell which events it has alerted on, so it repeats alerts.

### Reported

No `METADATA _id`.

```esql
FROM logs-*
| WHERE process.name == "mimikatz.exe"
```

### Not reported

The id is requested.

```esql
FROM logs-* METADATA _id, _version, _index
| WHERE process.name == "mimikatz.exe"
```

### How to fix

Add `METADATA _id, _version, _index` to `FROM`.

### How it is found

Reported for a `FROM` query without `STATS` that has no `METADATA _id`. Not reported for hunts, or when all your Elastic tenants are on 9.4 or later or serverless.

### When to ignore it

All your clusters are on 9.4 or later. Set the version on the tenant so that the lint knows it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
esql_metadata_id = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/esql](https://www.elastic.co/docs/reference/query-languages/esql)

## esql_parse_error

The ES|QL query does not parse.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**ES|QL does not parse.** Elasticsearch rejects the query, so the rule never runs.

### Reported

A no-break space, pasted from a web page, is read as part of the index name.

```esql
FROM logs-* METADATA _id
| WHERE process.name == "cmd.exe"
```

The bracket is not closed.

```esql
FROM logs-* METADATA _id
| WHERE (process.name == "cmd.exe"
```

### Not reported

The brackets match.

```esql
FROM logs-* METADATA _id
| WHERE (process.name == "cmd.exe")
```

### How to fix

Correct the query at the marked place.

### How it is found

Reported when the text is not valid ES|QL, for example a missing bracket or an unknown command. It is an error, and `opentide validate` reports it too. Text inside `KQL()` or `QSTR()` is checked with its own lints.

### When to ignore it

Never. Elasticsearch refuses the query.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
esql_parse_error = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/esql](https://www.elastic.co/docs/reference/query-languages/esql)

## esql_pattern

A LIKE or RLIKE pattern escapes or matches differently than it reads.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Pattern that Elasticsearch cannot read.** Elasticsearch fails the query, so the rule does not run.

### Reported

Elasticsearch 9 needs too much work to compile the `&` with the long repeat.

```esql
FROM logs-* METADATA _id
| WHERE process.command_line RLIKE "(.*-enc.*)&(.*[A-Za-z0-9+/=]{200,}.*)"
```

The escape before the dot is not allowed in `LIKE`.

```esql
FROM logs-* METADATA _id
| WHERE process.command_line LIKE "*evil\\.com*"
```

### Not reported

A dot needs no escape in `LIKE`.

```esql
FROM logs-* METADATA _id
| WHERE process.command_line LIKE "*evil.com*"
```

### How to fix

For a literal backslash in `LIKE`, write it escaped in the pattern as well. A raw string in triple quotes is easiest. Correct the regular expression for `RLIKE`.

### How it is found

Reported for a `LIKE` pattern with a backslash before anything other than `*`, `?` or a backslash, and for an `RLIKE` regular expression that Elasticsearch rejects or finds too complex. Most are errors that `opentide validate` reports too.

### When to ignore it

Never for errors: the query fails.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
esql_pattern = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/esql](https://www.elastic.co/docs/reference/query-languages/esql)

## esql_unavailable

The command, function or form is missing or in preview on a targeted stack version.

Severity: warning, or info when only an older stack lacks the form, or it is in technical preview. Group: portability. Platforms: Elastic Security.

**Not available on every Elasticsearch version.** A cluster that lacks this command or function rejects the query or reads it differently.

### Reported

`CHANGE_POINT` is not in 8.19.

```esql
FROM logs-*
| STATS events = COUNT(*) BY bucket = BUCKET(@timestamp, 1 hour)
| CHANGE_POINT events ON bucket
```

### Not reported

`STATS` works on every release.

```esql
FROM logs-*
| STATS events = COUNT(*) BY bucket = BUCKET(@timestamp, 1 hour)
```

### How to fix

Use a form that your version supports, upgrade, or set the version on the tenant.

### How it is found

Reported for a command, function or form that your tenants' version does not have. Without a known version, forms that 8.19 lacks are reported, and forms in technical preview get a softer note. A function that exists only in snapshot builds is an error that `opentide validate` reports too.

### When to ignore it

All your clusters support it. It is better to set that version on the tenant, which removes the finding.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
esql_unavailable = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/esql](https://www.elastic.co/docs/reference/query-languages/esql)

## exabeam_correlation_window

An Exabeam correlation window is shorter than the longest sequence threshold window.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**The correlation window is too short.** Exabeam checks ordered sequences one after the other. A short window may end before every condition is met, so the rule misses the attack.

### Reported

The sequences need 62 minutes and the window is 15.

```yaml
exabeam:
  enabled: true
  schema: platform::exabeam::1.0
  status: STAGING
  outcome: case
  sequences:
    - query: activity_type:"app-login" AND outcome:"fail"
      threshold: {function: count, operator: more_than, value: 10, within: 1h}
    - query: activity_type:"app-login" AND outcome:"success"
  correlation:
    within: 15m
```

### Not reported

The window is longer than 62 minutes.

```yaml
exabeam:
  enabled: true
  schema: platform::exabeam::1.0
  status: STAGING
  outcome: case
  sequences:
    - query: activity_type:"app-login" AND outcome:"fail"
      threshold: {function: count, operator: more_than, value: 10, within: 1h}
    - query: activity_type:"app-login" AND outcome:"success"
  correlation:
    within: 2h
```

### How to fix

Make `correlation.within` longer than the time that the message gives.

### How it is found

`correlation.within` of a block with two or more sequences is not more than the time they need: each `threshold.within` (one minute for a sequence without a threshold) plus one minute between sequences. Not reported: a block with one sequence or without `correlation`.

### When to ignore it

Never: the window cannot hold the sequences that you wrote.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_correlation_window = "off"
```

## exabeam_implicit_and

Two Exabeam terms, not both free text, stand side by side and are read as AND; write AND.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**Two terms with no operator.** Exabeam does not document what two filters side by side mean. The search can return other events than you expect.

### Reported

No operator joins the two filters.

```exabeam
activity_type:"app-login" outcome:"fail"
```

### Not reported

`AND` is written.

```exabeam
activity_type:"app-login" AND outcome:"fail"
```

### How to fix

Write `AND` between the two terms.

### How it is found

Two terms stand side by side with no operator between them, and at least one is not free text. Not reported: two free-text words, such as `web application`, which Exabeam documents.

### When to ignore it

Never: writing `AND` costs nothing and removes the doubt.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_implicit_and = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_legacy_regex

An Exabeam value between slashes may be read as a regular expression; write RGX("...") for a pattern, or drop the slashes for a path.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**A value between slashes.** Exabeam may read `/.../` as a regular expression or as plain text. The rule can match other events than you meant.

### Reported

It is not clear if this is a pattern.

```exabeam
process_command_line:"/enc[a-z]+/"
```

### Not reported

`RGX` says that it is a pattern.

```exabeam
process_command_line:RGX("enc[a-z]+")
```

### How to fix

Write `RGX("...")` for a pattern. For a path, remove one of the slashes if the filter still says what you mean.

### How it is found

A quoted value of more than two characters starts and ends with `/`. Not reported: a path that does not end with `/`, and a pattern written with `RGX()`.

### When to ignore it

You mean a literal path such as `/tmp/` and you have checked that Exabeam matches it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_legacy_regex = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_mixed_boolean

Exabeam AND and OR are mixed at one level without parentheses; Exabeam does not document their precedence.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**AND and OR without parentheses.** The reader cannot be sure which terms belong together, and Exabeam does not document it. The rule can match far more events than you meant.

### Reported

It is not clear what `AND` applies to.

```exabeam
activity_type:"app-login" OR activity_type:"vpn-login" AND outcome:"fail"
```

### Not reported

The parentheses show the two choices.

```exabeam
(activity_type:"app-login" OR activity_type:"vpn-login") AND outcome:"fail"
```

### How to fix

Add parentheses around the terms that belong together.

### How it is found

`AND` and `OR` join terms at the same level. Not reported: a query that puts parentheses around one of the groups, and a query with only one of the two words.

### When to ignore it

You want `AND` to bind first and you have checked the results.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_mixed_boolean = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_outcome_silent

An Exabeam rule's outcome is none and it sends no email, so it only writes a rule-trigger event.

Severity: warning. Group: triage. Platforms: Exabeam New-Scale SIEM.

**Nobody is told when the rule fires.** The rule only writes a `rule-trigger` event. No analyst gets an alert.

### Reported

No alert and no email.

```yaml
exabeam:
  enabled: true
  schema: platform::exabeam::1.0
  status: STAGING
  outcome: none
  sequences:
    - query: activity_type:"app-login" AND outcome:"fail"
```

### Not reported

The rule opens a case.

```yaml
exabeam:
  enabled: true
  schema: platform::exabeam::1.0
  status: STAGING
  outcome: case
  sequences:
    - query: activity_type:"app-login" AND outcome:"fail"
```

### How to fix

Use `outcome: alert` or `outcome: case`, or add an `email`.

### How it is found

A block has `outcome: none` and no `email`. Not reported: any other outcome, and `outcome: none` with an `email`.

### When to ignore it

You only want the trigger events, for example to feed another rule.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_outcome_silent = "off"
```

## exabeam_pipe_misuse

An Exabeam statement after a pipe follows no SELECT or uses none of its columns; write one query with AND or WHERE.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**A pipe that should be one query.** Exabeam asks you not to use a pipe to add a filter. The second stage may not see the columns you expect.

### Reported

The first stage selects nothing.

```yaml
response:
  alert_severity: High
  procedure:
    analysis: Read the alert.
    searches:
      - purpose: Look at the logins
        system: exabeam
        query: |
          activity_type:"app-login" | outcome:"fail"
```

### Not reported

One query holds both filters.

```yaml
response:
  alert_severity: High
  procedure:
    analysis: Read the alert.
    searches:
      - purpose: Look at the logins
        system: exabeam
        query: |
          activity_type:"app-login" AND outcome:"fail"
```

### How to fix

Write one query with `AND` or `WHERE`, or select the columns that the next stage reads.

### How it is found

A statement after a pipe follows a statement that has no `SELECT`, or uses none of the columns that statement selects. Not reported: a `FOREACH` after a pipe, and any statement after `SELECT *`. Pipes belong to searches, such as a hunt or a `.exabeam` file. In a rule sequence they are an error.

### When to ignore it

You tested the search and it returns what you expect.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_pipe_misuse = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_single_group

Parentheses hold a single Exabeam expression, which the Search guide calls an error; drop them.

Severity: warning. Group: hygiene. Platforms: Exabeam New-Scale SIEM.

**Parentheses around one term.** Exabeam's search guide calls this an error in one of its examples. The search may fail or behave in another way.

### Reported

The first parentheses hold one term.

```exabeam
(activity_type:"app-login") AND outcome:"fail"
```

### Not reported

No extra parentheses.

```exabeam
activity_type:"app-login" AND outcome:"fail"
```

### How to fix

Remove the parentheses.

### How it is found

Parentheses hold one term only. Not reported: parentheses around terms joined by `AND` or `OR`, and `NOT (...)`.

### When to ignore it

The same query already runs as you expect in your tenant.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_single_group = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_string_field_number

An unquoted number is matched against a field the Exabeam Common Information Model types as a string; Exabeam requires the number in double quotes.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**A number without quotes on a text field.** Exabeam requires quotes for the value of a text field. Without them the filter may match nothing.

### Reported

`event_code` is a text field.

```exabeam
event_code:4625
```

### Not reported

The number is quoted.

```exabeam
event_code:"4625"
```

### How to fix

Put the number in double quotes.

### How it is found

A field that the Common Information Model types as text is compared with `:` or `=` to a number without quotes. Not reported: numeric fields, comparisons such as `>`, and fields that opentide does not know.

### When to ignore it

Never: the quoted form is the one Exabeam requires.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_string_field_number = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_unknown_field

The field is not in Exabeam's Common Information Model, a platform field, a c_ or m_ field, or an AS name defined earlier in the query; a tenant's parsers may still define it.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**A field that Exabeam does not list.** A misspelled field is empty on every event, so the filter matches nothing and the rule never fires.

### Reported

`proces_name` misses a letter.

```exabeam
proces_name:"powershell.exe"
```

### Not reported

The field name is correct.

```exabeam
process_name:"powershell.exe"
```

### How to fix

Correct the name. The message suggests one when a known field is close.

### How it is found

The query names a field that is not in Exabeam's Common Information Model. Not reported: custom fields that start with `c_` or `m_`, and names made with `AS` earlier in the query.

### When to ignore it

A parser of your tenant makes this field.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_unknown_field = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_unknown_value

An Exabeam activity_type, subject or outcome value is not one the Common Information Model lists; a tenant's parsers may still emit it.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**A value that Exabeam does not list.** A value that no event carries makes the filter match nothing, so the rule never fires.

### Reported

The model has no `network-connection`.

```exabeam
activity_type:"network-connection" AND process_name:"powershell.exe"
```

### Not reported

`network-session` is a listed activity type.

```exabeam
activity_type:"network-session" AND process_name:"powershell.exe"
```

### How to fix

Use the listed value. The message suggests one when it is close.

### How it is found

An `activity_type`, `subject` or `outcome` value is not one the Common Information Model lists. Letter case is ignored. Not reported: wildcards, `WLD` and `RGX` calls, values between slashes, `null`, empty values, unquoted numbers and IP addresses, `@` references and names made with `AS`. `opentide validate` does not fail on it.

### When to ignore it

A parser of your tenant really sends this value: check it with a search first.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_unknown_value = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_unquoted_value

An Exabeam field value is a bare word that is not a number, boolean, null, IP address or @field; Exabeam documents string values in double quotes.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**A value without quotes.** Exabeam documents text values in double quotes. A bare word can be read in another way than you meant.

### Reported

The value `fail` has no quotes.

```exabeam
activity_type:"app-login" AND outcome:fail
```

### Not reported

The value is quoted.

```exabeam
activity_type:"app-login" AND outcome:"fail"
```

### How to fix

Put the value in double quotes.

### How it is found

A field is compared to a bare word. Not reported: numbers, `true`, `false`, `null`, IP addresses, and `@` references.

### When to ignore it

Never: the quoted form is the documented one and costs nothing.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_unquoted_value = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## exabeam_wildcard_in_phrase

A quoted Exabeam value with a space holds * or ?, which Exabeam does not expand inside a phrase.

Severity: warning. Group: reliability. Platforms: Exabeam New-Scale SIEM.

**A wildcard inside a quoted phrase.** Exabeam does not expand a wildcard in a phrase with spaces. The filter looks for the `*` itself and usually matches nothing.

### Reported

The wildcards are inside a phrase.

```exabeam
process_command_line:"powershell -enc *"
```

### Not reported

`WLDi` reads the value as a pattern.

```exabeam
process_command_line:WLDi("powershell -enc *")
```

### How to fix

Use `WLD()` or `WLDi()` for the pattern.

### How it is found

A quoted value holds a space and a `*` or `?`. Not reported: a wildcard in a value with no space, an escaped wildcard or escaped spaces, and a pattern written with `WLD()`.

### When to ignore it

The value really contains a `*` or `?` that you want to match.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
exabeam_wildcard_in_phrase = "off"
```

### Sources

- [https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html)

## falco_deprecated_field

A field Falco deprecates (`evt.dir`, `evt.latency`): it no longer carries the value it used to.

Severity: warning. Group: portability. Platforms: Sysdig Secure.

**A deprecated Falco field.** A deprecated field can stop giving a value in a newer agent, and the rule then matches the wrong events. `evt.dir` already does.

### Reported

`evt.dir` no longer tells anything.

```falco
evt.type = execve and evt.dir = < and proc.name = nc
```

### Not reported

The test on `evt.dir` is gone.

```falco
evt.type = execve and proc.name = nc
```

### How to fix

Remove the test on `evt.dir`, or use the replacement field. Remove `%container.info`, because the container fields are added for you.

### How it is found

The condition or the output reads a field that Falco marks as deprecated, or the output uses `%container.info`.

### When to ignore it

Your agents are old and pinned, and you plan the change with the next upgrade.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_deprecated_field = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_exception

A rule exception Falco refuses: comparison operators, field and value counts, or a value the field's type cannot hold.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A faulty exception.** Falco refuses a rule whose exception it cannot turn into a condition. A repeated exception name makes it unclear which one applies.

### Reported

Two exceptions have the same name.

```yaml
sysdig:
  status: PRODUCTION
  condition: spawned_process and proc.name = nc
  exceptions:
    - name: known_tools
      fields: [proc.pname]
      values: [[ansible]]
    - name: known_tools
      fields: [user.name]
      values: [[backup]]
```

### Not reported

Each exception has its own name.

```yaml
sysdig:
  status: PRODUCTION
  condition: spawned_process and proc.name = nc
  exceptions:
    - name: known_parents
      fields: [proc.pname]
      values: [[ansible]]
    - name: known_users
      fields: [user.name]
      values: [[backup]]
```

### How to fix

Give `fields`, `comps` and each row of `values` the same number of items, and give each exception its own name.

### How it is found

An item of `exceptions` has lists of different lengths, an unsupported comparison operator, values of the wrong shape, or a name used twice. `opentide lint` reports a repeated name. The other cases are errors that `opentide validate` reports.

### When to ignore it

Never. Two exceptions with one name can be merged into one.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_exception = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_field_as_value

A constant value that is a field name: compare with `val(field)` to read the field.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A field name used as text.** The condition compares with the field's name as plain text, not with the field's value. It almost never matches.

### Reported

This compares with the text `proc.pname`.

```falco
spawned_process and proc.name = proc.pname
```

### Not reported

`val()` reads the other field's value.

```falco
spawned_process and proc.name = val(proc.pname)
```

### How to fix

Write `val(field.name)` to compare two fields.

### How it is found

A value on the right side of a comparison is the name of a field of the rule's source. A value inside `val()` is read as a field and is not reported.

### When to ignore it

You really search for that text, for example a command line that contains a field name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_field_as_value = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_newer_syntax

Syntax that only recent libsinsp releases parse (operator modifiers, `join`, `concat`, `getopt`, transformer arguments); an older Falco or Sysdig agent refuses the rule.

Severity: warning. Group: portability. Platforms: Sysdig Secure.

**Syntax that needs a newer agent.** An agent older than the syntax refuses the rule, so hosts that are not upgraded are not watched.

### Reported

`concat()` needs a recent release.

```falco
spawned_process and proc.cmdline = concat((proc.name, proc.args))
```

### Not reported

Two plain tests work on every agent.

```falco
spawned_process and proc.name = nc and proc.args contains -e
```

### How to fix

Rewrite the condition without the new syntax, or make sure all agents run that release or later.

### How it is found

The condition uses `join()`, `concat()`, `getopt()` or a field argument on a function, which only recent releases read. The message names the release. Operator modifiers are not reported here for Sysdig, which refuses them with another finding.

### When to ignore it

All agents that load the rule run the release named in the message.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_newer_syntax = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_no_evttype

The rule cannot be narrowed to a few event types (`evt.type`), so it runs on every event; Falco and Sysdig warn about the performance penalty.

Severity: warning. Group: performance. Platforms: Sysdig Secure.

**No event type filter.** The agent checks the rule against nearly every system event, which costs much CPU on a busy host.

### Reported

Nothing limits the event types.

```falco
proc.name = nc
```

### Not reported

The macro limits the rule to process starts.

```falco
spawned_process and proc.name = nc
```

### How to fix

Add an `evt.type` test, or a macro that has one, such as `spawned_process` or `open_write`.

### How it is found

A `syscall` rule, including a tuning's combined condition, can match more than 100 event types. Falco and Sysdig warn about this too. Not reported: other event sources, and a condition that already has an error.

### When to ignore it

The rule must really look at every kind of event, and you accept the cost.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_no_evttype = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_output_syntax

The output template does not format: a `%` at the end, a length with no field, or a token that is no field or transformer.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A broken alert output.** Falco refuses a rule with an output it cannot format, so the rule never runs.

### Reported

`%nope` is not a field that opentide knows.

```yaml
sysdig:
  status: PRODUCTION
  source: my_plugin
  condition: evt.type = plugin_event
  output: Event seen %nope
```

### Not reported

The output is plain text with no `%`.

```yaml
sysdig:
  status: PRODUCTION
  source: my_plugin
  condition: evt.type = plugin_event
  output: Plugin event seen
```

### How to fix

Write `%` followed by a field of the source, and remove any `%` that stands alone.

### How it is found

A `%` in `output` is not followed by a known field or function, ends the text, or names a field that only a condition can use. `opentide lint` reports it when opentide does not know the rule's event source, where the field may belong to a plugin. For a known source the same code is an error that `opentide validate` reports.

### When to ignore it

The plugin of this source really has the field. A lone `%` is never safe.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_output_syntax = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_regex_simple

A `regex` check a plain operator (`=`, `contains`, `startswith`, `endswith`) could make, which libsinsp warns about: regex is the slowest check.

Severity: warning. Group: performance. Platforms: Sysdig Secure.

**A regex that is not needed.** A regular expression costs more than a plain comparison on every event.

### Reported

The expression only tests for a substring.

```falco
spawned_process and proc.cmdline regex '.*base64.*'
```

### Not reported

`contains` does the same test.

```falco
spawned_process and proc.cmdline contains base64
```

### How to fix

Use `=`, `contains`, `startswith` or `endswith`.

### How it is found

A `regex` value uses no special character other than a leading `^`, a trailing `$`, or `.*` and similar at either end. A plain operator can do the same. Other expressions are not reported.

### When to ignore it

The cost does not matter to you and the expression reads better.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_regex_simple = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_transformer_as_value

A constant value that looks like a transformer call, compared as text.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A function used as text.** A function written as a value is not run. The condition compares with the text itself and almost never matches.

### Reported

The quotes turn the function into plain text.

```falco
spawned_process and proc.name = "tolower(proc.pname)"
```

### Not reported

The function is applied to the field.

```falco
spawned_process and tolower(proc.name) = nc
```

### How to fix

Remove the quotes, or apply the function to the field on the left side.

### How it is found

A value on the right side of a comparison looks like a call of a Falco transformer, such as `val(...)` or `tolower(...)`, but is read as plain text, for example because it is quoted.

### When to ignore it

You really search for that text.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_transformer_as_value = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_unknown_event

The event type is not in the driver's event table nor a syscall name; libsinsp refuses it.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**An event type that does not exist.** A comparison with an event type that does not exist never matches. A misspelling silently removes events from the rule.

### Reported

`execvee` is a misspelling of `execve`.

```falco
evt.type = execvee and proc.name = nc
```

### Not reported

The event type exists.

```falco
evt.type = execve and proc.name = nc
```

### How to fix

Write the event type correctly. The message often suggests the closest one.

### How it is found

A value compared with `evt.type` in a `syscall` rule is not an event or system call that opentide knows. On Sysdig it is a warning, because a Sysdig agent may have event types of its own.

### When to ignore it

A Sysdig agent reports this event type, and you have checked it on a live agent.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_unknown_event = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_unknown_field

The field is not one Falco or its plugins define for the rule's event source; in a Sysdig rule, not one Sysdig serves for the block's source. A warning where Sysdig runs no field validator for the source (`azure_platformlogs`).

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A field Falco does not have.** A rule that reads a field its event source does not have cannot match on it, and Falco or Sysdig often refuses the rule. A typing error in a field name is the usual cause.

### Reported

`jevt.valu` is a misspelling of `jevt.value`.

```yaml
sysdig:
  status: PRODUCTION
  source: azure_platformlogs
  condition: jevt.valu[/operationName] = delete
```

### Not reported

The field name is right.

```yaml
sysdig:
  status: PRODUCTION
  source: azure_platformlogs
  condition: jevt.value[/operationName] = delete
```

### How to fix

Write the field name the source has. The message often suggests the closest one.

### How it is found

A field in the condition, the output or an exception is not in the field list of the rule's `source`. `opentide lint` reports the cases the platform still accepts, where Sysdig does not check the fields of the source, such as `azure_platformlogs`. In all other cases the same code is an error that `opentide validate` reports.

### When to ignore it

For a warning, only if you know the field exists for that source and is missing from opentide's list. An error means the platform refuses the rule.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_unknown_field = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_unknown_list

The name after a list operator, without parentheses, is not a list of the block or of the Falco default rules, so it is compared as a single value. With a committed Sysdig snapshot (`opentide sync sysdig`) a list name, bare or inside parentheses, must be a list of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A list that may not exist.** An unknown list name is compared as one plain word. The condition then matches far fewer events than you expect, or none.

### Reported

No list `remote_ports` is defined, and a port cannot be a word.

```falco
evt.type = connect and fd.sport in (remote_ports)
```

### Not reported

The block defines the list it uses.

```yaml
sysdig:
  status: PRODUCTION
  condition: evt.type = connect and fd.sport in (remote_ports)
  lists:
    - name: remote_ports
      items: [4444, 1337]
```

### How to fix

Correct the name, define the list in the block, or write the values themselves.

### How it is found

A name used as a list is not in the block's `lists`, not in the workspace's shared lists, and not in the Falco default rules. It is reported after `in` without parentheses. Inside parentheses it is reported when the field cannot hold the word, such as a port number. With a tenant snapshot, a list the tenant lacks is an error that `opentide validate` reports.

### When to ignore it

The tenant defines the list itself, or the word really is the value you want to match.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_unknown_list = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_unknown_macro

The name is not a macro of the block or of the Falco default rules; the tenant may define it, as Sysdig does for its managed macros. With a committed Sysdig snapshot (`opentide sync sysdig`) the name must be a macro of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A macro that may not exist.** If your tenant does not define the macro, Sysdig refuses the rule. A misspelled macro name looks the same.

### Reported

No default rule or block defines `spawned_proces`.

```falco
spawned_proces and proc.name = nc
```

### Not reported

`spawned_process` is a macro of the Falco default rules.

```falco
spawned_process and proc.name = nc
```

### How to fix

Correct the name, or define the macro in the block's `macros` or in the workspace configuration.

### How it is found

The condition names a macro that is not in the block's `macros`, not in the workspace's shared macros, and not in the Falco default rules. With a tenant snapshot, a macro the tenant lacks is an error that `opentide validate` reports.

### When to ignore it

The tenant defines the macro itself, outside this repository.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_unknown_macro = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_unknown_rule

A tuning (`append_to_rule`) names a rule the Falco default rules do not define: Falco refuses the append, and on Sysdig the tenant must have that rule.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A tuning of an unknown rule.** A tuning changes nothing if the rule it names does not exist, and the platform can refuse it.

### Reported

The rule name is misspelled.

```yaml
sysdig:
  status: PRODUCTION
  append_to_rule: Terminal shell in containr
  condition: and proc.name != bash
```

### Not reported

The rule is one of the Falco default rules.

```yaml
sysdig:
  status: PRODUCTION
  append_to_rule: Terminal shell in container
  condition: and proc.name != bash
```

### How to fix

Write the exact name of the rule you tune. The message often suggests the closest one.

### How it is found

`append_to_rule` names a rule that is not in the Falco default rules. With a tenant snapshot, a rule the tenant lacks is an error that `opentide validate` reports.

### When to ignore it

The rule is one that Sysdig manages or that your tenant defines.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_unknown_rule = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_unsafe_na_check

A `ka.` or `jevt.` field compared with `<NA>`, which Falco warns about: the field may hold that text.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A missing value check that fails.** The rule cannot tell a missing value from the text `<NA>`, so it can miss events or raise false alerts.

### Reported

A Kubernetes audit field is compared with `<NA>`.

```yaml
sysdig:
  status: PRODUCTION
  source: k8s_audit
  condition: ka.user.name != <NA>
```

### Not reported

`exists` tests whether the field has a value.

```yaml
sysdig:
  status: PRODUCTION
  source: k8s_audit
  condition: ka.user.name exists
```

### How to fix

Test that the field is there with `exists`, or compare with the values you expect.

### How it is found

An equality or list comparison of a `ka.` or `jevt.` field with `<NA>`. Other fields are not reported.

### When to ignore it

You want to match events whose field really holds the text `<NA>`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_unsafe_na_check = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## falco_value_type

The value cannot be parsed as the field's type (a number, `true` or `false`, an IP address or network, a hex string for `bcontains`); Falco refuses to load the rule.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A value that may not fit the field.** The agent may not understand the value, and then it refuses the rule.

### Reported

`htps` is not a known service name.

```falco
evt.type = connect and fd.sport = htps
```

### Not reported

A port number works on every host.

```falco
evt.type = connect and fd.sport = 443
```

### How to fix

Write the number, or a service name that every host knows.

### How it is found

`opentide lint` reports values that Falco accepts only in some cases, such as a word compared with a port field: the agent looks it up as a service name on its host. A value that never fits the type, such as text for a process id, is an error that `opentide validate` reports.

### When to ignore it

Every host that runs the rule knows the service name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
falco_value_type = "off"
```

### Sources

- [https://falco.org/docs/concepts/rules/conditions/](https://falco.org/docs/concepts/rules/conditions/)

## false_positives_empty

The rule says nothing about its false alarms.

Severity: info. Group: triage. Platforms: Elastic Security, HarfangLab.

**Nothing about false alarms.** Whoever wrote the rule usually knows one harmless cause. The analyst who gets the alert does not.

### Reported

It tells the analyst nothing.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  language: eql
  scheduling:
    interval: 5m
    lookback: 10m
  query: process where process.name == "reg.exe"
  false_positives:
    - Unknown
```

### Not reported

A cause, and how to tell.

```yaml
elastic:
  status: PRODUCTION
  type: eql
  language: eql
  scheduling:
    interval: 5m
    lookback: 10m
  query: process where process.name == "reg.exe"
  false_positives:
    - Backup agents that read the registry hive each night, started by svc_backup
```

### How to fix

Name one harmless cause, and how to recognise it.

### How it is found

Reads the fields a rule has for this: `configurations.elastic.false_positives` and `configurations.harfanglab.sigma.false_positives`. The rule is reported when they are missing, empty, or hold only one of these, in any letter case and with or without a full stop: `unknown`, `none`, `none known`, `unlikely`, `n/a`, `na`, `tbd`, `todo`, `-`. One cause in either field is enough. Not reported: a rule with neither block, which has nowhere to write it.

### When to ignore it

The behaviour has no harmless cause. Say that in a sentence of your own, and the finding goes away.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
false_positives_empty = "off"
```

### Measured on public rules

- SigmaHQ/sigma: 1953 findings in 3779 rules. A lookup.
- elastic/detection-rules: 1259 findings in 2349 rules. A lookup.

## filename_mismatch

The file name does not follow the convention.

Severity: warning. Group: hygiene. Platforms: all.

**The file name does not fit the name.** People cannot find the object by its file name.

### Reported

The file name does not follow the name.

```yaml
# file: objects/rules/rule1.yaml
name: Encoded PowerShell
```

### Not reported

The file name follows the name.

```yaml
# file: objects/rules/encoded-powershell.yaml
name: Encoded PowerShell
```

### How to fix

Run `opentide lint --fix`, which renames the file.

### How it is found

The file name is not the one that the `name` gives. By default that is the name in lower case with `-` between words. `[filenames] style` in `lint.toml` can ask for the name itself, or for no check. Debug files are compared without `.debug`.

### When to ignore it

Your catalogue follows another naming rule. Then set `style` in `lint.toml` instead.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
filename_mismatch = "off"
```

## filename_pattern

The file name does not match the configured pattern.

Severity: warning. Group: hygiene. Platforms: all.

**The file name breaks your pattern.** Your team set a form for file names, and this file does not have it.

### Reported

The name `example` does not start with `SEN-`.

```yaml
# file: objects/rules/example.yaml
# lint.toml: filenames = { style = "none", pattern = "^SEN-.+" }
name: Example
```

### Not reported

The name starts as the pattern asks.

```yaml
# file: objects/rules/SEN-example.yaml
# lint.toml: filenames = { style = "none", pattern = "^SEN-.+" }
name: Example
```

### How to fix

Rename the file so it matches, or change the pattern. `--fix` cannot do this for you.

### How it is found

Only when `lint.toml` sets `[filenames] pattern`, for all kinds or one. The whole file name without its extension must match the regular expression. Not reported without a pattern.

### When to ignore it

The file is a deliberate exception to your naming rule.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
filename_pattern = "off"
```

## google_secops_live_frequency_unavailable

`run_frequency` is `LIVE` on a multi-event rule: Google stores `LIVE_CUSTOMIZABLE`, so the block differs from the tenant on every deploy.

Severity: warning. Group: portability. Platforms: Google Security Operations.

**LIVE on a multi-event rule.** Deploy refuses the rule, because Google allows `LIVE` for single-event rules only.

### Reported

The rule joins two events and asks for `LIVE`.

```yaml
google_secops:
  status: PRODUCTION
  run_frequency: LIVE
  events: |
    $a.metadata.event_type = "USER_LOGIN"
    $b.metadata.event_type = "USER_LOGIN"
    $a.principal.user.userid = $u
    $b.principal.user.userid = $u
  outcome: |
    $risk_score = 50
  condition: |
    $a and $b
```

### Not reported

The customizable frequency fits a multi-event rule.

```yaml
google_secops:
  status: PRODUCTION
  run_frequency: LIVE_CUSTOMIZABLE
  events: |
    $a.metadata.event_type = "USER_LOGIN"
    $b.metadata.event_type = "USER_LOGIN"
    $a.principal.user.userid = $u
    $b.principal.user.userid = $u
  match: |
    $u over 10m
  outcome: |
    $risk_score = max(50)
  condition: |
    $a and $b
```

### How to fix

Write `run_frequency: LIVE_CUSTOMIZABLE`, or remove the key to get Google's default.

### How it is found

`run_frequency` is `LIVE` and `events` uses two or more event variables. A single variable with `match` also counts as multi-event for Google. It is not reported here, but deploy refuses it too.

### When to ignore it

Never. The deploy fails.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
google_secops_live_frequency_unavailable = "off"
```

## google_secops_risk_score_missing

Google SecOps: the outcome assigns no risk score.

Severity: warning. Group: triage. Platforms: Google Security Operations.

**No risk score.** Every detection of the rule gets the same default score, so analysts cannot rank it by risk.

### Reported

The outcome sets no risk score.

```yaml
google_secops:
  status: PRODUCTION
  events: |
    $e.metadata.event_type = "PROCESS_LAUNCH"
  outcome: |
    $host = $e.principal.hostname
  condition: |
    $e
```

### Not reported

The outcome sets a score.

```yaml
google_secops:
  status: PRODUCTION
  events: |
    $e.metadata.event_type = "PROCESS_LAUNCH"
  outcome: |
    $risk_score = 70
  condition: |
    $e
```

### How to fix

Add `$risk_score` to `outcome` with a number from 0 to 100.

### How it is found

The block's `outcome` assigns no `$risk_score`, or there is no `outcome`. The default score is 40 for an alert and 15 otherwise, unless your instance settings change it.

### When to ignore it

The default score is what you want for this rule.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
google_secops_risk_score_missing = "off"
```

### Sources

- [https://docs.cloud.google.com/chronicle/docs/yara-l/outcome-syntax](https://docs.cloud.google.com/chronicle/docs/yara-l/outcome-syntax)

## google_secops_rule_id_literal

The rule compares `detection.detection.rule_id` with a literal `ru_` id, which differs per tenant: match `detection.detection.rule_name` instead.

Severity: warning. Group: portability. Platforms: Google Security Operations.

**A rule matched by its id.** A rule id is different on every instance and changes when the rule is created again, so the rule stops matching.

### Reported

The producing rule is named by its id.

```yaml
google_secops:
  status: PRODUCTION
  events: |
    $d.detection.detection.rule_id = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1"
  outcome: |
    $risk_score = 50
  condition: |
    $d
```

### Not reported

The producing rule is named by its name.

```yaml
google_secops:
  status: PRODUCTION
  events: |
    $d.detection.detection.rule_name = "password_spray"
  outcome: |
    $risk_score = 50
  condition: |
    $d
```

### How to fix

Compare `detection.detection.rule_name` with the producing rule's name.

### How it is found

A line of `events` or `condition` compares `detection.detection.rule_id` with a literal `ru_` id.

### When to ignore it

Never. The id is not stable.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
google_secops_rule_id_literal = "off"
```

## graylog_all_streams

Graylog: no stream narrows the rule.

Severity: warning. Group: noise. Platforms: Graylog.

**No stream narrows the rule.** The rule searches every stream the token's user can read. It is slower, and it can alert on messages from sources you did not mean.

### Reported

The block names no stream, and no tenant sets one.

```yaml
# tenant: live
graylog:
  query: event_code:4625
```

### Not reported

The rule searches one stream.

```yaml
# tenant: live
graylog:
  query: event_code:4625
  streams: [Windows]
```

### How to fix

Set `streams` or `stream_categories` on the block, or default `streams` on the tenant.

### How it is found

A `graylog` block sets no `streams` and no `stream_categories`, and a tenant it deploys to sets no default `streams`. Not reported: a block or tenant that names streams.

### When to ignore it

The rule has to search every stream, such as a search for one indicator in all logs.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
graylog_all_streams = "off"
```

## graylog_analyzed_field

A regex, wildcard, or range applies to an analysed Graylog field (`message`, `full_message`, or a Graylog Schema `text/standard` field), so it matches single lower-cased tokens, never the whole value.

Severity: warning. Group: reliability. Platforms: Graylog.

**The field is split into words.** A pattern, wildcard or range on an analysed field is tried on single lower-case words, never on the whole value. It usually matches nothing.

### Reported

No single word holds the space in the pattern.

```lucene
message:/.*powershell -enc.*/
```

### Not reported

A phrase matches the words in order.

```lucene
message:"powershell -enc"
```

### How to fix

Match a keyword field that a pipeline extracts, or search for the words as a phrase.

### How it is found

A regex, wildcard or range is on `message`, `full_message`, a text field of the Graylog Schema such as `http_url_analyzed`, or a `text` column declared in `visibility.toml`. Not reported: plain words, phrases, and fields that hold the whole value.

### When to ignore it

The pattern fits inside one lower-case word, and you have checked the matches.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
graylog_analyzed_field = "off"
```

### Sources

- [https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html](https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html)

## graylog_double_backslash

A Graylog query holds four backslashes in a row: `\\` is already one literal backslash, so `\\\\` matches two.

Severity: warning. Group: reliability. Platforms: Graylog.

**Four backslashes match two.** A path with one backslash is not found, because the query asks for two.

### Reported

The query asks for two backslashes.

```lucene
image_lc:/.*\\\\mshta\.exe/
```

### Not reported

Two backslashes match one.

```lucene
image_lc:/.*\\mshta\.exe/
```

### How to fix

Write `\\` for each literal backslash.

### How it is found

A Graylog query has four or more backslashes in a row. In Graylog, `\\` is already one literal backslash. Not reported: two backslashes.

### When to ignore it

The data really has two backslashes in a row, such as some escaped log formats.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
graylog_double_backslash = "off"
```

### Sources

- [https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html](https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html)

## graylog_overlapping_window

Graylog: overlapping windows alert once per run.

Severity: warning. Group: noise. Platforms: Graylog.

**One message alerts several times.** Each matching message raises an event in every run that sees it. Analysts get the same alert again and again.

### Reported

Each run of 5 minutes searches the last 15 minutes.

```yaml
graylog:
  query: event_code:4625
  streams: [Windows]
  schedule: {every: 5m, window: 15m}
```

### Not reported

The window equals the interval.

```yaml
graylog:
  query: event_code:4625
  streams: [Windows]
  schedule: {every: 5m, window: 5m}
```

### How to fix

Make `window` equal to `every`, or turn the filter into an aggregation.

### How it is found

A filter has a `window` longer than `every` (5 minutes if unset), so runs search overlapping time. Not reported: a block with an `aggregation` or a `cron` schedule.

### When to ignore it

You want the overlap to catch late messages and you accept, or suppress, the repeated events.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
graylog_overlapping_window = "off"
```

## graylog_regex_operator

A Graylog regex holds an unescaped `#`, `&`, `@`, `~`, `<`, or `>`, which Lucene reads as a regex operator, not the character.

Severity: warning. Group: reliability. Platforms: Graylog.

**A character is a regex operator.** Lucene reads `#`, `&`, `@`, `~`, `<` and `>` as operators inside a pattern, so it does not match the character you wrote.

### Reported

`&` is read as the intersection operator.

```lucene
command_line:/.*cmd.exe&calc.*/
```

### Not reported

The character is escaped.

```lucene
command_line:/.*cmd.exe\&calc.*/
```

### How to fix

Put a backslash before the character.

### How it is found

A Graylog `/.../` pattern has an unescaped `#`, `&`, `@`, `~`, `>`, or a `<` that does not start a number interval. Graylog still accepts the query. Not reported: escaped characters and characters inside `[...]`.

### When to ignore it

You use the operator on purpose.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
graylog_regex_operator = "off"
```

### Sources

- [https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html](https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html)

## graylog_regex_quote

A Graylog regex holds an unescaped `"`, which Lucene reads as a quoted literal, not the character: escape it as `\"`.

Severity: warning. Group: reliability. Platforms: Graylog.

**A quote in a pattern is not matched.** Lucene reads `"..."` inside a pattern as literal text without the quotes, so the pattern does not require the quote characters.

### Reported

The quotes are not part of what is matched.

```lucene
command_line:/.*"invoke".*/
```

### Not reported

Escaped quotes are matched.

```lucene
command_line:/.*\"invoke\".*/
```

### How to fix

Write `\"` to match a quote character.

### How it is found

A Graylog `/.../` pattern holds a quoted part. Graylog still accepts the query. Not reported: an escaped quote `\"`. A single unpaired quote is a pattern error.

### When to ignore it

You use the quotes on purpose to switch off operators in that part.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
graylog_regex_quote = "off"
```

### Sources

- [https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html](https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html)

## graylog_schema_field

A field in a Graylog query is a near miss of a Graylog Schema field (the model Graylog Illuminate normalises to), so it likely misspells it and matches nothing; a field the schema lacks is custom and passes.

Severity: warning. Group: reliability. Platforms: Graylog.

**The field name looks misspelt.** A misspelt field matches nothing, so the rule never fires.

### Reported

`soruce_ip` swaps two letters of `source_ip`.

```lucene
soruce_ip:10.0.0.1
```

### Not reported

The field name is the schema name.

```lucene
source_ip:10.0.0.1
```

### How to fix

Use the suggested field name.

### How it is found

A field name is one edit from a Graylog Schema field, or is that field in another case. Not reported: names far from the schema, built-in message fields, plurals, names with or without underscores, short-word changes, wildcards, and columns declared in `visibility.toml`.

### When to ignore it

Your messages hold this field. Declare it in the `columns` of a `graylog` log source.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
graylog_schema_field = "off"
```

### Sources

- [https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html](https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html)

## harfanglab_block_not_stable

A HarfangLab rule blocks or quarantines but its maturity is not Stable, so the agent only alerts.

Severity: warning. Group: reliability. Platforms: HarfangLab.

**Blocking without a stable rule.** You expect the agent to block or quarantine, but it only alerts.

### Reported

The maturity is left out, so it is `Experimental`.

```yaml
harfanglab:
  status: PRODUCTION
  action: Alert & Block

  yara:
    signature: |
      rule Cmd_String {
        meta:
          context = "file"
        strings:
          $a = "cmd.exe /c whoami" ascii
        condition:
          $a
      }
```

### Not reported

A stable rule can block.

```yaml
harfanglab:
  status: PRODUCTION
  action: Alert & Block
  maturity: Stable

  yara:
    signature: |
      rule Cmd_String {
        meta:
          context = "file"
        strings:
          $a = "cmd.exe /c whoami" ascii
        condition:
          $a
      }
```

### How to fix

Set `maturity: Stable` if the rule must block, or `action: Alert` if it must only alert.

### How it is found

`action` is `Alert & Block` or `Alert, Block & Quarantine` and `maturity` is not `Stable`. A missing `maturity` counts as `Experimental`. A rule with `action: Alert` is not reported.

### When to ignore it

You set the blocking action early and will make the rule stable later, after testing.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
harfanglab_block_not_stable = "off"
```

## harfanglab_unknown_setting

A HarfangLab action, maturity or confidence is none of the words opentide knows, so the rule deploys as Alert, Experimental or Moderate instead.

Severity: warning. Group: reliability. Platforms: HarfangLab.

**A setting HarfangLab does not know.** The rule deploys with another setting than you wrote, for example it only alerts where you wrote a block.

### Reported

`Block` is not an action, so the rule only alerts.

```yaml
harfanglab:
  status: PRODUCTION
  action: Block

  yara:
    signature: |
      rule Cmd_String {
        meta:
          context = "file"
        strings:
          $a = "cmd.exe /c whoami" ascii
        condition:
          $a
      }
```

### Not reported

Both words are known.

```yaml
harfanglab:
  status: PRODUCTION
  action: Alert & Block
  maturity: Stable

  yara:
    signature: |
      rule Cmd_String {
        meta:
          context = "file"
        strings:
          $a = "cmd.exe /c whoami" ascii
        condition:
          $a
      }
```

### How to fix

Write `Alert`, `Alert & Block` or `Alert, Block & Quarantine` for `action`, `Stable`, `Testing` or `Experimental` for `maturity`, and `Weak`, `Moderate` or `Strong` for `confidence`.

### How it is found

`action`, `maturity` or `confidence` is not one of the known words. The words must match exactly, including capitals. An unknown `action` deploys as `Alert`, `maturity` as `Experimental` and `confidence` as `Moderate`.

### When to ignore it

Never. Write the word that names what is deployed.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
harfanglab_unknown_setting = "off"
```

## harfanglab_yara_context

A HarfangLab YARA rule's meta context is not a comma-joined list, without blanks, of file, memory, file.pe, file.elf, file.macho, file.pdf, process and thread.

Severity: warning. Group: reliability. Platforms: HarfangLab.

**An unknown scan context.** HarfangLab may accept the rule and then never scan with it.

### Reported

`disk` is not a scan context.

```yara
rule Cmd_String {
  meta:
    context = "disk"
  strings:
    $a = "cmd.exe /c whoami" ascii
  condition:
    $a
}
```

### Not reported

Two known contexts are joined with a comma.

```yara
rule Cmd_String {
  meta:
    context = "file,memory"
  strings:
    $a = "cmd.exe /c whoami" ascii
  condition:
    $a
}
```

### How to fix

Write one or more of these words, joined with commas and no spaces.

### How it is found

The `context` of a rule that is not `private` is not a comma list, without spaces, of `file`, `memory`, `file.pe`, `file.elf`, `file.macho`, `file.pdf`, `process` and `thread`. A value that is not text is reported too.

### When to ignore it

Your HarfangLab version documents another value and you have seen it work.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
harfanglab_yara_context = "off"
```

## kql_deprecated_function

KQL: a function has a newer name.

Severity: warning. Group: portability. Platforms: Microsoft Sentinel, Microsoft Defender.

**An old function name.** Microsoft keeps the old name for now, but recommends the newer one. A rule that uses it can stop working later.

### Reported

`makeset` is the old name of `make_set`.

```kql
DeviceProcessEvents
| summarize arg_max(Timestamp, ReportId), Names = makeset(FileName) by DeviceId
```

### Not reported

The current name is used.

```kql
DeviceProcessEvents
| summarize arg_max(Timestamp, ReportId), Names = make_set(FileName) by DeviceId
```

### How to fix

Use the name that the message gives.

### How it is found

The query calls a function that the KQL reference marks as deprecated, such as `makeset` or `makelist`. A function that the query defines with `let` is not reported.

### When to ignore it

You must run the same query on a system that only has the old name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_deprecated_function = "off"
```

### Sources

- [https://learn.microsoft.com/kusto/query/make-list-aggregation-function](https://learn.microsoft.com/kusto/query/make-list-aggregation-function)

## kql_deprecated_operator

KQL: an operator has a newer spelling.

Severity: warning. Group: portability. Platforms: Microsoft Sentinel, Microsoft Defender.

**An old operator spelling.** The old spelling is kept for compatibility only. A reader can take it for another operator, and it can stop working later.

### Reported

`containscs` is the old spelling.

```kql
DeviceProcessEvents
| where ProcessCommandLine containscs "DownloadString"
```

### Not reported

The current spelling is used.

```kql
DeviceProcessEvents
| where ProcessCommandLine contains_cs "DownloadString"
```

### How to fix

Use the spelling that the message gives, such as `contains_cs` or `!contains`.

### How it is found

A comparison uses a legacy spelling of a text operator, such as `containscs` or `notcontains`.

### When to ignore it

You must run the same query on a system that only has the old spelling.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_deprecated_operator = "off"
```

## kql_function_unavailable

The KQL function is another dialect's: a Microsoft Defender advanced hunting function in a Microsoft Sentinel query.

Severity: warning. Group: reliability. Platforms: Microsoft Sentinel.

**A Defender function in Sentinel.** A Sentinel workspace does not have this function, so the rule fails to run.

### Reported

`FileProfile` is a Defender function.

```kql
DeviceFileEvents
| project SHA1
| invoke FileProfile()
```

### Not reported

The query reads the table only.

```kql
DeviceFileEvents
| project SHA1
```

### How to fix

Move the rule to a `microsoft_defender` block, or read the same data from tables of the workspace.

### How it is found

A Sentinel query calls `FileProfile`, `DeviceFromIP`, `SeenBy` or `AssignedIPAddresses`, which belong to Defender advanced hunting. Not reported: a function that the query defines with `let`, or one declared under exactly that name in `visibility.toml`.

### When to ignore it

Your workspace has a saved function of that name. Declare it in `visibility.toml` instead.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_function_unavailable = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-fileprofile-function](https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-fileprofile-function)

## kql_join_summarize_before_project

KQL: a join carries every column.

Severity: warning. Group: performance. Platforms: Microsoft Sentinel, Microsoft Defender.

**The join carries every column.** The join moves all columns of its left side, also the ones that are dropped later. This costs time and memory, and a slow rule can time out.

### Reported

Every column of the table goes into the join.

```kql
DeviceProcessEvents
| join kind=inner (DeviceInfo | project DeviceId, OSPlatform) on DeviceId
| project Timestamp, DeviceName, OSPlatform
```

### Not reported

The columns are narrowed before the join.

```kql
DeviceProcessEvents
| project Timestamp, ReportId, DeviceId
| join kind=inner (DeviceInfo | project DeviceId, OSPlatform) on DeviceId
| project Timestamp, ReportId, DeviceId, OSPlatform
```

### How to fix

Add a `project` of the needed columns on the left side, before the `join`.

### How it is found

A `join` comes before any step that narrows the columns, and a later `project` narrows them. Not reported: no `project` after the join, a left side already narrowed by `project` or `summarize`, and a left side that starts from a `let` that ends that way. The right side is not checked.

### When to ignore it

The join needs all the columns, or the left side returns few rows.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_join_summarize_before_project = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/kusto/query/best-practices](https://learn.microsoft.com/en-us/kusto/query/best-practices)
- [https://learn.microsoft.com/kusto/query/join-operator](https://learn.microsoft.com/kusto/query/join-operator)

## kql_render_not_valid

render draws a chart; it has no effect in a detection rule.

Severity: warning. Group: hygiene. Platforms: Microsoft Sentinel, Microsoft Defender.

**`render` in a detection query.** `render` draws a chart, and a detection rule shows none. It is not valid in a detection query.

### Reported

The query draws a chart.

```kql
DeviceProcessEvents
| summarize arg_max(Timestamp, ReportId), count() by DeviceId
| render barchart
```

### Not reported

The query returns rows only.

```kql
DeviceProcessEvents
| summarize arg_max(Timestamp, ReportId), count() by DeviceId
```

### How to fix

Remove the `render` step.

### How it is found

The query holds a `render` step.

### When to ignore it

The query is only run by hand, to look at a chart.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_render_not_valid = "off"
```

### Sources

- [https://learn.microsoft.com/kusto/query/render-operator](https://learn.microsoft.com/kusto/query/render-operator)

## kql_table_not_declared

A known table is not declared in visibility.toml.

Severity: warning. Group: reliability. Platforms: Microsoft Sentinel, Microsoft Defender.

**The table is not declared.** Your workspace lists the data it has, and this table is not on the list. If the data does not arrive, the rule never fires.

### Reported

The workspace declares another table only.

```kql
// declared: SigninLogs
DeviceProcessEvents
| where FileName =~ "powershell.exe"
```

### Not reported

The table is declared.

```kql
// declared: DeviceProcessEvents
DeviceProcessEvents
| where FileName =~ "powershell.exe"
```

### How to fix

If the data is collected, add a log source with the table name to `visibility.toml`. If it is not, connect the data source or change the query.

### How it is found

`visibility.toml` declares at least one log source for the platform, and a query reads a table that opentide knows but no log source names. A `*` in a declared name matches any characters. Not reported: `let` names, known functions, ASIM parsers, and legs of `union isfuzzy=true`. `opentide lint` reports a table once, with every rule that reads it; the editor shows it in each rule.

### When to ignore it

The table is present and you choose not to keep it in `visibility.toml`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_table_not_declared = "off"
```

## kql_unknown_table

A table is neither known to the engine nor declared in visibility.toml.

Severity: warning, or info when the workspace has no visibility.toml. Group: reliability. Platforms: Microsoft Sentinel.

**The table is not known.** If no table of that name exists, the query fails to run and the rule raises no alert.

### Reported

No table of this name is known or declared.

```kql
Other_CL
| where Status == "Failed"
```

### Not reported

The workspace declares the table.

```kql
// declared: Other_CL
Other_CL
| where Status == "Failed"
```

### How to fix

Correct the name. If your workspace really holds the table or function, declare it as a log source in `visibility.toml`.

### How it is found

A query reads from a name that opentide does not know and that `visibility.toml` does not declare. Not reported: `let` names, known functions, ASIM parsers, and in Sentinel without declarations most lower-case names, which may be saved functions. In Sentinel a near miss of a known name is `kql_table_misspelt`. In Defender the same code is an error that only `opentide validate` reports. `opentide lint` reports a table once, with every rule that reads it; the editor shows it in each rule.

### When to ignore it

The workspace holds the table and you do not want to declare it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_unknown_table = "off"
```

## kql_unknown_value

A string compared with an ASIM column that has enumerated values is not one of them.

Severity: warning. Group: reliability. Platforms: Microsoft Sentinel.

**The column never holds this value.** The comparison can never be true, or an exclusion removes nothing. The rule then misses events or keeps noise.

### Reported

ASIM writes `Failure`, not `Failed`.

```kql
_Im_Authentication
| where EventResult == "Failed"
```

### Not reported

The value is in the list.

```kql
_Im_Authentication
| where EventResult == "Failure"
```

### How to fix

Use one of the values that the message lists, with the same case.

### How it is found

A column that comes unchanged from an ASIM parser is compared with a text that is not one of its allowed values. `==` and `in` also check the case. Not reported: an empty text, columns that the query made or renamed, and columns without a fixed list of values.

### When to ignore it

Your own parser fills the column with values outside the ASIM schema.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_unknown_value = "off"
```

## kql_unscoped_search

KQL: search without a table scans the workspace.

Severity: warning. Group: performance. Platforms: Microsoft Sentinel, Microsoft Defender.

**Search without a table.** `search` without a table looks through every table of the workspace. The query is slow, and a slow rule can time out.

### Reported

Every table is searched.

```kql
search "mimikatz"
```

### Not reported

The search is limited to one table.

```kql
search in (SecurityEvent) "mimikatz"
```

### How to fix

List the tables with `search in (Table)`, or better, start from the table and filter with `where`.

### How it is found

A `search` with a search term starts a statement and has no `in (...)` list. Not reported: `search in (Table)`, and `search` after a table and a `|`. In a Sentinel rule, `search *` is instead the error `kql_rule_search_star`.

### When to ignore it

A one-time search by hand where you do not know which table holds the data.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_unscoped_search = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/kusto/query/best-practices](https://learn.microsoft.com/en-us/kusto/query/best-practices)
- [https://learn.microsoft.com/kusto/query/search-operator](https://learn.microsoft.com/kusto/query/search-operator)

## kql_unscoped_union

KQL: an unscoped union reads every table.

Severity: warning. Group: performance. Platforms: Microsoft Defender.

**A union of every table.** `union *` reads every table of the workspace. The query is slow and can match rows you did not mean.

### Reported

All tables are combined.

```kql
union *
| where TimeGenerated > ago(1h)
```

### Not reported

The tables are named.

```kql
union DeviceProcessEvents, DeviceNetworkEvents
| where Timestamp > ago(1h)
```

### How to fix

Name the tables in the `union`.

### How it is found

A `union` has a bare `*` among its tables. Not reported: a pattern that names part of a name, such as `Sec*`. In a Sentinel rule the same text is the error `kql_rule_union_star`, which `opentide validate` reports.

### When to ignore it

A one-time search by hand across all data.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_unscoped_union = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/kusto/query/best-practices](https://learn.microsoft.com/en-us/kusto/query/best-practices)
- [https://learn.microsoft.com/kusto/query/union-operator](https://learn.microsoft.com/kusto/query/union-operator)

## kql_where_not_first

A filter comes after a more expensive operator; filtering first scans fewer rows.

Severity: warning. Group: performance. Platforms: Microsoft Sentinel, Microsoft Defender.

**The filter comes late.** Every step before the filter works on rows that the filter then throws away. On a large table that makes the query slow, and a slow rule can time out.

### Reported

The name is lower-cased for every process, then most rows are dropped.

```kql
DeviceProcessEvents
| extend Name = tolower(FileName)
| where ActionType == "ProcessCreated"
```

### Not reported

The filter comes first.

```kql
DeviceProcessEvents
| where ActionType == "ProcessCreated"
| extend Name = tolower(FileName)
```

The filter reads the column that the step before it makes, so it cannot move.

```kql
DeviceProcessEvents
| extend Name = tolower(FileName)
| where Name == "netsh.exe"
```

### How to fix

Move the `where` directly below the table's name.

### How it is found

The first `where` of a query on a table comes after other steps, and could come first without changing the result. Not reported: a filter on a column that an earlier step made, a filter after a step that picks one row of each group, such as `arg_max`, unless it reads only the group's keys, and a query that starts from a `let`.

### When to ignore it

The table is small, and the query reads better this way.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_where_not_first = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/kusto/query/best-practices](https://learn.microsoft.com/en-us/kusto/query/best-practices)

## kql_wildcard_table

KQL: a wildcard table name reads every matching table.

Severity: warning. Group: performance. Platforms: Microsoft Sentinel, Microsoft Defender.

**Every table is read.** A `*` in place of a table name reads all tables. The query is slow and can match data you did not mean.

### Reported

The star reads every table.

```kql
*
| where Timestamp > ago(1h)
```

### Not reported

The table is named.

```kql
DeviceProcessEvents
| where Timestamp > ago(1h)
```

### How to fix

Name the tables the detection needs.

### How it is found

A bare `*` stands where a table name belongs, at the start of a query or in the list of `search in (...)`. Not reported: a pattern that names part of a name, such as `Sec*`, and `union *`, which is `kql_unscoped_union`.

### When to ignore it

A one-time search by hand where you do not know which table holds the data.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kql_wildcard_table = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/kusto/query/best-practices](https://learn.microsoft.com/en-us/kusto/query/best-practices)

## kuery_escape

A character needs escaping in Kibana KQL (kuery).

Severity: warning. Group: reliability. Platforms: Elastic Security.

**Backslash changes the value.** `\t`, `\r` and `\n` become a tab or a new line. A Windows path such as `C:\temp` then never matches.

### Reported

`\t` is a tab, not a backslash and a `t`.

```kuery
file.path: "C:\temp\evil.exe"
```

### Not reported

Each backslash is written twice.

```kuery
file.path: "C:\\temp\\evil.exe"
```

### How to fix

Write two backslashes for one backslash. For `\not`, use the replacement that the finding suggests.

### How it is found

Reported when a quoted string has `\t`, `\r` or `\n` followed by a letter or digit. Also reported for `\not` in an unquoted value, which Kibana reads as a new line and then `ot`.

### When to ignore it

You really want a tab or a new line in the value.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_escape = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_free_text

A value with no field searches every field.

Severity: info. Group: performance. Platforms: Elastic Security.

**Value without a field.** The value is searched in every field. That is slow, and it can match text that you did not mean.

### Reported

`powershell.exe` is not limited to `process.name`.

```kuery
process.name: cmd.exe or powershell.exe
```

### Not reported

Both values belong to the field.

```kuery
process.name: (cmd.exe or powershell.exe)
```

### How to fix

Name the field, or list the values after it: `field: (x or y)`.

### How it is found

Reported for a value in KQL that names no field. In `a: x or y`, `y` has no field either. Not reported for `*`, inside a nested query, or in a `KQL()` call that sets a default field.

### When to ignore it

A hunt where you do not know the field.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_free_text = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_looks_like_lucene

The query reads like Lucene; language: lucene may be meant.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**The query looks like Lucene.** The query was probably written for Lucene. Read as KQL, it matches something else or nothing.

### Reported

A range and a boost, both from Lucene.

```kuery
destination.port: [1 TO 1024] and process.name: nc^2
```

### Not reported

The same search in KQL.

```kuery
destination.port >= 1 and destination.port <= 1024 and process.name: nc
```

### How to fix

Set `language: lucene` on the rule, or rewrite the query in KQL. In ES|QL, use `QSTR()` for Lucene text.

### How it is found

Reported when a KQL query shows two different kinds of Lucene syntax, or one kind and text that only Lucene can parse. One sign alone is not enough.

### When to ignore it

Never. Either the language or the query is wrong.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_looks_like_lucene = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_lucene_syntax

Lucene syntax inside a Kibana KQL (kuery) query.

Severity: warning, or info when a value holds a regular expression, a fuzzy or a boost operator. Group: reliability. Platforms: Elastic Security.

**Lucene syntax in a KQL query.** KQL reads much of Lucene syntax as plain text, so the rule searches for something else and may find nothing.

### Reported

KQL searches the range as text.

```kuery
destination.port: [1 TO 1024]
```

### Not reported

The KQL form of a range.

```kuery
destination.port >= 1 and destination.port <= 1024
```

### How to fix

Use the KQL form (`>=` and `<=`, `field:*`, `and`, `or`, `not`), or set `language: lucene`.

### How it is found

Reported in KQL for Lucene ranges such as `[1 TO 5]`, `_exists_`, `&&`, `||` and `+` or `-` before a field name. A regular expression, `~` or `^` gets a softer note, because file paths can look the same.

### When to ignore it

The `/`, `~` or `^` is really part of the value you search.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_lucene_syntax = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_mixed_operators

and and or mixed without parentheses in an ES|QL KQL() string, where Elasticsearch gives them the same precedence.

Severity: warning. Group: portability. Platforms: Elastic Security.

**`and` and `or` mixed in KQL().** Elasticsearch groups them differently from Kibana, so the query matches other events than the same text in the search bar.

### Reported

Read as `a and (b or c)`.

```esql
FROM logs-* METADATA _id
| WHERE KQL("host.name:a and user.name:b or user.name:c")
```

### Not reported

Brackets fix the meaning.

```esql
FROM logs-* METADATA _id
| WHERE KQL("(host.name:a and user.name:b) or user.name:c")
```

### How to fix

Add brackets around the parts that belong together.

### How it is found

In `KQL()` in ES|QL, `and` and `or` bind equally and group to the right: `a and b or c` means `a and (b or c)`. Only reported where the two readings differ. Not reported for `kuery` rules, which Kibana reads.

### When to ignore it

Never. Brackets cost nothing and make the meaning clear.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_mixed_operators = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_parse_error

The Kibana KQL (kuery) query does not parse.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**KQL does not parse.** Kibana or Elasticsearch rejects the query, so the rule does not run.

### Reported

`KQL()` does not end the string at the quote after two backslashes, so it runs on to a later one.

```esql
FROM logs-* METADATA _id
| WHERE KQL("""file.directory: "C:\\" admin\"""")
```

The bracket is not closed.

```kuery
process.name: (cmd.exe or powershell.exe
```

### Not reported

The brackets match.

```kuery
process.name: (cmd.exe or powershell.exe)
```

### How to fix

Correct the query at the marked place.

### How it is found

Reported when the text of a `kuery` rule or of `KQL()` in ES|QL is not valid KQL, for example a missing bracket or a missing `and`. Some forms depend on the Kibana or Elasticsearch version. It is usually an error that `opentide validate` reports too.

### When to ignore it

Never for errors: the query is refused.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_parse_error = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_question_mark

? is a literal in Kibana KQL (kuery), not a single-character wildcard.

Severity: info. Group: reliability. Platforms: Elastic Security.

**Question mark is not a wildcard.** KQL searches for the `?` character itself, so the value you meant is missed.

### Reported

This does not match `john` or `joan`.

```kuery
user.name: jo?n
```

### Not reported

`*` matches any characters.

```kuery
user.name: jo*n
```

### How to fix

Use `*`, or set `language: lucene`, where `?` stands for one character.

### How it is found

Reported for a `?` in an unquoted value. Not reported when it looks like the query part of a URL. In `KQL()` in ES|QL, a value that also has `*` is not reported, because there `?` works.

### When to ignore it

You search for a real question mark.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_question_mark = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_quoted_wildcard

A wildcard inside quotes is a literal * in Kibana KQL (kuery).

Severity: info. Group: reliability. Platforms: Elastic Security.

**Wildcard inside quotes.** Inside quotes `*` is a plain asterisk, so the pattern does not match.

### Reported

No command line holds these asterisks.

```kuery
process.command_line: "*mimikatz*"
```

### Not reported

Without quotes the `*` is a wildcard.

```kuery
process.command_line: *mimikatz*
```

### How to fix

Remove the quotes and escape spaces with a backslash.

### How it is found

Reported when a quoted string contains `*`. A string that is only `"*"` is not reported.

### When to ignore it

You search for a real asterisk.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_quoted_wildcard = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## kuery_range_type

A range compares a value of the wrong type.

Severity: info. Group: reliability. Platforms: Elastic Security.

**Range on a text field.** A text field is compared letter by letter, so `10` comes before `9`. The range matches the wrong events.

### Reported

Version `9` sorts after version `10`.

```kuery
host.os.version >= "10"
```

### Not reported

The wanted versions are listed.

```kuery
host.os.version: (10* or 11*)
```

### How to fix

List the values you want, or use a number field.

### How it is found

Reported for `>`, `>=`, `<` or `<=` on a field that ECS defines as text or keyword. Fields that are not in ECS, and number, date and IP fields, are not reported.

### When to ignore it

All values have the same length, such as zero-padded codes, so text order is right.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
kuery_range_type = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/kql](https://www.elastic.co/docs/reference/query-languages/kql)

## lookback_long

Elastic: the overlap added to the interval is longer than an hour, so alerts repeat.

Severity: warning. Group: noise. Platforms: Elastic Security.

**Look-back longer than an hour.** In Elastic the look-back is added to the interval. Each run searches the same hours again, which costs time and can repeat alerts.

### Reported

Each run searches the last two hours again.

```yaml
elastic:
  status: PRODUCTION
  type: query
  language: kuery
  scheduling:
    interval: 5m
    lookback: 2h
  query: |
    process.name: "mimikatz.exe"
```

### Not reported

The overlap covers a short delay.

```yaml
elastic:
  status: PRODUCTION
  type: query
  language: kuery
  scheduling:
    interval: 5m
    lookback: 10m
  query: |
    process.name: "mimikatz.exe"
```

### How to fix

Set `lookback` to the delay you expect for late data, for example `5m`. To search a long time, raise `interval`.

### How it is found

Reported when `scheduling.lookback` of an Elastic rule is longer than one hour. It is not the whole time window as in Sentinel: the rule already searches the interval.

### When to ignore it

Your data really arrives hours late.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lookback_long = "off"
```

## lookback_zero

Elastic: the look-back is zero.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**No extra look-back.** Each run starts exactly where the last one ended. An event that arrives late is never searched, so the rule misses it.

### Reported

The look-back is zero.

```yaml
elastic:
  status: PRODUCTION
  type: query
  language: kuery
  scheduling:
    interval: 5m
    lookback: 0m
  query: |
    process.name: "mimikatz.exe"
```

### Not reported

One extra minute catches late events.

```yaml
elastic:
  status: PRODUCTION
  type: query
  language: kuery
  scheduling:
    interval: 5m
    lookback: 1m
  query: |
    process.name: "mimikatz.exe"
```

### How to fix

Set `lookback` to at least `1m`, or remove the line.

### How it is found

Reported when an Elastic rule sets `scheduling.lookback` to zero. Not reported when `lookback` is not set, because the default is `1m`.

### When to ignore it

The data is never late. This is rare, and hard to promise.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lookback_zero = "off"
```

## lucene_bare_term

A term with no field searches every field.

Severity: warning, or info when the search covers every field, outside Carbon Black Cloud. Group: noise. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**A word has no field.** The word is searched in other fields than you expect, not only in the field before it. The rule can match unrelated events, or in Carbon Black Cloud require more than you meant.

### Reported

`powershell` has no field.

```lucene
process_name:cmd.exe powershell
```

### Not reported

Both values belong to the field.

```lucene
process_name:(cmd.exe OR powershell.exe)
```

### How to fix

Give the word its field, or write `field:(one two)` for both values.

### How it is found

A word or phrase follows a `field:value` clause with no operator and no field. In Carbon Black Cloud this is a warning. In Elastic and Graylog it is a note. Not reported: a word after `AND`, `OR` or `NOT`, and a query that starts with a word.

### When to ignore it

You mean to search every field for the word. Write `AND` or `OR` before it to show that.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_bare_term = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_elasticsearch_only

The syntax works in Elasticsearch but not in Carbon Black Cloud.

Severity: warning. Group: reliability. Platforms: Carbon Black Cloud.

**Elasticsearch syntax on Carbon Black.** Carbon Black Cloud reads this syntax as plain text, so the rule does not match what you meant.

### Reported

`_exists_` is searched as a field of that name.

```lucene
_exists_:process_cmdline AND process_name:cmd.exe
```

### Not reported

`field:*` requires the field.

```lucene
process_cmdline:* AND process_name:cmd.exe
```

### How to fix

Use `field:[11 TO *]` for a range and `field:*` to require a field.

### How it is found

A Carbon Black Cloud query uses a one-sided range such as `field:>10`, the `_exists_` field, or `\*` or `\?` in a field name. Not reported: Elastic and Graylog queries, where this syntax works.

### When to ignore it

Never. Carbon Black does not support the syntax.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_elasticsearch_only = "off"
```

### Sources

- [https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-fields/](https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-fields/)

## lucene_escape

A character needs escaping in Lucene.

Severity: warning. Group: reliability. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**A backslash is dropped.** Lucene removes a single backslash, so a Windows path is searched without it and matches nothing.

### Reported

The search is for `C:WindowsSystem32`.

```lucene
process.executable:"C:\Windows\System32"
```

### Not reported

Each backslash is doubled.

```lucene
process.executable:"C:\\Windows\\System32"
```

### How to fix

Write `\\` for one literal backslash.

### How it is found

A quoted value has a single backslash before a letter or digit. `\u` without four hex digits, and a value that ends in a lone backslash, are errors: the platform refuses the query and `opentide validate` reports them.

### When to ignore it

Never. The backslash does nothing, so remove it or double it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_escape = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_fuzzy

Elasticsearch accepts only 0, 1, 2 or AUTO as a fuzziness.

Severity: warning. Group: reliability. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**The fuzzy marker does not work.** The `~` is ignored or changed, so the rule does not match the near spellings you expect.

### Reported

The `~` after a wildcard term is ignored.

```lucene
process.name:powersh*~1
```

### Not reported

A plain word allows one edit.

```lucene
process.name:powershell~1
```

### How to fix

Use `~1` or `~2` on a plain word, or remove the `~`.

### How it is found

A `~` follows a regular expression or a wildcard term, where Lucene ignores it. In Carbon Black Cloud, a distance over 2, a fraction or a negative number is reported. In Elastic and Graylog, a bad distance is an error that `opentide validate` reports. Not reported: a phrase with `~`, which means words near each other.

### When to ignore it

Never. An ignored or changed marker only misleads the next reader.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_fuzzy = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_kuery_syntax

Kibana KQL (kuery) syntax inside a Lucene query.

Severity: warning. Group: reliability. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**A comparison is written like KQL.** Lucene searches for the `>=` sign as text, so the rule does not compare any number and does not do what you meant.

### Reported

The `>=` is a search term here.

```lucene
event.code:4625 AND winlog.logon.failure_count >= 10
```

### Not reported

A range in brackets compares the number.

```lucene
event.code:4625 AND winlog.logon.failure_count:[10 TO 1000]
```

### How to fix

Write `field:>=100`. Carbon Black Cloud does not read that form, so write `field:[100 TO *]` there.

### How it is found

A word is followed by `<`, `<=`, `>` or `>=` with spaces, as in `bytes >= 100`. Not reported: the Lucene form `bytes:>=100` and ranges in brackets.

### When to ignore it

Never. The query does not do a comparison as written.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_kuery_syntax = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_looks_like_kuery

The query reads like Kibana KQL (kuery); language: kuery may be meant.

Severity: warning. Group: reliability. Platforms: Elastic Security.

**The query reads like Kibana KQL.** Lucene reads KQL syntax differently, so the rule searches for something else than you wrote.

### Reported

Lower-case operators and a spaced comparison are KQL.

```lucene
process.name:cmd.exe and network.bytes >= 1000
```

### Not reported

The query is written in Lucene.

```lucene
process.name:cmd.exe AND network.bytes:>=1000
```

### How to fix

Set `language: kuery` on the rule, or rewrite the query in Lucene.

### How it is found

The query shows two or more signs of KQL: lower-case `and`, `or` or `not`; comparisons such as `bytes >= 10`; a leading `not`; or text that only KQL can read. One sign alone is not reported under this code.

### When to ignore it

You mean the query as Lucene and have checked the matches. Fix the other findings on the query first.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_looks_like_kuery = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_lowercase_operator

Lucene operators are upper case; lowercase and/or/not are search terms.

Severity: warning. Group: reliability. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**A lower-case operator is a search word.** The query searches for the word `and`, `or` or `not` instead of combining the terms. It then matches events that you did not want, or the opposite of what you meant.

### Reported

`and` is a search term here.

```lucene
process.name:cmd.exe and user.name:admin
```

### Not reported

The operator is in upper case.

```lucene
process.name:cmd.exe AND user.name:admin
```

### How to fix

Write the operator in upper case: `AND`, `OR`, `NOT`.

### How it is found

A word `and`, `or` or `not` that is not all upper case stands between two clauses. Not reported: the word at the start or end of the query, or in quotes.

### When to ignore it

You really search for that word. Then put it in quotes to make that clear.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_lowercase_operator = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_mixed_operators

AND and OR mixed without parentheses do not bind as they read.

Severity: warning. Group: reliability. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**AND and OR are mixed without parentheses.** Lucene does not group `AND` before `OR`. The query matches a different set of events than it reads like, so the rule can miss attacks or fire on normal events.

### Reported

`a OR b AND c` requires both `b` and `c`.

```lucene
process.name:cmd.exe OR process.name:powershell.exe AND user.name:admin
```

### Not reported

The parentheses say what belongs together.

```lucene
(process.name:cmd.exe OR process.name:powershell.exe) AND user.name:admin
```

### How to fix

Add parentheses around each group.

### How it is found

`AND` and `OR` stand at the same level of the query. Not reported: each level that uses only one of them, such as when parentheses group the other.

### When to ignore it

Never. Write the parentheses, because the meaning without them is rarely the intended one.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_mixed_operators = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_range_operator

f:> 10 searches f for the text >; the value must follow the operator.

Severity: warning. Group: reliability. Platforms: Elastic Security, Graylog.

**A space splits the range.** The field is searched for the sign itself, and the number is searched in every field. The rule does not compare anything.

### Reported

`bytes:>` searches for the text `>`.

```lucene
network.bytes:> 1000000
```

### Not reported

The value follows the sign directly.

```lucene
network.bytes:>1000000
```

### How to fix

Remove the space: `field:>100`.

### How it is found

A field has `<`, `<=`, `>` or `>=` as its value, with a space before the number, as in `bytes:> 100`. Not reported: the form without a space.

### When to ignore it

Never. The query does not do what it says.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_range_operator = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_regexp

The /regexp/ body is rejected by, or too costly for, Lucene's RegExp.

Severity: warning, or info when an upper-case letter in a pattern on a lower-cased field. Group: reliability. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**The regular expression does not work as written.** Lucene regular expressions differ from the common kind. The pattern can match nothing, so the rule never fires.

### Reported

`^` and `$` are literal characters, not anchors.

```lucene
process.name:/^power.*exe$/
```

### Not reported

The pattern matches the whole term.

```lucene
process.name:/power.*exe/
```

### How to fix

Remove `^`, `$` and `(?...)`: the pattern always has to match the whole term.

### How it is found

A `/.../` pattern uses `(?`, `^` or `$`, which Lucene reads as plain text or does not support. A pattern that Lucene rejects is an error that `opentide validate` reports, except in Carbon Black Cloud or without a field name, where it is a warning. In Carbon Black Cloud, an upper-case letter on a lower-cased field is a note.

### When to ignore it

You search for the literal `^` or `$`. Escape it with a backslash to make that clear.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_regexp = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## lucene_unescaped_slash

An unescaped / starts a regular expression.

Severity: warning. Group: reliability. Platforms: Elastic Security, Graylog, Carbon Black Cloud.

**A slash starts a regular expression.** A `/` in a path is read as the start or end of a pattern. The value splits into separate parts and matches other events than you meant.

### Reported

`/var/` is read as a pattern.

```lucene
file.path:/var/log
```

### Not reported

The slashes are escaped.

```lucene
file.path:\/var\/log
```

### How to fix

Write each slash as `\/`, or put the value in quotes.

### How it is found

A `/.../` pattern touches other text, as in `path:/var/log`. Not reported: a slash written as `\/`, a value in quotes, and a pattern that stands alone. An unclosed pattern is a syntax error.

### When to ignore it

Never. Escape the slash or quote the value.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
lucene_unescaped_slash = "off"
```

### Sources

- [https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query)

## metadata_recommended

A recommended metadata key is empty.

Severity: info. Group: hygiene. Platforms: all.

**Author or organisation is missing.** Nobody can tell whom to ask about this object.

### Reported

The author is missing.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
```

### Not reported

Both keys are filled.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
```

### How to fix

Add the missing keys under `metadata`.

### How it is found

A key that `[metadata] required` lists in `lint.toml` is missing or empty. By default these are `author` and `organisation`. Not reported: keys that the schema of the object does not accept. It is a note: it fails no run, and prints only with `--verbose`.

### When to ignore it

Your catalogue does not track these keys. Then set `required = []` in `lint.toml`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
metadata_recommended = "off"
```

## microsoft_defender_column_not_in_output

Microsoft Defender: a mapped column is not in the query's output.

Severity: error. Group: reliability. Platforms: Microsoft Defender.

**The mapped column is missing.** Defender refuses the rule at deploy, or the alert gets no value for that field.

### Reported

The host is mapped from a column with a typing mistake.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: DevicId
```

### Not reported

The mapped column is in the result.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: DeviceId
```

### How to fix

Use a column that the query returns, spelled the same way, or add the column to the last `project`.

### How it is found

A column named in `entities`, in an action, in `alert.custom_details` or as `{{Column}}` in the alert text is not in the query result. Names are case-sensitive. When the query ends without a column list, only a near miss of a documented column is reported. Not reported: a query whose result columns cannot be worked out. It is an error: `opentide validate` reports it, and `opentide lint` does not list errors.

### When to ignore it

Never. The named column is not in the result.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
microsoft_defender_column_not_in_output = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules)

## microsoft_defender_column_type

An entity field or action column is mapped from an output column whose type is `dynamic`, `datetime`, `bool` or `timespan`.

Severity: warning. Group: reliability. Platforms: Microsoft Defender.

**The mapped column has the wrong type.** Defender reads an entity as text. A list, an object, a date or a true/false value names no device, user or address.

### Reported

The device is mapped from a date.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: Timestamp
```

### Not reported

The device is mapped from its identifier.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: DeviceId
```

### How to fix

Map a column that holds the identifier, or take the text out in the query, for example with `tostring()`.

### How it is found

An `entities` field or an action column is mapped from a result column of type `dynamic`, `datetime`, `bool` or `timespan`. Numbers are not reported. Custom details and alert text take any type. Not reported when the type is unknown.

### When to ignore it

Never. Such a column cannot identify anything.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
microsoft_defender_column_type = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules)

## microsoft_defender_impacted_asset_identifier

A device or user mapping sets no strong identifier of its impacted asset.

Severity: warning. Group: triage. Platforms: Microsoft Defender.

**The device or user is not identified.** Defender may not know which device or user the alert is about.

### Reported

An account name alone can belong to many users.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId, AccountName
  entities:
    accounts:
      - name: AccountName
```

### Not reported

The user principal name identifies the account.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId, AccountUpn
  entities:
    accounts:
      - upn: AccountUpn
```

### How to fix

Add a strong identifier and return its column from the query, such as `upn: AccountUpn`.

### How it is found

A `hosts` or `accounts` mapping has no strong identifier. `device_id`, `name`, `upn`, `sid` or `aad_user_id` can be one, and so can some pairs, such as an account `name` with `nt_domain`. An account `name` alone is reported. The rule still deploys, and `opentide validate` reports it too, as a warning.

### When to ignore it

No strong identifier exists in the data, and a plain name is enough for your analysts.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
microsoft_defender_impacted_asset_identifier = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules)

## microsoft_defender_no_entities

Microsoft Defender: the block maps no entity.

Severity: warning. Group: triage. Platforms: Microsoft Defender.

**The alert names no entity.** The alert shows no device, user or mailbox. An analyst cannot triage or act on it by entity.

### Reported

No entity is mapped.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
```

### Not reported

The device is mapped.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: DeviceId
```

### How to fix

Map at least one column of the result, such as `hosts` with `device_id: DeviceId`.

### How it is found

The `entities` of a Defender block is missing, empty, or holds only empty kinds. The rule still deploys. `opentide validate` reports it too, as a warning.

### When to ignore it

The finding is about no single device or user, for example a change to a tenant setting.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
microsoft_defender_no_entities = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules)

## microsoft_defender_nrt_query

A `frequency: NRT` rule's query is one Defender documents it cannot run continuously: it reads more than one table or a table outside the NRT list, joins, unions, uses externaldata, has a comment, or reads `EmailEvents`' `LatestDeliveryLocation` or `LatestDeliveryAction`.

Severity: warning. Group: reliability. Platforms: Microsoft Defender.

**The query cannot run continuously.** Microsoft documents limits for near real-time rules. A query outside them may be refused or may not run as you expect.

### Reported

A continuous rule that joins two tables.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: NRT
  query: |
    DeviceProcessEvents
    | join kind=inner (DeviceInfo) on DeviceId
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: DeviceId
```

### Not reported

A continuous rule on one table.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: NRT
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: DeviceId
```

### How to fix

Filter one supported table and remove comments, or run the rule on a schedule such as `frequency: 1H`.

### How it is found

The block has `frequency: NRT` and the query reads a second table, reads a table not on the Microsoft list, uses `join`, `union` or `externaldata`, has a comment, or reads an excluded `EmailEvents` column. Not reported: queries with syntax errors, and tables read through a function or another database.

### When to ignore it

You have deployed this query as an NRT rule and seen it work.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
microsoft_defender_nrt_query = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules)

## microsoft_defender_unprojected_output

The query returns columns no entity, action, custom detail or alert placeholder uses, from which Defender derives entity mappings of its own.

Severity: info. Group: triage. Platforms: Microsoft Defender.

**The query returns unused columns.** Defender makes entity mappings of its own from result columns. Graph can later refuse them, and a disabled rule may then not be enabled again.

### Reported

Without a `project`, every column of the table is returned.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
  entities:
    hosts:
      - device_id: DeviceId
```

### Not reported

Only the used and required columns are returned.

```yaml
microsoft_defender:
  status: PRODUCTION
  schedule:
    frequency: 1H
  query: |
    DeviceProcessEvents
    | where FileName =~ "powershell.exe"
    | project Timestamp, ReportId, DeviceId
  entities:
    hosts:
      - device_id: DeviceId
```

### How to fix

End the query with a `project` of the columns that the rule uses and requires. The finding suggests one.

### How it is found

The query result has columns that no entity, action, custom detail or alert text uses, and that the rule does not require. Not reported when the result columns cannot be worked out. It is a note and fails no run.

### When to ignore it

You want the extra columns in the alert results and accept what Defender maps from them.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
microsoft_defender_unprojected_output = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules)

## name_missing

The object has no name.

Severity: error. Group: hygiene. Platforms: all.

**The object has no name.** Without a name there is no file name to check, and readers cannot tell the object apart.

### Reported

The name is empty.

```yaml
name: ""
```

### Not reported

The object has a name.

```yaml
name: Example
```

### How to fix

Add a `name`.

### How it is found

The object file loads but its `name` is missing or empty.

### When to ignore it

Never. Every object needs a name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
name_missing = "off"
```

## name_unused

The query defines a name that nothing reads.

Severity: info. Group: reliability. Platforms: Microsoft Sentinel, Microsoft Defender.

**A name nothing uses.** A threshold or an exclusion list is defined, and no line reads it. The rule looks tuned and is not.

### Reported

The line that used the threshold is commented out.

```kql
// declared: Uploads
let threshold = 2;
Uploads
| summarize Seen = count() by File
// | where Seen > threshold
```

### Not reported

The threshold is read.

```kql
// declared: Uploads
let threshold = 2;
Uploads
| summarize Seen = count() by File
| where Seen > threshold
```

### How to fix

Put back the line that used the name, or delete the name.

### How it is found

A `let` names a value and no later statement reads it. A name is read when another statement writes it, also in another `let`, in a function's body or as a table's name in a string. A comment does not read it. A column of the same name counts as a read, because the two cannot always be told apart. A `view` is also read by a pattern such as `union Up*`, by `search` and by `find`. Not reported: a query that does not parse, and one that holds definitions only.

### When to ignore it

The name is a note to the reader, or a switch for a hunt that shares the text.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
name_unused = "off"
```

### Measured on public rules

- Azure/Azure-Sentinel: 32 findings in 2567 rules. Of 20 read, 20 were real. All unused. In many, the line that used the name is commented out.

## nested_object_file

An object file is in a subfolder.

Severity: warning. Group: hygiene. Platforms: all.

**An object file in a subfolder.** opentide does not read this file. The object is not indexed, checked, documented or deployed.

### Reported

The rule is one folder too deep.

```yaml
# file: objects/rules/team-a/example.yaml
name: Example
```

### Not reported

The file is directly in the object folder.

```yaml
# file: objects/rules/example.yaml
name: Example
```

### How to fix

Move the file directly into the object folder, or delete it if it is an old copy.

### How it is found

A YAML file sits in a subfolder of an object folder such as `objects/rules/`. `opentide validate` reports it too, as a warning.

### When to ignore it

The file is not meant to be an object. It is better kept outside the object folders.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
nested_object_file = "off"
```

## placeholder

A value opentide new filled in is still there.

Severity: warning. Group: hygiene. Platforms: all.

**A placeholder is still there.** A stand-in value looks like a real choice. It is exported and shown as if you had picked it.

### Reported

The description is still the stand-in.

```yaml
description: Describe the detection.  # opentide:placeholder
```

### Not reported

A real description and no comment.

```yaml
description: PowerShell runs an encoded command.
```

### How to fix

Replace the value with the real one, then delete the comment on that line.

### How it is found

A line of the object file holds the `# opentide:placeholder` comment that `opentide new` writes.

### When to ignore it

The object is still a draft and you are not ready to choose the value.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
placeholder = "off"
```

## query_copied

Two rules on one platform run the same query.

Severity: warning. Group: hygiene. Platforms: all.

**Two rules run the same query.** Either every alert comes twice, or someone copied a rule and forgot to change the query. Then what the copy is named after is not detected.

### Reported

The second rule was copied to make the first, and GenericAll is never detected.

```kql
// declared: Paths
// rule: Large groups with GenericAll
Paths
| where Finding == "LargeGroupsPSRemote"

// rule: Large groups with PS Remote
Paths
| where Finding == "LargeGroupsPSRemote"
```

### Not reported

Each rule has its own query.

```kql
// declared: Paths
// rule: Large groups with GenericAll
Paths
| where Finding == "LargeGroupsGenericAll"

// rule: Large groups with PS Remote
Paths
| where Finding == "LargeGroupsPSRemote"
```

### How to fix

Give the copy its own query, or keep one of the rules.

### How it is found

Two or more enabled blocks on one platform, with a tenant in common, run the same query. Comments and spacing do not count. Every setting of the block that decides what is found or whether it alerts does, such as a threshold, an index or an exclusion. The schedule, suppression, severity, title and response actions do not. A HarfangLab YARA rule written as `strings` and `condition` is compared with its comments. A rule whose status disables or removes it is not compared. The group is reported once, at the query of the first rule, with the others named beside it. The editor does not show it, because it needs the other files.

### When to ignore it

The rules differ in schedule on purpose, such as a scheduled rule kept beside a near-real-time one. Say so at the query of one of them: `# opentide:allow query_copied -- the scheduled rule covers late events`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
query_copied = "off"
```

### Measured on public rules

- Azure/Azure-Sentinel and splunk/security_content: 32 findings in 4977 rules. Of 32 read, 32 were real. Groups of rules, 76 in all. 30 are renamed products, new versions or near-real-time twins. Two are copy mistakes.

## query_slow_measured

The platform measured a run longer than the budget.

Severity: advisory. Group: performance. Platforms: Microsoft Sentinel, Splunk Enterprise Security, CrowdStrike Falcon, Elastic Security, Datadog Cloud SIEM.

**The query takes too long.** A query's shape only hints at its cost. The platform knows the real run time.

### Reported

A run that took two minutes is reported, with the measured time and the tenant.

```toml
# lint.toml
[queries]
max_runtime = "30s"
```

### Not reported

Two minutes is within the budget.

```toml
# lint.toml
[queries]
max_runtime = "5m"
```

### How to fix

Filter earlier and read fewer sources or a shorter range. Start with the performance findings beside this one.

### How it is found

`opentide validate query --live` and `opentide backtest` report it in the run that measured it, for the slowest run on each tenant. The platform says how long one run of the rule's query took, and the finding says when that is longer than `[queries] max_runtime` in `lint.toml`. Without a `max_runtime` nothing is reported. It never changes the exit code.

opentide compares only the time the platform reports, never the time an answer took to arrive. Not reported: a `backtest` query that covers many runs of the rule at once, and a measurement from the cache. `opentide lint` asks no tenant, so it lists the code under `skipped`.

| Platform | `validate query --live` | `backtest` |
|---|---|---|
| Datadog | A `.datadog` search or a rule's hunt | Yes |
| Elastic | The rule preview | Yes |
| Microsoft Sentinel | Yes | Yes |
| CrowdStrike Falcon | No tenant check | Yes |
| Splunk | No, the check only parses the query | Yes |

The other platforms document no run time, so they never report it.


### When to ignore it

The rule runs once a day and its cost is accepted. Raise `max_runtime`, or turn the lint off for that rule with an `[[overrides]]` entry.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
query_slow_measured = "off"
```

### Sources

- [https://learn.microsoft.com/en-us/azure/azure-monitor/logs/api/prefer-options](https://learn.microsoft.com/en-us/azure/azure-monitor/logs/api/prefer-options)
- [https://learn.microsoft.com/en-us/graph/api/resources/security-huntingqueryresults](https://learn.microsoft.com/en-us/graph/api/resources/security-huntingqueryresults)
- [https://www.elastic.co/docs/api/doc/kibana/operation/operation-rulepreview](https://www.elastic.co/docs/api/doc/kibana/operation/operation-rulepreview)
- [https://www.elastic.co/docs/api/doc/elasticsearch/operation/operation-eql-search](https://www.elastic.co/docs/api/doc/elasticsearch/operation/operation-eql-search)
- [https://docs.datadoghq.com/api/latest/logs/search-logs-post/](https://docs.datadoghq.com/api/latest/logs/search-logs-post/)
- [https://library.humio.com/logscale-api/api-search-query-poll.html](https://library.humio.com/logscale-api/api-search-query-poll.html)
- [https://help.splunk.com/en/splunk-enterprise/leverage-rest-apis/rest-api-reference/10.0/search-endpoints/search-endpoint-descriptions](https://help.splunk.com/en/splunk-enterprise/leverage-rest-apis/rest-api-reference/10.0/search-endpoints/search-endpoint-descriptions)

## recommended_field_missing

A field the templates ask for is missing.

Severity: info. Group: hygiene. Platforms: all.

**A recommended field is missing.** A rule without `configurations` deploys nowhere, and without `response` the analyst gets no guidance.

### Reported

The rule has no `response` key.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
configurations:
  sentinel:
    status: PRODUCTION
    query: SigninLogs
```

### Not reported

The rule has a `response`.

```yaml
name: Example
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
configurations:
  sentinel:
    status: PRODUCTION
    query: SigninLogs
response:
  alert_severity: High
```

### How to fix

Add `configurations` with a block per platform, and `response` with the alert guidance.

### How it is found

A rule has no `configurations` or no `response` key. Both are optional for `opentide validate`. It is a note and fails no run.

### When to ignore it

The rule is still a draft. To drop the check, set `enabled = false` under `[recommended]` in `lint.toml`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
recommended_field_missing = "off"
```

## reviewed_before_modified

The review is older than the last change.

Severity: warning. Group: hygiene. Platforms: all.

**Changed after the last review.** The rule changed and nobody has reviewed the change.

### Reported

The review is older than the change.

```yaml
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
  reviewed: 2026-01-01
```

### Not reported

The review is on the day of the change.

```yaml
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: analyst@example.com
  organisation:
    uuid: 00000000-0000-4000-8009-000000000001
    name: Example
  reviewed: 2026-01-02
```

### How to fix

Review the rule again, then set `metadata.reviewed` to the day of the review.

### How it is found

On a `rule::1.1` rule, the day of `metadata.reviewed` is before the day of `metadata.modified`. Not reported: the same day, a missing or invalid date, and objects without `reviewed`.

### When to ignore it

The later change was trivial, such as a typing correction, and your process needs no new review.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
reviewed_before_modified = "off"
```

## risk_band

Elastic: the risk score is outside its severity's band.

Severity: warning. Group: triage. Platforms: Elastic Security.

**Risk score does not fit the severity.** Analysts sort alerts by severity and by risk score. When the two disagree, an alert lands in the wrong place in the queue.

### Reported

A high rule with a low score.

```yaml
elastic:
  status: PRODUCTION
  type: query
  language: kuery
  severity: high
  risk: 20
  query: |
    process.name: "mimikatz.exe"
```

### Not reported

The score is in the band for high.

```yaml
elastic:
  status: PRODUCTION
  type: query
  language: kuery
  severity: high
  risk: 60
  query: |
    process.name: "mimikatz.exe"
```

### How to fix

Change the score or the severity so that they agree.

### How it is found

Reported when an Elastic rule sets a risk score from 0 to 100 outside Kibana's band for its severity: low (and informational) 0 to 21, medium 22 to 47, high 48 to 73, critical 74 to 100. Without `severity` in the Elastic block, `response.alert_severity` is used. Not reported without a score.

### When to ignore it

Your team ranks by score on purpose and uses its own bands.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
risk_band = "off"
```

## s1ql_all_field_search

`* contains …` or `* matches …` in an S1QL query: valid, but it searches every field, which is slow in a rule body.

Severity: warning. Group: performance. Platforms: SentinelOne.

**A search reads every field.** Searching every field is slow in a rule. It also does not work in PowerQuery Alerts.

### Reported

Every indexed field is searched.

```s1ql
* contains 'evil.example'
```

### Not reported

Only the field that matters is searched.

```s1ql
url.address contains 'evil.example'
```

### How to fix

Name the field that should hold the value.

### How it is found

Reported for `* contains` and `* matches` in a rule query or `.s1ql` file. Not reported: the same search in a hunt.

### When to ignore it

When the value really can be in any field and the rule is not a PowerQuery Alert.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_all_field_search = "off"
```

## s1ql_event_type_case

An S1QL `event.type` or `event.category` compared to a value that equals a documented one only without regard to case: `event.type` is matched exactly, so the rule matches nothing.

Severity: warning. Group: reliability. Platforms: SentinelOne.

**An event type has the wrong case.** `event.type` and `event.category` are compared exactly. A value in the wrong case matches no event.

### Reported

The documented value is `Process Creation`.

```s1ql
event.type = 'process creation'
```

### Not reported

The case matches.

```s1ql
event.type = 'Process Creation'
```

### How to fix

Copy the value with its exact case, or use `in:anycase`.

### How it is found

Reported when `=`, `==`, `!=` or `in` compares one of these fields with a documented value written in another case. Not reported: `in:anycase`, `contains`, and values that are not in the documented list.

### When to ignore it

Only when your own data source writes the value in this case.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_event_type_case = "off"
```

## s1ql_field_near_miss

A field in an S1QL query that SentinelOne's documented schema does not list but is one edit (two for names of 16 characters or more) from one it does: a hint, since third-party sources carry fields of their own.

Severity: info. Group: reliability. Platforms: SentinelOne.

**A field name looks misspelled.** A misspelled field is empty, so the comparison never matches and the rule stays silent.

### Reported

`cmdlin` is one letter short of `cmdline`.

```s1ql
src.process.cmdlin contains 'mimikatz'
```

### Not reported

The field is spelled as documented.

```s1ql
src.process.cmdline contains 'mimikatz'
```

### How to fix

Write the field that the message suggests.

### How it is found

Reported as a hint when a name is not in SentinelOne's documented fields but is very close to one. Not reported: names far from every field, OCSF attribute paths, names with an index or an escape, and a lone word used as a text search.

### When to ignore it

When a third-party source really has a field with this name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_field_near_miss = "off"
```

## s1ql_hyphen_field

A hyphen without spaces joins two dotted field names into one name in an S1QL query (`a.b-c.d`), which is null when no such field exists: write `a.b - c.d` to subtract.

Severity: warning. Group: reliability. Platforms: SentinelOne.

**A minus sign joins two fields.** Without spaces, `a.x-b.y` is one field name. It is empty unless such a field exists, so the comparison never matches.

### Reported

This reads one long field name.

```s1ql
src.process.pid-tgt.process.pid = 0
```

### Not reported

The spaces make it a subtraction.

```s1ql
src.process.pid - tgt.process.pid = 0
```

### How to fix

To subtract, put spaces around the `-`.

### How it is found

Reported when a `-` joins two dotted names with no spaces and the whole is not a documented field. Not reported: documented fields, and hyphenated names where only one side has a dot.

### When to ignore it

When your data source really has a field with this hyphenated name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_hyphen_field = "off"
```

## s1ql_legacy_operator

An S1QL 1.0 operator (`ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains`, `In AnyCase`) in a 2.0 rule body, which SentinelOne accepts and never matches; `In (` is the 1.0 spelling of `in (` (warning).

Severity: warning. Group: portability. Platforms: SentinelOne.

**A version 1.0 operator is used.** Operators from S1QL 1.0 are accepted by a 2.0 query but never match. The rule stays silent.

### Reported

`In` with a capital letter is the old spelling.

```s1ql
event.type In ('Process Creation')
```

`ContainsCIS` never matches in 2.0.

```s1ql
src.process.cmdline ContainsCIS 'mimikatz'
```

`In` is the old spelling.

```s1ql
src.process.name In ('cmd.exe')
```

### Not reported

2.0 `contains` already ignores case.

```s1ql
src.process.cmdline contains 'mimikatz'
```

### How to fix

Use the 2.0 operator: `contains`, `matches`, `in` or `in:anycase`.

### How it is found

Reported for `ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains` and `In AnyCase`; these are errors, which `opentide validate` reports too. `In (` with a capital `I` is a warning. Not reported: the 2.0 spellings, and these words inside a string.

### When to ignore it

Never for the errors, because the condition cannot match. For `In (`, write `in` anyway.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_legacy_operator = "off"
```

## s1ql_literal_backslash

A single backslash in an S1QL string literal that is not a `matches` pattern: the engine reads a backslash as an escape and drops it, so the value is not the path written. Double it, or use a raw string `r'…'`.

Severity: warning. Group: reliability. Platforms: SentinelOne.

**A backslash in a string is dropped.** A single backslash is read as an escape and removed. The value is then not the text you wrote, so a Windows path does not match.

### Reported

The value becomes `C:WindowsTemp`.

```s1ql
tgt.file.path contains 'C:\Windows\Temp'
```

### Not reported

Each backslash is doubled.

```s1ql
tgt.file.path contains 'C:\\Windows\\Temp'
```

### How to fix

Double each backslash, or use a raw string `r'...'`.

### How it is found

Reported for a normal string, outside a `matches` pattern, with a backslash that is not followed by another backslash or a quote. Not reported: doubled backslashes and raw strings.

### When to ignore it

Never when the backslash is part of the value. If it was not meant, delete it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_literal_backslash = "off"
```

## s1ql_ocsf_field

A field path in an S1QL query that is not an OCSF attribute path but is one edit (two for names of 16 characters or more) from one, in the one segment that fails to resolve (`src_endpiont.ip` for `src_endpoint.ip`): a hint. SentinelOne AI SIEM stores OCSF-normalised events with the OCSF attributes at the event root, and OCSF fixes its names, so a misspelling never matches such an event.

Severity: info. Group: reliability. Platforms: SentinelOne.

**An OCSF field looks misspelled.** OCSF fixes its attribute names. A misspelled path never matches a normalised event.

### Reported

`usr` should be `user`.

```s1ql
actor.usr.name = 'alice'
```

### Not reported

The path is an OCSF attribute.

```s1ql
actor.user.name = 'alice'
```

### How to fix

Write the attribute that the message suggests.

### How it is found

Reported as a hint when a dotted path is one small edit from an OCSF attribute path. Not reported: paths far from every attribute, names without a dot, and paths under SentinelOne's own fields such as `src` or `event`.

### When to ignore it

When the field comes from the producer's own data and has this name.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_ocsf_field = "off"
```

## s1ql_ocsf_value

A literal compared with an OCSF enum attribute in an S1QL query (`severity_id = 7`, `class_uid in (3002, 9999)`) is not a number OCSF gives that attribute, so no OCSF-normalised event carries it: a hint, since other sources may have a field of that name. A caption written where its number goes (`severity_id = 'High'`) has the number as its suggestion.

Severity: info. Group: reliability. Platforms: SentinelOne.

**An OCSF value does not exist.** An OCSF number attribute takes a fixed list of values. Another value never matches a normalised event.

### Reported

OCSF has no severity 7.

```s1ql
severity_id = 7
```

### Not reported

4 and 5 are High and Critical.

```s1ql
severity_id in (4, 5)
```

### How to fix

Use a number that OCSF lists. Write a label such as High as its number, `4`.

### How it is found

Reported as a hint when `=`, `==`, `!=` or `in` compares an OCSF list attribute, such as `severity_id` or `class_uid`, with a value OCSF does not give it. Not reported: `>` and `<`, a vendor's own extension numbers, text attributes such as `severity`, and fields under SentinelOne's own roots.

### When to ignore it

When the field is the producer's own and not the OCSF attribute.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_ocsf_value = "off"
```

## s1ql_regex_backslash

A single backslash in the pattern of an S1QL `matches`: the string drops it before the regex sees it (`\d` reaches the regex as `d`). Error before a letter, a digit, a regex operator or at the end; warning before a dot or other punctuation. Double the backslash.

Severity: warning. Group: reliability. Platforms: SentinelOne.

**A regex backslash is dropped.** The string removes a single backslash before the regular expression sees it. The pattern then means something else, and the rule matches the wrong text or nothing.

### Reported

The string drops the backslash before `@`.

```s1ql
src.process.cmdline matches 'user\@example'
```

The regex receives `d+`, not `\d+`.

```s1ql
src.process.cmdline matches 'port \d+'
```

### Not reported

The doubled backslash reaches the regex.

```s1ql
src.process.cmdline matches 'port \\d+'
```

### How to fix

Double the backslash, or use a raw string `r'...'`.

### How it is found

Reported for a single backslash in the pattern of `matches` written in a normal string. It is an error, which `opentide validate` reports too, before a letter, a digit, a regex operator or at the end; before most other punctuation it is a warning. Not reported: `\\`, `\'`, `\"`, a backslash before `/` or `:`, and raw strings.

### When to ignore it

Never for an error. For a warning, only when you want the plain character and not the escaped one.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_regex_backslash = "off"
```

## s1ql_regex_dot

An unescaped dot between two word characters in the pattern of an S1QL `matches`, which matches any character.

Severity: warning. Group: noise. Platforms: SentinelOne.

**A dot matches any character.** In a regular expression `.` matches any character. `evil.com` also matches `evilxcom`, which can raise false alerts.

### Reported

The dot also matches other characters.

```s1ql
url.address matches 'evil.com'
```

### Not reported

The dot is escaped.

```s1ql
url.address matches 'evil\\.com'
```

### How to fix

Escape the dot as `\\.` in a normal string, or `\.` in a raw string. For plain text, use `contains`.

### How it is found

Reported when a pattern has a `.` without escape between two letters, digits or underscores. Not reported: a dot inside `[...]`, a dot next to `*` or `+`, an escaped dot, and a pattern that already has a dropped backslash.

### When to ignore it

When any character is meant at that place.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_regex_dot = "off"
```

## s1ql_subquery_leading_not

A SentinelOne correlation sub-query starts with `!`: the API accepts it and the rule misbehaves. Start with a positive term.

Severity: warning. Group: reliability. Platforms: SentinelOne.

**A sub-query starts with a negation.** SentinelOne accepts a correlation sub-query that starts with `!`, but the rule does not work as expected.

### Reported

The negation comes first.

```yaml
sentinel_one:
  status: PRODUCTION
  condition:
    correlation:
      match_in_order: false
      time_window: 1h
      sub_queries:
        - matches_required: 1
          query: |
            !(src.process.name = 'msiexec.exe') AND event.type = 'Process Creation'
        - matches_required: 1
          query: |
            event.type = 'File Creation'
```

### Not reported

A positive term comes first.

```yaml
sentinel_one:
  status: PRODUCTION
  condition:
    correlation:
      match_in_order: false
      time_window: 1h
      sub_queries:
        - matches_required: 1
          query: |
            event.type = 'Process Creation' AND !(src.process.name = 'msiexec.exe')
        - matches_required: 1
          query: |
            event.type = 'File Creation'
```

### How to fix

Put a positive term first and the negation after it.

### How it is found

Reported when a sub-query of a correlation rule starts with `!`. Not reported: `!` after another term, a sub-query that starts with `not`, and single-event queries.

### When to ignore it

Only when you have tested in your tenant that the rule fires as it should.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
s1ql_subquery_leading_not = "off"
```

## sigma_aggregation

A Sigma condition uses the Sigma 1 aggregation (`| count(field) by group > 5`) or `near`, which Sigma 2 removed: an error under the standard dialect; under HarfangLab's, an error for `count()`, which the tenant refuses, and a warning for the others, whose support is not documented.

Severity: warning. Group: portability. Platforms: HarfangLab.

**Old aggregation syntax.** Sigma 2 removed aggregations such as `| count()`. The platform may refuse the rule or not apply the threshold.

### Reported

The condition uses the old `min` aggregation.

```yaml
harfanglab:
  schema: platform::harfanglab::1.0
  status: PRODUCTION
  sigma:
    logsource:
      category: process_creation
      product: windows
    selections:
      - name: selection
        field: CommandLine
        value: -enc
        modifiers: [contains]
    condition: selection | min(ProcessId) > 5
```

### Not reported

The condition has no aggregation.

```yaml
harfanglab:
  schema: platform::harfanglab::1.0
  status: PRODUCTION
  sigma:
    logsource:
      category: process_creation
      product: windows
    selections:
      - name: selection
        field: CommandLine
        value: -enc
        modifiers: [contains]
    condition: selection
```

### How to fix

Remove the aggregation. To count events, write a correlation rule.

### How it is found

A condition has a `|` followed by an aggregation. `opentide lint` warns in HarfangLab's block for an aggregation other than `count`, because HarfangLab does not say if it supports it. `count` in that block, and any aggregation in a `.sigma` file, is an error that `opentide validate` reports.

### When to ignore it

Only the warning, when you have tested that your HarfangLab tenant applies the aggregation.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_aggregation = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_all_of_them

A Sigma condition says `all of them`, which the specification discourages: downstream users cannot filter unwanted matches; use `all of <pattern>`.

Severity: info. Group: hygiene. Platforms: HarfangLab.

**all of them blocks later filters.** A filter that someone adds later becomes one more thing that must match. The rule then does the opposite of what they meant.

### Reported

`them` takes every identifier.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection_image:
    Image|endswith: powershell.exe
  selection_args:
    CommandLine|contains: -enc
  condition: all of them
```

### Not reported

The pattern names the selections.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection_image:
    Image|endswith: powershell.exe
  selection_args:
    CommandLine|contains: -enc
  condition: all of selection_*
```

### How to fix

Name your selections with a common start and write `all of selection*`.

### How it is found

A condition says `all of them`. Not reported: `1 of them`, and `all of` with a name pattern.

### When to ignore it

Nobody adds filters to this rule from outside.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_all_of_them = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_attribute_type

A Sigma attribute has the wrong type or value: a `status`, `level` or correlation `type` outside its enumeration, an `id` that is not a UUID, a `date` or `modified` that is not YYYY-MM-DD, a `logsource` that is not a mapping, a `related` entry without its `id` or `type`, a `condition` that is null or not a string (a filter's cannot be a list), a field value that is an unquoted date, `.inf`, `.nan`, a number too large for a float or `!!binary` data, a `timespan` that is not `<n>[smhdMy]`, or, anywhere in the file, what YAML cannot load: a date the calendar does not have, or a tag it does not know or that does not fit its value.

Severity: warning. Group: hygiene. Platforms: HarfangLab.

**An attribute with the wrong form.** Sigma tools may refuse the rule or ignore the value.

### Reported

The date is written with slashes.

```sigma
date: 2026/1/5
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    Image|endswith: powershell.exe
  condition: selection
```

### Not reported

The date is written as YYYY-MM-DD.

```sigma
date: 2026-01-05
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    Image|endswith: powershell.exe
  condition: selection
```

### How to fix

Write the value in the form that the message names.

### How it is found

An attribute has a value in the wrong form. `opentide lint` warns about milder cases, such as a date with slashes, a very long `description`, or a tag with no namespace in HarfangLab's block. Most other cases are errors that `opentide validate` reports: an unknown `status` or `level`, an `id` that is not a UUID, a list where a text is needed.

### When to ignore it

A warning, when the tools you use accept the value.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_attribute_type = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_invalid_regex

A Sigma `re` value is not a regular expression that compiles (an error), or uses metacharacters the specification calls unsupported (a warning).

Severity: warning. Group: reliability. Platforms: HarfangLab.

**A regular expression that is not accepted.** A platform or a converter may refuse the rule, or read the expression in another way than you meant.

### Reported

The flag group is not in the Sigma list of constructs.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLine|re: '(?i)powershell'
  condition: selection
```

### Not reported

The `i` modifier does the same.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLine|re|i: 'powershell'
  condition: selection
```

### How to fix

Correct the expression. Use `.*` in place of `.*?`, and the `i`, `m` and `s` modifiers in place of a flag group.

### How it is found

A value with the `re` modifier does not follow the accepted syntax. `opentide lint` warns, in a `.sigma` file, about a lazy quantifier such as `.*?` and a flag group such as `(?i)`. An expression that cannot be read at all is an error that `opentide validate` reports: a `.sigma` file follows RE2 syntax, HarfangLab's block the syntax of Rust's `regex`.

### When to ignore it

A warning is safe to allow when the tools that read your `.sigma` file accept the expression. An error must be fixed.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_invalid_regex = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_missing_attribute

A required key of a Sigma rule, correlation rule or filter is missing: `title`, `logsource` (with a `category`, a `product` or a `service`), `detection` and its `condition`, or the correlation and filter keys the specification marks mandatory.

Severity: warning. Group: hygiene. Platforms: HarfangLab.

**A required attribute is missing.** The rule does not say something that Sigma requires. Tools may refuse it, or count events in another way than you meant.

### Reported

The correlation has no `group-by`.

```sigma
title: Many encoded commands
correlation:
  type: event_count
  rules:
    - encoded_powershell
  timespan: 5m
  condition:
    gte: 10
```

### Not reported

The events are counted for each computer.

```sigma
title: Many encoded commands
correlation:
  type: event_count
  rules:
    - encoded_powershell
  group-by:
    - ComputerName
  timespan: 5m
  condition:
    gte: 10
```

### How to fix

Add the key that the message names.

### How it is found

`opentide lint` warns about a correlation rule without `group-by`. Other missing keys are errors that `opentide validate` reports: a rule with no `title`, `logsource` or `detection`, a `logsource` with no `category`, `product` or `service`, or a correlation rule with no `type`, `rules` or `timespan`.

### When to ignore it

Only the warning about `group-by`, when you mean to count all events together.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_missing_attribute = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_modifier_combination

A Sigma field's modifiers do not combine or do not suit the value: `i`, `m` or `s` without `re`, `utf16*` or `wide` without `base64` or `base64offset`, `all` on a single value, `exists` with a non-boolean, a numeric modifier on a non-number, a text modifier (`contains`, `cidr`, `base64`) on a number, a boolean or null, two value-type modifiers that conflict, or HarfangLab's `version` alone (an error the tenant refuses), beside a modifier other than `lt`/`lte`/`gt`/`gte`, or on a value that is not a quoted version (`'3.10'`).

Severity: warning. Group: reliability. Platforms: HarfangLab.

**Modifiers that do not work together.** The rule is refused or matches something else than you meant. Some combinations can never match.

### Reported

`all` needs two or more values.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLine|contains|all: -enc
  condition: selection
```

### Not reported

Two values are joined by `all`.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLine|contains|all:
      - -enc
      - -nop
  condition: selection
```

### How to fix

Follow the message: change the order of the modifiers, remove one, or correct the value.

### How it is found

The modifiers of one field conflict with each other or with its values, in a `.sigma` file or HarfangLab's block. `opentide lint` warns about milder cases, such as `all` with one value or `wide` with no `base64` after it. Cases such as `re` not written first, two comparisons or a value of the wrong type are errors that `opentide validate` reports.

### When to ignore it

A warning such as `all` with one value changes nothing in what matches. Errors must be fixed.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_modifier_combination = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_unknown_attribute

A Sigma rule has a top-level key the specification does not define (custom attributes are allowed).

Severity: info. Group: hygiene. Platforms: HarfangLab.

**A key that Sigma does not define.** A misspelled key is ignored, so what you wrote there is lost.

### Reported

`descripton` misses a letter.

```sigma
descripton: Looks for encoded commands
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLine|contains: -enc
  condition: selection
```

### Not reported

The key is spelled correctly.

```sigma
description: Looks for encoded commands
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLine|contains: -enc
  condition: selection
```

### How to fix

Correct the spelling. The message suggests a key when one is close.

### How it is found

A top-level key is not one the Sigma specification defines. Custom keys are allowed, so the finding is for information.

### When to ignore it

The key is your own and you added it on purpose.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_unknown_attribute = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_unknown_field

A Sigma field is not among the fields of its log source (under HarfangLab's catalogue: an error for one its tenant refuses, such as a field of another category, and a warning for a name not known to have been tried; a hint under the standard taxonomy, only where it lists that log source's fields).

Severity: warning, or info when the rule is in the standard Sigma dialect. Group: reliability. Platforms: HarfangLab.

**A field the log source does not have.** A field that the events do not carry never matches, so the rule can miss everything.

### Reported

`CommandLin` misses its last letter.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLin|contains: -enc
  condition: selection
```

### Not reported

The field name is complete.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    CommandLine|contains: -enc
  condition: selection
```

### How to fix

Use a field of the log source. The message suggests one when it is close.

### How it is found

A field name is not in the list for the rule's log source. Not reported: log sources with no field list. In a `.sigma` file the list is the SigmaHQ taxonomy and the finding is for information. In HarfangLab's block it is a warning, or an error when the tenant is known to refuse the field, and `opentide validate` reports the error.

### When to ignore it

Your pipeline adds this field to the events.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_unknown_field = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_unknown_logsource

A Sigma log source's product, category or service is outside the dialect's catalogue (under HarfangLab's, which also needs a `product`, and a `category` or a listed `service`: an error where its tenant refuses the log source, and a warning where that is not known; a hint under the standard taxonomy).

Severity: warning, or info when the rule is in the standard Sigma dialect. Group: reliability. Platforms: HarfangLab.

**A log source that is not known.** No data is read for a misspelled log source, so the rule never fires.

### Reported

`proces_creation` misses a letter.

```sigma
title: Encoded PowerShell
logsource:
  category: proces_creation
  product: windows
detection:
  selection:
    Image|endswith: powershell.exe
  condition: selection
```

### Not reported

The category is in the taxonomy.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    Image|endswith: powershell.exe
  condition: selection
```

### How to fix

Use a listed name. The message suggests one when it is close.

### How it is found

The `product`, `category` or `service` is not in the list for the dialect. In a `.sigma` file the list is the SigmaHQ taxonomy, private names are allowed and the finding is for information. In HarfangLab's block the list is HarfangLab's: the finding is a warning or an error, and `opentide validate` reports the error. A missing `product` there is a warning. A missing `category` and `service` for a known product is an error.

### When to ignore it

In a `.sigma` file, when your own pipeline maps a private name. Not for a HarfangLab error.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_unknown_logsource = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## sigma_unused_identifier

A Sigma search identifier is defined but no condition reaches it: not named, not covered by `them` or a pattern, and not prefixed with an underscore.

Severity: warning. Group: hygiene. Platforms: HarfangLab.

**A selection that no condition uses.** The selection has no effect. A filter you wrote to remove false positives may not be applied.

### Reported

`filter_admin` is never used.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    Image|endswith: powershell.exe
  filter_admin:
    User: admin
  condition: selection
```

### Not reported

The condition applies the filter.

```sigma
title: Encoded PowerShell
logsource:
  category: process_creation
  product: windows
detection:
  selection:
    Image|endswith: powershell.exe
  filter_admin:
    User: admin
  condition: selection and not filter_admin
```

### How to fix

Add the identifier to the condition, or delete it.

### How it is found

A search identifier under `detection` is not named by any condition, directly or by a pattern. Not reported: identifiers that start with `_`.

### When to ignore it

You keep it for later on purpose. A name that starts with `_` says so.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sigma_unused_identifier = "off"
```

### Sources

- [https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html](https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html)

## spl_datamodel_value

The value is not one the CIM data model lists for the field (a hint: add-ons emit others).

Severity: info. Group: reliability. Platforms: Splunk Enterprise Security.

**The value is not one CIM lists.** The comparison may match nothing, for example when the value is misspelt.

### Reported

`sucess` is a misspelling of `success`.

```spl
| tstats count from datamodel=Authentication where Authentication.action=sucess by Authentication.user
```

### Not reported

The value is one that CIM lists.

```spl
| tstats count from datamodel=Authentication where Authentication.action=success by Authentication.user
```

### How to fix

Use the listed value, such as `success`, `failure`, `pending` or `error`.

### How it is found

A CIM field is compared with a value that is one edit or so from a listed one (`sucess`). For `action` of Authentication, Network_Traffic, Filesystem and Registry, and `severity` of Alerts and Intrusion_Detection, any unlisted value is reported. Not reported: case differences, wildcards, `IN` lists, macros and fields with no listed values.

### When to ignore it

Your add-on writes this value. CIM values are recommendations, and you have checked your data.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_datamodel_value = "off"
```

## spl_dataset_not_declared

A known Splunk dataset is not declared in visibility.toml.

Severity: warning. Group: reliability. Platforms: Splunk Enterprise Security.

**The sourcetype is not declared.** A sourcetype that no log source names may be misspelt or not collected, and then the rule never fires. Your visibility records also miss what the rule reads.

### Reported

The search reads a sourcetype that no log source names.

```spl
``` declared: WinEventLog:Security ```
index=wineventlog sourcetype=XmlWinEventLog:Security EventCode=4688
```

## Not reported

The sourcetype is declared.

```spl
``` declared: WinEventLog:Security ```
index=wineventlog sourcetype=WinEventLog:Security EventCode=4688
```

### How to fix

Correct the sourcetype, or add a `splunk` log source whose `name` is the sourcetype or a pattern that covers it.

### How it is found

A search reads a `sourcetype` that no `splunk` log source in `visibility.toml` names. Only the first search of the query or of a subsearch, and the `where` of `tstats`, are checked. Names match regardless of case, and `*` matches any characters. Not reported: a workspace with no `splunk` log source, an excluded sourcetype (`NOT` or `!=`), a later `| search`, `index`, `source` and macros. `opentide lint` reports a sourcetype once, with every rule that reads it; the editor shows it in each rule.

### When to ignore it

You are trying a new data source and will declare it before the rule goes to production.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_dataset_not_declared = "off"
```

## spl_empty_command

A command with no arguments: Splunk runs it, but it does nothing, returns no results, or fails at run time.

Severity: warning. Group: reliability. Platforms: Splunk Enterprise Security.

**A command has no arguments.** The command does nothing or returns nothing, so the rule does not do what it reads like. A condition may be missing.

### Reported

The `where` has no condition, so it filters nothing.

```spl
index=main action=failure | where | stats count by user
```

### Not reported

The `where` has its condition.

```spl
index=main action=failure | stats count by user | where count > 5
```

### How to fix

Add the missing arguments, or remove the command.

### How it is found

`where`, `search`, `fields`, `lookup`, `eventstats`, `streamstats` or `sistats` has no arguments. `stats` and `inputlookup` without arguments are errors that `opentide validate` reports. Not reported: a part of the query with a syntax error.

### When to ignore it

Never. Remove the command, because it does nothing.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_empty_command = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/SearchReference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference)

## spl_empty_stage

A trailing | with no command; Splunk ignores it.

Severity: warning. Group: hygiene. Platforms: Splunk Enterprise Security.

**The query ends with a pipe.** Splunk ignores the last `|`, but a command may be missing, such as a threshold.

### Reported

Nothing follows the last pipe.

```spl
index=main action=failure | stats count by user |
```

### Not reported

The query ends with its last command.

```spl
index=main action=failure | stats count by user | where count > 5
```

### How to fix

Remove the `|`, or add the missing command.

### How it is found

The last thing in the query is a `|` with no command after it. Not reported: a query with a syntax error.

### When to ignore it

Never. Remove the `|`, which changes nothing.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_empty_stage = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/SearchReference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference)

## spl_leading_not

SPL: a base search starts with NOT.

Severity: warning. Group: performance. Platforms: Splunk Enterprise Security.

**The search starts with NOT.** Splunk reads the events and then throws away the ones that match. The search is slow, and a slow rule can time out or be skipped.

### Reported

Nothing narrows the read before the exclusion.

```spl
NOT user=system EventCode=4625
```

### Not reported

The index and sourcetype narrow the read first.

```spl
index=wineventlog sourcetype=WinEventLog:Security EventCode=4625 NOT user=system
```

### How to fix

Start with terms that narrow the read, such as `index` and `sourcetype`, and put `NOT` after them.

### How it is found

The first term of a base search is `NOT`, at the start of the query or of a subsearch. A leading `search` and opening parentheses are skipped. Not reported: a `NOT` after another term, `NOT` in `where`, and `NOT` in a later `| search`.

### When to ignore it

The data the search reads is very small.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_leading_not = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/Search/Booleanexpressions](https://docs.splunk.com/Documentation/Splunk/latest/Search/Booleanexpressions)

## spl_search_operator

A search clause compares with an operator search does not have (`==`, `<>`, `=>`, `=<`, `!~`): Splunk accepts it but the comparison never matches, or `=~`, which compares with a value that starts with `~`.

Severity: warning. Group: reliability. Platforms: Splunk Enterprise Security.

**The comparison never matches.** Splunk accepts the search but reads the operator as separate words, so the rule never fires.

### Reported

`=~` looks like a regex match but searches the value `~powershell.*`.

```spl
index=main process=~powershell.*
```

### Not reported

`match()` applies the regular expression.

```spl
index=main process=* | where match(process, "powershell.*")
```

### How to fix

Use `=`, `!=`, `<=` or `>=`. For a regular expression, use `match()` in a `where` command.

### How it is found

A search clause uses `==`, `<>`, `=>`, `=<`, `!~` or `=~`. This covers the first search, `| search`, and the `where` of `tstats` and `inputlookup`. All but `=~` are errors that `opentide validate` reports. `=~` is a warning, because a value can start with `~`. Not reported: `where` and `eval`, quoted values and comments.

### When to ignore it

For `=~` only, when the value really starts with `~`. Quote the value to make that clear.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_search_operator = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Search](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Search)

## spl_subsearch_truncation

SPL: a subsearch is cut at its result or time limit without a word.

Severity: warning. Group: evasion. Platforms: Splunk Enterprise Security.

**Results may be cut without an error.** The rule can miss events, because Splunk drops what is over the limit without an error. It happens when the data is large, such as during an attack.

### Reported

Sign-ins past the subsearch limit are dropped from the join.

```spl
index=auth action=failure | stats count by user | join user [ search index=auth action=success | fields user, src ]
```

### Not reported

One search reads both kinds of event and `stats` groups them.

```spl
index=auth (action=failure OR action=success) | stats count(eval(action="failure")) as failures count(eval(action="success")) as successes by user
```

### How to fix

Read both sets of events in one search with `OR`, and group them with `stats`.

### How it is found

The query uses `join` or `append`, whose subsearch stops at 50,000 events or 60 seconds. It also uses this code for `transaction`, which drops events when too many groups are open (`maxopentxn`). Not reported: `appendcols` and a subsearch in a plain search filter.

### When to ignore it

The subsearch or the number of open groups is small and cannot reach the limit, such as a short list of hosts.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_subsearch_truncation = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/Search/Aboutsubsearches](https://docs.splunk.com/Documentation/Splunk/latest/Search/Aboutsubsearches)
- [https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Transaction](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Transaction)

## spl_unknown_command

The SPL command is not in the Splunk Search Reference or a catalogued app such as MLTK: a warning, since an app on the search head can add commands, or an error when the name is one edit from a known command or a subsearch starts with search terms.

Severity: warning. Group: reliability. Platforms: Splunk Enterprise Security.

**The command is not a known one.** Splunk refuses a search with a command it does not have, so the rule does not run.

### Reported

No known command has this name.

```spl
index=main sourcetype=misp | mispsearch value=evil.example | table value
```

### Not reported

Every command is a known one.

```spl
index=main sourcetype=misp | search value=evil.example | table value
```

### How to fix

Correct the spelling. Start a subsearch that searches events with `search`.

### How it is found

A command is not in the Splunk Search Reference or a known app such as MLTK. This is a warning, because an app on your search head can add commands. It is an error that `opentide validate` reports when the name is one edit from a known command, or when a subsearch starts with search terms (`[ index=main ]`).

### When to ignore it

An app on your search head provides the command. Then lower this code to `info` in `lint.toml`.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_unknown_command = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/SearchReference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference)

## spl_unknown_datamodel_field

The field is not in the CIM data model the search reads.

Severity: warning. Group: reliability. Platforms: Splunk Enterprise Security.

**The field name looks misspelt.** A field that the data model does not have matches nothing, so the rule misses what it should find.

### Reported

`process_nam` is one letter from `process_name`.

```spl
tag=process tag=report process_nam=cmd.exe
```

### Not reported

The field name is the one CIM has.

```spl
tag=process tag=report process_name=cmd.exe
```

### How to fix

Use the suggested field name.

### How it is found

A name is very close to a field of the CIM dataset the search reads. With a `tag=` search on raw events it is a warning, for names of six characters or more. In `Dataset.field` form, or in a data model name, it is an error that `opentide validate` reports. Not reported: names far from every CIM field, and columns declared in `visibility.toml`.

### When to ignore it

Your events really have a field of this name. Declare it in the `columns` of a `splunk` log source.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_unknown_datamodel_field = "off"
```

## spl_unknown_function

A function Splunk's eval and where do not have.

Severity: warning. Group: reliability. Platforms: Splunk Enterprise Security.

**The function is not a known one.** Splunk refuses a search with a function it does not have, so the rule does not run.

### Reported

`eval` has no function of this name.

```spl
index=main | eval name=basename(process) | table name
```

### Not reported

`replace` is a function of `eval`.

```spl
index=main | eval name=replace(process, "^.*/", "") | table name
```

### How to fix

Correct the name. Compute an aggregate with `stats` or `eventstats` first.

### How it is found

An `eval` or `where` calls a function that is not known. This is a warning, because a newer Splunk may have it. It is an error that `opentide validate` reports for a near miss of a known name, for a `stats` aggregate used in `eval` or `where`, and for `not(` written without a space.

### When to ignore it

Your Splunk version has the function and you have run the search there.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_unknown_function = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/SearchReference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference)

## spl_wildcard

SPL: a wildcard in a base search that nothing else narrows.

Severity: warning. Group: performance. Platforms: Splunk Enterprise Security.

**A wildcard makes Splunk read everything.** Splunk cannot use its index for a term with `*` at the start or in the middle. The search reads far more events than it needs and can time out.

### Reported

Nothing narrows the read, and the wildcard is at the start.

```spl
CommandLine="*mimikatz*"
```

### Not reported

The index and sourcetype narrow the read.

```spl
index=sysmon sourcetype=XmlWinEventLog CommandLine="*mimikatz*"
```

### How to fix

Name the `index` and `sourcetype` in the base search, or use a wildcard only at the end of a term.

### How it is found

A base search has a bare `*`, or a term with `*` at the start or in the middle. Not reported: `*` only at the end (`fail*`), `field=*`, and a search that also names `index`, `sourcetype`, `source`, `host`, `TERM()`, `PREFIX()` or a macro (`index=*` does not count). Later stages such as `| search` are not checked.

### When to ignore it

The events the search reads are few, so a full read is cheap.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
spl_wildcard = "off"
```

### Sources

- [https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Search](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Search)

## splunk_frequency_uneven

Splunk: the runs are not the frequency apart.

Severity: warning. Group: noise. Platforms: Splunk Enterprise Security.

**The runs are not evenly spaced.** Some runs come sooner or later than the frequency says. With a lookback equal to the frequency, events are then searched twice or not at all.

### Reported

`45m` runs at minute 0 and 45, so the gaps are 45 and 15 minutes.

```yaml
splunk:
  query: index=main action=failure
  scheduling:
    schedule:
      frequency: 45m
    timerange:
      lookback: 45m
```

### Not reported

`30m` divides the hour.

```yaml
splunk:
  query: index=main action=failure
  scheduling:
    schedule:
      frequency: 30m
    timerange:
      lookback: 30m
```

### How to fix

Use a frequency that divides its hour or day, such as `15m`, `30m` or `6h`, or write a `cron` schedule.

### How it is found

A `frequency` does not divide its hour or day, such as `45m` or `5h`, or is more than one day. Splunk starts the count again with each hour, day or month. Not reported: a block with `cron`, a `cron_schedule` in `advanced`, and a `Real Time` rule.

### When to ignore it

The `lookback` is long enough to cover the longest gap, and repeated alerts are suppressed.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
splunk_frequency_uneven = "off"
```

## splunk_real_time_bounds

Splunk: a real-time rule with an ordinary time never runs.

Severity: warning. Group: reliability. Platforms: Splunk Enterprise Security.

**The real-time rule never runs.** The rule is saved but never raises an alert, and nothing tells you.

### Reported

An ordinary start time on a real-time rule.

```yaml
splunk:
  query: index=main action=failure
  scheduling:
    type: Real Time
    timerange:
      earliest: -15m
```

### Not reported

`lookback` gives the window to watch.

```yaml
splunk:
  query: index=main action=failure
  scheduling:
    type: Real Time
    timerange:
      lookback: 15m
```

### How to fix

Remove `earliest` and `latest` and set `lookback` for the window to watch. Or remove `type` and set a `schedule`.

### How it is found

A rule with `scheduling.type: Real Time` has an `earliest` or `latest` time that does not start with `rt`. Not reported: a block whose `advanced` table sets `is_scheduled`, `dispatch.earliest_time` or `dispatch.latest_time`.

### When to ignore it

Never. The rule does not run.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
splunk_real_time_bounds = "off"
```

## sysdig_list_self_reference

A block list names itself: Falco keeps the name as a literal item, which on Sysdig resolves against a tenant list of that name, not this one.

Severity: warning. Group: reliability. Platforms: Sysdig Secure.

**A list that names itself.** The list's own name stays in the condition as a plain value. On Sysdig it can match a tenant list of the same name, or just that word.

### Reported

`shells` lists itself.

```yaml
sysdig:
  status: PRODUCTION
  condition: spawned_process and proc.name in (shells)
  lists:
    - name: shells
      items: [bash, zsh, shells]
```

### Not reported

The list holds only values.

```yaml
sysdig:
  status: PRODUCTION
  condition: spawned_process and proc.name in (shells)
  lists:
    - name: shells
      items: [bash, zsh]
```

### How to fix

Remove the item, or name the list you meant.

### How it is found

An item of a block list is the name of that same list. Falco does not expand it. A list that names another list of the block is not reported.

### When to ignore it

You want Sysdig to add the tenant's list of the same name, and that list exists.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
sysdig_list_self_reference = "off"
```

## technique_not_enterprise

Elastic: the technique is not in the Enterprise matrix, so deploy skips it.

Severity: warning. Group: portability. Platforms: Elastic Security.

**Technique is not sent to Elastic.** The deployed rule does not show this technique, so your ATT&CK coverage in Kibana is incomplete.

### Reported

T1398 is a Mobile technique.

```yaml
techniques:
  - T1398
configurations:
  elastic:
    status: PRODUCTION
    type: query
    language: kuery
    query: |
      process.name: "mimikatz.exe"
```

### Not reported

T1003 is an Enterprise technique.

```yaml
techniques:
  - T1003
configurations:
  elastic:
    status: PRODUCTION
    type: query
    language: kuery
    query: |
      process.name: "mimikatz.exe"
```

### How to fix

Use the matching Enterprise technique, if there is one.

### How it is found

Reported when a technique of the rule, or one it gets through `detection_model`, belongs to the Mobile or Industrial (ICS) matrix. Elastic deploy sends only Enterprise techniques.

### When to ignore it

The rule is really about a mobile or industrial system. The technique stays correct in your repository.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
technique_not_enterprise = "off"
```

## technique_removed

The rule names an ATT&CK technique that has been removed.

Severity: advisory. Group: hygiene. Platforms: all.

**The technique no longer exists.** ATT&CK removes and replaces techniques. An object that names an old one drops off a coverage map of the current version.

### Reported

ATT&CK replaced it with T1685.

```yaml
techniques:
  - T1562.001
```

### Not reported

The current technique.

```yaml
techniques:
  - T1685
```

### How to fix

Name the replacement, which the message gives. `opentide lint --fix` writes it when ATT&CK gives exactly one, and the editor has a quick fix. If the object already names the replacement, delete the old technique. `T0807` and `T0853` have no replacement: name the technique that describes the behaviour now, or delete them.

### How it is found

Reads the object's own techniques: `techniques` of a rule, `threat.mitre_attack` and `objective.mitre_attack`. Not reported: a platform's own field, such as `configurations.sentinel.alert.techniques`, which follows the version that platform is on. `opentide validate` accepts the id, because an object may name a technique of an older version.

### When to ignore it

Your coverage map is pinned to an older ATT&CK version.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
technique_removed = "off"
```

### Measured on public rules

- Azure/Azure-Sentinel: 134 findings in 2214 rules. A lookup, on the rules that name a technique.
- splunk/security_content: 157 findings in 2238 rules. A lookup. 75 of them name T1562.001.

## threshold_lookback

Elastic: a threshold rule's windows overlap, so alerts repeat.

Severity: warning. Group: noise. Platforms: Elastic Security.

**Threshold counts the same events twice.** Runs overlap by more than one interval, so the same events are counted again. You get repeated alerts for one burst.

### Reported

The look-back is twice the interval.

```yaml
elastic:
  status: PRODUCTION
  type: threshold
  scheduling:
    interval: 5m
    lookback: 10m
  threshold:
    field: source.ip
    value: 20
  query: |
    event.outcome: "failure"
```

### Not reported

A small overlap for late events.

```yaml
elastic:
  status: PRODUCTION
  type: threshold
  scheduling:
    interval: 5m
    lookback: 1m
  threshold:
    field: source.ip
    value: 20
  query: |
    event.outcome: "failure"
```

### How to fix

Make `lookback` no longer than `interval`.

### How it is found

Reported for a `threshold` rule whose `scheduling.lookback` is longer than its `interval`. Elastic does not remove duplicate threshold alerts across overlapping runs. Other rule types are not reported.

### When to ignore it

Repeated alerts are wanted, or an alert suppression removes them.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
threshold_lookback = "off"
```

## yaml_parse

The file does not parse.

Severity: error. Group: hygiene. Platforms: all.

**The file is not valid YAML.** The object cannot be loaded. It is not indexed, checked or deployed.

### Reported

The list is never closed.

```yaml
tags: [windows
```

### Not reported

The list is closed.

```yaml
tags: [windows]
```

### How to fix

Correct the file at the line and column that the message gives. Look for an unclosed bracket or quote, a tab used to indent, or wrong indentation.

### How it is found

An object file has a YAML syntax error, repeats a key, is not UTF-8, or does not hold one mapping of keys at the top. `opentide validate` reports it too, as an error.

### When to ignore it

Never. Nothing else can check a file that does not load.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yaml_parse = "off"
```

## yara_engine_version

This YARA uses a feature newer than the YARA engine the platform's oldest agents run: those agents do not load the rule.

Severity: warning. Group: portability. Platforms: HarfangLab.

**A feature too new for some agents.** Agents with an older YARA engine do not load the rule, so those endpoints are not protected.

### Reported

`elf.telfhash` is newer than YARA 4.2.

```yara
import "elf"
rule Elf_Telfhash {
  meta:
    context = "file"
  condition:
    elf.telfhash() == "t1abc"
}
```

### Not reported

The section count is in every supported engine.

```yara
import "elf"
rule Elf_Sections {
  meta:
    context = "file"
  condition:
    elf.number_of_sections > 3
}
```

### How to fix

Write the condition with features of YARA 4.2.

### How it is found

The rule uses a feature that YARA added after 4.2, the oldest engine of HarfangLab's agents. Examples are `~` in a hex string, `of ... at`, the `string` module and `elf.telfhash`. The message names the agents that do not load it. `opentide validate` does not fail on it.

### When to ignore it

Every agent meant to run the rule has a new enough engine. Agent 3.7 or later runs YARA 4.5.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yara_engine_version = "off"
```

## yara_entrypoint_deprecated

entrypoint is deprecated in libyara and refused by YARA-X (yara_undefined_identifier); use pe.entry_point or elf.entry_point.

Severity: warning. Group: portability. Platforms: HarfangLab, Bitdefender GravityZone.

**The old entrypoint keyword.** Newer YARA engines do not accept `entrypoint`, so the rule stops loading.

### Reported

The old keyword is used.

```yara
rule Packed_Entry {
  meta:
    context = "file"
  strings:
    $a = { 60 BE ?? ?? ?? ?? 8D BE }
  condition:
    $a at entrypoint
}
```

### Not reported

The `pe` module gives the entry point.

```yara
import "pe"
rule Packed_Entry {
  meta:
    context = "file"
  strings:
    $a = { 60 BE ?? ?? ?? ?? 8D BE }
  condition:
    $a at pe.entry_point
}
```

### How to fix

Use `pe.entry_point` or `elf.entry_point` and import that module.

### How it is found

The condition uses the `entrypoint` keyword. It also comes with an error, because opentide does not support the keyword, and `opentide validate` fails on it.

### When to ignore it

Never. Use the module value.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yara_entrypoint_deprecated = "off"
```

### Sources

- [https://virustotal.github.io/yara-x/](https://virustotal.github.io/yara-x/)

## yara_meta_missing

A non-private YARA rule lacks a meta key the platform profile recommends.

Severity: warning. Group: hygiene. Platforms: HarfangLab.

**No scan context.** The agent receives the rule without being told where to scan, so it may not scan where you expect.

### Reported

The rule has no meta section.

```yara
rule Cmd_String {
  strings:
    $a = "cmd.exe /c whoami" ascii
  condition:
    $a
}
```

### Not reported

The rule says to scan files.

```yara
rule Cmd_String {
  meta:
    context = "file"
  strings:
    $a = "cmd.exe /c whoami" ascii
  condition:
    $a
}
```

### How to fix

Add `context` to the `meta` section, such as `file`, `memory` or `file,memory`.

### How it is found

A rule that is not `private` has no `context` in its `meta` section. In the decomposed form, an empty `meta.context` list is the same case.

### When to ignore it

You have checked that the agent's default is what you want.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yara_meta_missing = "off"
```

## yara_module_unconfirmed

The YARA module is known but not confirmed on the platform's agents.

Severity: warning. Group: portability. Platforms: HarfangLab, Bitdefender GravityZone.

**A module the agent may lack.** If the agent does not have the module, it cannot load the rule.

### Reported

The `console` module is not confirmed.

```yara
import "console"
rule Big_File {
  meta:
    context = "file"
  condition:
    filesize > 10MB and console.log("big file")
}
```

### Not reported

The `pe` module is confirmed.

```yara
import "pe"
rule Many_Sections {
  meta:
    context = "file"
  condition:
    pe.number_of_sections > 8
}
```

### How to fix

Write the condition without that module.

### How it is found

The rule imports a module that opentide knows but has not confirmed on the platform's agents. HarfangLab is confirmed for `pe`, `elf`, `math`, `hash`, `time`, `dotnet`, `string` and `macho`. Bitdefender is confirmed for `pe`, `elf`, `math`, `hash` and `time`.

### When to ignore it

You have deployed the rule and seen the agent load it.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yara_module_unconfirmed = "off"
```

### Sources

- [https://virustotal.github.io/yara-x/](https://virustotal.github.io/yara-x/)

## yara_slow_pattern

libyara warns that this YARA string or loop may slow scanning down.

Severity: warning. Group: performance. Platforms: HarfangLab, Bitdefender GravityZone.

**A string that scans slowly.** The scan of every file or process takes longer, which costs CPU on each endpoint.

### Reported

The regex has an unlimited repeat.

```yara
rule Download_Cradle {
  meta:
    context = "file"
  strings:
    $a = /powershell.*DownloadString/ ascii
  condition:
    $a
}
```

### Not reported

The repeat has an upper bound.

```yara
rule Download_Cradle {
  meta:
    context = "file"
  strings:
    $a = /powershell.{0,100}DownloadString/ ascii
  condition:
    $a
}
```

### How to fix

Make the string longer or more specific, and give a regex repeat an upper bound, such as `.{0,100}`.

### How it is found

A string has no distinctive run of 2 to 4 bytes that the engine can search for first, or a regular expression contains an unlimited `.*`, `.+` or `.{x,}`.

### When to ignore it

The rule runs rarely or on few files, and no better string exists.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yara_slow_pattern = "off"
```

### Sources

- [https://virustotal.github.io/yara-x/](https://virustotal.github.io/yara-x/)

## yara_suspicious_expression

A YARA condition is invariant, unsatisfiable or not boolean, or compares an integer with a boolean.

Severity: warning. Group: reliability. Platforms: HarfangLab, Bitdefender GravityZone.

**A condition that looks wrong.** Part of the condition is always true, always false, or not the test it looks like. The rule can then fire on everything or never.

### Reported

A number used as true or false is true for any non-zero value.

```yara
rule Encoded_PowerShell {
  meta:
    context = "file"
  strings:
    $a = "powershell -enc" ascii wide
  condition:
    $a and filesize
}
```

### Not reported

The size is compared with a limit.

```yara
rule Encoded_PowerShell {
  meta:
    context = "file"
  strings:
    $a = "powershell -enc" ascii wide
  condition:
    $a and filesize < 1MB
}
```

### How to fix

Write a real comparison, such as `#a > 3` or `filesize < 1MB`.

### How it is found

Examples are a number or a text used as true or false, a comparison whose result never changes, a request for more strings than the rule has, and `0 of` where `none of` is meant.

### When to ignore it

You have checked that the expression does what you want, for example in a test rule.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yara_suspicious_expression = "off"
```

### Sources

- [https://virustotal.github.io/yara-x/](https://virustotal.github.io/yara-x/)

## yaral_deprecated_field

The UDM field is deprecated.

Severity: warning. Group: portability. Platforms: Google Security Operations.

**A deprecated UDM field.** Google can stop filling a deprecated field, and the rule then stops matching.

### Reported

The `ahash` hash field is deprecated.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.process.file.ahash = "abc"
  condition:
    $e
}
```

### Not reported

`sha256` is a current field.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.process.file.sha256 = "abc"
  condition:
    $e
}
```

### How to fix

Use the field the message names.

### How it is found

The rule reads a field that the UDM field list marks as deprecated. The message gives Google's note, which often names the replacement.

### When to ignore it

Your data still fills only the old field, and you plan the change.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yaral_deprecated_field = "off"
```

### Sources

- [https://cloud.google.com/chronicle/docs/reference/udm-field-list](https://cloud.google.com/chronicle/docs/reference/udm-field-list)

## yaral_leading_wildcard_regex

The regular expression starts with `.*` without an anchor: RE2 matches anywhere already, and the prefix only costs time.

Severity: warning. Group: performance. Platforms: Google Security Operations.

**A regex that starts with .*.** The `.*` adds matching work and finds nothing more.

### Reported

The expression starts with `.*`.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.process.command_line = /.*mimikatz/ nocase
  condition:
    $e
}
```

### Not reported

The prefix is gone.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.process.command_line = /mimikatz/ nocase
  condition:
    $e
}
```

### How to fix

Remove the leading `.*`. The regex already matches anywhere in the value.

### How it is found

A regular expression starts with `.*`, with or without flags such as `(?i)`. One that starts with `^.*` is not reported.

### When to ignore it

Never. Removing it gives the same matches.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yaral_leading_wildcard_regex = "off"
```

### Sources

- [https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax)

## yaral_reference_list_deprecated

Reference lists are deprecated from May 2027 and migrate to data tables by July 2027: use a data table (`%table.column`).

Severity: warning. Group: portability. Platforms: Google Security Operations.

**A deprecated reference list.** Google deprecates reference lists from May 2027, so the rule will need a change.

### Reported

The test reads a reference list.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.hostname in %admin_hosts
  condition:
    $e
}
```

### Not reported

The test reads a data table column.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.hostname in %admin_hosts.host
  condition:
    $e
}
```

### How to fix

Move the values into a data table and read its column.

### How it is found

An `in` test reads a reference list, written `%name`. A data table column, written `%table.column`, is not reported.

### When to ignore it

You plan to move the list before May 2027.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yaral_reference_list_deprecated = "off"
```

### Sources

- [https://docs.cloud.google.com/chronicle/docs/investigation/data-tables](https://docs.cloud.google.com/chronicle/docs/investigation/data-tables)

## yaral_string_escape

A double-quoted string holds an escape Google does not document (only backslash, double quote, n, r and t); the tenant decides whether it compiles.

Severity: warning. Group: portability. Platforms: Google Security Operations.

**An escape YARA-L does not know.** The text may not hold what you meant, so a path or a pattern fails to match.

### Reported

`\W` is not an escape.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.process.file.full_path = "C:\Windows\cmd.exe"
  condition:
    $e
}
```

### Not reported

Each backslash is written twice.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.process.file.full_path = "C:\\Windows\\cmd.exe"
  condition:
    $e
}
```

### How to fix

Double the backslash, or write a regex between back quotes.

### How it is found

A double-quoted string has a backslash followed by something other than `\`, `"`, `n`, `r` or `t`.

### When to ignore it

Never. Writing the backslash twice says what you mean.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yaral_string_escape = "off"
```

### Sources

- [https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax)

## yaral_unfiltered_event

An event variable has no equality on `metadata.event_type`, `metadata.log_type` or `metadata.product_name`, so the rule scans every event.

Severity: warning. Group: performance. Platforms: Google Security Operations.

**An event without a type filter.** The rule reads every event of the tenant for that variable, which is slow and uses quota.

### Reported

Only the command line is tested.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.principal.process.command_line = /mimikatz/ nocase
  condition:
    $e
}
```

### Not reported

The event type limits the search.

```yaral
rule example {
  meta:
    author = "soc"
  events:
    $e.metadata.event_type = "PROCESS_LAUNCH"
    $e.principal.process.command_line = /mimikatz/ nocase
  condition:
    $e
}
```

### How to fix

Add an equality on the event type or log type of the events you want.

### How it is found

An event variable has no `=` or `in` test on `metadata.event_type`, `metadata.log_type`, `metadata.product_name` or, for entities, `metadata.entity_type`. Variables that read detections are not reported.

### When to ignore it

The rule must look at every kind of event.

### Change its level

In `.opentide/configurations/lint.toml`:

```toml
[codes]
yaral_unfiltered_event = "off"
```

### Sources

- [https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax)
