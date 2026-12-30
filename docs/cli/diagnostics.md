---
title: Diagnostic codes
description: What each opentide diagnostic code means, an example, and how to fix it.
---

<!-- Generated from src/opentide/data/diagnostics/ and the analysis engine's codes by
     `cargo xtask codegen`. Edit the pages there. -->

# Diagnostic codes

Every finding `opentide validate` and `opentide lint` report carries a stable `code`, and every command that fails sets a `failure.code` ([JSON output](./json-output.md#failure-codes)). `opentide explain <code>` prints the page for either; this reference collects them all. `opentide explain` with no code lists the codes.

| Code | Meaning |
|------|---------|
| [`analysis_engine`](#analysis_engine) | The analysis engine loads: the Rust module compiled into opentide (`opentide._native`) behind the `queries` checks of `opentide validate` and `opentide lint`, `opentide validate query` and `opentide lsp`. |
| [`api_key_literal`](#api_key_literal) | A `sharing.toml` block holds its API key as a literal. |
| [`api_key_unset`](#api_key_unset) | An enabled sharing target has no API key. |
| [`asset_unknown`](#asset_unknown) | A `visibility.toml` log source or detector names an asset that `[[assets]]` does not declare. |
| [`authentication_failed`](#authentication_failed) | A tenant refused the check itself, not a query: its credentials, or the account's rights on it. |
| [`backtest_duplicate_name`](#backtest_duplicate_name) | Two `[[overrides]]` entries, or two `[[exceptions]]` entries, of one `backtest.toml` have the same `name`. |
| [`backtest_empty_conditions`](#backtest_empty_conditions) | An `[[overrides]]` entry of `backtest.toml` has empty `conditions`, or an empty list in them, or sets no budget key. |
| [`backtest_exception_expired`](#backtest_exception_expired) | An `[[exceptions]]` entry's `expires` is before today (UTC): the exception no longer applies. |
| [`backtest_exception_incomplete`](#backtest_exception_incomplete) | An `[[exceptions]]` entry of `backtest.toml` has no `reason`, `owner` or `expires`, or sets no budget key. |
| [`backtest_exception_overlap`](#backtest_exception_overlap) | Two `[[exceptions]]` entries for one rule both list a tenant, or both list none. |
| [`backtest_exception_stale`](#backtest_exception_stale) | An `[[exceptions]]` entry names a rule the catalogue does not have, or a tenant the rule does not deploy to. |
| [`backtest_exception_too_long`](#backtest_exception_too_long) | An `[[exceptions]]` entry's `expires` is more than `max_exception_days` after today (UTC). |
| [`backtest_invalid_value`](#backtest_invalid_value) | A value of `backtest.toml`, or of a tenant's `[tenants.backtest]` table, that is of the wrong type, out of range, or a literal secret; or a `backtest.toml` that is not valid TOML. |
| [`backtest_missing_key`](#backtest_missing_key) | An `[[overrides]]` entry of `backtest.toml` has no `name` or no `conditions`, or an `[[exceptions]]` entry has no `name` or no `rule`. |
| [`backtest_peak_below_mean`](#backtest_peak_below_mean) | A budget of `backtest.toml`, resolved for some rule and tenant of the catalogue, has `daily_peak` below `daily_mean`. |
| [`backtest_unknown_key`](#backtest_unknown_key) | A key that `backtest.toml`, or a tenant's `[tenants.backtest]` table, does not take. |
| [`backtest_unknown_selector`](#backtest_unknown_selector) | A `[[overrides]]` entry's `conditions` names a platform, tenant, status or severity that does not exist. |
| [`binding_requires_1_1`](#binding_requires_1_1) | A signal binding (`reuse`) is written on an `objective::1.0` document, which only takes signal definitions. |
| [`bitdefender_action_scope`](#bitdefender_action_scope) | An automatic action is not allowed for the rule's kind or target. |
| [`bitdefender_actions_unsupported`](#bitdefender_actions_unsupported) | The block sets `actions`, and the tenant's subscription has no automatic actions. |
| [`bitdefender_contains_no_wildcard`](#bitdefender_contains_no_wildcard) | A `contains` criterion has neither `*` nor `?`, so GravityZone matches the value as written. |
| [`bitdefender_create_no_id`](#bitdefender_create_no_id) | A GravityZone create answered something other than a 24-hex rule id. |
| [`bitdefender_create_unconfirmed`](#bitdefender_create_unconfirmed) | A GravityZone create got no answer, and its retry found the name already taken. |
| [`bitdefender_criteria_combination`](#bitdefender_criteria_combination) | The criteria combine fields or values GravityZone does not allow together. |
| [`bitdefender_criterion_field`](#bitdefender_criterion_field) | A criterion's `field` does not belong to the block's `target`. |
| [`bitdefender_criterion_relation`](#bitdefender_criterion_relation) | A criterion uses a relation its field does not take. |
| [`bitdefender_criterion_shape`](#bitdefender_criterion_shape) | A criterion does not have `field` and exactly one of `is`, `contains` and `any`. |
| [`bitdefender_criterion_value`](#bitdefender_criterion_value) | A criterion's value is not one its field accepts. |
| [`bitdefender_incidents_api_unavailable`](#bitdefender_incidents_api_unavailable) | The tenant has no Incidents API, so it cannot take custom rules. |
| [`bitdefender_kind_changed`](#bitdefender_kind_changed) | An update was refused because the block's kind differs from the GravityZone rule's. |
| [`bitdefender_name_conflict`](#bitdefender_name_conflict) | GravityZone refused a create because a rule with the same name exists in the company. |
| [`bitdefender_name_duplicate`](#bitdefender_name_duplicate) | Two enabled Bitdefender blocks resolve to the same GravityZone rule name. |
| [`bitdefender_registry_full_hive`](#bitdefender_registry_full_hive) | A `Registry.Key` criterion starts with a full hive name, which GravityZone accepts and never matches. |
| [`bitdefender_request_failed`](#bitdefender_request_failed) | GravityZone refused a call for this rule with a JSON-RPC error. |
| [`bitdefender_rule_adopted`](#bitdefender_rule_adopted) | A GravityZone rule that carries the rule's opentide marker was found and adopted: its id is recorded. |
| [`bitdefender_rule_duplicated`](#bitdefender_rule_duplicated) | Several GravityZone rules carry the rule's opentide marker, so deploy cannot tell which one is the rule. |
| [`bitdefender_rule_kind`](#bitdefender_rule_kind) | A Bitdefender block sets both `detection` and `yara`, or neither. |
| [`bitdefender_rule_lookup_failed`](#bitdefender_rule_lookup_failed) | The tenant's GravityZone rules could not be listed to look the rule up by its opentide marker, so nothing was written. |
| [`bitdefender_rule_missing`](#bitdefender_rule_missing) | The recorded GravityZone rule a disable was sent to is gone, so its id was removed. |
| [`bitdefender_rule_recreated`](#bitdefender_rule_recreated) | The recorded GravityZone rule was gone, so it was created again. |
| [`bitdefender_severity`](#bitdefender_severity) | The block `severity` is not `Low`, `Medium` or `High`. |
| [`bitdefender_severity_collapsed`](#bitdefender_severity_collapsed) | `response.alert_severity` is `Critical` or `Informational`, which GravityZone sends as `High` or `Low`. |
| [`bitdefender_target`](#bitdefender_target) | The `detection.target` is not a GravityZone detection target. |
| [`bitdefender_target_unknown`](#bitdefender_target_unknown) | A `targets` alias is not in the tenant's `endpoint_tags` or `companies` table. |
| [`bitdefender_targets_shape`](#bitdefender_targets_shape) | `targets` sets both `endpoint_tags` and `companies`, or an empty list. |
| [`bitdefender_tenant_unauthorized`](#bitdefender_tenant_unauthorized) | GravityZone refused the tenant's API key, so no rule deploys to it. |
| [`bitdefender_tenant_unreachable`](#bitdefender_tenant_unreachable) | A call to the GravityZone tenant got no answer, so no further rule deploys to it. |
| [`bitdefender_yara_ascii`](#bitdefender_yara_ascii) | A Bitdefender YARA signature holds a character that is not ASCII. |
| [`bitdefender_yara_size`](#bitdefender_yara_size) | A Bitdefender YARA signature is longer than 30,000 characters. |
| [`carbon_black_report_collision`](#carbon_black_report_collision) | Two Carbon Black Cloud rules would deploy to one report: they have the same name and the same watchlist on a tenant both reach. |
| [`carbon_black_report_removed`](#carbon_black_report_removed) | A Carbon Black Cloud block still sets `report`, which was removed: each rule deploys as its own report, titled with its name. |
| [`carbon_black_tenant_watchlist_shared`](#carbon_black_tenant_watchlist_shared) | A Carbon Black Cloud block deploys to one watchlist on two tenants of one organization, so both would write one report. |
| [`cbc_unknown_field`](#cbc_unknown_field) | A field in a Carbon Black Cloud query is one or two letters away from a Carbon Black process search field, and is not that field. |
| [`chaining_relation_deprecated`](#chaining_relation_deprecated) | A threat's chaining relation is a spelling its schema revision still accepts and a later one removes: `preceeds`, a misspelling of `precedes`, on `threat::1.0`. |
| [`chaining_relation_unknown`](#chaining_relation_unknown) | A threat's chaining relation is not a relation of the `chaining_relations` contract its schema revision pins. |
| [`changed_diff`](#changed_diff) | `share push --changed` could not calculate which objects changed. |
| [`changed_on_pull_request`](#changed_on_pull_request) | `share push --changed` does not run on a pull request. |
| [`changed_outside_ci`](#changed_outside_ci) | `share push --changed` runs only in CI, where the diff it shares is known. |
| [`command_failed`](#command_failed) | The command failed for a reason no more specific code covers. |
| [`compile_empty_block`](#compile_empty_block) | A block the rule needs is present but empty, so the platform cannot read a value from it. |
| [`compile_failed`](#compile_failed) | The platform's compiler rejected the rule for a reason opentide cannot name more precisely. |
| [`compile_invalid_rule`](#compile_invalid_rule) | The rule does not load as a detection rule the platform can compile. |
| [`compile_invalid_value`](#compile_invalid_value) | A setting in the rule's platform block holds a value the platform cannot use. |
| [`compile_missing_field`](#compile_missing_field) | A rule's Sentinel block lacks a setting Sentinel needs to build the alert rule. |
| [`config_check_failed`](#config_check_failed) | opentide could not check this configuration file in the editor; the message says why. Its other findings are missing. |
| [`config_enum_unknown`](#config_enum_unknown) | A value is not one of those your deployment configuration declares. |
| [`config_parse`](#config_parse) | A configuration file could not be read as TOML. |
| [`configuration`](#configuration) | The workspace configuration files under `.opentide/configurations/` load. |
| [`cql_assignment_as`](#cql_assignment_as) | A CQL assignment names the output field and the function's as= parameter names it again. |
| [`cql_correlate_aggregate`](#cql_correlate_aggregate) | A Next-Gen SIEM correlation rule combines correlate() with another aggregate function, which CrowdStrike does not allow. |
| [`cql_correlate_placement`](#cql_correlate_placement) | CQL correlate() stands where its reference forbids: after an aggregate or a source function, inside another function's arguments, or with an aggregate in its queries. |
| [`cql_deprecated_function`](#cql_deprecated_function) | CrowdStrike's reference marks the CQL function deprecated. |
| [`cql_duplicate_parameter`](#cql_duplicate_parameter) | A CQL function parameter is given more than once. |
| [`cql_event_field_near_miss`](#cql_event_field_near_miss) | A CQL field is a near miss of a field seen with the Falcon event the query pins with #event_simpleName. |
| [`cql_event_function_after_aggregate`](#cql_event_function_after_aggregate) | A CQL eventSize(), eventInternals() or eventFieldCount() call comes after the first aggregate function, which LogScale refuses since 1.190. |
| [`cql_free_text_after_aggregate`](#cql_free_text_after_aggregate) | A CQL free-text filter comes after the first aggregate function, which LogScale refuses since 1.190. |
| [`cql_link_outside_correlate`](#cql_link_outside_correlate) | The CQL link operator &lt;=> appears outside the queries of correlate(), the only place it links fields. |
| [`cql_match_guard`](#cql_match_guard) | A CQL match guard is an aggregate function; a guard must be a filter. |
| [`cql_missing_parameter`](#cql_missing_parameter) | A CQL function call leaves out a required parameter. |
| [`cql_parameter_value`](#cql_parameter_value) | A literal CQL argument is not one of the parameter's allowed values, or is outside its bounds. |
| [`cql_parse_error`](#cql_parse_error) | The CrowdStrike Query Language (CQL) query does not parse. |
| [`cql_regex_flag`](#cql_regex_flag) | A CQL regex literal has a flag other than d, g, i, m or F. |
| [`cql_regex_group_under_or`](#cql_regex_group_under_or) | A CQL regex with named groups is an operand of or, where LogScale extracts none of its fields. |
| [`cql_removed_function`](#cql_removed_function) | The CQL function was removed from LogScale and Next-Gen SIEM no longer runs it. |
| [`cql_string_escape`](#cql_string_escape) | A CQL string has an escape LogScale does not translate; it keeps the backslash and the character. |
| [`cql_unknown_event`](#cql_unknown_event) | The #event_simpleName value is not a Falcon sensor event the engine knows. |
| [`cql_unknown_field`](#cql_unknown_field) | A CQL field is a near miss of an ECS field, in a query for third-party data parsed to the CrowdStrike Parsing Standard. |
| [`cql_unknown_function`](#cql_unknown_function) | No CQL function has this name; function names are matched without regard to case. |
| [`cql_unknown_parameter`](#cql_unknown_parameter) | The CQL function has no parameter with this name. |
| [`cql_unnamed_argument`](#cql_unnamed_argument) | A CQL function gets an argument without a name that it cannot take: a second one, or one when every parameter needs its name. |
| [`credential_unset`](#credential_unset) | A tenant's setup names an environment variable that is not set, so the command stopped before it called the tenant. |
| [`credentials`](#credentials) | Per configured tenant, whether every `$VARIABLE` its setup names is set. |
| [`crowdstrike_rule_adopted`](#crowdstrike_rule_adopted) | A CrowdStrike correlation rule that carries the rule's opentide marker was found and adopted: its id is recorded. |
| [`crowdstrike_rule_duplicated`](#crowdstrike_rule_duplicated) | Several CrowdStrike rules carry the rule's opentide marker, so deploy cannot tell which one is the rule. |
| [`crowdstrike_rule_lookup_failed`](#crowdstrike_rule_lookup_failed) | The tenant's CrowdStrike rules could not be looked up by the rule's opentide marker, so nothing was written. |
| [`crowdstrike_unsupported`](#crowdstrike_unsupported) | Retired in engine 0.12.0; CrowdStrike queries are now checked as CQL: see the `cql_*` codes. |
| [`cve_lookup_unavailable`](#cve_lookup_unavailable) | A threat lists CVE identifiers, but Vulnerability-Lookup could not be reached to check them. |
| [`datadog_calculated_field`](#datadog_calculated_field) | A Datadog calculated field is set on a rule with no `schedule`, has no `name` or `expression`, or shares its name with another. |
| [`datadog_calculated_field_in_rule`](#datadog_calculated_field_in_rule) | A detection rule's query names a calculated field (`#name`): real-time detection rules have none, so the clause never matches. |
| [`datadog_case_name`](#datadog_case_name) | A Datadog rule with more than one case leaves a case unnamed, or names two cases alike. |
| [`datadog_cidr`](#datadog_cidr) | A Datadog `CIDR()` call does not name an `@attribute` first, has no block, or has an argument that is not an IPv4 or IPv6 CIDR block. |
| [`datadog_cidr_as_value`](#datadog_cidr_as_value) | A detection rule's query writes a CIDR block as a value (`@ip:10.0.0.0/8`), which is compared as text and never matches an address: use `CIDR(@ip, 10.0.0.0/8)`. |
| [`datadog_comparison_without_colon`](#datadog_comparison_without_colon) | A Datadog comparison is written without its colon (`@port>400`): Datadog accepts it but never matches it; write `@port:>400`. |
| [`datadog_concurrent_modification`](#datadog_concurrent_modification) | The Datadog rule changed between deploy's read and its update. |
| [`datadog_condition`](#datadog_condition) | A case's condition does not parse, names an unknown query, does not suit the method or the window, or a query is in no condition. |
| [`datadog_condition_mixed`](#datadog_condition_mixed) | A condition mixes `&&` and `||` without parentheses, and Datadog does not document their precedence in a condition. |
| [`datadog_create_confirmed`](#datadog_create_confirmed) | A Datadog create went unconfirmed, and the org's rules held the rule it made: its id is recorded. |
| [`datadog_create_unconfirmed`](#datadog_create_unconfirmed) | A Datadog create got no answer, or a server error, and deploy could not find out whether it happened. |
| [`datadog_curly_quote`](#datadog_curly_quote) | A Datadog search holds a curly quote, which is not a quote: the words around it are searched as separate terms. |
| [`datadog_detached_operator`](#datadog_detached_operator) | A Datadog exclusion `-` is followed by a space. |
| [`datadog_detection_option`](#datadog_detection_option) | A `detection` key the method does not take, or a `new_value` setting Datadog refuses. |
| [`datadog_duration`](#datadog_duration) | A duration is not one of the values its key accepts. |
| [`datadog_duration_in_rule`](#datadog_duration_in_rule) | A detection rule's comparison carries a duration unit (`@duration:>1s`): a rule never matches it; write the number in the attribute's own unit. |
| [`datadog_full_text_in_rule`](#datadog_full_text_in_rule) | A detection rule's query searches every attribute with `*:term`, which Datadog refuses in a detection rule (`The syntax *: is not supported here`). |
| [`datadog_lowercase_operator`](#datadog_lowercase_operator) | A lower-case `and`, `or` or `not` stands between field clauses or in a value group, where Datadog reads it as a search term, not an operator. |
| [`datadog_measure`](#datadog_measure) | A query sets more than one measure, or a measure does not match the method. |
| [`datadog_message_template`](#datadog_message_template) | A Datadog signal `message` holds a tag that is a conditional or a helper by its form, which Datadog's notification pages do not list. |
| [`datadog_method_unsupported`](#datadog_method_unsupported) | `detection.method` is not a detection method of `platform::datadog::1.0`. |
| [`datadog_mixed_boolean`](#datadog_mixed_boolean) | A Datadog search puts OR beside an AND, written or implied, without parentheses: AND binds tighter, so the AND group is one operand of the OR. |
| [`datadog_notification_alias`](#datadog_notification_alias) | A case's `notify` names an alias the tenant does not define. |
| [`datadog_ocsf_attribute`](#datadog_ocsf_attribute) | An `@ocsf.*` attribute is not an attribute of the Open Cybersecurity Schema Framework: OCSF fixes its attribute names, so a misspelling never matches an event. |
| [`datadog_ocsf_value`](#datadog_ocsf_value) | A literal compared with an OCSF enum attribute (`@ocsf.class_uid`, `@ocsf.severity_id`, any `*_id`) is not one of the values OCSF defines for it, so it never matches an event. |
| [`datadog_or_free_text`](#datadog_or_free_text) | A bare word follows `OR` right after a field clause (`@a:x OR y`): it is searched as free text, not as a value of the field; write `@a:(x OR y)`. |
| [`datadog_parse_error`](#datadog_parse_error) | The Datadog search does not parse: an unbalanced bracket, a dangling operator, an empty group, a field with no value, two modifiers in a row, or an unclosed phrase. |
| [`datadog_pipelines_only`](#datadog_pipelines_only) | A Datadog search uses Observability Pipelines syntax (`_exists_:`, `_missing_:`, a quoted field name), which log search does not read the same way. |
| [`datadog_query_name`](#datadog_query_name) | A query name is not `[a-z][a-z0-9_]*`, or is a duplicate. |
| [`datadog_range`](#datadog_range) | A Datadog range is malformed (a missing bound, a lower-case `to`), has an open bound (`*`) in a Logs Search, or mixes an inclusive and an exclusive bound. |
| [`datadog_rate_limited`](#datadog_rate_limited) | Datadog's rate limit held after the waits a deploy allows. |
| [`datadog_regex`](#datadog_regex) | A Datadog search term holds `~` or `^`: the search syntax has no regular expression, fuzzy or boost operator. |
| [`datadog_request_failed`](#datadog_request_failed) | Datadog answered a rule's request with an error other than a refusal of the rule. |
| [`datadog_rule_adopted`](#datadog_rule_adopted) | A Datadog rule with no recorded id was found on the tenant by its `opentide_uuid` tag, and adopted: its id is recorded. |
| [`datadog_rule_default`](#datadog_rule_default) | The id a deployment state names is a Datadog default rule, which opentide never changes. |
| [`datadog_rule_duplicated`](#datadog_rule_duplicated) | More than one of the org's rules holds a rule's `opentide_uuid` tag: deploy cannot tell which one is the rule, and writes nothing. |
| [`datadog_rule_invalid`](#datadog_rule_invalid) | Datadog refused the rule: its validation, or a write, answered `400`. |
| [`datadog_rule_lookup_failed`](#datadog_rule_lookup_failed) | Listing the org's rules to find a Datadog rule by its `opentide_uuid` tag failed, so nothing was created. |
| [`datadog_rule_missing`](#datadog_rule_missing) | The rule a deployment state names no longer exists on the Datadog tenant. |
| [`datadog_rule_recreated`](#datadog_rule_recreated) | The rule a deployment state names was gone, and deploy created it again. |
| [`datadog_rule_reference`](#datadog_rule_reference) | A Datadog signals query's `rules` names no rule of the workspace with a `datadog` block, the rule itself, or a rule with no Datadog id on the tenant; or `rules` is on a query that is not `from: signals`. |
| [`datadog_schedule`](#datadog_schedule) | A Datadog schedule's `rrule` is not an RFC 5545 recurrence rule, its `timezone` is not an IANA time zone, or its `start` is not `YYYY-MM-DDThh:mm:ss`. |
| [`datadog_sequence`](#datadog_sequence) | A Datadog sequence has fewer than two or more than ten steps, a step named twice, a step condition over an unknown query, a query in no step, or a step after the first without `within`. |
| [`datadog_severity`](#datadog_severity) | A case severity is not one of Datadog's five statuses. |
| [`datadog_signal_group_by`](#datadog_signal_group_by) | A `signal.group_by` field is in no query's `group_by`. |
| [`datadog_site`](#datadog_site) | A tenant's `site` is not a Datadog site, and no `api_url` is set. |
| [`datadog_slash_regex`](#datadog_slash_regex) | A Datadog search value is written as a regular expression (`/ab+c/`): the search syntax has none, so it is searched as that literal text. |
| [`datadog_symbol_operator`](#datadog_symbol_operator) | `&&`, `||` or `!` stands as a Datadog search operator: Datadog reads them as AND, OR and NOT, but its docs list them as characters to escape; write AND, OR or NOT. |
| [`datadog_tag`](#datadog_tag) | A tag Datadog would refuse. |
| [`datadog_tenant_unauthorized`](#datadog_tenant_unauthorized) | Datadog refused the tenant's API or application key. |
| [`datadog_tenant_unreachable`](#datadog_tenant_unreachable) | The Datadog tenant did not answer. |
| [`datadog_third_party`](#datadog_third_party) | A Datadog third-party rule's query sets more than `query` and `group_by`, a case has no `query`, or a case of another method has one. |
| [`datadog_third_party_cases_kept`](#datadog_third_party_cases_kept) | A Datadog rule that is no longer `third_party` still holds its old third-party cases. |
| [`datadog_unescaped_colon`](#datadog_unescaped_colon) | A Datadog search value holds an unescaped `:`, which Datadog refuses: only a field's `:` stands unescaped; escape it (`\:`). |
| [`datadog_unescaped_special`](#datadog_unescaped_special) | A Datadog search term holds an unescaped `!`, or a value starts with an unescaped `-`, which Datadog reads as an exclusion: escape it with `\`. |
| [`datadog_unknown_attribute`](#datadog_unknown_attribute) | A Datadog search field is a dotted bare key, searched as a tag, where an `@attribute` was probably meant. |
| [`datadog_wildcard_in_phrase`](#datadog_wildcard_in_phrase) | A `*` or `?` touches a word inside a quoted phrase, where it is a literal character, not a wildcard: the phrase never matches what it seems to. |
| [`datadog_window_order`](#datadog_window_order) | The signal durations do not fit the window: `detection.window` is longer than `signal.keep_alive` or `signal.max_duration`, `signal.keep_alive` is longer than `signal.max_duration`, or a threshold window of `0` keeps a signal open. |
| [`defender_output_columns`](#defender_output_columns) | A Defender custom detection must return the columns Defender requires. |
| [`deploy_bulk_refused`](#deploy_bulk_refused) | `deploy` would change more rules on a tenant than `max_changed_rules` allows, and was not asked to. |
| [`deployment_state_platform`](#deployment_state_platform) | A deployment state shard names a platform that stores no external ids. |
| [`deployment_state_shape`](#deployment_state_shape) | A deployment state shard is not the JSON shape opentide writes. |
| [`deployment_state_uuid_mismatch`](#deployment_state_uuid_mismatch) | A deployment state shard's file name and contents name different rules. |
| [`deprecated_field`](#deprecated_field) | An object uses a field its schema marks as deprecated. |
| [`doctor_checks_failed`](#doctor_checks_failed) | At least one `opentide doctor` check failed. |
| [`drift_policy_invalid`](#drift_policy_invalid) | The drift policy, `.opentide/configurations/drift.toml`, does not read, or is ambiguous. |
| [`duplicate_id`](#duplicate_id) | Two object files carry the same UUID. |
| [`duplicate_name`](#duplicate_name) | Two `sharing.toml` blocks share a name. |
| [`duplicate_signal`](#duplicate_signal) | An entry of `objective.signals` on an `objective::1.1` document binds a signal (`reuse`) that an earlier binding of the same objective already names. |
| [`ecs_type_mismatch`](#ecs_type_mismatch) | The operation cannot apply to the field's type, from ECS or from the columns visibility.toml declares for the index. |
| [`ecs_unexpected_event_type`](#ecs_unexpected_event_type) | The `event.type` value is not one the Elastic Common Schema expects for the `event.category` the same query selects. |
| [`ecs_unknown_field`](#ecs_unknown_field) | The field is not in the Elastic Common Schema, on indices that use it, nor declared for the index in visibility.toml; ECS allows custom fields. |
| [`ecs_unknown_value`](#ecs_unknown_value) | The value is a near miss of one the Elastic Common Schema allows for the field, such as `event.category`, on indices that use it. |
| [`elastic_dataset_not_declared`](#elastic_dataset_not_declared) | The index pattern is not one the workspace declares in visibility.toml. |
| [`engine_unavailable`](#engine_unavailable) | The analysis engine (the Rust module compiled into opentide) does not load, so the command cannot check queries or serve the language server. |
| [`eql_argument_type`](#eql_argument_type) | A literal has a type the EQL verifier rejects in this position. |
| [`eql_case_sensitive`](#eql_case_sensitive) | The comparison is case-sensitive; the case-insensitive form may be meant. |
| [`eql_expression_depth`](#eql_expression_depth) | The expression nests deeper than Elasticsearch accepts. |
| [`eql_field_comparison`](#eql_field_comparison) | Both sides of a comparison read fields, which EQL does not support. |
| [`eql_function_arity`](#eql_function_arity) | An EQL function is called with the wrong number of arguments. |
| [`eql_literal_wildcard`](#eql_literal_wildcard) | A wildcard character is compared literally; use : or like for a pattern. |
| [`eql_maxspan_lookback`](#eql_maxspan_lookback) | A sequence maxspan is longer than the rule's lookback. |
| [`eql_maxspan_missing`](#eql_maxspan_missing) | A sequence has no maxspan, so partial sequences are held until they expire. |
| [`eql_maxspan_unit`](#eql_maxspan_unit) | A sequence maxspan uses a unit Elasticsearch does not accept. |
| [`eql_maxspan_window`](#eql_maxspan_window) | A sequence maxspan is longer than the rule's interval plus lookback, so the rule cannot see whole sequences. |
| [`eql_nested_comment`](#eql_nested_comment) | Elasticsearch nests /* */ comments; the comment ends later than it looks. |
| [`eql_not_boolean`](#eql_not_boolean) | A string or number literal is used as a condition. |
| [`eql_parse_error`](#eql_parse_error) | The EQL query does not parse. |
| [`eql_regex`](#eql_regex) | The regular expression trips a Lucene RegExp pitfall. |
| [`eql_runs_ignored`](#eql_runs_ignored) | A decimal runs count is truncated by Elasticsearch. |
| [`eql_unknown_function`](#eql_unknown_function) | The EQL function is not in the Elasticsearch function catalog. |
| [`eql_unsupported`](#eql_unsupported) | Elasticsearch EQL does not support this construct (pipes, relationships, ...). |
| [`eql_until_term`](#eql_until_term) | runs or a missing-event term ![ ] is not allowed on until. |
| [`esql_expression_depth`](#esql_expression_depth) | The expression nests deeper than Elasticsearch accepts. |
| [`esql_group_by_column`](#esql_group_by_column) | A suppression group_by field is not a column the ES|QL query returns. |
| [`esql_metadata_id`](#esql_metadata_id) | A non-aggregating ES|QL rule query has no METADATA _id, so alerts cannot be deduplicated. |
| [`esql_parse_error`](#esql_parse_error) | The ES|QL query does not parse. |
| [`esql_pattern`](#esql_pattern) | A LIKE or RLIKE pattern escapes or matches differently than it reads. |
| [`esql_unavailable`](#esql_unavailable) | The command, function or form is missing or in preview on a targeted stack version. |
| [`esql_unknown_command`](#esql_unknown_command) | The ES|QL command is not one Elasticsearch knows. |
| [`esql_unknown_function`](#esql_unknown_function) | The ES|QL function is not in the Elasticsearch function catalog. |
| [`esql_unknown_type`](#esql_unknown_type) | The ::type cast names a type no Elasticsearch release can cast to. |
| [`exabeam_advanced_in_rule`](#exabeam_advanced_in_rule) | A correlation rule sequence query uses Exabeam's advanced operators (SELECT, WHERE, pipes and the rest), which are Search only. |
| [`exabeam_bare_wildcard`](#exabeam_bare_wildcard) | A * alone is not an Exabeam query term. |
| [`exabeam_clause_order`](#exabeam_clause_order) | Exabeam clauses are out of order, or one appears twice in a statement: SELECT, FROM, WHERE, AS, GROUP-BY, ORDER-BY, LIMIT. |
| [`exabeam_context_table_limit`](#exabeam_context_table_limit) | An Exabeam query has more than two context table lookups. |
| [`exabeam_context_table_or`](#exabeam_context_table_or) | An Exabeam context table lookup is under OR; lookups combine with AND or AND NOT only. |
| [`exabeam_context_table_trigger`](#exabeam_context_table_trigger) | A sequence whose query looks a value up in a context table has a threshold. |
| [`exabeam_correlation`](#exabeam_correlation) | An Exabeam block with two or more sequences has no `correlation`, or one with a single sequence has one. |
| [`exabeam_correlation_window`](#exabeam_correlation_window) | `correlation.within` is not more than the time the ordered sequences need. |
| [`exabeam_create_no_id`](#exabeam_create_no_id) | Exabeam answered a create without a rule UUID. |
| [`exabeam_create_unconfirmed`](#exabeam_create_unconfirmed) | An Exabeam create got no answer, or a server error, so it may or may not have happened. |
| [`exabeam_duration`](#exabeam_duration) | A duration is not a whole number and a unit its field takes, or `delay` is outside 7 to 180 minutes. |
| [`exabeam_email`](#exabeam_email) | The block `email` has no recipients, a recipient that is not an address, a repeated recipient, or a blank subject. |
| [`exabeam_feature_unavailable`](#exabeam_feature_unavailable) | The Exabeam tenant's subscription does not include the feature, so no rule deploys to it. |
| [`exabeam_foreach_clause`](#exabeam_foreach_clause) | An Exabeam FOREACH sub-query has GROUP-BY or ORDER-BY. |
| [`exabeam_foreach_position`](#exabeam_foreach_position) | An Exabeam FOREACH is the first statement; it runs on the result of a preceding query. |
| [`exabeam_foreach_reference`](#exabeam_foreach_reference) | An Exabeam @field reference is outside a FOREACH sub-query. |
| [`exabeam_free_text_special`](#exabeam_free_text_special) | Unquoted Exabeam free text holds a character other than letters, digits, _, * and ?; put it in double quotes. |
| [`exabeam_function_arity`](#exabeam_function_arity) | An Exabeam function gets the wrong arguments: a filter function takes one string, an aggregation one field (* for COUNT only), RGX_EXTRACT an optional field and a pattern. |
| [`exabeam_group_by`](#exabeam_group_by) | A `group_by` is not a list of one to three distinct field names. |
| [`exabeam_group_by_column`](#exabeam_group_by_column) | An Exabeam selected column is neither in GROUP-BY nor aggregated. |
| [`exabeam_group_by_select_star`](#exabeam_group_by_select_star) | An Exabeam GROUP-BY is combined with SELECT *. |
| [`exabeam_implicit_and`](#exabeam_implicit_and) | Two Exabeam terms, not both free text, stand side by side and are read as AND; write AND. |
| [`exabeam_implicit_operator`](#exabeam_implicit_operator) | An Exabeam NOT stands between two terms with no AND or OR before it, which Exabeam calls invalid; write AND NOT or OR NOT. |
| [`exabeam_ipv6_range`](#exabeam_ipv6_range) | An Exabeam range or CIDR block holds an IPv6 address; Exabeam ranges are IPv4 only. |
| [`exabeam_keyword_case`](#exabeam_keyword_case) | An Exabeam clause keyword, aggregation or RGX_EXTRACT is in mixed case; write it all upper or all lower case. |
| [`exabeam_leading_slash`](#exabeam_leading_slash) | An Exabeam query cannot start with /. |
| [`exabeam_legacy_regex`](#exabeam_legacy_regex) | An Exabeam value between slashes may be read as a regular expression; write RGX("...") for a pattern, or drop the slashes for a path. |
| [`exabeam_mixed_boolean`](#exabeam_mixed_boolean) | Exabeam AND and OR are mixed at one level without parentheses; Exabeam does not document their precedence. |
| [`exabeam_name_conflict`](#exabeam_name_conflict) | An Exabeam rule with the block's name already exists, so deploy did not create a second one. |
| [`exabeam_name_duplicate`](#exabeam_name_duplicate) | Two enabled Exabeam blocks resolve to the same Exabeam rule name. |
| [`exabeam_name_length`](#exabeam_name_length) | The Exabeam rule name is longer than 128 characters. |
| [`exabeam_not_equal`](#exabeam_not_equal) | Exabeam filters have no != operator; write NOT field:value. |
| [`exabeam_outcome`](#exabeam_outcome) | The block `outcome` is not `alert`, `case` or `none`. |
| [`exabeam_outcome_silent`](#exabeam_outcome_silent) | An Exabeam block has `outcome: none` and no `email`, so nobody is told when it triggers. |
| [`exabeam_parse_error`](#exabeam_parse_error) | The Exabeam query does not parse: an unterminated string, an unbalanced bracket, a missing operand, an empty sequence query, or a comparison with a non-number. |
| [`exabeam_pipe_limit`](#exabeam_pipe_limit) | An Exabeam query has more than five pipes. |
| [`exabeam_pipe_misuse`](#exabeam_pipe_misuse) | An Exabeam statement after a pipe follows no SELECT or uses none of its columns; write one query with AND or WHERE. |
| [`exabeam_range`](#exabeam_range) | The Exabeam range or CIDR block is invalid: a bound that is not a number, IPv4 address, datetime or *, mixed kinds, low above high, two open bounds, mismatched brackets, or a bad network. |
| [`exabeam_regex`](#exabeam_regex) | The Exabeam regular expression is not valid RE2: a syntax error, a back-reference, look-around, an atomic group or a possessive quantifier. |
| [`exabeam_request_failed`](#exabeam_request_failed) | An Exabeam call for one rule failed. |
| [`exabeam_request_rejected`](#exabeam_request_rejected) | Exabeam refused the rule with HTTP 400. |
| [`exabeam_reserved_alias`](#exabeam_reserved_alias) | An Exabeam AS name is one of the Search guide's reserved words. |
| [`exabeam_rgx_extract_limit`](#exabeam_rgx_extract_limit) | An Exabeam query has more than three RGX_EXTRACT calls. |
| [`exabeam_rule_adopted`](#exabeam_rule_adopted) | An Exabeam rule with no recorded id was found on the tenant by its `opentide:` marker, and adopted: its id is recorded. |
| [`exabeam_rule_auto_disabled`](#exabeam_rule_auto_disabled) | Exabeam has stopped the rule on its own. |
| [`exabeam_rule_duplicated`](#exabeam_rule_duplicated) | More than one rule of the tenant carries a rule's `opentide:` marker: deploy cannot tell which one is the rule, and writes nothing. |
| [`exabeam_rule_lookup_failed`](#exabeam_rule_lookup_failed) | Listing the tenant's rules to find an Exabeam rule by its `opentide:` marker failed, so nothing was created. |
| [`exabeam_rule_missing`](#exabeam_rule_missing) | A rule to disable or delete was already gone from Exabeam, so its id was removed. |
| [`exabeam_rule_recreated`](#exabeam_rule_recreated) | The recorded Exabeam rule was gone, so deploy created it again. |
| [`exabeam_schedule`](#exabeam_schedule) | A `schedule` recurrence is not one Exabeam takes. |
| [`exabeam_schedule_retained`](#exabeam_schedule_retained) | The Exabeam rule keeps a schedule the block no longer sets. |
| [`exabeam_sequences`](#exabeam_sequences) | An Exabeam block has no sequences, or a sequence has no query. |
| [`exabeam_severity`](#exabeam_severity) | The block `severity` is not `none`, `low`, `medium`, `high` or `critical`. |
| [`exabeam_single_group`](#exabeam_single_group) | Parentheses hold a single Exabeam expression, which the Search guide calls an error; drop them. |
| [`exabeam_string_field_number`](#exabeam_string_field_number) | An unquoted number is matched against a field the Exabeam Common Information Model types as a string; Exabeam requires the number in double quotes. |
| [`exabeam_tenant_unauthorized`](#exabeam_tenant_unauthorized) | Exabeam refused the tenant's API key, so nothing more is sent to it. |
| [`exabeam_tenant_unreachable`](#exabeam_tenant_unreachable) | An Exabeam tenant did not answer, so no rule deploys to it. |
| [`exabeam_threshold_function`](#exabeam_threshold_function) | A threshold's `function` is not an Exabeam function, or its `field` is missing or blank. |
| [`exabeam_threshold_operator`](#exabeam_threshold_operator) | A threshold's `operator` is not one its function takes. |
| [`exabeam_threshold_value`](#exabeam_threshold_value) | A threshold's `value` does not have the shape its operator takes. |
| [`exabeam_time_exact`](#exabeam_time_exact) | An Exabeam time field (time, approxLogTime, ingest_time, raw_log_time) is matched with an exact value; Search matches time with a range only. |
| [`exabeam_unknown_field`](#exabeam_unknown_field) | The field is not in Exabeam's Common Information Model, a platform field, a c_ or m_ field, or an AS name defined earlier in the query; a tenant's parsers may still define it. |
| [`exabeam_unknown_function`](#exabeam_unknown_function) | The call is not an Exabeam function: RGX, RGXi, WLD and WLDi in a filter, an aggregation or RGX_EXTRACT in SELECT. |
| [`exabeam_unknown_value`](#exabeam_unknown_value) | An Exabeam `activity_type`, `subject` or `outcome` value is not one the Common Information Model lists. |
| [`exabeam_unquoted_value`](#exabeam_unquoted_value) | An Exabeam field value is a bare word that is not a number, boolean, null, IP address or @field; Exabeam documents string values in double quotes. |
| [`exabeam_wildcard_in_phrase`](#exabeam_wildcard_in_phrase) | A quoted Exabeam value with a space holds * or ?, which Exabeam does not expand inside a phrase. |
| [`exclusion_adds_alerts`](#exclusion_adds_alerts) | An enabled, unexpired exclusion is on a rule whose form does not show that removing events can only remove alerts. An exclusion asks for fewer alerts, and on a rule that alerts because something is missing, too few or never seen before, it can raise one. |
| [`exclusion_duplicate`](#exclusion_duplicate) | Two exclusions have the same `name`, so a finding or a deployment record could not say which one it means: twice in one block's `exclusions`, twice in one `exclusions.toml`, or in a block and in an entry of the file that targets it. |
| [`exclusion_expired`](#exclusion_expired) | An exclusion's `expires` is past, so it is no longer applied: the next deploy of the rule sends the query without it. |
| [`exclusion_expiring`](#exclusion_expiring) | An exclusion expires within `warn_before` of `exclusions.toml` (14 days by default); from the day after its `expires`, a deploy no longer applies it. |
| [`exclusion_field`](#exclusion_field) | A condition's `field` is not a field name of the block's language. |
| [`exclusion_field_unknown`](#exclusion_field_unknown) | An applicable exclusion's condition is on a field that opentide's catalogue of the platform does not have. |
| [`exclusion_invalid`](#exclusion_invalid) | An entry of a platform block's `exclusions` is not written as an exclusion, so nothing is compiled from the list. |
| [`exclusion_let`](#exclusion_let) | A `let` of an exclusion cannot be written into the query. |
| [`exclusion_lifetime`](#exclusion_lifetime) | An exclusion's `expires` is too far ahead to be reviewed. |
| [`exclusion_missing_expiry`](#exclusion_missing_expiry) | An exclusion limited to some tenants, or an entry of `exclusions.toml`, has no `expires`. |
| [`exclusion_not_a_filter`](#exclusion_not_a_filter) | The `raw` text of an exclusion does more than remove rows from the query. |
| [`exclusion_operator_unsupported`](#exclusion_operator_unsupported) | An exclusion has an operator, a value or a `raw` that its platform cannot compile, or cannot compare without case. |
| [`exclusion_query`](#exclusion_query) | The query compiled with an exclusion fails the platform's offline check, and the query without it passes. |
| [`exclusion_state_unreadable`](#exclusion_state_unreadable) | A record of applied exclusions is not the JSON shape opentide writes, or its name is not its `object_uuid`. |
| [`exclusion_targets`](#exclusion_targets) | An entry of `.opentide/configurations/exclusions.toml` names no rule: its `conditions` has neither `rules` nor `flags`. An exclusion for every rule of a platform would name a field many of their queries do not have. |
| [`exclusion_unknown_tenant`](#exclusion_unknown_tenant) | An entry's `tenants` names a tenant that the platform's configuration does not list, so the exclusion would never apply there. For an entry of `exclusions.toml`, each name of `conditions.tenants` must be a tenant of at least one platform of `match`. |
| [`exclusion_unsupported`](#exclusion_unsupported) | An enabled, unexpired exclusion is on a platform, or a kind of rule, that compiles none, so its rule would deploy without it. |
| [`exclusion_unused`](#exclusion_unused) | An entry of `.opentide/configurations/exclusions.toml` targets no rule block: no rule has a block for a platform of its `match` that meets its `rules`, `flags` and `status` conditions, so the entry removes nothing. |
| [`external_id_in_rule`](#external_id_in_rule) | A rule still carries a vendor rule id key, which belongs in deployment state. |
| [`external_id_shape`](#external_id_shape) | A vendor rule id in deployment state has the wrong form. |
| [`falco_append_condition`](#falco_append_condition) | An appended condition has to start with `and` or `or`; a new rule's condition must not. |
| [`falco_bare_list_operand`](#falco_bare_list_operand) | In a Sysdig rule of source `k8s_audit`, `in`, `intersects` or `pmatch` takes a bare word or list name instead of a list in parentheses: libsinsp accepts it, but Sysdig's `k8s_audit` validator refuses the rule at deploy. Write `in (create)`. |
| [`falco_definition_cycle`](#falco_definition_cycle) | The `[[macros]]` and `[[lists]]` entries of `platforms/sysdig.toml` name each other in a cycle on a tenant. |
| [`falco_definition_name`](#falco_definition_name) | A Falco macro's or list's name is not a Falco identifier. |
| [`falco_deprecated_field`](#falco_deprecated_field) | A field Falco deprecates (`evt.dir`, `evt.latency`): it no longer carries the value it used to. |
| [`falco_exception`](#falco_exception) | A rule exception Falco refuses: comparison operators, field and value counts, or a value the field's type cannot hold. |
| [`falco_field_argument`](#falco_field_argument) | A known Falco field is used with an argument it refuses, or without one it requires (libsinsp's field rules: `proc.aname[N]` takes an index, `evt.arg.NAME` an event argument). |
| [`falco_field_as_value`](#falco_field_as_value) | A constant value that is a field name: compare with `val(field)` to read the field. |
| [`falco_invalid_regex`](#falco_invalid_regex) | The `regex` pattern does not compile. |
| [`falco_misplaced_list`](#falco_misplaced_list) | A list is used where its expansion breaks the condition: as a macro, or as a single value; a list belongs inside a value list, `in (name)`. |
| [`falco_modifier_unsupported`](#falco_modifier_unsupported) | An operator modifier (`anyof`, `allof`, `oneof`) in a Sysdig rule: none of Sysdig's validators parses one, so Sysdig refuses the rule. Write `in (...)`, or expand the comparison with `or` or `and`. |
| [`falco_newer_syntax`](#falco_newer_syntax) | Syntax that only recent libsinsp releases parse (operator modifiers, `join`, `concat`, `getopt`, transformer arguments); an older Falco or Sysdig agent refuses the rule. |
| [`falco_no_evttype`](#falco_no_evttype) | The rule cannot be narrowed to a few event types (`evt.type`), so it runs on every event; Falco and Sysdig warn about the performance penalty. |
| [`falco_operator_type`](#falco_operator_type) | The operator does not apply to the field's type (libsinsp `flt_is_comparable`); Falco refuses to load the rule. |
| [`falco_output_syntax`](#falco_output_syntax) | The output template does not format: a `%` at the end, a length with no field, or a token that is no field or transformer. |
| [`falco_parse_error`](#falco_parse_error) | The Falco condition does not parse. |
| [`falco_regex_simple`](#falco_regex_simple) | A `regex` check a plain operator (`=`, `contains`, `startswith`, `endswith`) could make, which libsinsp warns about: regex is the slowest check. |
| [`falco_rhs_field`](#falco_rhs_field) | A field cannot be compared with another field here (`val(...)` or a transformer on the right): not with `pmatch` or `regex`, not on networks, not on fields that refuse it, and only between fields of the same type. |
| [`falco_transformer`](#falco_transformer) | A field transformer cannot apply here: the field's type, a field that refuses transformers, or the arguments of `join`, `concat`, or `getopt`. |
| [`falco_transformer_as_value`](#falco_transformer_as_value) | A constant value that looks like a transformer call, compared as text. |
| [`falco_unknown_event`](#falco_unknown_event) | The event type is not in the driver's event table nor a syscall name; libsinsp refuses it. |
| [`falco_unknown_field`](#falco_unknown_field) | The field is not one Falco or its plugins define for the rule's event source; in a Sysdig rule, not one Sysdig serves for the block's source. A warning where Sysdig runs no field validator for the source (`azure_platformlogs`). |
| [`falco_unknown_list`](#falco_unknown_list) | The name after a list operator, without parentheses, is not a list of the block or of the Falco default rules, so it is compared as a single value. With a committed Sysdig snapshot (`opentide sync sysdig`) a list name, bare or inside parentheses, must be a list of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it. |
| [`falco_unknown_macro`](#falco_unknown_macro) | The name is not a macro of the block or of the Falco default rules; the tenant may define it, as Sysdig does for its managed macros. With a committed Sysdig snapshot (`opentide sync sysdig`) the name must be a macro of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it. |
| [`falco_unknown_rule`](#falco_unknown_rule) | A tuning (`append_to_rule`) names a rule the Falco default rules do not define: Falco refuses the append, and on Sysdig the tenant must have that rule. |
| [`falco_unknown_source`](#falco_unknown_source) | Reserved: an event source the engine had no field catalogue for. No longer reported, since every source a Sysdig custom rule may name has one; an unknown source is `sysdig_source_unknown`. |
| [`falco_unsafe_na_check`](#falco_unsafe_na_check) | A `ka.` or `jevt.` field compared with `<NA>`, which Falco warns about: the field may hold that text. |
| [`falco_value_type`](#falco_value_type) | The value cannot be parsed as the field's type (a number, `true` or `false`, an IP address or network, a hex string for `bcontains`); Falco refuses to load the rule. |
| [`file_not_found`](#file_not_found) | A `--file` path names a file that does not exist, so it was not validated. |
| [`filename_mismatch`](#filename_mismatch) | An object file's name is not the stem `lint.toml` `[filenames].style` (or its kind's `[filenames.<kind>].style`) asks for: `slugify(name)` by default. |
| [`filename_pattern`](#filename_pattern) | An object file's name does not match the regular expression `lint.toml` sets for it. |
| [`filename_slug`](#filename_slug) | Retired in opentide 0.24.0; `opentide lint` reports a file name that is not the object's as `filename_mismatch`. |
| [`git`](#git) | git is on `PATH`. |
| [`git_repository`](#git_repository) | The workspace is in a git repository, and its default branch (`origin/HEAD`). |
| [`google_secops_compile_error`](#google_secops_compile_error) | Google SecOps's compiler refuses a rule in a live query check. |
| [`google_secops_compile_warning`](#google_secops_compile_warning) | Google SecOps's compiler accepts a rule with a warning in a live query check. |
| [`google_secops_create_no_id`](#google_secops_create_no_id) | A Google SecOps create answered without a rule id. |
| [`google_secops_create_unconfirmed`](#google_secops_create_unconfirmed) | A Google SecOps create got no answer or a server error, so the rule may exist without a binding. |
| [`google_secops_credentials_missing`](#google_secops_credentials_missing) | opentide has no usable Google credentials for a Google SecOps tenant. |
| [`google_secops_delete_refused`](#google_secops_delete_refused) | Google SecOps refused to delete a rule, so deploy archived it. |
| [`google_secops_deployment_failed`](#google_secops_deployment_failed) | A Google SecOps rule exists, but its run state could not be set. |
| [`google_secops_live_frequency_unavailable`](#google_secops_live_frequency_unavailable) | A Google SecOps rule with two or more event variables asks for `run_frequency: LIVE`. |
| [`google_secops_meta_key`](#google_secops_meta_key) | A Google SecOps block's `meta` holds a key deploy cannot write. |
| [`google_secops_name_duplicate`](#google_secops_name_duplicate) | Two enabled Google SecOps blocks resolve to one YARA-L rule name. |
| [`google_secops_request_failed`](#google_secops_request_failed) | A Chronicle API request for one Google SecOps rule failed. |
| [`google_secops_risk_score_missing`](#google_secops_risk_score_missing) | A Google SecOps rule's `outcome` assigns no `$risk_score`. |
| [`google_secops_rule_adopted`](#google_secops_rule_adopted) | A Google SecOps rule that carries the rule's opentide marker was found and adopted: its id is recorded. |
| [`google_secops_rule_compilation_failed`](#google_secops_rule_compilation_failed) | Google reports that a deployed Google SecOps rule no longer compiles. |
| [`google_secops_rule_conflict`](#google_secops_rule_conflict) | A Google SecOps rule changed between deploy's read and its update. |
| [`google_secops_rule_duplicated`](#google_secops_rule_duplicated) | Several Google SecOps rules carry the rule's opentide marker, so deploy cannot tell which one is the rule. |
| [`google_secops_rule_execution_limited`](#google_secops_rule_execution_limited) | Google reports that it limits or pauses a Google SecOps rule's runs. |
| [`google_secops_rule_id_literal`](#google_secops_rule_id_literal) | A Google SecOps rule matches a producer rule by a literal `ru_…` id. |
| [`google_secops_rule_lookup_failed`](#google_secops_rule_lookup_failed) | The instance's Google SecOps rules could not be listed to look the rule up by its opentide marker, so nothing was written. |
| [`google_secops_rule_missing`](#google_secops_rule_missing) | The Google SecOps rule a binding names no longer exists, and the rule is being retired. |
| [`google_secops_rule_name`](#google_secops_rule_name) | A Google SecOps block's `name` is not a YARA-L rule name. |
| [`google_secops_rule_recreated`](#google_secops_rule_recreated) | The Google SecOps rule a binding names no longer exists, so it was created again. |
| [`google_secops_run_frequency`](#google_secops_run_frequency) | A Google SecOps block's `run_frequency` is not one opentide deploys. |
| [`google_secops_run_frequency_not_allowed`](#google_secops_run_frequency_not_allowed) | A Google SecOps block's `run_frequency` is not one Google allows for the rule. |
| [`google_secops_schedule`](#google_secops_schedule) | A Google SecOps block's `schedule` cannot be sent with its run frequency, or holds a duration that is not one. |
| [`google_secops_severity`](#google_secops_severity) | A Google SecOps block's `severity` or `priority` is not one of Google's values. |
| [`google_secops_tenant_unauthorized`](#google_secops_tenant_unauthorized) | A Google SecOps instance refused opentide's credentials. |
| [`google_secops_tenant_unreachable`](#google_secops_tenant_unreachable) | A Google SecOps instance did not answer, so no rule was deployed to it. |
| [`google_secops_verify_failed`](#google_secops_verify_failed) | Google SecOps does not compile a rule, so deploy neither creates nor updates it. |
| [`graylog_aggregation`](#graylog_aggregation) | A Graylog aggregation condition does not parse, or a call has the wrong arguments. |
| [`graylog_alias_unknown`](#graylog_alias_unknown) | A Graylog block names a stream or notification alias the tenant does not define. |
| [`graylog_all_streams`](#graylog_all_streams) | A Graylog definition names no stream, so it searches every stream. |
| [`graylog_analyzed_field`](#graylog_analyzed_field) | A regex, wildcard or range applies to Graylog's analysed message field. |
| [`graylog_create_unconfirmed`](#graylog_create_unconfirmed) | A Graylog create got no answer, so the definition may exist without a binding. |
| [`graylog_definition_immutable`](#graylog_definition_immutable) | Graylog refuses to change or delete an event definition outside the default scope. |
| [`graylog_definition_in_use`](#graylog_definition_in_use) | Graylog refuses to delete an event definition another one depends on. |
| [`graylog_definition_invalid`](#graylog_definition_invalid) | Graylog refused an event definition, naming the fields at fault. |
| [`graylog_definition_missing`](#graylog_definition_missing) | The recorded Graylog event definition was gone when deploy came to disable it. |
| [`graylog_definition_recreated`](#graylog_definition_recreated) | The recorded Graylog event definition was gone, so deploy created it again. |
| [`graylog_double_backslash`](#graylog_double_backslash) | A Graylog query holds four backslashes in a row. |
| [`graylog_event_field`](#graylog_event_field) | A Graylog event field has an invalid name or value. |
| [`graylog_event_key`](#graylog_event_key) | A Graylog event_key item is not an event field of the block. |
| [`graylog_event_limit`](#graylog_event_limit) | A Graylog block's event_limit is out of range, or set on an aggregation. |
| [`graylog_field_name`](#graylog_field_name) | A Graylog aggregation groups by a name that is not a field name. |
| [`graylog_field_unsupported_version`](#graylog_field_unsupported_version) | A Graylog block sets a field the tenant's version cannot take. |
| [`graylog_forbidden`](#graylog_forbidden) | Graylog refused a request for want of a permission. |
| [`graylog_leading_wildcard`](#graylog_leading_wildcard) | A Graylog query term starts with `*` or `?`. |
| [`graylog_list_shape`](#graylog_list_shape) | A Graylog list field is not a string or a list of distinct, non-blank strings. |
| [`graylog_notification_unchecked`](#graylog_notification_unchecked) | Deploy could not read a notification a Graylog event definition names, so nothing checked that it exists. |
| [`graylog_open_range`](#graylog_open_range) | A Graylog range has an open end, which Graylog's validator refuses. |
| [`graylog_overlapping_window`](#graylog_overlapping_window) | A Graylog filter searches a window longer than its interval. |
| [`graylog_priority`](#graylog_priority) | A Graylog block's priority is not one of Graylog's priorities. |
| [`graylog_priority_collapsed`](#graylog_priority_collapsed) | Graylog before 7.1 has no Informational priority: the definition is sent as Low. |
| [`graylog_query_blank`](#graylog_query_blank) | A Graylog block has no query, or an empty one. |
| [`graylog_query_invalid`](#graylog_query_invalid) | Graylog refused a query, so deploy saved nothing. |
| [`graylog_query_warning`](#graylog_query_warning) | Graylog has a reservation about a query. |
| [`graylog_regex_operator`](#graylog_regex_operator) | A Graylog regex holds a character Lucene reads as a regex operator. |
| [`graylog_regex_quote`](#graylog_regex_quote) | A Graylog regex holds an unescaped double quote. |
| [`graylog_regex_unsupported`](#graylog_regex_unsupported) | A Graylog regex uses syntax Lucene's regex engine does not have. |
| [`graylog_request_failed`](#graylog_request_failed) | A Graylog request failed for a reason the failure table does not name. |
| [`graylog_rule_adopted`](#graylog_rule_adopted) | A Graylog rule with no recorded id was found on the tenant by its opentide marker, and adopted: its id is recorded. |
| [`graylog_rule_duplicated`](#graylog_rule_duplicated) | More than one of the tenant's event definitions carries a rule's opentide marker: deploy cannot tell which one is the rule, and writes nothing. |
| [`graylog_rule_lookup_failed`](#graylog_rule_lookup_failed) | Listing the tenant's event definitions to find a Graylog rule by its opentide marker failed, so nothing was created. |
| [`graylog_schedule`](#graylog_schedule) | A Graylog block's schedule is invalid. |
| [`graylog_schema_field`](#graylog_schema_field) | A field in a Graylog query is one letter away from a field of the Graylog Schema, or the field in another case, and is not that field. |
| [`graylog_tenant_unauthorized`](#graylog_tenant_unauthorized) | A Graylog tenant refused the access token. |
| [`graylog_tenant_unreachable`](#graylog_tenant_unreachable) | A Graylog tenant did not answer. |
| [`graylog_title_duplicate`](#graylog_title_duplicate) | Two enabled Graylog blocks resolve to one event definition title. |
| [`graylog_unknown_field`](#graylog_unknown_field) | Graylog does not know a field the query names, on the streams it searches. |
| [`graylog_value_type`](#graylog_value_type) | A query compares a Graylog field with a value of the wrong type. |
| [`graylog_version_unsupported`](#graylog_version_unsupported) | A Graylog tenant runs a version opentide does not deploy to. |
| [`graylog_version_vulnerable`](#graylog_version_vulnerable) | A Graylog tenant runs a version affected by the access-token revocation flaw. |
| [`harfanglab_block_not_stable`](#harfanglab_block_not_stable) | A HarfangLab block blocks or quarantines, but its maturity is not `Stable`, so the agent only alerts. |
| [`harfanglab_rule_adopted`](#harfanglab_rule_adopted) | A HarfangLab YARA file that carries the rule's marker was found and adopted: its id is recorded. |
| [`harfanglab_rule_duplicated`](#harfanglab_rule_duplicated) | Several HarfangLab YARA files carry the rule's marker, so deploy cannot tell which one is the rule. |
| [`harfanglab_rule_kind`](#harfanglab_rule_kind) | A HarfangLab block sets both sigma and yara; a block is one kind. |
| [`harfanglab_rule_leftover`](#harfanglab_rule_leftover) | A HarfangLab tenant still holds a rule of the other kind under the uuid of a rule that opentide deploys there: a change of kind left the old rule live, a Sigma rule beside a YARA rule or a YARA file beside a Sigma rule. |
| [`harfanglab_rule_lookup_failed`](#harfanglab_rule_lookup_failed) | What the tenant holds of the rule's YARA file is not known, so nothing was written. |
| [`harfanglab_rule_name_duplicate`](#harfanglab_rule_name_duplicate) | Two HarfangLab rules of one kind share a `name`. |
| [`harfanglab_sigma_empty`](#harfanglab_sigma_empty) | A HarfangLab Sigma block's logsource.service or a selection's group is the empty string, which names nothing; write it, or leave the key out. |
| [`harfanglab_sigma_group_mixed`](#harfanglab_sigma_group_mixed) | A HarfangLab Sigma selection name has entries both with and without a group; either every entry of a name has a group or none does. |
| [`harfanglab_sigma_name`](#harfanglab_sigma_name) | A HarfangLab Sigma rule's name is longer than the 100 characters the tenant stores; `opentide deploy` and its dry run refuse the rule. |
| [`harfanglab_source_id_deprecated`](#harfanglab_source_id_deprecated) | A HarfangLab tenant's `[tenants.setup]` still sets `source_id`, which `sigma_source_id` and `yara_source_id` replace. |
| [`harfanglab_source_missing`](#harfanglab_source_missing) | `opentide doctor --live` found that a HarfangLab tenant setup names a source that is not on the tenant, or is a source of the other kind. |
| [`harfanglab_source_unchecked`](#harfanglab_source_unchecked) | `opentide doctor --live` could not check a source a HarfangLab tenant setup names. |
| [`harfanglab_unknown_setting`](#harfanglab_unknown_setting) | A HarfangLab `action`, `maturity` or `confidence` is not a word opentide knows, so the rule deploys with another one. |
| [`harfanglab_write_unconfirmed`](#harfanglab_write_unconfirmed) | `opentide doctor --live` could not confirm that a HarfangLab tenant's API token may write Sigma rules or YARA files. |
| [`harfanglab_yara_context`](#harfanglab_yara_context) | A HarfangLab YARA rule's meta `context` is not a comma-joined list of the scan contexts HarfangLab uses. |
| [`harfanglab_yara_form`](#harfanglab_yara_form) | A HarfangLab yara object sets signature together with decomposed keys (meta, strings, condition or imports). |
| [`harfanglab_yara_import`](#harfanglab_yara_import) | A decomposed HarfangLab YARA imports entry is not a module the YARA language knows. |
| [`harfanglab_yara_os`](#harfanglab_yara_os) | A decomposed HarfangLab YARA meta.os system is not Windows, MacOS or Linux (spelled so; a value may join several with commas and no blanks), or the list is empty or names a system twice. |
| [`harfanglab_yara_rule_name`](#harfanglab_yara_rule_name) | The YARA rule name deploy derives from the rule name is a YARA keyword or keeps a character other than an ASCII letter, digit or underscore. |
| [`harfanglab_yara_score`](#harfanglab_yara_score) | A decomposed HarfangLab YARA meta.score number is outside 0 to 100. |
| [`harfanglab_yara_section_header`](#harfanglab_yara_section_header) | A decomposed HarfangLab YARA fragment contains a strings:, condition: or rule header, which deploy writes itself. |
| [`harfanglab_yara_unreadable`](#harfanglab_yara_unreadable) | `opentide doctor --live` found that a HarfangLab tenant's API token may not read YARA files. |
| [`internal`](#internal) | opentide stopped on an exception it did not handle: a bug in opentide, not in your input. |
| [`interrupted`](#interrupted) | The command was stopped before it finished: an `opentide serve` client cancelled the run. |
| [`invalid_cve`](#invalid_cve) | A threat lists CVE identifiers Vulnerability-Lookup does not know. |
| [`invalid_ref`](#invalid_ref) | A reference names an object that does not exist. |
| [`invalid_uuid`](#invalid_uuid) | An object's `metadata.uuid` is not a UUID v4, or, for a rule, not a UUID of a version from 1 to 8. |
| [`invalid_value`](#invalid_value) | A `sharing.toml` value has the wrong type. |
| [`issues_found`](#issues_found) | The command ran and failed on what it found. |
| [`kql_asim_parameter`](#kql_asim_parameter) | An ASIM parser is called with a misspelling of one of its parameters, or with a value of the wrong type. |
| [`kql_control_command_unsupported`](#kql_control_command_unsupported) | A KQL control command (.show, .create, ...) is not a detection query; rules cannot run it. |
| [`kql_deprecated_function`](#kql_deprecated_function) | The KQL function is a deprecated alias; Microsoft Learn names its replacement. |
| [`kql_deprecated_operator`](#kql_deprecated_operator) | The KQL scalar operator is a legacy spelling (containscs); use the current name (contains_cs). |
| [`kql_function_unavailable`](#kql_function_unavailable) | A KQL query calls a function that exists in another product's dialect, not in this one: a Microsoft Defender advanced hunting function in a Microsoft Sentinel query. |
| [`kql_join_summarize_before_project`](#kql_join_summarize_before_project) | A `join` runs while the pipeline it sits in still carries every column, and a later `project` would have narrowed it. |
| [`kql_parse_error`](#kql_parse_error) | The KQL query does not parse. |
| [`kql_render_not_valid`](#kql_render_not_valid) | render draws a chart; it has no effect in a detection rule. |
| [`kql_rule_search_star`](#kql_rule_search_star) | A Microsoft Sentinel analytics rule's query contains `search *`, which Microsoft does not allow in a scheduled rule. |
| [`kql_rule_too_long`](#kql_rule_too_long) | A Microsoft Sentinel analytics rule's query is longer than the 10,000 characters Microsoft allows. |
| [`kql_rule_union_star`](#kql_rule_union_star) | A Microsoft Sentinel analytics rule's query contains `union *`, which Microsoft does not allow in a scheduled rule. |
| [`kql_table_misspelt`](#kql_table_misspelt) | A KQL table is not one the engine knows or the workspace declares, but is a near miss of one that is (one edit for a name of up to seven characters, two for a longer one, and not a custom `_CL` table): most likely a typo, unless the workspace saved a function of that name. |
| [`kql_table_not_declared`](#kql_table_not_declared) | The table is one the engine knows for the platform, but no log source of the workspace declares it in visibility.toml. |
| [`kql_type_mismatch`](#kql_type_mismatch) | The operator cannot apply to the column's documented or declared type. |
| [`kql_unknown_column`](#kql_unknown_column) | The column is not in the documented schema of the table or ASIM parser it comes from, or in the columns visibility.toml declares for the table. |
| [`kql_unknown_function`](#kql_unknown_function) | The KQL function is not in the Kusto function catalog. |
| [`kql_unknown_operator`](#kql_unknown_operator) | The KQL tabular operator is not one Kusto knows. |
| [`kql_unknown_table`](#kql_unknown_table) | The table is neither one the engine knows for the platform nor one the workspace declares in visibility.toml: a warning under Sentinel, whose workspaces hold tables no catalog lists; an error under Defender's advanced hunting schema. Declaring it in visibility.toml makes it known. |
| [`kql_unknown_value`](#kql_unknown_value) | A string compared with an ASIM column that has enumerated values is not one of them. |
| [`kql_unscoped_search`](#kql_unscoped_search) | search without a table scans every table in the workspace. |
| [`kql_unscoped_union`](#kql_unscoped_union) | union * or an unscoped union reads every table. |
| [`kql_where_not_first`](#kql_where_not_first) | A filter comes after a more expensive operator; filtering first scans fewer rows. |
| [`kql_wildcard_table`](#kql_wildcard_table) | A wildcard table name reads every matching table. |
| [`kuery_escape`](#kuery_escape) | A character needs escaping in Kibana KQL (kuery). |
| [`kuery_free_text`](#kuery_free_text) | A value with no field searches every field. |
| [`kuery_looks_like_lucene`](#kuery_looks_like_lucene) | The query reads like Lucene; language: lucene may be meant. |
| [`kuery_lucene_syntax`](#kuery_lucene_syntax) | Lucene syntax inside a Kibana KQL (kuery) query. |
| [`kuery_mixed_operators`](#kuery_mixed_operators) | `and` and `or` are mixed without parentheses in the string of `KQL()`, and Elasticsearch groups them otherwise than Kibana. |
| [`kuery_parse_error`](#kuery_parse_error) | The Kibana KQL (kuery) query does not parse. |
| [`kuery_question_mark`](#kuery_question_mark) | ? is a literal in Kibana KQL (kuery), not a single-character wildcard. |
| [`kuery_quoted_wildcard`](#kuery_quoted_wildcard) | A wildcard inside quotes is a literal * in Kibana KQL (kuery). |
| [`kuery_range_type`](#kuery_range_type) | A range compares a value of the wrong type. |
| [`leql_bad_cidr`](#leql_bad_cidr) | A LEQL `IP()` stands outside a key-value condition, or is not an IPv4 block with a prefix from /1 to /32. |
| [`leql_bad_negation`](#leql_bad_negation) | A LEQL `!` stands before an operator family, or `NOT` before `=`, `>`, `<` or `==`. |
| [`leql_bad_regex`](#leql_bad_regex) | A LEQL regular expression is one RE2 refuses, or has a flag other than `i`. |
| [`leql_catalogue_not_synced`](#leql_catalogue_not_synced) | The LEQL event type, key and value checks did not run: no Rapid7 catalogue is synced, or the event type is not known. |
| [`leql_clause_in_rule`](#leql_clause_in_rule) | A Rapid7 detection rule's query or exception uses `select`, `groupby`, `calculate`, `having`, `sort`, `limit` or `timeslice`, or an exception uses `from`. |
| [`leql_clause_order`](#leql_clause_order) | LEQL clauses are out of the reference's order (`where`, `groupby`, `calculate`, `having`, `sort`, `limit`, `timeslice`), or one is written twice. |
| [`leql_groupby_keys`](#leql_groupby_keys) | A LEQL `groupby` takes more than 5 keys. |
| [`leql_having`](#leql_having) | A LEQL `having` names a function with a key that the query does not calculate. |
| [`leql_implicit_and`](#leql_implicit_and) | Two terms of a Rapid7 detection rule or exception have no `AND` or `OR` between them. |
| [`leql_keyword_in_rule`](#leql_keyword_in_rule) | A Rapid7 detection rule's query or exception searches by keyword: a word, a string or a regular expression with no key. |
| [`leql_loose_in_rule`](#leql_loose_in_rule) | A Rapid7 detection rule uses `loose`, which Rapid7 documents for searches only. |
| [`leql_not_precedence`](#leql_not_precedence) | A LEQL `NOT` stands before an `OR` that no parentheses close: Rapid7 does not document which binds first. |
| [`leql_parse_error`](#leql_parse_error) | The LEQL query does not parse: an unbalanced bracket or quote, a missing operator or value, an unknown clause or function, a `limit` or percentile out of range, a second `from`, `where` or `select`, or a `from` in a search. |
| [`leql_rule_needs_from`](#leql_rule_needs_from) | A Rapid7 detection rule's query has no `from(event_type = …)`. |
| [`leql_rule_needs_where`](#leql_rule_needs_where) | A Rapid7 detection rule's query or exception has no `where(…)` that tests a key. |
| [`leql_select`](#leql_select) | A LEQL `select` is not the first clause, or stands with `groupby` or `calculate`. |
| [`leql_timeslice`](#leql_timeslice) | A LEQL `timeslice` is neither 1 to 200 intervals nor a positive number of `s`, `m`, `h` or `d`. |
| [`leql_type_mismatch`](#leql_type_mismatch) | A LEQL condition compares a text key with `>` or `<`, or `IP()` with a key that is not an address. |
| [`leql_unknown_event_type`](#leql_unknown_event_type) | A LEQL `from(event_type = …)` names no event type of the synced Rapid7 catalogue. |
| [`leql_unknown_key`](#leql_unknown_key) | A LEQL key is not listed by the schema of the query's event type. |
| [`leql_unknown_value`](#leql_unknown_value) | A LEQL value is outside the closed list of its key, or a prefix or substring that matches none of it. |
| [`leql_value_case`](#leql_value_case) | A LEQL `=` or `IN` value is in the closed list of its key only in another letter case. |
| [`lookback_long`](#lookback_long) | The Elastic rule's lookback exceeds an hour; it is added to the interval, not the whole window. |
| [`lookback_zero`](#lookback_zero) | The Elastic rule's lookback is zero, so events that arrive late are missed. |
| [`lsp_catalog`](#lsp_catalog) | opentide can generate the language server's catalog for this workspace, and a committed copy is current. |
| [`lucene_bare_term`](#lucene_bare_term) | A term with no field searches every field. |
| [`lucene_elasticsearch_only`](#lucene_elasticsearch_only) | The syntax works in Elasticsearch but not in Carbon Black Cloud. |
| [`lucene_escape`](#lucene_escape) | A character needs escaping in Lucene. |
| [`lucene_fuzzy`](#lucene_fuzzy) | Elasticsearch accepts only 0, 1, 2 or AUTO as a fuzziness. |
| [`lucene_kuery_syntax`](#lucene_kuery_syntax) | Kibana KQL (kuery) syntax inside a Lucene query. |
| [`lucene_looks_like_kuery`](#lucene_looks_like_kuery) | The query reads like Kibana KQL (kuery); language: kuery may be meant. |
| [`lucene_lowercase_operator`](#lucene_lowercase_operator) | Lucene operators are upper case; lowercase and/or/not are search terms. |
| [`lucene_mixed_operators`](#lucene_mixed_operators) | AND and OR mixed without parentheses do not bind as they read. |
| [`lucene_parse_error`](#lucene_parse_error) | The Lucene query does not parse. |
| [`lucene_range_operator`](#lucene_range_operator) | f:> 10 searches f for the text >; the value must follow the operator. |
| [`lucene_regexp`](#lucene_regexp) | The /regexp/ body is rejected by, or too costly for, Lucene's RegExp. |
| [`lucene_unescaped_slash`](#lucene_unescaped_slash) | An unescaped / starts a regular expression. |
| [`max_tlp_unknown`](#max_tlp_unknown) | A `sharing.toml` block's `max_tlp` is not a TLP value. |
| [`mcp_config`](#mcp_config) | An MCP configuration from `opentide setup mcp` runs `opentide mcp start`. Claude Desktop's configuration counts when its server's `OPENTIDE_REPO_ROOT` is this workspace. |
| [`metadata_recommended`](#metadata_recommended) | An object has no `metadata.author` or `metadata.organisation`. |
| [`microsoft_defender_action_kind`](#microsoft_defender_action_kind) | A key of a Microsoft Defender block's `actions` is not an automated action. |
| [`microsoft_defender_action_target`](#microsoft_defender_action_target) | A Microsoft Defender automated action has no target, or a target is empty or names a field its action does not take. |
| [`microsoft_defender_column`](#microsoft_defender_column) | A Microsoft Defender column name is blank or not a string. |
| [`microsoft_defender_column_not_in_output`](#microsoft_defender_column_not_in_output) | A column a Microsoft Defender block names is not a column of its query's output. |
| [`microsoft_defender_column_type`](#microsoft_defender_column_type) | A Microsoft Defender entity or action is mapped from a column that holds no identifier, name or address. |
| [`microsoft_defender_custom_details`](#microsoft_defender_custom_details) | A Microsoft Defender block's `alert.custom_details` is not a mapping of non-blank names to result columns. |
| [`microsoft_defender_custom_details_limit`](#microsoft_defender_custom_details_limit) | A Microsoft Defender block's `alert.custom_details` is past the limits Graph and Microsoft set. |
| [`microsoft_defender_entity_identifier`](#microsoft_defender_entity_identifier) | A Microsoft Defender entity mapping sets more than the four identifier fields Graph accepts. |
| [`microsoft_defender_entity_kind`](#microsoft_defender_entity_kind) | A key of a Microsoft Defender block's `entities` is not an entity kind. |
| [`microsoft_defender_entity_mapping`](#microsoft_defender_entity_mapping) | A Microsoft Defender entity mapping is empty, is not a mapping, or names a field its kind does not have. |
| [`microsoft_defender_frequency`](#microsoft_defender_frequency) | A Microsoft Defender block's `schedule.frequency` is not `NRT`, `<n>H` or `<n>D`. |
| [`microsoft_defender_grouping`](#microsoft_defender_grouping) | A Microsoft Defender block's `alert.grouping` is not `alert_per_event` or `single_alert`. |
| [`microsoft_defender_impacted_asset_identifier`](#microsoft_defender_impacted_asset_identifier) | A Microsoft Defender device or user mapping sets no strong identifier of its impacted asset. |
| [`microsoft_defender_incident`](#microsoft_defender_incident) | A Microsoft Defender block's `incident` is not a mapping whose `exclude_from_correlation` is `true` or `false`. |
| [`microsoft_defender_isolation_type`](#microsoft_defender_isolation_type) | A Microsoft Defender `isolate_devices` target's `isolation_type` is not `full` or `selective`. |
| [`microsoft_defender_lookback`](#microsoft_defender_lookback) | A Microsoft Defender block's `schedule.lookback` is not a duration, is set on a near-real-time rule, is shorter than its frequency, or is over 30 days. |
| [`microsoft_defender_no_entities`](#microsoft_defender_no_entities) | A Microsoft Defender block maps no entity. |
| [`microsoft_defender_nrt_query`](#microsoft_defender_nrt_query) | A Microsoft Defender rule runs continuously (`frequency: NRT`), and its query is one Microsoft documents NRT cannot run. |
| [`microsoft_defender_placeholder_limit`](#microsoft_defender_placeholder_limit) | A Microsoft Defender alert title or description references more than the three columns Graph accepts. |
| [`microsoft_defender_required_columns`](#microsoft_defender_required_columns) | A Microsoft Defender query's output lacks a column a custom detection needs. |
| [`microsoft_defender_route_not_found`](#microsoft_defender_route_not_found) | Graph answered `404` to a Microsoft Defender rule call, but not with its own not-found for the rule, so the rule was not read as gone or absent and nothing was written. |
| [`microsoft_defender_rule_absent`](#microsoft_defender_rule_absent) | A Microsoft Defender rule to disable is not on the tenant, so nothing was disabled or created. |
| [`microsoft_defender_rule_conflict`](#microsoft_defender_rule_conflict) | Graph refused to create a Microsoft Defender rule because another rule most likely holds its display name or alert title. |
| [`microsoft_defender_schema`](#microsoft_defender_schema) | A Microsoft Defender block's `schema` names another schema. |
| [`microsoft_defender_scope`](#microsoft_defender_scope) | A Microsoft Defender block's `scope` is not a non-empty list of device group names. |
| [`microsoft_defender_severity`](#microsoft_defender_severity) | A Microsoft Defender block's `alert.severity` is not one of opentide's five severities. |
| [`microsoft_defender_unprojected_output`](#microsoft_defender_unprojected_output) | A Microsoft Defender query returns columns nothing in its block uses. |
| [`microsoft_defender_xdr_schedule`](#microsoft_defender_xdr_schedule) | Retired in opentide 1.3.0; Graph accepts a frequency or lookback outside the ones Microsoft documents, so nothing reports one (microsoft-defender-1.0 1.6). |
| [`missing_author`](#missing_author) | Retired in opentide 0.24.0; `opentide lint` reports a missing recommended metadata field as `metadata_recommended`. |
| [`missing_field`](#missing_field) | A configuration file is missing a required key, once it is merged with the bundled file and the parent instance. |
| [`missing_organisation`](#missing_organisation) | Retired in opentide 0.24.0; `opentide lint` reports a missing recommended metadata field as `metadata_recommended`. |
| [`missing_uuid`](#missing_uuid) | An object file has no UUID, so it cannot be indexed. |
| [`modifier_invalid`](#modifier_invalid) | A platform file's `[[modifiers]]` entry cannot apply as written. The message says which part and why. |
| [`modifier_invalid_block`](#modifier_invalid_block) | A rule's block is invalid as a tenant receives it: a `[[modifiers]]` entry of the platform's file changes it into a block its model refuses, though the rule as written and the modifier on its own are both valid. The message ends with the tenants and the modifiers. |
| [`modifier_legacy_syntax`](#modifier_legacy_syntax) | A platform file's `[[modifiers]]` entry has a `modifications` table, which opentide no longer reads. Nothing in it is applied. |
| [`name_invalid`](#name_invalid) | A `sharing.toml` block name is not 1-64 lowercase letters, digits, `-` or `_`. |
| [`name_missing`](#name_missing) | An object has no `name`, so lint cannot derive its file name. |
| [`needs_human_decision`](#needs_human_decision) | `migrate` cannot finish a rewrite without a decision of yours: `migrate vocab-scope` left values that only a person can place, or an old exclusion entry needs an owner or an end. |
| [`nested_object_file`](#nested_object_file) | A YAML file sits in a subfolder of an object folder, so it is not an object and no command reads it. |
| [`no_tenant_reached`](#no_tenant_reached) | `validate query --live` sent no query, because no configured tenant takes the rules. |
| [`not_a_configuration_file`](#not_a_configuration_file) | The file is not one opentide reads as configuration, or it has no configuration model to check it against. |
| [`not_implemented`](#not_implemented) | The command is reserved and does nothing yet. |
| [`not_run`](#not_run) | The command was skipped, and says why in its message. |
| [`object_type_unknown`](#object_type_unknown) | A `sharing.toml` block lists an object type opentide cannot share. |
| [`opentide_latest`](#opentide_latest) | Whether PyPI has a newer opentide release than the one installed. |
| [`opentide_version`](#opentide_version) | The installed opentide version. |
| [`organisation_uuid_invalid`](#organisation_uuid_invalid) | A `sharing.toml` block's `organisation_uuid` is not a UUID. |
| [`organisation_uuid_mismatch`](#organisation_uuid_mismatch) | The organisation configured for a sharing target is not the one its API key belongs to. |
| [`path_exists`](#path_exists) | `opentide new` would write a file that already exists, and it never overwrites one. |
| [`path_not_writable`](#path_not_writable) | `opentide new` could not create the folder or the file it scaffolds, because the operating system refused the write: a read-only checkout, a folder another user owns, or a full disk. |
| [`placeholder`](#placeholder) | A value still holds the stand-in `opentide new` wrote for a required field nobody chose yet. |
| [`platform_not_enabled`](#platform_not_enabled) | A rule has a block for a platform this workspace has not enabled, so it will not deploy there. |
| [`platform_sdk`](#platform_sdk) | Each enabled platform's SDK imports. |
| [`platforms_enabled`](#platforms_enabled) | Which platforms the workspace enables. |
| [`promotion_target_unknown`](#promotion_target_unknown) | `deployment.toml` `[promotion] promotion_target` is not the name of a `[[statuses]]` entry. |
| [`proxy`](#proxy) | The proxy in `--proxy`, `OPENTIDE_PROXY` or `HTTPS_PROXY` accepts a connection. |
| [`python_version`](#python_version) | The Python interpreter running opentide. |
| [`query_check_timeout`](#query_check_timeout) | `validate query --live` failed because a tenant did not answer a query's check within the check timeout. |
| [`query_folded_comment`](#query_folded_comment) | A `//` comment in a query that YAML folds into one line comments out the lines after it. |
| [`query_position_needs_platform`](#query_position_needs_platform) | A query on its own is to be checked as a rule's query, but no platform says whose rule block it is. |
| [`query_rejected`](#query_rejected) | `validate query --live` failed because a tenant refused a rule's query as invalid. |
| [`query_unverified`](#query_unverified) | `validate query --live` could not verify a query, because the tenant answered its check with a server error or a rate limit. |
| [`rapid7_action`](#rapid7_action) | The `action` of a `rapid7` block is not one Rapid7 takes. |
| [`rapid7_assess_expires`](#rapid7_assess_expires) | A `rapid7` rule with `action: assess` does not stay on. |
| [`rapid7_count_by`](#rapid7_count_by) | A `rapid7` threshold counts distinct values of more than one key. |
| [`rapid7_group_by`](#rapid7_group_by) | A `rapid7` threshold groups by too many keys. |
| [`rapid7_priority`](#rapid7_priority) | The priority of a `rapid7` rule, written or derived, is one Rapid7 does not take. |
| [`rapid7_threshold`](#rapid7_threshold) | The counts of a `rapid7` threshold are not ones Rapid7 takes. |
| [`rapid7_window`](#rapid7_window) | The window of a `rapid7` threshold is not one Rapid7 takes. |
| [`recommended_field_missing`](#recommended_field_missing) | A field the templates ask for is missing; `opentide validate` accepts the object without it. |
| [`reference_not_found`](#reference_not_found) | `--objective` or `--threat` names a UUID that no object in the catalogue carries. |
| [`retired_configuration_file`](#retired_configuration_file) | A file or folder under `.opentide/configurations/` that opentide does not read. |
| [`retract_unconfirmed`](#retract_unconfirmed) | `share retract` would delete a remote event, and was not confirmed. |
| [`reviewed_before_modified`](#reviewed_before_modified) | A rule's `metadata.reviewed` date is earlier than its `metadata.modified` date: the rule changed after its last review. |
| [`risk_band`](#risk_band) | The risk score is outside the band of the rule's severity. |
| [`rule_status_unknown`](#rule_status_unknown) | A `sharing.toml` block lists a rule status your configuration does not declare. |
| [`s1ql_all_field_search`](#s1ql_all_field_search) | `* contains …` or `* matches …` in an S1QL query: valid, but it searches every field, which is slow in a rule body. |
| [`s1ql_ambiguous_hyphen`](#s1ql_ambiguous_hyphen) | A hyphen without spaces in a SentinelOne hunt joins names of which the query already uses one (`total-errors` after `total`), so SentinelOne cannot tell a name from a subtraction and refuses it (HTTP 400 `Identifier is ambiguous`). |
| [`s1ql_any_quoted_field`](#s1ql_any_quoted_field) | A string literal in the field list of `any()` or `all()`, which SentinelOne refuses (HTTP 400 `Expected ")"`): the list takes bare field names, with an escaped space for a name that holds one. |
| [`s1ql_anycase_eq`](#s1ql_anycase_eq) | `=:anycase` or `==:anycase` in an S1QL query, which matches nothing on a populated field: write `in:anycase ('value')`. |
| [`s1ql_backtick`](#s1ql_backtick) | A backtick-quoted name in an S1QL query, which SentinelOne refuses (`Don't understand [`]`): write the dotted field name bare. |
| [`s1ql_bare_star`](#s1ql_bare_star) | A SentinelOne rule body is `*`, or starts with a `*` that is not the left side of `contains` or `matches`: the console refuses it (`Don't understand [*]`). |
| [`s1ql_bracket_key`](#s1ql_bracket_key) | A bracketed key (`field['key']`) in an S1QL query, which SentinelOne refuses (HTTP 400). |
| [`s1ql_columns_star`](#s1ql_columns_star) | A SentinelOne hunt asks for every column with `columns *`, which SentinelOne refuses (HTTP 400). |
| [`s1ql_command_position`](#s1ql_command_position) | A command of a SentinelOne hunt stands where SentinelOne refuses it. |
| [`s1ql_contradiction`](#s1ql_contradiction) | An S1QL query ANDs one field with `=` to two different literals: no event carries both, so it matches nothing. Write `field in ('a', 'b')`. |
| [`s1ql_dot_quote`](#s1ql_dot_quote) | A `columns`, `group` or `let` of a SentinelOne hunt names a field with a quoted key after a dot (`unmapped."user id"`), which SentinelOne refuses there (HTTP 400). |
| [`s1ql_duplicate_let`](#s1ql_duplicate_let) | A `let` of a SentinelOne hunt defines a name that a `let` of the same pipeline has already defined, which SentinelOne refuses (HTTP 400 `duplicate definition of field`). |
| [`s1ql_event_type_case`](#s1ql_event_type_case) | An S1QL `event.type` or `event.category` compared to a value that equals a documented one only without regard to case: `event.type` is matched exactly, so the rule matches nothing. |
| [`s1ql_field_near_miss`](#s1ql_field_near_miss) | A field in an S1QL query that SentinelOne's documented schema does not list but is one edit (two for names of 16 characters or more) from one it does: a hint, since third-party sources carry fields of their own. |
| [`s1ql_first_last_without_sort`](#s1ql_first_last_without_sort) | A `group` of a SentinelOne hunt uses `first()` or `last()` with no `sort` before it, which SentinelOne refuses (`requires a previous sort command`). |
| [`s1ql_hyphen_field`](#s1ql_hyphen_field) | A hyphen without spaces joins two dotted field names into one name in an S1QL query (`a.b-c.d`), which is null when no such field exists: write `a.b - c.d` to subtract. |
| [`s1ql_indexed_array`](#s1ql_indexed_array) | An indexed array field (`resources[0].name`, or the name quoted) in an S1QL query, which SentinelOne refuses (HTTP 400): use the `[*]` wildcard accessor. |
| [`s1ql_legacy_operator`](#s1ql_legacy_operator) | An S1QL 1.0 operator (`ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains`, `In AnyCase`) in a 2.0 rule body, which SentinelOne accepts and never matches; `In (` is the 1.0 spelling of `in (` (warning). |
| [`s1ql_literal_backslash`](#s1ql_literal_backslash) | A single backslash in an S1QL string literal that is not a `matches` pattern: the engine reads a backslash as an escape and drops it, so the value is not the path written. Double it, or use a raw string `r'…'`. |
| [`s1ql_named_subquery`](#s1ql_named_subquery) | A `let`, a `columns` or a `group` of a SentinelOne hunt gives a name to a query in parentheses, which SentinelOne does not support. |
| [`s1ql_nolimit_subquery`](#s1ql_nolimit_subquery) | A SentinelOne hunt has a `nolimit` and a membership subquery (`field in (filter | ...)`), which SentinelOne refuses together. |
| [`s1ql_not_star`](#s1ql_not_star) | `field != *` in an S1QL query, which SentinelOne refuses (HTTP 400): absence is `!(field = *)`. |
| [`s1ql_null_comparison`](#s1ql_null_comparison) | `field = null` or `field == null` in an S1QL query, which SentinelOne refuses in a rule body and in a hunt's filters before its first `limit`, `group` or `lookup` (HTTP 500 `Illegal value [null]`): absence is `!(field = *)`. |
| [`s1ql_ocsf_field`](#s1ql_ocsf_field) | A field path in an S1QL query is not an OCSF attribute path but is one edit from one: OCSF fixes its attribute names, so a misspelling never matches an OCSF-normalised event. |
| [`s1ql_ocsf_value`](#s1ql_ocsf_value) | A literal compared with an OCSF enum attribute in an S1QL query (`severity_id`, `class_uid`, any `*_id`) is not one of the numbers OCSF defines for it, so no OCSF-normalised event carries it. |
| [`s1ql_parse_error`](#s1ql_parse_error) | The S1QL query does not parse: an unbalanced bracket or parenthesis, a dangling operator, an empty group, a comparison with no right side, a list that holds a non-literal, an operator modifier the operator does not take, an unterminated string, a digit-led word that is not a number, or `->`. |
| [`s1ql_pipe_in_rule`](#s1ql_pipe_in_rule) | A SentinelOne rule body holds a single `|`: a rule body is one filter expression, and the console refuses a pipeline (`Don't understand [|]`). |
| [`s1ql_presence_in_expression`](#s1ql_presence_in_expression) | A SentinelOne hunt uses `field = *` as a value: in `let`, in `columns`, or in the argument of an aggregate. SentinelOne refuses it there (HTTP 400 `Don't understand [*]`). |
| [`s1ql_regex_backslash`](#s1ql_regex_backslash) | A single backslash in the pattern of an S1QL `matches`: the string drops it before the regex sees it (`\d` reaches the regex as `d`). Error before a letter, a digit, a regex operator or at the end; warning before a dot or other punctuation. Double the backslash. |
| [`s1ql_regex_dot`](#s1ql_regex_dot) | An unescaped dot between two word characters in the pattern of an S1QL `matches`, which matches any character. |
| [`s1ql_regex_too_long`](#s1ql_regex_too_long) | The pattern of an S1QL `matches` is longer than 1,000 bytes, SentinelOne's ceiling for a regular expression. |
| [`s1ql_shortcut_field`](#s1ql_shortcut_field) | A `#name` shortcut field (`#hash`, `#cmdline`, `#ip`, …) in an S1QL rule body, where SentinelOne auto-disables the rule, or after a `|` in a hunt, which it refuses (`Don't understand [#]`). Name the fields. |
| [`s1ql_sort_direction`](#s1ql_sort_direction) | A key of `sort` in a SentinelOne hunt is followed by `asc` or `desc`, which SentinelOne refuses (HTTP 400). |
| [`s1ql_subquery_leading_not`](#s1ql_subquery_leading_not) | A SentinelOne correlation sub-query starts with `!`: the API accepts it and the rule misbehaves. Start with a positive term. |
| [`s1ql_subquery_position`](#s1ql_subquery_position) | A membership subquery (`field in (filter | ...)`) of a SentinelOne hunt stands after a `group`, a `sort` or a `limit`, which SentinelOne refuses (HTTP 400 `subqueries can't be used after group, sort, or limit`). |
| [`s1ql_subquery_too_long`](#s1ql_subquery_too_long) | A SentinelOne correlation sub-query is longer than 8,192 characters, which the API refuses. |
| [`s1ql_unknown_command`](#s1ql_unknown_command) | A stage of a SentinelOne hunt starts with a word that is no PowerQuery command, so SentinelOne refuses the query (HTTP 400 `Unknown command`). |
| [`s1ql_unknown_function`](#s1ql_unknown_function) | A call to a name the S1QL function reference does not list, which SentinelOne refuses (HTTP 400 `Unknown function`). |
| [`s1ql_unparenthesised_negation`](#s1ql_unparenthesised_negation) | A `!` or `not` in an S1QL query negates the bare field, not the comparison that follows (or stands before `in` or a word operator): the rule matches nothing, or every event. Write `!(field contains 'x')`. |
| [`schema_missing`](#schema_missing) | An object has no `metadata.schema`, so no schema can check it. |
| [`schema_validation`](#schema_validation) | An object does not match the schema its `metadata.schema` names. |
| [`schemas_fresh`](#schemas_fresh) | Every JSON schema this opentide version generates exists and matches what `opentide generate schemas` writes now. |
| [`scope_no_match`](#scope_no_match) | A `--file`, `--uuid` or `--type` selection matched no object, so nothing was validated. |
| [`search_language`](#search_language) | A search under `response.procedure.searches` sets `language` with a `system` other than `elastic`, or to a value that is not one of Elastic's languages. |
| [`self_signal`](#self_signal) | An entry of `objective.signals` on an `objective::1.1` document binds a signal (`reuse`) that the same objective defines: the UUID is the `uuid` of one of its own definition entries. |
| [`sentinel_custom_details_limit`](#sentinel_custom_details_limit) | A Microsoft Sentinel block's `alert.custom_details` has more than 20 details. |
| [`sentinel_entity_mapping_limit`](#sentinel_entity_mapping_limit) | A Microsoft Sentinel block has more than 10 entity mappings, or an entity mapping has more than 3 identifiers. |
| [`sentinel_frequency`](#sentinel_frequency) | A Microsoft Sentinel block's `scheduling.frequency` is shorter than 5 minutes or longer than 14 days. |
| [`sentinel_lookback`](#sentinel_lookback) | A Microsoft Sentinel block's `scheduling.lookback` is shorter than 5 minutes, longer than 14 days, or shorter than its frequency. |
| [`sentinel_one_rule_adopted`](#sentinel_one_rule_adopted) | A SentinelOne STAR rule that carries the rule's opentide marker was found and adopted: its id is recorded. |
| [`sentinel_one_rule_duplicated`](#sentinel_one_rule_duplicated) | Several SentinelOne rules carry the rule's opentide marker, so deploy cannot tell which one is the rule. |
| [`sentinel_one_rule_lookup_failed`](#sentinel_one_rule_lookup_failed) | The tenant's SentinelOne rules could not be looked up by the rule's opentide marker, so nothing was written. |
| [`share_failed`](#share_failed) | `share` reached the destination, and every object failed. |
| [`share_partial`](#share_partial) | `share` shared some objects, and others failed. |
| [`share_unreachable`](#share_unreachable) | `share` could not authenticate to, or reach, any destination. |
| [`sharing_config`](#sharing_config) | `sharing.toml` failed validation, so `share` did not run. |
| [`sharing_directory`](#sharing_directory) | A `sharing/` configuration directory exists; sharing is configured in one `sharing.toml` file. |
| [`sigma_aggregation`](#sigma_aggregation) | A Sigma condition uses the Sigma 1 aggregation (`| count(field) by group > 5`) or `near`, which Sigma 2 removed: an error under the standard dialect; under HarfangLab's, an error for `count()`, which the tenant refuses, and a warning for the others, whose support is not documented. |
| [`sigma_all_of_them`](#sigma_all_of_them) | A Sigma condition says `all of them`, which the specification discourages: downstream users cannot filter unwanted matches; use `all of <pattern>`. |
| [`sigma_attribute_type`](#sigma_attribute_type) | A Sigma attribute has the wrong type or value: a `status`, `level` or correlation `type` outside its enumeration, an `id` that is not a UUID, a `date` or `modified` that is not YYYY-MM-DD, a `logsource` that is not a mapping, a `related` entry without its `id` or `type`, a `condition` that is null or not a string (a filter's cannot be a list), a field value that is an unquoted date, `.inf`, `.nan`, a number too large for a float or `!!binary` data, a `timespan` that is not `<n>[smhdMy]`, or, anywhere in the file, what YAML cannot load: a date the calendar does not have, or a tag it does not know or that does not fit its value. |
| [`sigma_comparison_decimal`](#sigma_comparison_decimal) | A Sigma `gt`, `gte`, `lt` or `lte` value is a decimal, which HarfangLab's tenant refuses (HarfangLab dialect only). |
| [`sigma_duplicate_key`](#sigma_duplicate_key) | A Sigma mapping repeats a key: YAML 1.2 forbids it and PyYAML silently keeps the last, so a selection loses a test. |
| [`sigma_invalid_cidr`](#sigma_invalid_cidr) | A Sigma `cidr` value is not an IPv4 or IPv6 CIDR block, or is one with host bits set (`10.0.0.1/8` for `10.0.0.0/8`). |
| [`sigma_invalid_regex`](#sigma_invalid_regex) | A Sigma `re` value is not a regular expression that compiles (an error), or uses metacharacters the specification calls unsupported (a warning). |
| [`sigma_missing_attribute`](#sigma_missing_attribute) | A required key of a Sigma rule, correlation rule or filter is missing: `title`, `logsource` (with a `category`, a `product` or a `service`), `detection` and its `condition`, or the correlation and filter keys the specification marks mandatory. |
| [`sigma_modifier_combination`](#sigma_modifier_combination) | A Sigma field's modifiers do not combine or do not suit the value: `i`, `m` or `s` without `re`, `utf16*` or `wide` without `base64` or `base64offset`, `all` on a single value, `exists` with a non-boolean, a numeric modifier on a non-number, a text modifier (`contains`, `cidr`, `base64`) on a number, a boolean or null, two value-type modifiers that conflict, or HarfangLab's `version` alone (an error the tenant refuses), beside a modifier other than `lt`/`lte`/`gt`/`gte`, or on a value that is not a quoted version (`'3.10'`). |
| [`sigma_modifier_unsupported`](#sigma_modifier_unsupported) | A Sigma field uses a modifier the specification defines but the dialect's list lacks (HarfangLab's closed list of modifiers, less those a 6.3.25 tenant refuses although its documentation lists them): an error, since the tenant refuses the rule. |
| [`sigma_parse_error`](#sigma_parse_error) | The Sigma file does not parse: broken YAML (a tab in indentation, an unclosed quote or bracket, a mis-indented line, an escape YAML does not have in a double-quoted string) or a condition with a syntax error; only the first is reported. |
| [`sigma_pattern_matches_none`](#sigma_pattern_matches_none) | A Sigma condition's `1 of` or `all of` pattern matches no search identifier of the detection. |
| [`sigma_unknown_attribute`](#sigma_unknown_attribute) | A Sigma rule has a top-level key the specification does not define (custom attributes are allowed). |
| [`sigma_unknown_field`](#sigma_unknown_field) | A Sigma field is not among the fields of its log source (under HarfangLab's catalogue: an error for one its tenant refuses, such as a field of another category, and a warning for a name not known to have been tried; a hint under the standard taxonomy, only where it lists that log source's fields). |
| [`sigma_unknown_identifier`](#sigma_unknown_identifier) | A Sigma condition names a search identifier the detection does not define. |
| [`sigma_unknown_logsource`](#sigma_unknown_logsource) | A Sigma log source's product, category or service is outside the dialect's catalogue (under HarfangLab's, which also needs a `product`, and a `category` or a listed `service`: an error where its tenant refuses the log source, and a warning where that is not known; a hint under the standard taxonomy). |
| [`sigma_unknown_modifier`](#sigma_unknown_modifier) | A Sigma field uses a value modifier the specification does not define. |
| [`sigma_unused_identifier`](#sigma_unused_identifier) | A Sigma search identifier is defined but no condition reaches it: not named, not covered by `them` or a pattern, and not prefixed with an underscore. |
| [`signal_entry_mixed`](#signal_entry_mixed) | An entry of `objective.signals` on an `objective::1.1` document is not exactly one of a binding and a definition: it has `reuse` and a definition field, or it has neither. |
| [`signal_tlp`](#signal_tlp) | An `objective::1.1` binds a signal whose owning objective has a more restrictive `metadata.tlp` than its own. A binding may not widen the signal's distribution. |
| [`spl_command_arguments`](#spl_command_arguments) | An argument of a command that Splunk refuses, such as a field listed twice. |
| [`spl_command_without_pipe`](#spl_command_without_pipe) | The query starts with a command name but no |, so Splunk searches for the word instead of running the command. |
| [`spl_datamodel_value`](#spl_datamodel_value) | The value is not one the CIM data model lists for the field (a hint: add-ons emit others). |
| [`spl_dataset_not_declared`](#spl_dataset_not_declared) | The sourcetype is not one the workspace declares in visibility.toml. |
| [`spl_empty_command`](#spl_empty_command) | A command with no arguments: Splunk runs it, but it does nothing, returns no results, or fails at run time. |
| [`spl_empty_stage`](#spl_empty_stage) | A trailing | with no command; Splunk ignores it. |
| [`spl_function_arguments`](#spl_function_arguments) | An eval function with too few or too many arguments, which Splunk refuses. |
| [`spl_leading_not`](#spl_leading_not) | A base search that starts with NOT scans every event before excluding any. |
| [`spl_parse_error`](#spl_parse_error) | The SPL search does not parse. |
| [`spl_search_operator`](#spl_search_operator) | A search clause compares with an operator search does not have (`==`, `<>`, `=>`, `=<`, `!~`): Splunk accepts it but the comparison never matches, or `=~`, which compares with a value that starts with `~`. |
| [`spl_subsearch_truncation`](#spl_subsearch_truncation) | A subsearch is silently truncated at its result or time limit. |
| [`spl_type_mismatch`](#spl_type_mismatch) | An eval or where expression with a value of the wrong type, which Splunk refuses. |
| [`spl_unknown_command`](#spl_unknown_command) | The SPL command is not in the Splunk Search Reference or a catalogued app such as MLTK: a warning, since an app on the search head can add commands, or an error when the name is one edit from a known command or a subsearch starts with search terms. |
| [`spl_unknown_datamodel`](#spl_unknown_datamodel) | The CIM data model or dataset is not one Splunk CIM defines. |
| [`spl_unknown_datamodel_field`](#spl_unknown_datamodel_field) | The field is not in the CIM data model the search reads. |
| [`spl_unknown_function`](#spl_unknown_function) | A function Splunk's eval and where do not have. |
| [`spl_wildcard`](#spl_wildcard) | A leading or mid-token wildcard in a base search that nothing else narrows (no index, sourcetype, source, host, TERM() or macro) cannot use the index and scans every event. |
| [`splunk_frequency`](#splunk_frequency) | A Splunk block's `scheduling.schedule.frequency` is not 1 to 60 minutes, 1 to 24 hours or 1 to 30 days, so Splunk refuses the rule. |
| [`splunk_frequency_uneven`](#splunk_frequency_uneven) | A Splunk block's `scheduling.schedule.frequency` does not divide its hour or day, or is more than one day, so the rule's runs are not that far apart. |
| [`splunk_macro_adopted`](#splunk_macro_adopted) | A pull-request run bound a Splunk search macro the tenant's inflight record lists. |
| [`splunk_macro_args`](#splunk_macro_args) | An argument name of a `[[macros]]` entry is not valid, or is given twice. |
| [`splunk_macro_arity`](#splunk_macro_arity) | A Splunk rule calls a macro with an argument count that no macro of that name has. |
| [`splunk_macro_call`](#splunk_macro_call) | A backtick in a Splunk search starts a macro call that is not `name` or `name(arguments)`. |
| [`splunk_macro_changed`](#splunk_macro_changed) | A Splunk search macro was written on the tenant since the last deploy, and deploy overwrites it. |
| [`splunk_macro_config`](#splunk_macro_config) | `macros` of `platforms/splunk.toml`, or one of its `[[macros]]` entries, breaks its shape. |
| [`splunk_macro_cycle`](#splunk_macro_cycle) | Search macros call each other in a cycle. |
| [`splunk_macro_definition`](#splunk_macro_definition) | A macro's `definition`, or its `validation`, does not parse on its own. |
| [`splunk_macro_depth`](#splunk_macro_depth) | Expanding a Splunk rule's macro call nests deeper than 16 macros, or grows past the search's budget of 10000 expanded calls or 1048576 added bytes. |
| [`splunk_macro_duplicate`](#splunk_macro_duplicate) | Two enabled `[[macros]]` entries define one macro on a tenant. |
| [`splunk_macro_expansion`](#splunk_macro_expansion) | With its macro calls expanded, a Splunk rule's search does not parse. |
| [`splunk_macro_failed`](#splunk_macro_failed) | Splunk refused a search macro's write, so the saved searches that call it are held back. |
| [`splunk_macro_in_use`](#splunk_macro_in_use) | A Splunk search macro to retire is still called. |
| [`splunk_macro_lookup_failed`](#splunk_macro_lookup_failed) | A pull-request run could not read the stanza of a Splunk search macro it would create, so it did not create it. |
| [`splunk_macro_managed`](#splunk_macro_managed) | A Splunk search macro to retire is shipped by an app, so it is not deleted. |
| [`splunk_macro_name`](#splunk_macro_name) | A `[[macros]]` entry's `name` is not a Splunk macro name. |
| [`splunk_macro_name_taken`](#splunk_macro_name_taken) | A Splunk search macro deploy would create is already on the tenant, and the state file does not record it. |
| [`splunk_macro_not_deployed`](#splunk_macro_not_deployed) | A Splunk rule calls a macro that `platforms/splunk.toml` defines for other tenants, not for one the rule reaches. |
| [`splunk_macro_not_visible`](#splunk_macro_not_visible) | A Splunk rule calls a macro that exists only in another app, shared with that app alone. |
| [`splunk_macro_overwritten`](#splunk_macro_overwritten) | A Splunk search macro read back after deploy's write is not what deploy sent. |
| [`splunk_macro_recreated`](#splunk_macro_recreated) | A Splunk search macro the state file records was gone from the tenant, and deploy created it again. |
| [`splunk_macro_retirable`](#splunk_macro_retirable) | A Splunk search macro the state file records is no longer in the file for the tenant, and is kept until a run retires definitions. |
| [`splunk_macro_retire_skipped`](#splunk_macro_retire_skipped) | A Splunk search macro was not retired because a saved search of the run failed on the tenant. |
| [`splunk_macro_tenant`](#splunk_macro_tenant) | A `[[macros]]` entry of `platforms/splunk.toml` names a tenant that is not one of its `[[tenants]]`. |
| [`splunk_macro_unconfirmed`](#splunk_macro_unconfirmed) | A Splunk macro create got no answer, or a server error, and a read did not show it landed. |
| [`splunk_macro_unknown`](#splunk_macro_unknown) | A Splunk rule calls a macro that no step of the resolution holds. |
| [`splunk_macro_unverified`](#splunk_macro_unverified) | A Splunk search macro to retire is on a tenant with no committed snapshot. |
| [`splunk_real_time_bounds`](#splunk_real_time_bounds) | A Splunk `Real Time` rule writes an `earliest` or `latest` time that is not a real-time one, so it never runs. |
| [`splunk_snapshot_drift`](#splunk_snapshot_drift) | A Splunk tenant's snapshot in the workspace differs from the tenant. |
| [`splunk_sync_failed`](#splunk_sync_failed) | A Splunk tenant's snapshot could not be read from the tenant, or written into the workspace. |
| [`sysdig_create_unconfirmed`](#sysdig_create_unconfirmed) | A Sysdig rule create got no answer, or a server error, so whether the rule exists is unknown. |
| [`sysdig_definition_duplicate`](#sysdig_definition_duplicate) | A name is defined more than once across the block's macros and lists. |
| [`sysdig_definition_name`](#sysdig_definition_name) | A block macro or list name is not `[A-Za-z_][A-Za-z0-9_]*`, or is a Falco operator or keyword. |
| [`sysdig_definition_order`](#sysdig_definition_order) | A block macro uses itself or a macro defined after it: Falco gives a macro no view of itself or later macros, and refuses it as an undefined macro. |
| [`sysdig_deploy_partial`](#sysdig_deploy_partial) | Some of a Sysdig rule's writes landed and some did not. |
| [`sysdig_exception_shape`](#sysdig_exception_shape) | An exception's fields, comps, and values do not have a shape Falco's rule loader accepts (`validate_exception_info`). |
| [`sysdig_falco_base_missing`](#sysdig_falco_base_missing) | An append to a Falco macro or list has no base on the Sysdig tenant or in the run. |
| [`sysdig_falco_changed`](#sysdig_falco_changed) | A Falco entry on the tenant was changed since the last deploy, and deploy overwrites it. |
| [`sysdig_falco_config`](#sysdig_falco_config) | A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` has a shape the entry does not allow. |
| [`sysdig_falco_duplicate`](#sysdig_falco_duplicate) | Two enabled `[[macros]]` or `[[lists]]` entries of `platforms/sysdig.toml` are one entry on a tenant. |
| [`sysdig_falco_entry_adopted`](#sysdig_falco_entry_adopted) | A pull-request run bound a Falco macro or list by the id the tenant's inflight record names. |
| [`sysdig_falco_entry_duplicated`](#sysdig_falco_entry_duplicated) | A pull-request run found more than one Falco entry it could take for a macro or list, and wrote nothing. |
| [`sysdig_falco_entry_lookup_failed`](#sysdig_falco_entry_lookup_failed) | A pull-request run could not look a Falco macro or list up by name, so it did not create it. |
| [`sysdig_falco_failed`](#sysdig_falco_failed) | Sysdig refused a Falco entry's write, so the rules that name it are held back. |
| [`sysdig_falco_file_moved`](#sysdig_falco_file_moved) | The workspace still has `platforms/sysdig-falco.toml`, whose Falco macros and lists now belong in `platforms/sysdig.toml`. |
| [`sysdig_falco_in_use`](#sysdig_falco_in_use) | A Falco base to delete is still named, or Sysdig refused the delete. |
| [`sysdig_falco_managed`](#sysdig_falco_managed) | A Falco macro or list that deploy would write is managed by Sysdig. |
| [`sysdig_falco_name_taken`](#sysdig_falco_name_taken) | A Falco macro or list base is already defined on the Sysdig tenant. |
| [`sysdig_falco_not_deployed`](#sysdig_falco_not_deployed) | A Sysdig rule names a macro or list that `platforms/sysdig.toml` defines for other tenants, not for one the rule reaches. |
| [`sysdig_falco_overwritten`](#sysdig_falco_overwritten) | A Falco entry was written by someone else right after deploy's update. |
| [`sysdig_falco_recreated`](#sysdig_falco_recreated) | A Falco entry was gone from the tenant, and deploy created it again. |
| [`sysdig_falco_retirable`](#sysdig_falco_retirable) | A Falco base is kept on the tenant until a run retires definitions. |
| [`sysdig_falco_retire_skipped`](#sysdig_falco_retire_skipped) | A Falco base was not retired because a rule of the run failed on the tenant. |
| [`sysdig_falco_tenant`](#sysdig_falco_tenant) | A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` names a tenant that is not one of its `[[tenants]]`. |
| [`sysdig_falco_unverified`](#sysdig_falco_unverified) | A Falco base to retire is on a tenant with no committed snapshot. |
| [`sysdig_list_in_value`](#sysdig_list_in_value) | A block list name appears in an exception value where Falco's expansion would not produce a value list. |
| [`sysdig_list_self_reference`](#sysdig_list_self_reference) | A block list names itself as one of its items, so its own name stays in the expanded condition. |
| [`sysdig_policy_disabled`](#sysdig_policy_disabled) | A policy a Sysdig rule joins is disabled on the tenant. |
| [`sysdig_policy_id`](#sysdig_policy_id) | An item of a Sysdig block's `policies` is not a Sysdig policy id, or an id is named twice. |
| [`sysdig_policy_managed`](#sysdig_policy_managed) | A runtime policy a Sysdig rule should join is managed by Sysdig. |
| [`sysdig_policy_missing`](#sysdig_policy_missing) | A runtime policy a Sysdig rule should join is not on the tenant. |
| [`sysdig_policy_renamed`](#sysdig_policy_renamed) | A runtime policy has another name on the tenant than its label in the tenant setup. |
| [`sysdig_policy_required`](#sysdig_policy_required) | A new Sysdig rule joins no runtime policy. |
| [`sysdig_policy_type_mismatch`](#sysdig_policy_type_mismatch) | A runtime policy a Sysdig rule should join has a type that does not run the rule's source. |
| [`sysdig_policy_unrecorded`](#sysdig_policy_unrecorded) | A runtime policy holds the Sysdig rule, but deployment state does not record it and the block does not name it: deploy leaves it alone. |
| [`sysdig_policy_write_conflict`](#sysdig_policy_write_conflict) | A runtime policy changed on the tenant while deploy added the rule to it or took it out, and the retry did not land either. |
| [`sysdig_priority`](#sysdig_priority) | `priority` is not one of Falco's eight priorities (or `INFO`), compared case-insensitively. |
| [`sysdig_rate_limited`](#sysdig_rate_limited) | Sysdig's rate limit held after the waits a deploy allows. |
| [`sysdig_request_failed`](#sysdig_request_failed) | A Sysdig request failed for a reason no other Sysdig code names. |
| [`sysdig_rule_adopted`](#sysdig_rule_adopted) | A Sysdig rule with no recorded id was found on the tenant by its `opentide_uuid` tag, and adopted: its id is recorded. |
| [`sysdig_rule_duplicated`](#sysdig_rule_duplicated) | More than one rule on the Sysdig tenant carries a rule's `opentide_uuid` tag: deploy cannot tell which one is the rule, and writes nothing. |
| [`sysdig_rule_in_use`](#sysdig_rule_in_use) | Sysdig refused to delete a rule because a runtime policy still holds it. |
| [`sysdig_rule_invalid`](#sysdig_rule_invalid) | Sysdig's server-side validation refused the rule. |
| [`sysdig_rule_lookup_failed`](#sysdig_rule_lookup_failed) | Looking up a Sysdig rule by its name and `opentide_uuid` tag failed, so nothing was created. |
| [`sysdig_rule_name_taken`](#sysdig_rule_name_taken) | Another rule on the Sysdig tenant already has the name of the rule deploy would create. |
| [`sysdig_rule_shape`](#sysdig_rule_shape) | A Sysdig block is a new rule with a non-blank `condition`, or a tuning (`append_to_rule`) that appends a condition, exceptions, or both. |
| [`sysdig_rule_write_dropped`](#sysdig_rule_write_dropped) | Sysdig answered a rule update without applying it. |
| [`sysdig_snapshot_drift`](#sysdig_snapshot_drift) | A Sysdig tenant's snapshot in the workspace differs from the tenant. |
| [`sysdig_source`](#sysdig_source) | Retired in opentide 1.3.0; `sysdig_source_unknown`, at the block's `source`, with the source to write (sysdig-1.1). |
| [`sysdig_source_managed_only`](#sysdig_source_managed_only) | The Sysdig block's `source` is one only Sysdig-managed policies hold. |
| [`sysdig_source_unknown`](#sysdig_source_unknown) | The Sysdig block's `source` is not an event source Sysdig runs. |
| [`sysdig_sync_failed`](#sysdig_sync_failed) | A Sysdig tenant's snapshot could not be read from the tenant, or written into the workspace. |
| [`sysdig_tenant_policies`](#sysdig_tenant_policies) | A Sysdig tenant's `policies` is not a flat list of `{ id, name, description }` tables. |
| [`sysdig_tenant_unauthorized`](#sysdig_tenant_unauthorized) | A Sysdig tenant refused the API token. |
| [`sysdig_tenant_unreachable`](#sysdig_tenant_unreachable) | A Sysdig tenant could not be reached. |
| [`sysdig_tuning_keys`](#sysdig_tuning_keys) | A tuning (`append_to_rule`) inherits `output`, `priority`, `policies`, `source`, and `name` from the rule it tunes, so it must not set them. |
| [`technique_not_enterprise`](#technique_not_enterprise) | The ATT&CK technique is not in the Enterprise matrix that Elastic maps. |
| [`template_missing`](#template_missing) | `opentide new` found no generated template or schema for the object type it was asked for. |
| [`templates_fresh`](#templates_fresh) | Every template this opentide version generates exists and matches what it would write. |
| [`tenant_duplicate_name`](#tenant_duplicate_name) | Two `[[tenants]]` of one platform file have the same `name`. |
| [`tenant_name_padded`](#tenant_name_padded) | A tenant `name` has white space at the start or the end. |
| [`tenant_unreachable`](#tenant_unreachable) | A tenant did not answer, so nothing was checked on it. |
| [`threshold_lookback`](#threshold_lookback) | A threshold rule's lookback exceeds its interval, so windows overlap and alerts repeat. |
| [`unknown_connector`](#unknown_connector) | `sharing.toml` has a top-level array that names a sharing connector opentide does not have; it was skipped. |
| [`unknown_key`](#unknown_key) | A configuration file has a key opentide does not read, usually a misspelling. |
| [`url_invalid`](#url_invalid) | A `sharing.toml` block's `url` is not an http(s) URL. |
| [`usage_error`](#usage_error) | The command line cannot be used as written, for a reason no other usage code covers. |
| [`usage_invalid_choice`](#usage_invalid_choice) | An option or argument has a value outside the ones it accepts. |
| [`usage_invalid_value`](#usage_invalid_value) | An option has a value that cannot be used, although it is spelled correctly. |
| [`usage_missing_option`](#usage_missing_option) | A required option or argument is missing. |
| [`usage_needs_input`](#usage_needs_input) | The command would ask a question, but nobody can answer it. |
| [`usage_tui_needs_tty`](#usage_tui_needs_tty) | `opentide tui` ran where it cannot draw: it needs a person at a terminal. |
| [`usage_unknown_command`](#usage_unknown_command) | The command line names a command that does not exist. |
| [`usage_unknown_option`](#usage_unknown_option) | The command line passes an option the command does not take. |
| [`usage_watch_needs_tty`](#usage_watch_needs_tty) | `validate --watch` ran where nobody can watch it. |
| [`vocab_unknown`](#vocab_unknown) | A value is not in the vocabulary its field uses. |
| [`vscode_settings`](#vscode_settings) | The workspace recommends the opentide VS Code extension in `.vscode/extensions.json` under both its ids (`opentide.opentide-vscode` on the VS Code Marketplace, `opentidehq.opentide` on Open VSX), and `.vscode/settings.json` maps no object files to opentide's JSON schemas in `yaml.schemas`. |
| [`vscode_snippets`](#vscode_snippets) | The editor snippet file `opentide generate snippets` writes exists. |
| [`workspace`](#workspace) | Where the workspace is, and how it was found. |
| [`workspace_not_found`](#workspace_not_found) | `opentide new`, `opentide generate` or `opentide migrate vocab-scope` ran outside a workspace: neither `.opentide/` nor `objects/` is there. Or the MCP server has no workspace to serve: it was started in an Agent Plugin's directory, or in any folder that is not in a workspace, and nothing named one, or `OPENTIDE_REPO_ROOT` names a folder that does not exist. |
| [`yaml_parse`](#yaml_parse) | An object file is not valid YAML, or not one mapping, so it could not be loaded. |
| [`yara_duplicate_rule`](#yara_duplicate_rule) | Two YARA rules in one signature have the same name. |
| [`yara_duplicate_string`](#yara_duplicate_string) | Two strings of one YARA rule have the same identifier. |
| [`yara_duplicate_tag`](#yara_duplicate_tag) | A YARA rule repeats a tag. |
| [`yara_empty_signature`](#yara_empty_signature) | The YARA signature has no rule, or only private or global rules. |
| [`yara_engine_version`](#yara_engine_version) | This YARA uses a feature newer than the YARA engine the platform's oldest agents run: those agents do not load the rule. |
| [`yara_entrypoint_deprecated`](#yara_entrypoint_deprecated) | entrypoint is deprecated in libyara and refused by YARA-X (yara_undefined_identifier); use pe.entry_point or elf.entry_point. |
| [`yara_hex_string`](#yara_hex_string) | A YARA hex string is invalid: an odd number of nibbles, a bad jump, or unbalanced alternatives. |
| [`yara_include`](#yara_include) | A YARA signature uses an include directive, which no platform resolves: each API takes one text with no file system behind it. |
| [`yara_meta_missing`](#yara_meta_missing) | A HarfangLab YARA rule has no meta `context`, which the HarfangLab profile recommends on every rule that is not private. |
| [`yara_module_not_imported`](#yara_module_not_imported) | A YARA module field or function is used without importing its module. |
| [`yara_module_unconfirmed`](#yara_module_unconfirmed) | The YARA module is known but not confirmed on the platform's agents. |
| [`yara_number_out_of_range`](#yara_number_out_of_range) | A YARA integer, size suffix, jump bound or string index is outside the range YARA-X accepts. |
| [`yara_parse_error`](#yara_parse_error) | The YARA signature does not parse as YARA-X 1.x reads it. |
| [`yara_regexp`](#yara_regexp) | A YARA regular expression is invalid. |
| [`yara_rule_identifier_conflict`](#yara_rule_identifier_conflict) | A YARA rule is named like a keyword, a built-in or an imported module. |
| [`yara_signature_alias`](#yara_signature_alias) | A `yara.signature` is a YAML alias of text anchored elsewhere in the file instead of YARA written in the block. |
| [`yara_slow_pattern`](#yara_slow_pattern) | libyara warns that this YARA string or loop may slow scanning down. |
| [`yara_string_modifier`](#yara_string_modifier) | YARA-X refuses this combination of YARA string modifiers, or an xor or base64 argument is out of range. |
| [`yara_suspicious_expression`](#yara_suspicious_expression) | A YARA condition is invariant, unsatisfiable or not boolean, or compares an integer with a boolean. |
| [`yara_type`](#yara_type) | A YARA operator or function is applied to a value of the wrong type. |
| [`yara_undefined_identifier`](#yara_undefined_identifier) | A YARA identifier is neither a rule defined earlier in the signature nor an imported module, or is used as YARA-X refuses: a module field called as a function, a module function named without a call, or `entrypoint`. |
| [`yara_undefined_string`](#yara_undefined_string) | A YARA condition names a string ($id, #id, @id, !id or $prefix*) that the rule does not define. |
| [`yara_unknown_module`](#yara_unknown_module) | A YARA import names a module opentide does not know: it knows YARA-X's default modules except vt, and refuses magic, which YARA-X does not build by default. |
| [`yara_unknown_module_member`](#yara_unknown_module_member) | The YARA module has no such field or function, or the function takes other arguments. |
| [`yara_unreferenced_string`](#yara_unreferenced_string) | A YARA string is never used in the condition, which YARA-X refuses unless the condition uses them. |
| [`yara_x_incompatible`](#yara_x_incompatible) | Retired in opentide 0.29.0; YARA-X is the YARA language: what it refuses is an error with its own code (`yara_regexp`, `yara_type`, `yara_parse_error`, ...), and syntax only YARA-X has is `yara_x_only_syntax` under a profile that refuses it. |
| [`yara_x_only_syntax`](#yara_x_only_syntax) | This YARA uses syntax only YARA-X has, and the platform profile has yara_x_syntax refused: the platform may not accept it. |
| [`yaral_condition_shape`](#yaral_condition_shape) | The condition is not one Google compiles: `not` or a comma on event terms, `or` across too many event variables or in an unbounded condition, or non-existence without a window and a bounded event. |
| [`yaral_deprecated_field`](#yaral_deprecated_field) | The UDM field is deprecated. |
| [`yaral_enum_value`](#yaral_enum_value) | The value is not one of the enumerated UDM field's values. |
| [`yaral_export_value`](#yaral_export_value) | An `export` `write_row` value is not an outcome variable: Google exports outcome variables only. |
| [`yaral_function_unavailable`](#yaral_function_unavailable) | The function exists, but not in this profile (rules or search). |
| [`yaral_leading_wildcard_regex`](#yaral_leading_wildcard_regex) | The regular expression starts with `.*` without an anchor: RE2 matches anywhere already, and the prefix only costs time. |
| [`yaral_match_shape`](#yaral_match_shape) | A YARA-L `match` is not a `YaraLMatch` object. |
| [`yaral_match_variable`](#yaral_match_variable) | A `match` name is not a placeholder bound in `events`. |
| [`yaral_match_window`](#yaral_match_window) | A YARA-L `match` window is not a duration in `m`, `h` or `d`, or is longer than its kind allows. |
| [`yaral_meta_duplicate`](#yaral_meta_duplicate) | A meta key appears twice, or a meta value is not a double-quoted string. |
| [`yaral_multi_event_match`](#yaral_multi_event_match) | A rule with two or more event variables has no `match` section. |
| [`yaral_nocase_on_enum`](#yaral_nocase_on_enum) | `nocase` is applied to a comparison with an enumerated UDM field. |
| [`yaral_option`](#yaral_option) | A YARA-L `options` key is unknown, or its value is of the wrong kind. |
| [`yaral_outcome_aggregation`](#yaral_outcome_aggregation) | With `match`, an outcome reads an event field, or a placeholder that is not a `match` variable, outside an aggregation; or it aggregates an outcome variable. |
| [`yaral_outcome_limit`](#yaral_outcome_limit) | A rule or search assigns more than 20 outcome variables. |
| [`yaral_parse_error`](#yaral_parse_error) | The YARA-L text does not parse, or a text holds a second rule. |
| [`yaral_reference_list_deprecated`](#yaral_reference_list_deprecated) | Reference lists are deprecated from May 2027 and migrate to data tables by July 2027: use a data table (`%table.column`). |
| [`yaral_reference_list_limit`](#yaral_reference_list_limit) | More `in` statements than the profile allows (rules: 10, 5 with regex, 5 with cidr; search: 7, 4, 2). |
| [`yaral_regex`](#yaral_regex) | The regular expression is not valid RE2. |
| [`yaral_reserved_identifier`](#yaral_reserved_identifier) | A YARA-L keyword is used as a rule name, meta key or variable, or a variable is named `$window_start` or `$window_end`. |
| [`yaral_section_alias`](#yaral_section_alias) | A YARA-L section key is a YAML alias instead of its own text. |
| [`yaral_section_empty`](#yaral_section_empty) | A YARA-L section key is present with no text. |
| [`yaral_section_header`](#yaral_section_header) | A YARA-L section text holds a section label, a `rule` header or a rule's braces. |
| [`yaral_section_missing`](#yaral_section_missing) | A YARA-L rule has no `events` or no `condition` section. |
| [`yaral_section_order`](#yaral_section_order) | A YARA-L section is repeated or out of order (meta, setup, events, match, outcome, condition, options, export). |
| [`yaral_section_unavailable`](#yaral_section_unavailable) | The section is not part of this profile: `dedup`, `order`, `limit`, `select` and `unselect` are search sections; `meta`, `setup` and `options` are rule sections. |
| [`yaral_string_escape`](#yaral_string_escape) | A double-quoted string holds an escape Google does not document (only backslash, double quote, n, r and t); the tenant decides whether it compiles. |
| [`yaral_type`](#yaral_type) | An operator or function is applied to a value of the wrong type: a count compared with a string, `any` or `all` on a map key, `nocase` on a number. |
| [`yaral_undefined_variable`](#yaral_undefined_variable) | A variable in `match`, `outcome` or `condition` is not defined by `events` or `outcome`, or an event variable of `events` is absent from `condition`. |
| [`yaral_unfiltered_event`](#yaral_unfiltered_event) | An event variable has no equality on `metadata.event_type`, `metadata.log_type` or `metadata.product_name`, so the rule scans every event. |
| [`yaral_unknown_function`](#yaral_unknown_function) | The function is not in Google's YARA-L function list, or it takes a different number of arguments. |
| [`yaral_unknown_udm_field`](#yaral_unknown_udm_field) | The field path is not in the Unified Data Model. |
| [`yaral_window_bound`](#yaral_window_bound) | `window_start` or `window_end` is used in `events`, or in a rule or search with no `match` window. |

## analysis_engine

The analysis engine loads: the Rust module compiled into opentide (`opentide._native`) behind the `queries` checks of `opentide validate` and `opentide lint`, `opentide validate query` and `opentide lsp`.

Reported by `opentide doctor`, with the version of the language-server crates compiled in. Fails when the engine does not load (`engine_unavailable`).

### Example

```text illustrative
✗ The opentide analysis engine does not load: cannot import name '_native' from 'opentide' · analysis_engine
  → pip install --force-reinstall opentide
```

### How to fix

Reinstall opentide with the command it prints. The engine is part of the opentide package, in the wheel for each supported platform, so a failed import means a broken or mixed environment, or an install from source that did not compile it: see `opentide explain engine_unavailable`.

## api_key_literal

A `sharing.toml` block holds its API key as a literal.

Severity: warning. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
api_key = "8f4c…"
```

### How to fix

Reference an environment variable instead, `api_key = "${MISP_API_KEY}"`, and set it in your shell or CI secrets. opentide never prints the literal.

## api_key_unset

An enabled sharing target has no API key.

Exit 1, as `failure.code` and `preflight`. Nothing was sent.

### Example

```bash
opentide share push --target misp-prod
```

### How to fix

Set the environment variable the target's `api_key` names in `sharing.toml`.

## asset_unknown

A `visibility.toml` log source or detector names an asset that `[[assets]]` does not declare.

Severity: warning. Reported by `opentide validate` (check `configuration`); the loaders log it and go on.

### Example

```toml
[[assets]]
name = "domain-controllers"
description = "Active Directory"
criticality = "high"

[[logsources]]
name = "Security events"
description = "Windows security log"
system = "splunk"
assets = ["domain-controller"]   # declared as domain-controllers
```

### How to fix

Correct the asset name, or declare the asset under `[[assets]]`.

## authentication_failed

A tenant refused the check itself, not a query: its credentials, or the account's rights on it.

Exit 1, as `failure.code` of `validate query --live`. The run goes on: that tenant's remaining queries are not sent and the next tenant is checked; `tenant` names the first tenant that refused, `refused_tenants` names them all when there are several, and `rejected` lists every query any tenant refused as invalid. A query refused as invalid is `query_rejected`. Splunk's `401` (a token it refuses) and `403` (a role it refuses) are this code, whichever call of the check they answer. `doctor` and the SDKs use the same code for the same refusal.

`opentide deploy` reports it as `failure.code` when no rule failed and every tenant that failed refused its credential (an HTTP `401`, or a role the tenant refuses, on any platform): `tenant` names the first tenant, `refused_tenants` names them all when there are several, and `failures` holds each tenant's own entry. A tenant that failed another way too (one it cannot reach, an unset variable) makes the run `command_failed`; a rule the tenant refuses, a `403` on a write among them, is `issues_found` ([a real run](./deploy-results.md#a-real-run)). Earlier releases reported it as `command_failed`.

### Example

```bash
opentide validate query --live --platform splunk
```

### How to fix

Check the credentials of the tenant named in `tenant` (the environment variables its setup names) and the account's rights on the tenant.

## backtest_duplicate_name

Two `[[overrides]]` entries, or two `[[exceptions]]` entries, of one `backtest.toml` have the same `name`.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at each entry that repeats a name. Across layers a name is how an entry replaces the one before it (the bundled file, the workspace's, then a parent instance's), so within one file it must name one entry.

### Example

```toml
[[overrides]]
name = "twice"
conditions = { severity = ["High"] }
daily_mean = 2
daily_peak = 10

[[overrides]]
name = "twice"
conditions = { severity = ["Low"] }
daily_mean = 3
daily_peak = 12
```

### How to fix

Give each entry its own `name`. An exception's name works best as a ticket id.

## backtest_empty_conditions

An `[[overrides]]` entry of `backtest.toml` has empty `conditions`, or an empty list in them, or sets no budget key.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the entry's `conditions` (or at the entry, when it sets no key). An empty `conditions` table is an error, not a match-all: `[budget]` is the match-all. An empty list matches nothing. An override that sets no budget key changes nothing.

### Example

```toml
[[overrides]]
name = "match-nothing-yet"
conditions = {}
daily_mean = 2
daily_peak = 10
```

### How to fix

Name at least one of `platforms`, `tenants`, `severity`, `status` and `flags`, each with at least one value, and at least one budget key (`daily_mean`, `daily_peak`, `max_increase`, `breach`, `unmeasured`, `estimated_breach`, `grandfather`). To change every rule, edit `[budget]`.

## backtest_exception_expired

An `[[exceptions]]` entry's `expires` is before today (UTC): the exception no longer applies.

Severity: warning. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at `expires`. `expires` is the last day the exception applies, so one that expires today is not expired. An expired exception is not an error, so trunk never turns red on a date: the rule is held to the budget it would have without it, and only the next change to the rule that is over that budget fails.

### Example

```toml
[[exceptions]]
name = "DET-5001"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
daily_mean = 60
daily_peak = 150
reason = "Entra ID migration."
owner = "soc-detection"
expires = 2026-12-12
```

### How to fix

Delete the exception, or renew it (a new `expires`, within `max_exception_days`) through a reviewed change.

## backtest_exception_incomplete

An `[[exceptions]]` entry of `backtest.toml` has no `reason`, `owner` or `expires`, or sets no budget key.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the entry. An exception is a reviewed budget for one rule: it says why the volume is acceptable, who answers for it and when it ends, and it sets at least one budget key (`breach = "off"` alone counts).

### Example

```toml
[[exceptions]]
name = "DET-4002"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
daily_mean = 6
daily_peak = 30
reason = "No owner."
expires = 2027-01-15
```

### How to fix

Add the missing `reason`, `owner` or `expires`, or the budget key the exception sets. An exception without `name` or `rule` is `backtest_missing_key`.

## backtest_exception_overlap

Two `[[exceptions]]` entries for one rule both list a tenant, or both list none.

Severity: error. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the later entry. Overlap is checked whatever the expiry dates. An exception for every tenant and one that lists tenants do not overlap: the one that lists the tenant applies, and, if it has expired, the one for every tenant does.

### Example

```toml
[[exceptions]]
name = "DET-4004"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod", "sentinel-dev"]
daily_mean = 6
daily_peak = 30
reason = "First."
owner = "soc-detection"
expires = 2027-01-15

[[exceptions]]
name = "DET-4005"             # sentinel-prod is listed by both
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
daily_mean = 7
daily_peak = 30
reason = "Second."
owner = "soc-detection"
expires = 2027-01-15
```

### How to fix

Keep one exception for the rule and tenant, or give each a disjoint `tenants` list.

## backtest_exception_stale

An `[[exceptions]]` entry names a rule the catalogue does not have, or a tenant the rule does not deploy to.

Severity: warning. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the entry (or at the listed tenant). A rule is measured only where its release would deploy it, so an exception on a rule whose status does not deploy (a `DEVELOPMENT` rule, say) is stale too until the rule is promoted. The exception applies to nothing, so a change that deletes the rule, or drops the tenant from its routing, is never blocked by the exception that names it.

### Example

```toml
[[exceptions]]
name = "DET-5002"
rule = "00000000-0000-4000-8000-000000000000"
daily_mean = 6
daily_peak = 30
reason = "The rule was deleted."
owner = "soc-detection"
expires = 2027-01-15
```

### How to fix

Delete the exception, or correct the rule's UUID or the tenant's name.

## backtest_exception_too_long

An `[[exceptions]]` entry's `expires` is more than `max_exception_days` after today (UTC).

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at `expires`. The bound is checked against the current date, never a commit date, which the author sets and a shallow clone lacks. `max_exception_days` is 90 by default (1 to 365, in `[backtest]`); an exception that expires exactly that many days from today is allowed.

### Example

```toml
[[exceptions]]
name = "DET-4003"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
daily_mean = 6
daily_peak = 30
reason = "Too far away."
owner = "soc-detection"
expires = 2028-01-01
```

### How to fix

Set `expires` no later than today plus `max_exception_days`, and renew the exception through a reviewed change when it lapses. Raising `max_exception_days` is a decision for whoever owns the budget.

## backtest_invalid_value

A value of `backtest.toml`, or of a tenant's `[tenants.backtest]` table, that is of the wrong type, out of range, or a literal secret; or a `backtest.toml` that is not valid TOML.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the value.

**In `backtest.toml`**: a level is `"error"`, `"warning"`, `"info"` or `"off"` (lower case); `window` is whole days from `"1d"` to `"90d"`; `timeout` is a positive whole number and `m`, `h` or `d`; `max_queries_per_rule` is a whole number from 1; `max_exception_days` from 1 to 365; `daily_mean` and `max_increase` are finite numbers from 0; `daily_peak` is a whole number from 0; `grandfather` is `true` or `false`; `expires` is a date (`2027-01-15`); `rule` is a lower-case canonical UUID; `name`, `reason` and `owner` are not empty or blank. A value of the wrong type is not converted: `daily_peak = 2.5` and `grandfather = "true"` are both refused.

**In `[tenants.backtest]`**: `native_jobs` is `true` or `false`; every credential is a `$NAME` or `${NAME}` placeholder naming an environment variable. The message names the key and never the value, since these are credentials.

### Example

In `backtest.toml` (the message names the key and shows the value: the file holds no credential):

```toml
[budget]
breach = "fail"
```

```text illustrative
backtest_invalid_value: [budget] breach = "fail": expected one of "error", "warning", "info" or "off".
```

In a tenant's `[tenants.backtest]` table (the message never shows the value):

```text illustrative
backtest_invalid_value: the value is not a $NAME placeholder
```

### How to fix

In `backtest.toml`, write the value the key takes (the list above, or the key's row in `docs/usage/configuration.md`). In `[tenants.backtest]`, write the credential as `$NAME` (for example `api_token = "$READONLY_API_TOKEN"`), set that variable in the environment, and write `native_jobs` as a boolean.

## backtest_missing_key

An `[[overrides]]` entry of `backtest.toml` has no `name` or no `conditions`, or an `[[exceptions]]` entry has no `name` or no `rule`.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the entry. `name` is what merges an entry across layers and what a report names, so an entry without one cannot be layered. An override applies to the results its `conditions` match, and an exception to one rule.

### Example

```toml
[[overrides]]
daily_mean = 2
daily_peak = 10
```

### How to fix

Add the missing key: a unique `name`, and for an override the `conditions` it applies to; for an exception the `rule`'s UUID. An exception that lacks `reason`, `owner` or `expires` is `backtest_exception_incomplete`.

## backtest_peak_below_mean

A budget of `backtest.toml`, resolved for some rule and tenant of the catalogue, has `daily_peak` below `daily_mean`.

Severity: error. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the `daily_mean` of the override or exception that set the larger mean (or of `[budget]`). A busiest day cannot average less than the mean, so `daily_peak` must be at least `daily_mean` once every override and exception is applied. The check resolves the budget of every rule and tenant of the catalogue, so it catches an override that raises only the mean, and an exception whose mean is above the bundled `daily_peak` of 25 when it sets no peak of its own. The message names the rule and the tenant it was found for, and where the mean and the peak came from.

### Example

```toml
# The bundled daily_peak = 25 stays under this exception's mean.
[[exceptions]]
name = "DET-4001"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
daily_mean = 60
reason = "Noisy by design."
owner = "soc-detection"
expires = 2027-01-15
```

### How to fix

Set `daily_peak` beside `daily_mean` in the same override or exception, to at least the mean (the busiest day is usually well above it).

## backtest_unknown_key

A key that `backtest.toml`, or a tenant's `[tenants.backtest]` table, does not take.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the key.

**In `backtest.toml`**: the file has four tables, `[backtest]`, `[budget]`, `[[overrides]]` and `[[exceptions]]`, each with a fixed set of keys; `conditions` takes `platforms`, `tenants`, `severity`, `status` and `flags`. A key outside them is refused rather than ignored, so a misspelling cannot leave a limit unset without a word.

**In `[tenants.backtest]`**: the table takes the platform's own credential keys (`api_token`, `api_key`, `client_secret`, ...) and, for Datadog, `native_jobs`. A setting of the tenant (`url`, `workspace_id`), another platform's credential key, and `native_jobs` on any other platform are unknown keys.

### Example

In `backtest.toml`:

```toml
[budget]
alerts_per_day = 5
```

```text illustrative
backtest_unknown_key: [budget]: unknown key "alerts_per_day".
```

In a tenant's `[tenants.backtest]` table:

```text illustrative
backtest_unknown_key: native_jobs is Datadog-only: sentinel has no historical job a backtest could run
```

### How to fix

In `backtest.toml`, use the key the table has: `daily_mean`, `daily_peak`, `max_increase`, `breach`, `unmeasured`, `estimated_breach` or `grandfather` in `[budget]`, an override or an exception; `docs/usage/configuration.md` lists every key. In `[tenants.backtest]`, remove the key: a setting such as `url` stays in the tenant's `[tenants.setup]`, and `native_jobs` belongs to a Datadog tenant only.

## backtest_unknown_selector

A `[[overrides]]` entry's `conditions` names a platform, tenant, status or severity that does not exist.

Severity: error. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the value. Platforms are checked against the built-in platforms, tenants against the tenants of the platform files, statuses against `deployment.toml`'s `[[statuses]]`, and severities against `Informational`, `Low`, `Medium`, `High` and `Critical`, in exactly that case. `flags` are free text and are not checked. A selector that matches nothing would leave the override silently unused, and `backtest` refuses to run on a file that fails.

### Example

```toml
[[overrides]]
name = "lowercase-severity"
conditions = { severity = ["high"] }
daily_mean = 2
daily_peak = 10
```

### How to fix

Spell the value as the catalogue does: `"High"`, a tenant name from `platforms/<platform>.toml`, a status from `deployment.toml`, a platform id from `opentide info`.

## binding_requires_1_1

A signal binding (`reuse`) is written on an `objective::1.0` document, which only takes signal definitions.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
metadata:
  schema: objective::1.0
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001   # a binding: only objective::1.1 has it
```

### How to fix

Set `metadata.schema` to `objective::1.1`, the revision that takes bindings; its definitions are the ones `objective::1.0` has, so no other line changes. Or write the signal out as a definition (`name`, `uuid`, `description`, `severity`, `methodology`, `entities`, `data`) and keep `objective::1.0`.

## bitdefender_action_scope

An automatic action is not allowed for the rule's kind or target.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). `kill_process` is for Basic rules only. `sandbox`, `kill_process` and `quarantine` need a `process` or `file` target or a `*.CreatedBy.*` criterion; a YARA rule takes `sandbox` and `quarantine`.

### Example

```yaml
configurations:
  bitdefender:
    actions:
      kill_process: true
    yara:
      signature: |
        rule A { condition: true }
```

### How to fix

Remove the action, or use one the kind and target allow (`isolate`, `collect_investigation_package`, `antimalware_scan`, `risk_scan` are allowed everywhere).

## bitdefender_actions_unsupported

The block sets `actions`, and the tenant's subscription has no automatic actions.

Severity: warning. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). With `automatic_actions = false` in the tenant setup, deploy omits `automaticActions` and the rule deploys without them.

### Example

```yaml
configurations:
  bitdefender:
    actions:
      isolate: true   # tenant: automatic_actions = false
```

### How to fix

Remove the block's `actions`, or set `automatic_actions = true` once the subscription includes them.

## bitdefender_contains_no_wildcard

A `contains` criterion has neither `*` nor `?`, so GravityZone matches the value as written.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `bitdefender` block (bitdefender-1.0). It is an advisory: GravityZone's `contains` relation compares the whole value with `*` and `?` as wildcards, so a value without one is an exact match, and the author most likely meant a substring.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: process
      criteria:
        - field: Process.CommandLine
          contains: -enc
```

### How to fix

Add the wildcards you mean (`contains: "*-enc*"`), or use `is` for an exact match.

## bitdefender_create_no_id

A GravityZone create answered something other than a 24-hex rule id.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). Deploy sends `returnRuleId: true` and records the id it gets back. Without one the rule may exist on the tenant with no binding in `.opentide/states/deployment/`.

### Example

```text illustrative
bitdefender_create_no_id: createCustomRule for 'Encoded PowerShell' answered True
```

### How to fix

Find the rule by name in the GravityZone console and record its id in the rule's deployment state shard, or delete it and deploy again.

## bitdefender_create_unconfirmed

A GravityZone create got no answer, and its retry found the name already taken.

Severity: error. Reported by `opentide deploy` on a `bitdefender` tenant. The first `createCustomRule` was sent and got no answer (a timeout, a reset or a cut-off response), so deploy sent it once more; the retry got no answer either, could not be sent (its connection refused), or GravityZone refused it because a rule of that name exists. The first create may have succeeded, but its rule id never reached opentide. When the retry was refused for its name, deploy lists the company's custom rules and adopts the one that carries the rule's opentide marker (`bitdefender_rule_adopted`), which is the first create; this code means no rule carries it, or the listing failed (a `bitdefender_rule_lookup_failed` warning), so nothing was recorded in `.opentide/states/deployment/`. A retry with no answer is not looked up: the next run's lookup adopts the rule. A first create that was never sent (its connection or the tenant's certificate refused) is `bitdefender_tenant_unreachable`, never this code.

### Example

```text illustrative
bitdefender_create_unconfirmed: the first create of 'Office application spawns encoded PowerShell'
got no answer and the retry found the name taken
```

### How to fix

Find the rule by its name in the GravityZone console (Incidents, Custom rules). Delete it and deploy again, or record its 24-hex id under `platforms.bitdefender.<tenant>` in the rule's `.opentide/states/deployment/<uuid>.json` and commit it.

## bitdefender_criteria_combination

The criteria combine fields or values GravityZone does not allow together.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). EDR-only and XDR-only fields or values are not mixed (`File.CreatedBy.*` with `File.MD5`, `rename` with `downloaded`). `File.Certificate*` needs `File.Name` or `File.FullPathName`. `Connection.Protocol` needs `Connection.Domain`. An XDR detection uses `alert` or an operation criterion, not both.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: connection
      criteria:
        - field: Connection.Protocol
          is: smb
```

### How to fix

Add the field the pairing needs (`Connection.Domain`), or split EDR and XDR conditions into two rules.

## bitdefender_criterion_field

A criterion's `field` does not belong to the block's `target`.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). Each target has its own fields in Bitdefender's criteria catalogue: `process` has `Process.*`, `file` has `File.*`, `connection` has `Connection.*` and `registry` has `Registry.*`. A field the catalogue does not list for any other target is a warning. The alert filter (`detection`) is never a criterion, on any target: write it as the block's `alert`.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: process
      criteria:
        - field: Process.Hash
          is: 44d88612fea8a8f36de82e1278abb02f
```

### How to fix

Use a field of the target, as the catalogue spells it (`Process.MD5`), or change the target.

## bitdefender_criterion_relation

A criterion uses a relation its field does not take.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). Enum fields (`File.Operation`, `Registry.Operation`, `Registry.DataType`, `Connection.Protocol`, ...) take `is` or `any` only, and `*.MD5` and `*.SHA2` do not take `contains`.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: registry
      criteria:
        - field: Registry.Operation
          contains: key_*
```

### How to fix

Use `is` with one value or `any` with several: `any: [key_created, key_renamed]`.

## bitdefender_criterion_shape

A criterion does not have `field` and exactly one of `is`, `contains` and `any`.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). `is` takes a string or an integer, `contains` a string, and `any` a non-empty list of strings or integers.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: process
      criteria:
        - field: Process.Name
          is: powershell.exe
          contains: "*shell*"
```

### How to fix

Keep one relation per criterion. Two conditions on one field are two criteria, which must both match.

## bitdefender_criterion_value

A criterion's value is not one its field accepts.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). An enum field takes only its catalogue values (`Registry.Operation`: `key_created`, `key_deleted`, ...), and a port is an integer from 0 to 65535.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: connection
      criteria:
        - field: Connection.DestinationPort
          any: [443, 70000]
```

### How to fix

Use a catalogue value, or a port in range written as a number.

## bitdefender_incidents_api_unavailable

The tenant has no Incidents API, so it cannot take custom rules.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). GravityZone answered `-32601` (method not found). On-premises GravityZone has no Incidents API.

### Example

```toml
url = "https://gravityzone.example.internal/api"   # on-premises
```

### How to fix

Use a GravityZone cloud or partner console URL, ending in `/api`.

## bitdefender_kind_changed

An update was refused because the block's kind differs from the GravityZone rule's.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). GravityZone cannot turn a YARA rule into a Basic rule or back, and `updateCustomRule` takes no `subtype`. A rule found by its opentide marker (`bitdefender_rule_adopted`) whose listing already says it is of the other kind is refused before any update is sent; its id is recorded, so the `DELETION` finds it.

### Example

```yaml
configurations:
  bitdefender:
    # deployed as yara, now a detection block
    detection:
      target: process
```

### How to fix

Deploy the rule with a `DELETION` status first, then deploy it again with the new kind.

## bitdefender_name_conflict

GravityZone refused a create because a rule with the same name exists in the company.

Severity: error. Reported by `opentide deploy` on a `bitdefender` tenant. GravityZone names are unique per company. Deploy then lists the company's custom rules and adopts the one rule of them that carries the rule's opentide marker (`opentide:<uuid>`, `bitdefender_rule_adopted`): a rule it created whose id it did not keep. This code means none carries it, so the rule of that name is not one opentide created for this rule, and is not adopted. `opentide validate` reports two opentide rules with one GravityZone name as `bitdefender_name_duplicate`; this code is a rule created outside opentide, or by another workspace.

### Example

```yaml
name: Office application spawns encoded PowerShell   # a console rule has this name
configurations:
  bitdefender:
    status: PRODUCTION
```

### How to fix

Set a distinct `configurations.bitdefender.name`, or delete the other rule in the console. To take over a rule made in the console, record its id in the rule's deployment state shard.

## bitdefender_name_duplicate

Two enabled Bitdefender blocks resolve to the same GravityZone rule name.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). The GravityZone name is the block's `name`, else the rule's `name`, normalised and cut at 128 characters. GravityZone refuses a second rule with one name in a company, so the second deploy would fail with `bitdefender_name_conflict`.

### Example

```yaml
# rule-a.yaml and rule-b.yaml, both:
name: Office application spawns encoded PowerShell
configurations:
  bitdefender:
    enabled: true
```

### How to fix

Give one of the blocks its own `configurations.bitdefender.name`, or rename one of the rules.

## bitdefender_registry_full_hive

A `Registry.Key` criterion starts with a full hive name, which GravityZone accepts and never matches.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `bitdefender` block (bitdefender-1.0). It is an advisory: the rule validates and deploys, but GravityZone stores registry keys under the short hive names, so `HKEY_LOCAL_MACHINE\…` never triggers.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: registry
      criteria:
        - field: Registry.Key
          contains: HKEY_LOCAL_MACHINE\Software\Microsoft\Windows\CurrentVersion\Run*
```

### How to fix

Write the short hive name, as in `HKLM\Software\Microsoft\Windows\CurrentVersion\Run*`: `HKLM`, `HKCU`, `HKCR` or `HKCC`; `HKU` for a user's hive, `HKEY_USERS\<SID>…`; and `HKLU` for any other `HKEY_USERS\…` key. The hive name is compared case-insensitively.

## bitdefender_request_failed

GravityZone refused a call for this rule with a JSON-RPC error.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). A response with an `error` member is a failure even with HTTP 200; the message carries its code and `error.data.details`. Other rules on the tenant carry on.

### Example

```text illustrative
bitdefender_request_failed: updateCustomRule: error -32602: Invalid params (Invalid value for parameter settings.criteriaList)
```

### How to fix

Read `error.data.details` in the message, fix the block it points at, and deploy again. `opentide validate` catches most refusals before any call.

## bitdefender_rule_adopted

A GravityZone rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `bitdefender` block (bitdefender-1.0); its `--json` row has `adopted: true` when the rule had no recorded id. Deploy tags each rule `opentide:<uuid>`. Before it creates a rule with no id for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others), it lists the company's custom rules (`getCustomRulesList`, every page) and looks for that tag, matched exactly after trimming. It does the same when GravityZone refuses a create for its name, and when the recorded rule is gone (`-32002`). A rule whose id is bound to another rule in deployment state never counts. Exactly one rule held it, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another, and recorded its id as a create's. The listing is read once per tenant per run.

Every opentide release that deployed to Bitdefender (0.25.0 on) wrote the tag, so a copy an earlier run created without keeping its id is found too. A rule whose tag was removed in the console is not.

### Example

```text illustrative
bitdefender_rule_adopted: rule_id 6372b7a3897aaa77ee021650
```

### How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.

## bitdefender_rule_duplicated

Several GravityZone rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). Deploy looked the rule up by its `opentide:<uuid>` tag (a rule with no recorded id, a create refused for its name, or a recorded rule that is gone) and more than one of the company's custom rules held it. Nothing was written; the error's `ids` field lists them.

### Example

```text illustrative
bitdefender_rule_duplicated: 2 GravityZone rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000051: 6372b7a3897aaa77ee021650, 6372b7a3897aaa77ee021651. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In the GravityZone console (Incidents, Custom rules), delete every rule the message names but one, or all of them, and deploy again.

## bitdefender_rule_kind

A Bitdefender block sets both `detection` and `yara`, or neither.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). A GravityZone custom rule is one kind: a Basic rule (`detection`, a list of criteria) or a YARA rule (`yara`, a signature). An `exclusion` key is unknown: GravityZone exclusion rules are not opentide rules, and deploy never creates, updates or deletes one.

### Example

```yaml
configurations:
  bitdefender:
    status: STAGING
    detection:
      target: process
      criteria:
        - field: Process.Name
          is: mshta.exe
    yara:
      signature: |
        rule A { condition: filesize < 10 }
```

### How to fix

Keep one kind per rule. Split a Basic rule and a YARA rule into two opentide rules; manage exclusions in the GravityZone console.

## bitdefender_rule_lookup_failed

The tenant's GravityZone rules could not be listed to look the rule up by its opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). Deploy lists the company's custom rules (`getCustomRulesList`) to find the one tagged `opentide:<uuid>` before it creates a rule with no recorded id, or creates again a recorded rule that is gone. The listing failed: GravityZone refused a page with a JSON-RPC error, a page could not be read (an item without an `id` or a `tags` list), the listing passed 500 pages, or it ended short of the `total` GravityZone reports. An adoption whose rule id is not a UUID fails the same way: no marker can name it. Deploy never creates a rule it could not look up, so a copy is never doubled. A refused key stops the tenant instead (`bitdefender_tenant_unauthorized`), as does a tenant that does not answer (`bitdefender_tenant_unreachable`). A listing that failed is not kept: the tenant's next rule lists again.

When GravityZone refused a create for its name, or a retried create may have landed, and the listing then fails, the rule keeps that failure (`bitdefender_name_conflict`, `bitdefender_create_unconfirmed`) and this code is a warning before it.

The same code is reported when GravityZone answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

### Example

```text illustrative
bitdefender_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the GravityZone rules of tenant "gravityzone-eu" could not be listed (getCustomRulesList: error -32000: Server error)
```

### How to fix

Run the deploy again. If it keeps failing, check that the API key may call `getCustomRulesList` (the Incidents API).

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## bitdefender_rule_missing

The recorded GravityZone rule a disable was sent to is gone, so its id was removed.

Severity: warning. Raised under `DISABLEMENT` when `updateCustomRule` answers `-32002` (bitdefender-1.0, Errors): nothing exists to disable, so deploy creates nothing and forgets the binding. `opentide deploy` then looks the rule up by its opentide marker (`opentide:<uuid>`), leaving out the recorded id and ids bound to other rules: it disables the one rule that carries it (`bitdefender_rule_adopted`) and records its id, or, when none does, skips the rule with `external_id_missing`.

### Example

```text illustrative
bitdefender_rule_missing: the recorded rule no longer exists on the tenant; its id is removed
```

### How to fix

Nothing to do: commit `.opentide/states/deployment/`. Delete rules through a `DELETION` status, not in the console.

## bitdefender_rule_recreated

The recorded GravityZone rule was gone, so it was created again.

Severity: warning. Raised when `updateCustomRule` answers `-32002` (resource not found), meaning someone deleted the rule in the console (bitdefender-1.0, Errors). `opentide deploy` first looks the rule up by its opentide marker (`opentide:<uuid>`), leaving out the recorded id and ids bound to other rules. The one rule found is adopted instead (`bitdefender_rule_adopted`, not this warning). When none carries it, the rule is created again, the id is replaced, and this warning is raised. A request that names no rule UUID (the SDK's `deploy_rule`) creates it again without the lookup.

### Example

```text illustrative
bitdefender_rule_recreated: the recorded rule no longer exists on the tenant; creating it again
```

### How to fix

Commit the updated deployment state. Delete rules through a `DELETION` status, not in the console.

## bitdefender_severity

The block `severity` is not `Low`, `Medium` or `High`.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). GravityZone has three severities, spelled with a capital letter. Without `severity`, deploy derives it from `response.alert_severity`.

### Example

```yaml
configurations:
  bitdefender:
    severity: Critical
```

### How to fix

Use `Low`, `Medium` or `High`, or remove the key.

## bitdefender_severity_collapsed

`response.alert_severity` is `Critical` or `Informational`, which GravityZone sends as `High` or `Low`.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a rule with a `bitdefender` block that sets no `severity` (bitdefender-1.0). GravityZone has three severities: deploy sends `Critical` as `High` and `Informational` as `Low`. It is an advisory: the rule validates and deploys.

### Example

```yaml
response:
  alert_severity: Critical
configurations:
  bitdefender:
    status: PRODUCTION
```

### How to fix

Set `configurations.bitdefender.severity` to `Low`, `Medium` or `High` to choose the GravityZone level, or accept the mapping.

## bitdefender_target

The `detection.target` is not a GravityZone detection target.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). The target must be spelled as the API spells it: `process`, `file`, `connection`, `registry`, `user connection`, `email`, `application`, `key vault`, `role`, `policy`, `sharing link`, `url`, `ssh key`, `launch template`, `service principal`, `user group`, `automation account`, `automation account hook`, `certificate authority`, `api`, `bucket`, `jira project` or `confluence page`. The exclusion-only targets `flow` and `bitbucket repository` are refused.

### Example

```yaml
configurations:
  bitdefender:
    detection:
      target: flow
      criteria:
        - field: Flow.Source
          is: 10.0.0.1
```

### How to fix

Use one of the detection targets, in lower case with spaces, such as `process`.

## bitdefender_target_unknown

A `targets` alias is not in the tenant's `endpoint_tags` or `companies` table.

Severity: error. Reported by `opentide deploy`, before any call for the rule on a `bitdefender` block (bitdefender-1.0). A rule file carries aliases, because GravityZone ids differ per tenant; each tenant maps them in `platforms/bitdefender.toml`.

### Example

```yaml
configurations:
  bitdefender:
    targets:
      endpoint_tags: [tier0-servers]   # the tenant has no tier0-servers
```

### How to fix

Add the alias to the tenant's `[tenants.setup.endpoint_tags]` (or `companies`) table, or change the block's `targets`.

## bitdefender_targets_shape

`targets` sets both `endpoint_tags` and `companies`, or an empty list.

Severity: error. Reported by `opentide validate` on a `bitdefender` block (bitdefender-1.0). A rule applies to endpoint tags or, on a partner tenant, to companies; neither means the whole company. Each list names aliases from the tenant's tables.

### Example

```yaml
configurations:
  bitdefender:
    targets:
      endpoint_tags: [tier0-servers]
      companies: [acme]
```

### How to fix

Keep one of the two lists, with at least one alias, or remove `targets`.

## bitdefender_tenant_unauthorized

GravityZone refused the tenant's API key, so no rule deploys to it.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). A `-32001` answer, HTTP 401 or HTTP 403 stops the tenant. The key must be valid and have the Incidents API enabled.

### Example

```text illustrative
bitdefender_tenant_unauthorized: tenant gravityzone-eu refused the API key: API Key is not allowed to access the selected API: Incidents
```

### How to fix

Check the variable `api_key` names, and enable the Incidents API for the key in GravityZone (My Account, API keys). `key_type` must match the key: `personal` or `service`.

## bitdefender_tenant_unreachable

A call to the GravityZone tenant got no answer, so no further rule deploys to it.

Severity: error. Reported by `opentide deploy` on a `bitdefender` tenant (bitdefender-1.0). A timeout or a connection error on an update or a delete stops the tenant, and so does a first create that was never sent (its connection refused, DNS, the connect timeout, a proxy that would not connect, or the tenant's certificate refused): nothing can have been created. A create sent with no answer is retried once instead; a retry with no answer, one that could not be sent, or one refused because the name is taken, is `bitdefender_create_unconfirmed` for that rule, and the tenant goes on.

### Example

```text illustrative
bitdefender_tenant_unreachable: bitdefender tenant 'gz' at https://cloudgz.gravityzone.bitdefender.com sent no complete answer within 30s
```

### How to fix

Check the tenant `url` (it ends in `/api`), the network path to it, and the tenant's `ssl` setting, then deploy again.

## bitdefender_yara_ascii

A Bitdefender YARA signature holds a character that is not ASCII.

Severity: error. Reported by `opentide validate` on a `bitdefender` block's `yara.signature` (bitdefender-1.0): GravityZone takes ASCII only. The analysis engine checks the signature under its Bitdefender profile and places the finding on the character; without the engine, `opentide validate` still reports it on `yara.signature`. `opentide validate query --platform bitdefender` reports it in a `.yar` file. Deploy refuses the rule.

### Example

```yaml
configurations:
  bitdefender:
    yara:
      signature: |
        rule Loader {
          meta:
            description = "Stage-1 loader — config blob"
          condition:
            true
        }
```

### How to fix

Replace the character with ASCII (`-` for `—`), or match it as a hex string (`{ E2 80 94 }`), then run `opentide validate` again.

## bitdefender_yara_size

A Bitdefender YARA signature is longer than 30,000 characters.

Severity: error. Reported by `opentide validate` on a `bitdefender` block's `yara.signature` (bitdefender-1.0): GravityZone takes at most 30,000 characters. The analysis engine checks the signature under its Bitdefender profile; without the engine, `opentide validate` still reports it on `yara.signature`. `opentide validate query --platform bitdefender` reports it in a `.yar` file. Deploy refuses the rule.

### Example

```yaml
configurations:
  bitdefender:
    yara:
      signature: |
        rule Loader {
          strings:
            $a01 = "..."   # thousands of strings, 30,001 characters in all
          condition:
            any of them
        }
```

### How to fix

Shorten the signature: drop comments and unused strings, or split its rules across several Tide rules, then run `opentide validate` again.

## carbon_black_report_collision

Two Carbon Black Cloud rules would deploy to one report: they have the same name and the same watchlist on a tenant both reach.

Severity: error. Reported by `opentide validate` (its `schema` check) on the `carbon_black_cloud` block of each rule involved (carbon-black-cloud-1.0, 1.4). A rule's report is titled with the rule's `name`, trimmed, and is found by that title in its watchlist (the block's `watchlist`, else the tenant's `setup.watchlist`). Two such rules would each overwrite the other's report. Every block with a query counts, whatever its status: a retirement deletes the report of its title.

### Example

```yaml
# rule-a.yaml: name: Encoded PowerShell
# rule-b.yaml:
name: Encoded PowerShell
configurations:
  carbon_black_cloud:
    status: PRODUCTION
    query: process_cmdline:"-enc"
```

### How to fix

Rename one of the rules, or give one block another `watchlist`.

## carbon_black_report_removed

A Carbon Black Cloud block still sets `report`, which was removed: each rule deploys as its own report, titled with its name.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `carbon_black_cloud` block (carbon-black-cloud-1.0, 1.4), and by its `configuration` check on a `[[modifiers]]` entry of `platforms/carbon_black_cloud.toml` that writes `report`. Through opentide 1.3, `report` named the report a rule's IOC went to, and several rules could share one. A shared report holds one description, so rules sharing it could never all be in sync. Now each rule's report is titled with the rule's `name` and holds the rule's IOC alone.

### Example

```yaml
configurations:
  carbon_black_cloud:
    status: PRODUCTION
    query: process_name:cmd.exe
    report: Shared detections     # removed
```

### How to fix

Run `opentide migrate carbon-black-report --apply`, or delete the key. On its next deploy the rule creates its own report and takes its IOC out of the report it shared, which is deleted once its last IOC has left.

## carbon_black_tenant_watchlist_shared

A Carbon Black Cloud block deploys to one watchlist on two tenants of one organization, so both would write one report.

Severity: error. Reported by `opentide validate` (its `schema` check) on the rule's `carbon_black_cloud` block (carbon-black-cloud-1.0, 1.10). Two tenants of `platforms/carbon_black_cloud.toml` are of one organization when their `setup.url` (scheme and host in any case; a trailing `/`, surrounding white space, the default port and a host's trailing `.` ignored) and `setup.org_key` are equal; `validate` compares them as written, so two tenants that name the same `$VARIABLE` are equal. A tenant's watchlist is the block's `watchlist`, else its `setup.watchlist`, after the platform's modifiers. A pull-request run on the staging tenant would overwrite production's report, and retiring its copy would delete it. One finding per rule names the first two such tenants and the watchlist. `opentide deploy` refuses the rule on both tenants with the same code, before any write; it compares `url` and `org_key` as the run resolves them, else as written.

### Example

```toml
# platforms/carbon_black_cloud.toml
[[tenants]]
name = "production"

[tenants.setup]
url = "https://defense.conferdeploy.net"
org_key = "$CBC_ORG_KEY"
watchlist = "opentide"

[[tenants]]
name = "staging"

[tenants.setup]
url = "https://defense.conferdeploy.net"
org_key = "$CBC_ORG_KEY"
watchlist = "opentide"          # the same watchlist
```

### How to fix

Give one of the tenants its own watchlist (its `setup.watchlist`, or a modifier that sets the block's `watchlist` there), or limit the block's `tenants` to one of them.

## cbc_unknown_field

A field in a Carbon Black Cloud query is one or two letters away from a Carbon Black process search field, and is not that field.

Severity: warning. Reported by `opentide lint` (its `queries` check), the MCP server's `validate_query` and an editor running `opentide lsp start` on `configurations.carbon_black_cloud.query`, and on hunts whose `system` is `carbon_black_cloud`, at the field name, with the field it is close to as the suggestion. The field list is the engine's Carbon Black process search catalog. A field far from every catalog field is not reported, because the catalog may not list it.

### Example

```text illustrative
`process_nmae` is not a Carbon Black Cloud process search field; did you mean `process_name`?
```

### How to fix

Use the suggested field (`process_name:cmd.exe`). If the field is right and Carbon Black accepts it, `opentide validate query --live` confirms it against the tenant; report the missing field to the language server's catalog (`catalogs/carbon_black/fields.toml`).

## chaining_relation_deprecated

A threat's chaining relation is a spelling its schema revision still accepts and a later one removes: `preceeds`, a misspelling of `precedes`, on `threat::1.0`.

Severity: warning. Reported by `opentide validate` (schema check); fails `--strict`.

### Example

```yaml
metadata:
  schema: threat::1.0
threat:
  chaining:
    - relation: sequence::preceeds   # deprecated: write sequence::precedes
      vector: 00000000-0000-4000-8001-000000000002
```

### How to fix

Write the relation `<stage>::<relation>` the warning's `suggestion` names (`sequence::precedes`). `threat::1.0` pins `chaining_relations::1.0`, which has only `preceeds`; `precedes` is a relation of `chaining_relations::2.0`, which `threat::1.1` pins. To move a threat to `threat::1.1`, set `metadata.schema: threat::1.1` and rewrite each `preceeds` to `precedes`: on `threat::1.1` the misspelling is [`chaining_relation_unknown`](#chaining_relation_unknown) with `sequence::precedes` as its suggestion.

## chaining_relation_unknown

A threat's chaining relation is not a relation of the `chaining_relations` contract its schema revision pins.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
threat:
  chaining:
    - relation: sequence::succeds
      vector: 00000000-0000-4000-8001-000000000002
```

### How to fix

Write the relation as `<stage>::<relation>` (`sequence::succeeds`), a relation of the `chaining_relations` vocabulary; the bare relation (`succeeds`) is accepted as a shorthand. `help` names the closest relation, scoped. A relation of another stage (`support::precedes`) is not a relation.

Two relations depend on the schema revision: `threat::1.0` pins `chaining_relations::1.0`, where `preceeds` is valid (with [`chaining_relation_deprecated`](#chaining_relation_deprecated)) and `precedes` is not; `threat::1.1` pins `chaining_relations::2.0`, where `precedes` replaces the misspelling and `sequence::preceeds` is this error, with `sequence::precedes` as its suggestion.

## changed_diff

`share push --changed` could not calculate which objects changed.

Exit 1, as `failure.code` and `preflight`. The message says why.

### Example

```bash
opentide share push --changed
```

### How to fix

Fetch enough history for the diff (`fetch-depth: 0` in GitHub Actions), or select objects with `--uuid`, `--type` or `--file`.

## changed_on_pull_request

`share push --changed` does not run on a pull request.

Exit 1, as `failure.code` and `preflight`. Objects are shared once they are merged.

### Example

```bash
opentide share push --changed
```

### How to fix

Run it on the default branch after the merge.

## changed_outside_ci

`share push --changed` runs only in CI, where the diff it shares is known.

Exit 1, as `failure.code` and `preflight`.

### Example

```bash
opentide share push --changed
```

### How to fix

Run it in GitHub Actions, GitLab CI or Azure Pipelines, or select objects with `--uuid`, `--type` or `--file`.

## command_failed

The command failed for a reason no more specific code covers.

Exit 1, as `failure.code`. `message` and `error` say what went wrong.

### Example

```bash
opentide deploy --strategy PREVIEW --all --platform sentinel
```

### How to fix

Read `message`. Run the command again with `--debug` to see the log lines that led to it.

## compile_empty_block

A block the rule needs is present but empty, so the platform cannot read a value from it.

Severity: error. Reported by `opentide deploy --dry-run` (and a real deploy) for one rule on one platform; the dry run lists the rule as failed and exits 1. An empty YAML block (`response:` with nothing under it) loads as nothing.

### Example

```text illustrative
error[compile_empty_block]: 'response' is empty, so Sentinel cannot read 'alert_severity'
  ╭─▶ objects/rules/sentinel-kql-rule.yaml
  ╰─ help: set response.alert_severity, or configurations.sentinel.alert.severity
```

### How to fix

Fill the block with the keys the help names, or delete it when the platform block sets the value itself (`configurations.sentinel.alert.severity`).

## compile_failed

The platform's compiler rejected the rule for a reason opentide cannot name more precisely.

Severity: error. Reported by `opentide deploy --dry-run` (and a real deploy) for one rule on one platform; the dry run lists the rule as failed and exits 1. The message quotes what the compiler said.

### Example

```text illustrative
error[compile_failed]: Sentinel cannot compile this rule: …
  ╰─▶ objects/rules/lsass-access.yaml
```

### How to fix

Read the quoted reason and fix the rule's platform block. Run `opentide validate --file <path>` first; if the rule validates and still fails here, add `--debug` and open an issue.

## compile_invalid_rule

The rule does not load as a detection rule the platform can compile.

Severity: error. Reported by `opentide deploy --dry-run` (and a real deploy) for one rule on one platform; the dry run lists the rule as failed and exits 1. The message is the data model's own error.

### Example

```text illustrative
error[compile_invalid_rule]: …
  ╰─▶ objects/rules/lsass-access.yaml
```

### How to fix

Run `opentide validate --file <path>` on the rule: it reports the same problem as a code frame at the line, with a fix when one is safe.

## compile_invalid_value

A setting in the rule's platform block holds a value the platform cannot use.

Severity: error. Reported by `opentide deploy --dry-run` (and a real deploy) for one rule on one platform; the dry run lists the rule as failed and exits 1.

### Example

```text illustrative
error[compile_invalid_value]: configurations.sentinel.alert.suppression is true
  ╭─▶ objects/rules/lsass-access.yaml
  ╰─ help: set it to false or a duration such as PT1H
```

### How to fix

Set the value the help names. Durations are ISO 8601 (`PT1H`, `P1D`).

## compile_missing_field

A rule's Sentinel block lacks a setting Sentinel needs to build the alert rule.

Severity: error. Reported by `opentide validate` (the `schema` check compiles each rule a deploy would send) and by `opentide deploy --dry-run` (and a real deploy) for one rule on one platform; the dry run lists the rule as failed, and both exit 1. The message names the key (`configurations.sentinel.grouping.alert is missing`) and the help says when it is required.

### Example

```text illustrative
error[compile_missing_field]: configurations.sentinel.scheduling.frequency is missing
  ╭─▶ objects/rules/lsass-access.yaml
  ╰─ help: required unless scheduling.nrt is true
```

### How to fix

Add the key under `configurations.sentinel` in the rule. The generated rule template, and a rule from `opentide new rule --platform sentinel`, show each one with its default.

## config_check_failed

opentide could not check this configuration file in the editor; the message says why. Its other findings are missing.

Severity: warning. Reported by the language server (`opentide lsp start`) on the first line of a file under `.opentide/configurations/` when the configuration check itself fails, for example because opentide raised an error while reading the parent instance's file. Nothing about the file is reported until the check runs again, so the file may still have problems `opentide validate` finds.

### Example

```text
opentide could not check this file: ImportError: cannot import name 'configuration_buffer_issues'
```

### How to fix

Run `opentide validate` in the workspace to see the file's findings and any error behind this one. If the message names an import or version error, the editor runs a different opentide than the one you installed: point the editor at it, or reinstall with `pip install --force-reinstall opentide`. Then edit the file or restart the language server to check it again.

## config_enum_unknown

A value is not one of those your deployment configuration declares.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
response:
  responders: Night Shift   # not declared under [[responders]]
```

### How to fix

Use one of the values the `expected` note lists, or declare the value in the matching `[[...]]` block (such as `[[responders]]`) of `deployment.toml` under `.opentide/configurations/`.

## config_parse

A configuration file could not be read as TOML.

Severity: error. Reported for `sharing.toml` by `opentide validate --check sharing-config` and `opentide share`, and for the platform files and `deployment.toml` under `.opentide/configurations/` by every command that reads them (`validate`, `info`, `deploy`, …), which then stops with exit 1 and `failure.code` `config_parse`.

### Example

```toml
[[tenants]
name = "prod"
```

### How to fix

Open the file at the line and column the diagnostic names and fix the TOML syntax there: an unclosed `[[` header, a missing quote, or a key written twice. Then run the command again.

## configuration

The workspace configuration files under `.opentide/configurations/` load.

Reported by `opentide doctor`. Fails when one does not parse; the message names the file and line. The checks that read the configuration are then skipped, so the broken file is reported once.

### Example

```text illustrative
✗ .opentide/configurations/platforms/sentinel.toml is not valid TOML: Expected '=' after a key (at line 4, column 9) · configuration
```

### How to fix

Fix the TOML at the line it names. `opentide explain config_parse` shows the common mistakes.

## cql_assignment_as

A CQL assignment names the output field and the function's as= parameter names it again.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_correlate_aggregate

A Next-Gen SIEM correlation rule combines correlate() with another aggregate function, which CrowdStrike does not allow.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_correlate_placement

CQL correlate() stands where its reference forbids: after an aggregate or a source function, inside another function's arguments, or with an aggregate in its queries.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_deprecated_function

CrowdStrike's reference marks the CQL function deprecated.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_duplicate_parameter

A CQL function parameter is given more than once.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_event_field_near_miss

A CQL field is a near miss of a field seen with the Falcon event the query pins with #event_simpleName.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_event_function_after_aggregate

A CQL eventSize(), eventInternals() or eventFieldCount() call comes after the first aggregate function, which LogScale refuses since 1.190.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_free_text_after_aggregate

A CQL free-text filter comes after the first aggregate function, which LogScale refuses since 1.190.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_link_outside_correlate

The CQL link operator &lt;=> appears outside the queries of correlate(), the only place it links fields.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_match_guard

A CQL match guard is an aggregate function; a guard must be a filter.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_missing_parameter

A CQL function call leaves out a required parameter.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_parameter_value

A literal CQL argument is not one of the parameter's allowed values, or is outside its bounds.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_parse_error

The CrowdStrike Query Language (CQL) query does not parse.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_regex_flag

A CQL regex literal has a flag other than d, g, i, m or F.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_regex_group_under_or

A CQL regex with named groups is an operand of or, where LogScale extracts none of its fields.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_removed_function

The CQL function was removed from LogScale and Next-Gen SIEM no longer runs it.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_string_escape

A CQL string has an escape LogScale does not translate; it keeps the backslash and the character.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_unknown_event

The #event_simpleName value is not a Falcon sensor event the engine knows.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_unknown_field

A CQL field is a near miss of an ECS field, in a query for third-party data parsed to the CrowdStrike Parsing Standard.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_unknown_function

No CQL function has this name; function names are matched without regard to case.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_unknown_parameter

The CQL function has no parameter with this name.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## cql_unnamed_argument

A CQL function gets an argument without a name that it cannot take: a second one, or one when every parameter needs its name.

Reported by the analysis engine in a CQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [CQL reference](https://library.humio.com/crowdstrike-query-language/) describes the syntax and the commands the engine checks against.

## credential_unset

A tenant's setup names an environment variable that is not set, so the command stopped before it called the tenant.

Exit 1, as `failure.code` of `validate query --live`. `message` names the variables (`Splunk credentials are unset ($SPLUNK_TOKEN)`). Nothing is sent to the tenant, and no value is printed.

### Example

```bash
opentide validate query --live --platform splunk
```

### How to fix

Set the variables the message names in the environment the command runs in (a CI secret, or a `.env` file you load). Never write the value into the TOML. `opentide doctor` lists the unset variables of every tenant.

## credentials

Per configured tenant, whether every `$VARIABLE` its setup names is set.

Reported by `opentide doctor`. Warns when a variable is unset or empty, with `subject` as `platform/tenant`; skipped when the platform has no tenant. It never prints a value.

### Example

```text illustrative
! sentinel/prod: 1 of 2 variables unset: AZURE_CLIENT_SECRET · credentials
  → set AZURE_CLIENT_SECRET in the environment (or a .env file you load)
```

### How to fix

Set the variables it names in the environment the deploy runs in (a CI secret, or a `.env` file you load). Never write the value into the TOML.

## crowdstrike_rule_adopted

A CrowdStrike correlation rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `crowdstrike` block (crowdstrike-1.0); its `--json` row has `adopted: true` when the rule had no recorded id. Deploy ends every correlation rule's description with the line `opentide: <uuid>`.

Deploy looks the rule up by that line, compared exactly, in two cases:

- before it creates a rule with no id for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others);
- when the recorded rule is gone.

To look, it lists the tenant's correlation rules: the rule ids, 100 at a time (`GET queries/rules/v1`), then the rules themselves (`GET entities/rules/v1`). The marker must be the description's last non-empty line. A rule whose id is bound to another rule in deployment state never counts. Exactly one other rule held the marker, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another, and recorded its id as a create's. The listing is read once per tenant per run.

A rule deployed by an earlier release has no marker line until its next update writes one, so a copy such a release left without an id is not found. Neither is a rule whose marker line was removed or edited in the console.

### Example

```text illustrative
crowdstrike_rule_adopted: rule_id 0a1b2c3d4e5f40718293a4b5c6d7e8f1
```

### How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.

## crowdstrike_rule_duplicated

Several CrowdStrike rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `crowdstrike` block (crowdstrike-1.0). Deploy looked the rule up by its `opentide: <uuid>` description line (a rule with no recorded id, or a recorded rule that is gone) and more than one of the tenant's correlation rules held it. Nothing was written; the error's `ids` field lists them.

### Example

```text illustrative
crowdstrike_rule_duplicated: 2 CrowdStrike rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000051: 0a1b2c3d4e5f40718293a4b5c6d7e8f1, 0a1b2c3d4e5f40718293a4b5c6d7e8f2. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In the Falcon console, delete every rule the message names but one, or all of them, and deploy again.

## crowdstrike_rule_lookup_failed

The tenant's CrowdStrike rules could not be looked up by the rule's opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `crowdstrike` block (crowdstrike-1.0).

Deploy lists the tenant's correlation rules: the rule ids, 100 at a time (`GET queries/rules/v1`), then the rules themselves (`GET entities/rules/v1`) to find the one whose description ends with `opentide: <uuid>`. It does so before it creates a rule with no recorded id, and when the recorded rule is gone. The listing failed, for one of these reasons:

- CrowdStrike answered a request with a status other than 2xx;
- an answer could not be read (no `resources` list, or a rule with no `rule_id`);
- a read of the rules lacked an id that was asked for;
- the listing named no `meta.pagination.total`, or a negative one;
- a page of ids ended short of that total;
- the listing was not at its end after 100 pages.

The same code is reported when:

- the adoption's rule id is not a UUID: it "is not a UUID, so no marker can name it";
- the ids other rules bind on the tenant are not known, so a rule carrying the marker could be another rule's;
- a rule found by its marker answered not found when the request was sent to it.

Deploy never creates a rule it could not look up, so a copy is never doubled. Credentials the tenant refuses (the sign-in, or a `401` for a new token too) stop the tenant instead (`authentication_failed`), as does a tenant that does not answer (`tenant_unreachable`, `tenant_timeout`). A listing that failed is not kept: the tenant's next rule lists again.

The same code is reported when CrowdStrike answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

### Example

```text illustrative
crowdstrike_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the CrowdStrike correlation rules of tenant "falcon-eu" could not be listed (Was not able to list rules (listing the correlation rule ids) against tenant falcon-eu - Error Code 500)
```

### How to fix

Run the deploy again. If it keeps failing, check that the API client may read correlation rules.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## crowdstrike_unsupported

Retired in engine 0.12.0; CrowdStrike queries are now checked as CQL: see the `cql_*` codes.

Severity: warning, while it was reported. CrowdStrike queries were not validated, and the engine said so rather than fake it.

Until engine 0.12.0, the analysis engine reported it as a warning on a CrowdStrike rule's `crowdstrike` block: an editor running `opentide lsp start` and `opentide tui` showed it. Engine 0.12.0 checks the query as the CrowdStrike Query Language (CQL) instead, and reports what it finds with the `cql_*` codes (`opentide explain` lists them). No command reports `crowdstrike_unsupported` now.

### Example

```bash
opentide explain cql_unknown_function
```

### How to fix

Nothing to fix: no command reports this code any more. A suppression list or SARIF baseline that names it can drop it.

## cve_lookup_unavailable

A threat lists CVE identifiers, but Vulnerability-Lookup could not be reached to check them.

Severity: warning. Reported by `opentide validate --check cve`; fails `--strict`.

### Example

```yaml
threat:
  cve: [CVE-2024-3094]   # checked while the lookup service is unreachable
```

### How to fix

Check network access to https://vulnerability.circl.lu (or the configured lookup URL and any proxy), then run `opentide validate --check cve` again. The identifiers themselves were not judged: the check failed open.

## datadog_calculated_field

A Datadog calculated field is set on a rule with no `schedule`, has no `name` or `expression`, or shares its name with another.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). `calculated_fields` defines fields computed from each log (`expression: lower(@domain)`), which the queries read as `#name`. Datadog takes them on scheduled rules only ("Calculated fields are only allowed for Cloud SIEM scheduled rules"), and checks each expression when the rule is sent.

### Example

```yaml
configurations:
  datadog:
    calculated_fields:
      - name: dom
        expression: lower(@domain)
```

### How to fix

Add a `schedule` to the block, or remove `calculated_fields` and search the attribute itself.

## datadog_calculated_field_in_rule

A detection rule's query names a calculated field (`#name`): real-time detection rules have none, so the clause never matches.

Severity: warning. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

Calculated fields are defined in a Log Explorer view; a real-time detection rule evaluates incoming logs, which carry none. Datadog takes the rule, but the clause never matches: `#env:probe` matches no event where `env:probe` does (probes `hash_tag` and `hash_tag_wildcard`, #1918). In a `.datadog` file (profile `search`) `#name` is allowed.

### Example

```datadog
#duration_ms:>500
```

### How to fix

Use the attribute the calculated field is computed from (`@duration:>500000000`), or, for a tag, write it without `#` (`env:prod`).

## datadog_case_name

A Datadog rule with more than one case leaves a case unnamed, or names two cases alike.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A block with one case may leave it unnamed. With two or more, Datadog refuses a rule whose case has no name or a blank one ("Case name cannot be empty when there are multiple cases"), and a rule with two cases of one name ("Case name must be unique"). The name shows in the signal and the notification, which tells the cases apart.

### Example

```yaml
configurations:
  datadog:
    cases:
      - name: many failures
        condition: a > 5
      - condition: a > 50
```

### How to fix

Give every case its own name: `name: very many failures` on the second case here.

## datadog_cidr

A Datadog `CIDR()` call does not name an `@attribute` first, has no block, or has an argument that is not an IPv4 or IPv6 CIDR block.

Severity: error. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

`CIDR(@attribute, block, …)` matches an IP attribute inside any of the blocks. The first argument is an attribute (with `@`); each block is an IPv4 or IPv6 address with an optional prefix length (`10.0.0.0/8`, `fc00::/7`), within 32 or 128.

### Example

```datadog
CIDR(network.client.ip, 10.0.0.0/8)
CIDR(@network.client.ip, 10.0.0.300)
```

### How to fix

Name the attribute with `@` and write each block as an address and prefix: `CIDR(@network.client.ip, 10.0.0.0/8)`.

## datadog_cidr_as_value

A detection rule's query writes a CIDR block as a value (`@ip:10.0.0.0/8`), which is compared as text and never matches an address: use `CIDR(@ip, 10.0.0.0/8)`.

Severity: warning. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

A value is compared as text: `@network.client.ip:192.168.0.0/16` matches only the text `192.168.0.0/16`, never an address in that block (probe `cidr_as_value`, #1918). The `CIDR()` function tests the block: `CIDR(@network.client.ip, 192.168.0.0/16)` matches `192.168.1.10` (probe `cidr_function`).

### Example

```datadog
@network.client.ip:192.168.0.0/16
```

### How to fix

Use `CIDR()`: `CIDR(@network.client.ip, 192.168.0.0/16)`. It takes several blocks: `CIDR(@network.client.ip, 10.0.0.0/8, 192.168.0.0/16)`.

## datadog_comparison_without_colon

A Datadog comparison is written without its colon (`@port>400`): Datadog accepts it but never matches it; write `@port:>400`.

Severity: error. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

A comparison goes right after the field's colon. Without it Datadog takes the query, in a rule and in Logs Search, but no event matches it: a rule with `@port>400`, or `port>400`, never fires on `port: 443` (probes `comparison_no_colon` and `comparison_no_colon_tag`, #3411). The engine reports it as an error on purpose, since such a rule never fires. The engine reports a word followed by one comparison and a value that starts with `@` or is a number.

### Example

```datadog
@scamalytics.risk_score>50
```

### How to fix

Put the colon between the field and the comparison: `@scamalytics.risk_score:>50`.

## datadog_concurrent_modification

The Datadog rule changed between deploy's read and its update.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). An update sends the `version` the `GET` returned; Datadog answers a stale version with `409` (`{"error": {"code": "ConcurrentModification"}}`). Someone or something changed the rule meanwhile. Through 1.2 opentide read a `401` on an update as this code; a `401` is now a refused key (`datadog_tenant_unauthorized`).

### Example

```text illustrative
datadog_concurrent_modification: Datadog rule abc-def-ghi changed after deploy read it (HTTP 409 on the update, which carries the version read): run the deploy again
```

### How to fix

Deploy again. If the rule keeps changing, find what else edits it (the UI, Terraform) and stop it.

## datadog_condition

A case's condition does not parse, names an unknown query, does not suit the method or the window, or a query is in no condition.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A condition compares query names with numbers or with other queries (`>`, `>=`, `<`, `<=`), joined by `&&` or `||` and grouped by parentheses: `(failed > 10 || denied > 10) && success > 0`. One upper-case `THEN` orders two conditions: `failed > 4 THEN success > 0`. The query name comes first (Datadog allows `a > 3`, not `3 < a`). Datadog refuses `=`, `==`, `!=`, `!`, `and`, a lower-case `then`, a second `THEN`, signs and exponents, and `THEN` when `detection.window` is `0`.

Each method has its own rule. `threshold` cases need a condition, and compare with whole numbers (Datadog refuses `a > 0.5`). `anomaly` cases may have none; a condition compares with a percentile, `0.95`, `0.99`, `0.995` or `0.999`, using `>` or `>=`. `new_value` cases take none. Every query is used by at least one condition, on either side of a comparison: Datadog refuses a rule with a query no case uses (reported at the query).

### Example

```yaml
configurations:
  datadog:
    queries:
      - name: failed
        query: source:okta @evt.outcome:FAILURE
    cases:
      - condition: 3 < failed
```

### How to fix

Put the query name first (`failed > 3`), name a query the block has, use every query in some case, and under `anomaly` compare with one of the four percentiles.

## datadog_condition_mixed

A condition mixes `&&` and `||` without parentheses, and Datadog does not document their precedence in a condition.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `datadog` block (`platform::datadog::1.0`). Datadog documents both operators but not which binds tighter in a case condition, so `a > 1 || b > 1 && c > 1` may not mean what it reads as. Parentheses settle it: `(a > 1 || b > 1) && c > 1` is not reported, nor are two sides of `THEN` that each keep to one operator. It is an advisory: the rule validates and deploys.

### Example

```yaml
configurations:
  datadog:
    cases:
      - condition: a > 1 || b > 1 && c > 1
```

### How to fix

Add parentheses (`a > 1 || (b > 1 && c > 1)`), split the condition into two cases, which Datadog tests in order, or keep to one operator.

## datadog_create_confirmed

A Datadog create went unconfirmed, and the org's rules held the rule it made: its id is recorded.

Severity: warning. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The create timed out, the connection was reset, or Datadog answered `5xx`. Deploy then listed the org's custom rules and found exactly one tagged `opentide_uuid:<uuid>` with the rule's uuid, so it recorded that rule's id as the create's, and sent nothing again.

### Example

```text illustrative
datadog_create_confirmed: the create of 'Okta brute force followed by a successful login' was not confirmed, and the org's rules hold one tagged opentide_uuid:2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11: Datadog rule abc-def-ghi, whose id is recorded
```

### How to fix

Nothing to fix: commit the updated `.opentide/states/deployment/` shard. The next deploy compares the recorded rule with the block and updates it if they differ.

## datadog_create_unconfirmed

A Datadog create got no answer, or a server error, and deploy could not find out whether it happened.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The create timed out, the connection was reset, or Datadog answered `5xx`, so Datadog may have created the rule without its id reaching opentide. Deploy then lists the org's custom rules to look for one tagged `opentide_uuid:<uuid>` (`datadog_create_confirmed`, `datadog_rule_duplicated`); this code is reported when that listing fails (its error is the line's `listing`), or when no rule was listed and the create sent once more went unanswered too. Deploy sends a create at most twice.

### Example

```text illustrative
datadog_create_unconfirmed: the create of 'Okta brute force followed by a successful login' got HTTP 503, so Datadog may have created it with an id opentide does not know
```

### How to fix

Look for the rule by its name, or by the tag `opentide_uuid:<uuid>`, in Datadog. Delete it and deploy again, or record its id under `platforms.datadog.<tenant>` in `.opentide/states/deployment/<uuid>.json` and commit it. If there is none, deploy again.

## datadog_curly_quote

A Datadog search holds a curly quote, which is not a quote: the words around it are searched as separate terms.

Severity: warning. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

Only the straight double quote `"` delimits a phrase. Text pasted from a document often carries `“` and `”`, which Datadog searches as part of the words.

### Example

```datadog
@evt.name:“Console Login”
```

### How to fix

Use straight double quotes: `@evt.name:"Console Login"`.

## datadog_detached_operator

A Datadog exclusion `-` is followed by a space.

Severity: warning. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

The exclusion is written against what it excludes. With a space after it, a reader cannot tell what is excluded, and the docs never write it so.

### Example

```datadog
- @login_type:k
```

### How to fix

Remove the space: `-@login_type:k`.

## datadog_detection_option

A `detection` key the method does not take, or a `new_value` setting Datadog refuses.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). `learning` goes with `new_value`, `anomaly` and `impossible_travel`; `forget_after` and `learning_threshold` with `new_value`; `bucket` and `tolerance` (a whole number, 1 to 5) with `anomaly`; `baseline_user_locations` and `detect_ip_transitions` with `impossible_travel`. `threshold` takes only `method` and `window`.

A `new_value` rule has no `window` (Datadog refuses one), needs `forget_after`, at least as long as `learning`, and learns either for a duration (`learning`) or until a value is seen a number of times (`learning_threshold`, `0` or `1`), not both. An `impossible_travel` rule with `baseline_user_locations: false` sets no `learning`, which is the baseline's duration.

### Example

```yaml
configurations:
  datadog:
    detection:
      method: new_value
      window: 5m
      forget_after: 7d
```

### How to fix

Remove the key, or use the method it belongs to. A `new_value` rule needs `forget_after`, no shorter than `learning`.

## datadog_duration

A duration is not one of the values its key accepts.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). `detection.window`, `signal.keep_alive` and `signal.max_duration` take `0`, `1m`, `5m`, `10m`, `15m`, `30m`, `1h`, `2h`, `3h`, `6h`, `12h` or `1d`. Under `anomaly`, `detection.window` is `30m` only (its default): Datadog stores 30 minutes on every anomaly rule, whatever is sent, so another value would never match what the tenant holds. `detection.bucket` takes `5m`, `10m`, `15m`, `30m`, `1h` or `3h`. `detection.learning` takes `0d` to `30d` under `new_value`, `1h`, `6h`, `12h`, `1d`, `2d`, `7d` or `14d` under `anomaly`, and `1d` to `30d` under `impossible_travel`. `detection.forget_after` takes `1d` to `30d`. Datadog's API takes only these values.

### Example

```yaml
configurations:
  datadog:
    detection:
      window: 7m
```

### How to fix

Pick the nearest value the key takes: `5m` or `10m` here. Under `anomaly`, remove `window` or write `30m`.

## datadog_duration_in_rule

A detection rule's comparison carries a duration unit (`@duration:>1s`): a rule never matches it; write the number in the attribute's own unit.

Severity: warning. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

The Log Explorer converts a duration unit (`ns`, `us`, `ms`, `s`, `m`, `h`, `d`, `w` and their spellings) to the attribute's own unit, so `@duration:>1s` finds the logs that took over a second there. A detection rule does not: Datadog takes the rule, but neither the comparison nor a range with units ever matches (probes `duration_unit_s`, `duration_unit_ms` and `range_duration_units`, #1918), while `@duration:>1000000000` does.

### Example

```datadog
@duration:>1s
@http.elapsed:[100ms TO 2s]
```

### How to fix

Write the number in the attribute's unit. Datadog's standard `@duration` is in nanoseconds: `@duration:>1000000000` for one second.

## datadog_full_text_in_rule

A detection rule's query searches every attribute with `*:term`, which Datadog refuses in a detection rule (`The syntax *: is not supported here`).

Severity: error. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

Datadog's search syntax page documents `*:term` for Log Management's searches, and Logs Search takes it, but a detection rule refuses it with a 400 (`The syntax *: is not supported here`, probes `star_field_term` and `star_field_number`, #3412). `*:*` (every event) is not reported. In a `.datadog` file (profile `search`) `*:term` is allowed.

### Example

```datadog
*:mimikatz
```

### How to fix

Name the attribute the term is in: `@process.command_line:*mimikatz*`.

## datadog_lowercase_operator

A lower-case `and`, `or` or `not` stands between field clauses or in a value group, where Datadog reads it as a search term, not an operator.

Severity: warning. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

Operators are upper case only. A lower-case `or` between two field clauses is a free-text term joined to both by AND; in a value group it is a value. Between free-text words it is just a word, and is not reported (`not enough attributes`).

### Example

```datadog
@login_type:(k OR n or E)
```

### How to fix

Write the operator in upper case: `@login_type:(k OR n OR E)`.

## datadog_measure

A query sets more than one measure, or a measure does not match the method.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A query sets at most one of `count_distinct`, `sum`, `max` and `new_value`; with none it counts events. `new_value` lists one to five fields and goes with `method: new_value`, and every query of a `new_value` rule sets it. An `impossible_travel` query takes no measure: it measures the distance between the locations of its `location` field (`@network.client.geoip` by default), and `location` goes with `impossible_travel` only.

### Example

```yaml
configurations:
  datadog:
    queries:
      - query: source:okta
        count_distinct: "@usr.email"
        sum: "@bytes"
```

### How to fix

Keep one measure per query, set `new_value` only under `method: new_value`, and `location` only under `method: impossible_travel`.

## datadog_message_template

A Datadog signal `message` holds a tag that is a conditional or a helper by its form, which Datadog's notification pages do not list.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `datadog` block (`platform::datadog::1.0`). Datadog's notification pages (a security rule's and a monitor's share one template language) list the conditionals `is_match`, `is_exact_match`, `if`, `is_alert`, `is_warning`, `is_recovery`, `is_warning_recovery`, `is_alert_recovery`, `is_alert_to_warning`, `is_no_data`, `is_no_data_recovery`, `is_priority`, `is_unknown`, `is_renotify` and `else`, and the helpers `eval`, `local_time`, `urlencode` and `raw`. `#` opens a conditional, `^` negates it and `/` closes it. A tag that starts with `#`, `^` or `/` followed by another word, or a word followed by quoted arguments, is read as one of them, so `{{#is_mtach "x" "y"}}` or `{{evl "1+1"}}` is a typo that Datadog may render as written. A backslash-escaped `\{{...}}` and the text of a raw block are not tags and are not read. A variable is never reported: `{{env}}` and `{{service.name}}` are tag variables whatever they are called. It is an advisory: the rule validates and deploys.

### Example

```yaml
configurations:
  datadog:
    message: |
      {{#is_mtach "@evt.name" "login"}}A login{{/is_mtach}}
```

### How to fix

Spell the conditional or helper as the page does, or, if the text is meant to show braces, wrap it in a raw block (`{{{{raw}}}}` ... `{{{{/raw}}}}`).

## datadog_method_unsupported

`detection.method` is not a detection method of `platform::datadog::1.0`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). The block takes `threshold`, `new_value`, `anomaly`, `impossible_travel`, `third_party` and `sequence`, written in lower case. `hardcoded` is the method of Datadog's own built-in rules: Datadog refuses to create one ("Cannot create rule with type log_detection & detection method hardcoded"), so no block can deploy it. Datadog no longer accepts new `signal_correlation` rules: to count other rules' signals, write a query `from: signals`, with `rules` naming them.

### Example

```yaml
configurations:
  datadog:
    detection:
      method: hardcoded
```

### How to fix

Use one of the six methods. To rebuild a built-in rule, write its query as a `threshold` rule.

## datadog_mixed_boolean

A Datadog search puts OR beside an AND, written or implied, without parentheses: AND binds tighter, so the AND group is one operand of the OR.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

In Datadog's search syntax, a space between two clauses is AND, and AND binds tighter than OR, in detection rules and in Logs Search alike (probes `or_then_and` and `implicit_and_then_or`, #1918). `service:x status:error OR warning` reads as `(service:x status:error) OR warning`: any log containing the word `warning` matches. The same holds inside a value group: `@SourceFileName:(*.exe OR *.rar *.7z)` asks for a name ending in both `.rar` and `.7z`, so `a.rar` is not matched. The query does what Datadog says it does, rarely what it seems to: a warning.

### Example

```datadog
service:azure-service-bus status:error OR warning
```

### How to fix

Add parentheses to say which you mean: `service:azure-service-bus status:(error OR warning)`.

## datadog_notification_alias

A case's `notify` names an alias the tenant does not define.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Also reported by `opentide deploy --dry-run` and `validate query --live` for a tenant the run reaches. An entry that starts with `@` is a Datadog handle and is sent as written; any other entry is an alias, which `[tenants.setup.notifications]` in `platforms/datadog.toml` maps to a handle. A dry run with no tenant shows an alias as `<tenant:notifications.ALIAS>`.

### Example

```toml
# platforms/datadog.toml: no secops alias for notify: [secops]
[tenants.setup.notifications]
soc = "@slack-soc-alerts"
```

### How to fix

Add the alias to the tenant's `notifications`, or write the `@handle` itself.

## datadog_ocsf_attribute

An `@ocsf.*` attribute is not an attribute of the Open Cybersecurity Schema Framework: OCSF fixes its attribute names, so a misspelling never matches an event.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Datadog Cloud SIEM puts an OCSF event under the dedicated `ocsf` attribute (`@ocsf.src_endpoint.ip`). Every name below it is OCSF's: an attribute of an event class at the root, then the attributes of the object each one holds (`src_endpoint` is a `network_endpoint`, which has `ip`, `port`, `hostname`). The engine checks each segment against the schema (OCSF 1.10: every class, object and attribute, with the Windows, Linux and macOS extensions' registry classes, objects and attributes such as `@ocsf.reg_key.path` and `@ocsf.process.euid`; a vendor's own extension is not in it) and, when the segment is one or two edits from a real one, names it. An array is addressed without an index (`@ocsf.evidences.actor.user.name`), and anything under `@ocsf.unmapped` is the producer's own, so it is not checked. A path that Datadog's own integrations write is not reported even where OCSF lacks it (the `tmp_*` scratch attributes, `@ocsf.metadata.environment.*`): a query on it matches. A warning, not an error, because an integration may add a field the schema does not have.

### Example

```datadog
@ocsf.src_endpoint.ipp:10.0.0.1
```

### How to fix

Write the attribute the schema names (`@ocsf.src_endpoint.ip`), or put a field of your own under `@ocsf.unmapped`.

## datadog_ocsf_value

A literal compared with an OCSF enum attribute (`@ocsf.class_uid`, `@ocsf.severity_id`, any `*_id`) is not one of the values OCSF defines for it, so it never matches an event.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

An OCSF `*_id` attribute holds one number of a fixed list (`severity_id`: 0 to 6 and 99; `class_uid`: the uid of an event class, `3002` for Authentication; `type_uid`: `class_uid * 100 + activity_id`). A rule does not name the class it reads, so at the event root a value is reported only when no class has it. The name attributes whose list is closed (`@ocsf.class_name`, `@ocsf.category_name`) take the captions OCSF gives, compared without regard to case; the others (`@ocsf.severity`, `@ocsf.status`) carry a producer's own label when the id is 99 (Other), so they are not checked. A Windows, Linux or macOS extension's class is numbered from 100000 (`@ocsf.class_uid:201001` is Windows' Registry Key Activity) and is checked like a core one, so `@ocsf.class_uid:201099` is reported. The uids of a vendor's own extension (a `class_uid` from 400000, a `type_uid` from 40000000, a `category_uid` from 30) are not checked: OCSF's catalog does not hold them. A wildcard (`@ocsf.class_uid:30*`), a comparison (`>=4`) and a range (`[4 TO 6]`) are not checked.

### Example

```datadog
@ocsf.severity_id:7
```

### How to fix

Use a value OCSF lists: `@ocsf.severity_id:(4 OR 5)`. A caption written where the number goes (`@ocsf.severity_id:High`) belongs in the name attribute (`@ocsf.severity:High`) or is its number (`4`).

## datadog_or_free_text

A bare word follows `OR` right after a field clause (`@a:x OR y`): it is searched as free text, not as a value of the field; write `@a:(x OR y)`.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

OR does not carry a field over to the next word: `@evt.name:StopLogging OR DeleteTrail` is `@evt.name:StopLogging` or any log whose text holds `DeleteTrail`, so an event with `evt.name: DeleteTrail` is not matched (probe `value_or_full_text`, #1918). The engine reports the first bare word (no field, wildcard or quotes) that follows `OR` right after a field clause whose value is a term or a phrase.

### Example

```datadog
@evt.name:StopLogging OR DeleteTrail
```

### How to fix

Put the values in a value group: `@evt.name:(StopLogging OR DeleteTrail)`, or repeat the field: `@evt.name:StopLogging OR @evt.name:DeleteTrail`.

## datadog_parse_error

The Datadog search does not parse: an unbalanced bracket, a dangling operator, an empty group, a field with no value, two modifiers in a row, or an unclosed phrase.

Severity: error. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

Datadog refuses the query. The engine reports the first fault only: what follows it is not checked. Modifiers do not stack (`--a`, `NOT NOT a`, `-NOT a`), a field needs a value after its colon, and a space between a field and its colon makes the field free text, so the colon starts nothing. Nesting deeper than 1,000 groups is the same error.

### Example

```datadog
service:(web OR api
@usr.email:
@session.view.count :> 3
```

### How to fix

Close the bracket, give the field a value, write one modifier, and put the colon right after the field: `service:(web OR api)`, `@session.view.count:>3`.

## datadog_pipelines_only

A Datadog search uses Observability Pipelines syntax (`_exists_:`, `_missing_:`, a quoted field name), which log search does not read the same way.

Severity: warning. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

Observability Pipelines (VRL) has its own search dialect. In log search, existence is `@attribute:*`, absence `-@attribute:*`, and a field name is written bare, with what needs it escaped.

### Example

```datadog
_exists_:service
"service.status":disabled
```

### How to fix

Write the log search form: `service:*`, `service.status:disabled` (as a tag) or `@service.status:disabled` (as an attribute).

## datadog_query_name

A query name is not `[a-z][a-z0-9_]*`, or is a duplicate.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Conditions call queries by name. An unnamed query is called `a`, `b`, … by its position, so a query named `a` after an unnamed first query clashes with it. A `new_value` query may be named, as Datadog's own are; it is sent without a name when it has none.

### Example

```yaml
configurations:
  datadog:
    queries:
      - name: Failed-Logins
        query: source:okta @evt.outcome:FAILURE
```

### How to fix

Use lower-case letters, digits and underscores, starting with a letter (`failed_logins`), and give each query its own name.

## datadog_range

A Datadog range is malformed (a missing bound, a lower-case `to`), has an open bound (`*`) in a Logs Search, or mixes an inclusive and an exclusive bound.

Severity: error (a malformed range, an open bound in profile `search`); warning (mixed bounds). Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

A range is `[low TO high]` (inclusive) or `{low TO high}` (exclusive), with `TO` in upper case. A range that is never closed, or has no `TO`, is an error. `*` for an open end is taken by a detection rule but refused by Logs Search (`Found incomplete range query`, probes `range_open_upper` and `range_open_lower`, #3418), so it is an error in a `.datadog` file, a hunt and `opentide query` (profile `search`) only. `[1 TO 5}`, which mixes the two brackets, is a warning: Datadog does not document it.

### Example

```datadog
@http.status_code:[400 to 499]
@http.status_code:[400 TO 499}
@network.destination.port:[443 TO *]
```

### How to fix

Write `TO` in upper case and the same bracket on both ends: `@http.status_code:[400 TO 499]`. For an open end, write a comparison: `@network.destination.port:>=443` (`>443` for `{443 TO *}`, `<=5` for `[* TO 5]`).

## datadog_rate_limited

Datadog's rate limit held after the waits a deploy allows.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). A `429` is waited out for the seconds its `X-RateLimit-Reset` gives and sent again, at most three times. A reset more than 120 seconds away is not waited for. The rule fails; the next rule is tried.

### Example

```text illustrative
datadog_rate_limited: POST /api/v2/security_monitoring/rules: Datadog's rate limit resets in 600s, more than the 120s a deploy waits
```

### How to fix

Deploy again later, or deploy fewer rules in one run.

## datadog_regex

A Datadog search term holds `~` or `^`: the search syntax has no regular expression, fuzzy or boost operator.

Severity: error. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

Lucene's `foo~2` (fuzzy) and `foo^2` (boost) are not Datadog syntax, and `/…/` is not a regular expression: `/` is an ordinary character.

### Example

```datadog
@msg:foo~2
```

### How to fix

Use wildcards (`@msg:foo*`), or escape the character to search for it (`@msg:foo\~2`).

## datadog_request_failed

Datadog answered a rule's request with an error other than a refusal of the rule.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Any answer that is not `400` (`datadog_rule_invalid`), a refused key, a stale version or a rate limit: a `404` on a path, a `5xx` on an update or a read after its retries. The rule fails; the next rule is tried.

### Example

```text illustrative
datadog_request_failed: PUT /api/v2/security_monitoring/rules/abc-def-ghi: HTTP 500: Internal Server Error
```

### How to fix

Deploy again; if it persists, check Datadog's status page.

## datadog_rule_adopted

A Datadog rule with no recorded id was found on the tenant by its `opentide_uuid` tag, and adopted: its id is recorded.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`), in every run, when deployment state (and, in a pull or merge request run, the inflight id record) holds no id for the rule on the tenant. Before creating anything, deploy lists the org's custom rules (one listing per tenant per run) and looks for the tag `opentide_uuid:<uuid>` with the rule's uuid. Exactly one rule held it, so deploy took that rule as the rule's: it was read, updated when it differed (or disabled, or deleted, as the strategy says), and its id recorded as a create's. A staging run of a pull request whose recorded id was lost (a fork, a rerun before the record was published) therefore updates the rule it created before instead of creating a second one. A recorded rule gone from the tenant is looked up the same way before it is created again.

### Example

```text illustrative
datadog_rule_adopted rule_id=abc-def-ghi
```

### How to fix

Nothing to fix. If the rule found is not this rule's (someone copied the tag onto another rule), remove the tag `opentide_uuid:<uuid>` from that rule in Datadog, forget its id in `.opentide/states/deployment/<uuid>.json`, and deploy again.

## datadog_rule_default

The id a deployment state names is a Datadog default rule, which opentide never changes.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Datadog ships and maintains default rules (`isDefault: true`); they can be enabled and tuned, but not rewritten or deleted through opentide. Deploy checks before any write and refuses.

### Example

```text illustrative
datadog_rule_default: Datadog rule def-000-u7q is a default rule, which opentide never changes or deletes
```

### How to fix

Remove the id from `.opentide/states/deployment/<uuid>.json`: the next deploy creates a rule of its own.

## datadog_rule_duplicated

More than one of the org's rules holds a rule's `opentide_uuid` tag: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`) in two cases. Before a create: the rule has no recorded id on the tenant, and the org's custom rules hold several tagged `opentide_uuid:<uuid>` with its uuid (the lookup that `datadog_rule_adopted` reports when it finds one). After a create that went unconfirmed (the create timed out, the connection was reset, or Datadog answered `5xx`): the listing taken after it found several. Either way it records none, and sends nothing.

### Example

```text illustrative
datadog_rule_duplicated: 2 Datadog rules on this tenant carry the opentide marker of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11: abc-def-ghi, jkl-mno-pqr. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In Datadog, delete every rule the message names but one and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.

## datadog_rule_invalid

Datadog refused the rule: its validation, or a write, answered `400`.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Also reported by `validate query --live` on a block. Every create and update is first sent to `POST /security_monitoring/rules/validation`, so an invalid rule is reported before anything changes. The finding lists Datadog's `errors[]`.

### Example

```text illustrative
datadog_rule_invalid: POST /api/v2/security_monitoring/rules/validation: HTTP 400: Invalid query: unbalanced parenthesis
```

### How to fix

Fix what Datadog names, then run `opentide validate query --live --platform datadog` before deploying.

## datadog_rule_lookup_failed

Listing the org's rules to find a Datadog rule by its `opentide_uuid` tag failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`) for a rule with no recorded id on the tenant, or a recorded rule gone from it. Deploy looks the rule up by its tag before it creates it (`datadog_rule_adopted`), with `GET /api/v2/security_monitoring/rules`, every page of 100. The listing was refused (a non-2xx answer other than a refused key), stayed rate limited, answered something that is not a list of rules, or held more than 100 000 rules. Deploy never reads a failed listing as "no rule holds the tag", so the rule fails and nothing is written: a create then could make a second copy of a rule an earlier run made.

The same code is reported when Datadog answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete or a disable, the same answer is `datadog_request_failed`, and the id is kept too.

### Example

```text illustrative
datadog_rule_lookup_failed: the lookup of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11 by its opentide marker failed, so nothing was written: listing the org's rules to find the rule tagged opentide_uuid:2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11 failed, so it is not known whether Datadog already holds it; nothing was created: GET /api/v2/security_monitoring/rules?page%5Bsize%5D=100&page%5Bnumber%5D=0: HTTP 400
```

### How to fix

Read the listing's error at the end of the message. A rate limit passes: deploy again. Check that the application key can read detection rules (`security_monitoring_rules_read`). Once the listing answers, deploy again.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## datadog_rule_missing

The rule a deployment state names no longer exists on the Datadog tenant.

Severity: warning. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Under a DELETION or a DISABLEMENT status, the stored id's read answered `isDeleted: true`, or a `404` (to the read, the update or the `DELETE`) that the org's custom rules, listed after it (`GET /api/v2/security_monitoring/rules`, every page), confirm: the complete listing lacks the id. There is nothing to delete or disable, so the id is removed from the deployment state. A `404` the listing does not confirm (it still holds the id, or a page fails) is not this warning: Datadog's `404` body does not name the rule, so it may be a route's, and the rule fails (`datadog_request_failed`) and keeps its id.

### Example

```text illustrative
datadog_rule_missing: Datadog rule abc-def-ghi no longer exists on the tenant; its id is removed
```

### How to fix

Nothing to do; commit the updated `.opentide/states/deployment/` shard.

## datadog_rule_recreated

The rule a deployment state names was gone, and deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The stored id answered `404`, or `isDeleted: true`, so deploy created the rule anew and recorded its new id. A CI run that cannot persist deployment state does not create it (`deployment_state_unpersisted`).

### Example

```text illustrative
datadog_rule_recreated: Datadog rule abc-def-ghi no longer exists on the tenant; creating it again
```

### How to fix

Commit the updated `.opentide/states/deployment/` shard. If the rule was deleted on purpose, set the block's status to a DELETION status instead.

## datadog_rule_reference

A Datadog signals query's `rules` names no rule of the workspace with a `datadog` block, the rule itself, or a rule with no Datadog id on the tenant; or `rules` is on a query that is not `from: signals`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`), and by `opentide deploy` and `validate query --live` for the tenant they reach. A query `from: signals` counts other rules' signals; `rules` lists those rules by their UUID, and opentide sends the ids Datadog gave them on the tenant (`@workflow.rule.id`). Deploy sends the rules named first, in one run, and reads each id from the deployment state: a rule not yet deployed to the tenant is refused before any request. A dry run with no tenant shows each id as `<rule:UUID>`.

### Example

```yaml
configurations:
  datadog:
    queries:
      - name: brute_force
        from: signals
        rules: [00000000-0000-4000-8003-000000000999]
```

### How to fix

Name a rule of the workspace that has a `datadog` block, and deploy it to the tenant first (or in the same run).

## datadog_schedule

A Datadog schedule's `rrule` is not an RFC 5545 recurrence rule, its `timezone` is not an IANA time zone, or its `start` is not `YYYY-MM-DDThh:mm:ss`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A block with `schedule` is a scheduled rule: Datadog runs its queries on the recurrence `rrule` (`FREQ=HOURLY`, `FREQ=MINUTELY;INTERVAL=5`, `FREQ=DAILY;BYHOUR=6`), in `timezone`, from `start` if given. Datadog refuses an `rrule` it cannot read and a `timezone` it does not know (`Europe/Paris`, `UTC`).

### Example

```yaml
configurations:
  datadog:
    schedule:
      rrule: EVERY HOUR
      timezone: Paris
```

### How to fix

Write the recurrence in RFC 5545 form (`rrule: FREQ=HOURLY`) and an IANA zone name (`timezone: Europe/Paris`).

## datadog_sequence

A Datadog sequence has fewer than two or more than ten steps, a step named twice, a step condition over an unknown query, a query in no step, or a step after the first without `within`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Under `detection.method: sequence`, `detection.steps` lists the steps in the order they must happen: each has a unique `name`, a `condition` over the block's queries (`failed > 5`), and a `window`; every step after the first has `within`, the time the step may follow the one before it. Datadog takes two to ten steps, each window and each `within` under one day, and refuses a step it cannot place. The cases' conditions name steps, not queries.

### Example

```yaml
configurations:
  datadog:
    detection:
      method: sequence
      steps:
        - name: failures
          condition: failed > 5
          window: 10m
```

### How to fix

Add the step that must follow, with `within`: `- {name: success, condition: ok > 0, window: 5m, within: 30m}`.

## datadog_severity

A case severity is not one of Datadog's five statuses.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A case's `severity` is `info`, `low`, `medium`, `high` or `critical`, in lower case. Left out, it comes from `response.alert_severity`, else `info`.

### Example

```yaml
configurations:
  datadog:
    cases:
      - condition: a > 5
        severity: urgent
```

### How to fix

Use one of the five values, or leave `severity` out.

## datadog_signal_group_by

A `signal.group_by` field is in no query's `group_by`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Signals can only be grouped by a field the queries group their matches by. Which subset Datadog requires exactly is not documented; opentide asks that each field be in some query's `group_by`.

### Example

```yaml
configurations:
  datadog:
    queries:
      - query: source:okta
        group_by: ["@usr.email"]
    signal:
      group_by: ["@usr.id"]
```

### How to fix

Group the signals by a field the queries group by, or add the field to a query's `group_by`.

## datadog_site

A tenant's `site` is not a Datadog site, and no `api_url` is set.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The sites are `datadoghq.com`, `us3.datadoghq.com`, `us5.datadoghq.com`, `datadoghq.eu`, `ap1.datadoghq.com`, `ap2.datadoghq.com`, `uk1.datadoghq.com`, `ddog-gov.com` and `us2.ddog-gov.com`; calls go to `https://api.<site>`.

### Example

```toml
[tenants.setup]
site = "app.datadoghq.eu"
```

### How to fix

Write the site, not the web address (`datadoghq.eu`), or set `api_url` for a new site or a proxy.

## datadog_slash_regex

A Datadog search value is written as a regular expression (`/ab+c/`): the search syntax has none, so it is searched as that literal text.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Datadog's search syntax has no regular expression: `/` is an ordinary character, so `@x:/ab+c/` matches only the text `/ab+c/`, slashes included, and in a rule it never matches `abbc` (probe `slash_regex`, #1918). The engine reports a value that starts and ends with `/` and holds a character a pattern uses and a path does not (`+`, `|`, `$`, `.*`, `\d`, ...), so `@path:/var/log/` is not reported.

### Example

```datadog
@x:/ab+c/
```

### How to fix

Use wildcards (`*`, `?`) in a term, or list the values in a value group: `@x:(abc OR abbc)`.

## datadog_symbol_operator

`&&`, `||` or `!` stands as a Datadog search operator: Datadog reads them as AND, OR and NOT, but its docs list them as characters to escape; write AND, OR or NOT.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Between clauses, Datadog reads `&&` as AND, `||` as OR and `!` (touching what it negates) as NOT, in rules and in Logs Search alike (#1918), but its documentation lists them among the characters to escape, not the operators. Touching a term they are not what they look like: `a&&b` is AND between free-text words, but `@pa:y&&x` matches only the value `y&&x`, and `a||b` does not match `a` (probes `symbol_and_glued_free_text`, `symbol_and_glued_value`, `symbol_or_glued_free_text`). Where such an operator leaves the next field clause's colon in a value (`@pa:y&&@pb:y`), Datadog refuses the query: that is `datadog_unescaped_colon`. A space after `!` is a syntax error (`datadog_parse_error`).

### Example

```datadog
source:okta && @evt.outcome:FAILURE
!@evt.name:ConsoleLogin
@pa:y&&x
```

### How to fix

Write the operator: `source:okta AND @evt.outcome:FAILURE`, `NOT @evt.name:ConsoleLogin` or `-@evt.name:ConsoleLogin`. To search for the characters, escape them: `@pa:y\&\&x`.

## datadog_tag

A tag Datadog would refuse.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Also reported by `opentide deploy` for a tenant's `tags`. A tag starts with a letter or a digit, holds only ASCII letters, digits, `_`, `-`, `:`, `.` and `/`, does not end with `:`, and is at most 200 characters. Datadog refuses any other (`a b`, `env:`, `:x`, `é:x`). Upper case is allowed: Datadog keeps a rule tag as written (`Team:SecOps`), and only signals show it in lower case.

### Example

```yaml
configurations:
  datadog:
    tags: ["team identity"]
```

### How to fix

Write the tag with the allowed characters, and give a `key:` its value: `team:identity`.

## datadog_tenant_unauthorized

Datadog refused the tenant's API or application key.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Also reported by `validate query --live` and `opentide query`. Datadog answered `401` or `403`. Datadog answers `403` for a key it does not know, for an application key without the scopes opentide uses, and on the rules API while Cloud SIEM is not activated in the organisation; the message says so. The application key needs `security_monitoring_rules_read` and `security_monitoring_rules_write` (validation needs write), and `logs_read_data` for queries and for checking `.datadog` files live. The tenant's other rules are not attempted.

### Example

```text illustrative
datadog_tenant_unauthorized: tenant datadog-eu refused GET /api/v2/security_monitoring/rules/abc-def-ghi: HTTP 403 (Forbidden)
```

### How to fix

Check `$DD_API_KEY` and `$DD_APP_KEY`, the scopes of the application key, that the tenant's `site` is the organisation's, and that Cloud SIEM is activated (Security > Cloud SIEM in Datadog).

## datadog_tenant_unreachable

The Datadog tenant did not answer.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). DNS, TLS or a timeout stopped the request. The tenant's other rules are not attempted.

### Example

```text illustrative
datadog_tenant_unreachable: Cannot reach datadog tenant 'datadog-eu' at https://api.datadoghq.eu: dns error
```

### How to fix

Check the tenant's `site` or `api_url`, the network and the proxy, then deploy again.

## datadog_third_party

A Datadog third-party rule's query sets more than `query` and `group_by`, a case has no `query`, or a case of another method has one.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Under `detection.method: third_party`, each query is a root query: the logs the rule turns into signals, with only `query` and `group_by`. Each case matches those logs with a `query` of its own and sets the signal's `severity`; a case takes no `condition`. The logs no case matches raise a signal of `detection.default_severity`, which is required. Under any other method a case has a `condition` and no `query`.

### Example

```yaml
configurations:
  datadog:
    queries:
      - query: source:guardduty
        group_by: ["@detail.id"]
    detection:
      method: third_party
      default_severity: info
    cases:
      - severity: high
        condition: a > 0
```

### How to fix

Give each case a `query` in place of its `condition` (`query: "@detail.severity:>7"`), and keep only `query` and `group_by` on the root queries.

## datadog_third_party_cases_kept

A Datadog rule that is no longer `third_party` still holds its old third-party cases.

Severity: warning. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The rule on the tenant has third-party cases, and the block's `detection.method` is now another one. Datadog refuses an update that sends both kinds of cases, so deploy leaves the old ones out, and an update keeps what it leaves out. The warning says that the rule Datadog answered still has them, or that Datadog refused the update with a `400` (the rule then also fails).

### Example

```text illustrative
datadog_third_party_cases_kept: Datadog rule abc-def-ghi was updated, and still holds its old third-party cases. To replace it, deploy the rule once with a DELETION status, then with its own status again: Datadog then creates it under a new id
```

### How to fix

Replace the rule: deploy it once with a DELETION status, then with its own status again. The rule detects nothing between the two deploys, and the new rule has a new Datadog id, so earlier signals stay with the old one.

## datadog_unescaped_colon

A Datadog search value holds an unescaped `:`, which Datadog refuses: only a field's `:` stands unescaped; escape it (`\:`).

Severity: error. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

A field is everything before the first unescaped colon. A second one in a value is a syntax error on both Datadog APIs: a detection rule answers 400 (`mismatched input ':'`) and Logs Search refuses the query (probes `colon_in_value` and `colon_twice`, #3412). In a value group, `key:value` names another field, which Datadog refuses (`illegal field re-specification`, probe `group_field_respecification`) for every field but `tags`: `tags:(env:prod)` searches the tag `env:prod` (probe `tags_group_colon`). When `&&` or `||` touches the terms around it (`@pa:y&&@pb:y`), the next field clause's colon lands in the value: the message then says to put spaces around the operator.

### Example

```datadog
@usr.id:system:serviceaccount:x
@a:(b:c)
@pa:y&&@pb:y
```

### How to fix

Escape the colons: `@usr.id:system\:serviceaccount\:x`, `@a:(b\:c)`. Put spaces around an operator: `@pa:y && @pb:y`, or better `@pa:y AND @pb:y`.

## datadog_unescaped_special

A Datadog search term holds an unescaped `!`, or a value starts with an unescaped `-`, which Datadog reads as an exclusion: escape it with `\`.

Severity: error. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Inside a term, Datadog reads `!` as NOT of what follows: `@a:foo!bar` is `@a:foo` without the word `bar`, so it never matches the value `foo!bar` (probe `bang_inside_term`, #1918); the engine reports it as an error on purpose. Before a clause, touching it, `!` is NOT (`!@a:b`, see `datadog_symbol_operator`). A value cannot start with an unescaped `!` (`@a:!x`): Datadog refuses it (probe `symbol_not_after_colon`); put `!` before the field (`!@a:x`), or escape it (`\!`). A `-` before a value excludes it. `<`, `>`, `<=` and `>=` inside a term are literal characters (`@q:*<script*`, `@a:a<b`); only right after a field's colon are they a comparison (`@x:>=5`), and a negative number there is fine (`@x:>-1`).

### Example

```datadog
foo!bar
@x:-1
```

### How to fix

Escape the character (`foo\!bar`, `@x:\-1`) or quote the value (`@x:"-1"`). To exclude, put `-` before the field: `-@x:1`.

## datadog_unknown_attribute

A Datadog search field is a dotted bare key, searched as a tag, where an `@attribute` was probably meant.

Severity: hint. Reported by the analysis engine on a Datadog log search: in an editor on a `.datadog` file (`opentide lsp start`, profile `search`), and, once the `datadog` platform lands, on a detection rule's queries (profile `rule`).

A bare key (`host`, `service`, `env:prod`) searches a reserved attribute or a tag; an attribute of the log is written with `@`. A dotted bare key such as `evt.name` searches a tag named `evt.name`, which is rarely what was meant.

### Example

```datadog
evt.name:ConsoleLogin
```

### How to fix

Add `@` to search the attribute: `@evt.name:ConsoleLogin`. If the tag is meant, escape the dot (`evt\.name:ConsoleLogin`) to say so.

## datadog_wildcard_in_phrase

A `*` or `?` touches a word inside a quoted phrase, where it is a literal character, not a wildcard: the phrase never matches what it seems to.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Wildcards work in terms only. Inside quotes, `"*mimikatz*"` matches only text holding the asterisks themselves, so in a detection rule it never matches a command line that merely contains `mimikatz` (probes `phrase_wrapped_in_stars` and `wildcard_in_phrase`, #1918). Datadog takes the query, so this is a warning.

### Example

```datadog
"*mimikatz*"
```

### How to fix

Take the wildcard out of the quotes, escaping any space: `*mimikatz*`, `*my\ test*`.

## datadog_window_order

The signal durations do not fit the window: `detection.window` is longer than `signal.keep_alive` or `signal.max_duration`, `signal.keep_alive` is longer than `signal.max_duration`, or a threshold window of `0` keeps a signal open.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A signal would close before the window its cases are tested over ends, and Datadog refuses each of these. `keep_alive` defaults to `1h` and `max_duration` to `1d`, so a window of `2h` or more needs a longer `keep_alive`. An `anomaly` window is `30m`. A `new_value` rule has no window, so only the order of `keep_alive` and `max_duration` is checked there (`0` and `0`, as on Datadog's own rules, is fine). A `threshold` rule with `window: 0` needs `keep_alive: 0` and `max_duration: 0`.

### Example

```yaml
configurations:
  datadog:
    detection:
      window: 1h
    signal:
      keep_alive: 30m
```

### How to fix

Make `signal.keep_alive` and `signal.max_duration` at least as long as `detection.window`, and `max_duration` at least `keep_alive`, or shorten the window.

## defender_output_columns

A Defender custom detection must return the columns Defender requires.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## deploy_bulk_refused

`deploy` would change more rules on a tenant than `max_changed_rules` allows, and was not asked to.

Exit 2, as `failure.code`. Nothing was sent. `bulk` lists each tenant over the limit with the number of rules it would change.

### Example

```bash
opentide deploy --strategy RELEASE
```

### How to fix

A change this wide is usually a migration, a bulk rename or a reformat: check the diff first. Then pass `--allow-bulk`, or set `OPENTIDE_ALLOW_BULK=1` in CI, or raise `max_changed_rules` under `[deployment]` in `.opentide/configurations/deployment.toml` (`0` turns the guard off). `deploy --all` is exempt, except for the retirements of `--prune`.

## deployment_state_platform

A deployment state shard names a platform that stores no external ids.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```json
{"object_uuid": "…", "platforms": {"splunk": {"prod": "…"}}}
```

### How to fix

Remove that platform from the shard. Only the platforms the message lists keep vendor ids in deployment state.

## deployment_state_shape

A deployment state shard is not the JSON shape opentide writes.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```json
{"object_uuid": "00000000-0000-4000-8003-000000000001"}   # no platforms object
```

### How to fix

Restore the shard from version control, or delete it and let the next deploy write it again. A shard is `.opentide/states/deployment/<uuid>.json` with `object_uuid` and a `platforms` object of tenant to vendor id.

## deployment_state_uuid_mismatch

A deployment state shard's file name and contents name different rules.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```text illustrative
.opentide/states/deployment/00000000-0000-4000-8003-00000000000A.json   # not lowercase
```

### How to fix

Name each shard `<uuid>.json` with the rule's lowercase canonical UUID, keep one shard per rule, and make `object_uuid` inside it match the file name.

## deprecated_field

An object uses a field its schema marks as deprecated.

Severity: warning. Reported by `opentide validate` (schema check); fails `--strict`.

### Example

```yaml
metadata:
  old_field: value       # deprecated: use new_field
```

### How to fix

Move the value to the field the message names, then remove the deprecated one.

## doctor_checks_failed

At least one `opentide doctor` check failed.

Exit 1, as `failure.code`. Warnings and skipped checks never change the exit code. Under `--json`, `checks` lists every check with its `code`, `status`, `message` and `fix`.

### Example

```bash
opentide --json doctor
```

### How to fix

Run the fix printed under each `✗` line (or read each failed check's `fix` in JSON), then run `opentide doctor` again. `opentide explain <check code>` describes each check.

## drift_policy_invalid

The drift policy, `.opentide/configurations/drift.toml`, does not read, or is ambiguous.

Severity: error. Reported by `opentide validate` (its `configuration` check), by `opentide validate --watch` and in an editor running `opentide lsp start`, at the line and column of the fault in the file it is in (a layer's `drift.toml`); and by `opentide drift` and `opentide drift fix`, which stop with exit 2 before they read a tenant (`drift.policy::1.0`). A workspace without the file has the default policy (`default = "report"`, no rules) and is never reported. The causes:

- the file cannot be read (its permissions, bytes that are not UTF-8), or is TOML that does not parse: this is `drift_policy_invalid` for this file, not the `config_parse` of the others;
- an unknown key, at the top level or in a `[[policy]]` table: the keys are `default`, `inflight_max_age` and `policy`, and `kind`, `platform`, `tenant`, `fields` and `direction`;
- a `default` or `direction` that is not `report`, `tenant` or `repository`;
- an `inflight_max_age` that is not a whole number of days, at least 1;
- a `[[policy]]` table without `kind` or `direction`, or with a `kind` that is not an object kind (`rule`, `sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name`, `splunk_search_macro`);
- a `platform` that is not a platform identifier (lower case, as `--platform` takes it, a plugin platform included), or a Sysdig kind on a platform other than `sysdig` (`splunk_search_macro` on one other than `splunk`);
- an empty `platform`, `tenant` or `kind`, an empty `fields`, or a `fields` entry that is empty (it would cover every path) or is not a path pattern (`queries[].query`, `action.*`);
- a kind that supports one direction given the other: `sysdig_policy_name` is `repository` only, since opentide never renames a policy;
- two rules that overlap: the same kind and the same specificity (`fields`, then `tenant`, then `platform`, then `kind` alone), and each of `platform` and `tenant` unset in either rule or equal in both, and, for rules with `fields`, a pattern of one and a pattern of the other that both cover some path (`items[]` and `items[0]`, `a.*` and `a.b`, `queries` and `queries[0].query`). The direction would depend on the order of the file, so the file is refused before anything is compared.

### Example

```text illustrative
drift_policy_invalid: drift.toml: policy 1 and policy 2 overlap: both can match one difference of kind `rule` at the same specificity, so the direction is ambiguous
```

### How to fix

Read the message: it names the rule (`policy 1` is the first `[[policy]]` table of the file) and the key at fault, and the diagnostic points at it. For an overlap, narrow one of the two rules (`platform`, `tenant` or `fields`) so that they no longer match one difference, or delete one. Rules of different specificity may overlap: the most specific one wins, so a `fields` rule can carve an exception out of a `platform` rule, and a `platform` rule out of a `kind` rule.

## duplicate_id

Two object files carry the same UUID.

Severity: error. Reported by `opentide validate` (id-uniqueness check).

### Example

```text illustrative
objects/rules/a.yaml     metadata.uuid: 00000000-0000-4000-8003-000000000001
objects/rules/a-copy.yaml metadata.uuid: 00000000-0000-4000-8003-000000000001
```

A signal definition's `uuid` is an identifier like `metadata.uuid`: it may not repeat another definition's or an object's. UUIDs compare without regard to case. The finding is on every use after the first in index order (the families `threat`, `objective`, `rule`, the files of a family by path, then an object's `metadata.uuid` before its signals in list order), at `metadata.uuid` or `objective.signals[i].uuid`. A later definition is not in the signal library, so a binding of the UUID resolves to the first use, or is `invalid_ref` when that is not a definition.

### How to fix

Give the copy a fresh UUID v4. A copied file is the usual cause. Keep the UUID on the object that is already deployed or referenced, since references and deployment state follow the UUID.

## duplicate_name

Two `sharing.toml` blocks share a name.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
[[misp]]
name = "misp-prod"

[[misp]]
name = "misp-prod"
```

### How to fix

Give each block a unique `name`; `share --target` selects blocks by it.

## duplicate_signal

An entry of `objective.signals` on an `objective::1.1` document binds a signal (`reuse`) that an earlier binding of the same objective already names.

Severity: error. Reported by `opentide validate` (schema check), at `objective.signals[i].reuse`, on the later binding; the context holds `entry`, the position of the earlier one.

### Example

```yaml
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-00000000020a
    - reuse: 00000000-0000-4000-8099-00000000020A   # the same signal: case is ignored
```

### How to fix

Remove the second binding. A signal counts once toward an objective however often it is written.

## ecs_type_mismatch

The operation cannot apply to the field's type, from ECS or from the columns visibility.toml declares for the index.

Reported by the analysis engine in an ECS field query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ECS field reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference) describes the syntax and the commands the engine checks against.

## ecs_unexpected_event_type

The `event.type` value is not one the Elastic Common Schema expects for the `event.category` the same query selects.

Reported by the analysis engine in an ECS field query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ECS field reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference) describes the syntax and the commands the engine checks against.

## ecs_unknown_field

The field is not in the Elastic Common Schema, on indices that use it, nor declared for the index in visibility.toml; ECS allows custom fields.

Reported by the analysis engine in an ECS field query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ECS field reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference) describes the syntax and the commands the engine checks against.

## ecs_unknown_value

The value is a near miss of one the Elastic Common Schema allows for the field, such as `event.category`, on indices that use it.

Reported by the analysis engine in an ECS field query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ECS field reference](https://www.elastic.co/docs/reference/ecs/ecs-field-reference) describes the syntax and the commands the engine checks against.

## elastic_dataset_not_declared

The index pattern is not one the workspace declares in visibility.toml.

Severity: warning. Reported by the analysis engine on an Elastic rule (`elastic`): its `index`, a threat match's `index`, or an ES|QL `FROM`. `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it, with the query's findings; `opentide validate` does not fail on it. It is opt-in: only a workspace whose `visibility.toml` has at least one `elastic` log source gets it, for an index pattern no log source names, whether or not the engine knows it otherwise. An Elastic log source's `name` is its index pattern or data stream; data views are not declared. A declared pattern covers the patterns inside it: `logs-*` covers `logs-azure.*`.

### Example

```toml
[[logsources]]
name = "logs-endpoint.events.*"
description = "Elastic Defend endpoint data."
system = "elastic"
```

```yaml
configurations:
  elastic:
    index:
      - winlogbeat-*   # not declared for elastic
```

### How to fix

Correct the pattern, or declare it: add an `elastic` log source whose `name` is the index pattern in `visibility.toml`. The editor applies the change as you type it; the CLI reads the file on its next run. See [The datasets a log source fills](../usage/configuration.md#the-datasets-a-log-source-fills).

```toml
[[logsources]]
name = "winlogbeat-*"
description = "Windows event logs shipped by Winlogbeat."
system = "elastic"
```

## engine_unavailable

The analysis engine (the Rust module compiled into opentide) does not load, so the command cannot check queries or serve the language server.

Exit 1, as `failure.code`, from `opentide validate query` (offline), `opentide lint` (its `queries` check) and `opentide lsp start`; an error issue of the `queries` check in `opentide validate`, whatever `--queries` says but `off`; and the `analysis_engine` check of `opentide doctor`. The check is never skipped: a missing engine fails the command.

### Example

```text illustrative
error: The opentide analysis engine does not load: cannot import name '_native' from 'opentide'
  help: reinstall opentide: pip install --force-reinstall opentide
```

### How to fix

The engine is part of the opentide package: each opentide wheel carries it, compiled for its platform, and there is nothing else to install. Reinstall opentide with the command it prints, in a clean environment (`uv tool install --reinstall opentide` for a uv tool install). When pip builds opentide from source instead of downloading a wheel, your platform has no prebuilt wheel and the build compiles the engine: install a Rust toolchain (https://rustup.rs) and reinstall, or report the platform at https://github.com/opentidehq/opentide/issues.

## eql_argument_type

A literal has a type the EQL verifier rejects in this position.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_case_sensitive

The comparison is case-sensitive; the case-insensitive form may be meant.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_expression_depth

The expression nests deeper than Elasticsearch accepts.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_field_comparison

Both sides of a comparison read fields, which EQL does not support.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_function_arity

An EQL function is called with the wrong number of arguments.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_literal_wildcard

A wildcard character is compared literally; use : or like for a pattern.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_maxspan_lookback

A sequence maxspan is longer than the rule's lookback.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_maxspan_missing

A sequence has no maxspan, so partial sequences are held until they expire.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_maxspan_unit

A sequence maxspan uses a unit Elasticsearch does not accept.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_maxspan_window

A sequence maxspan is longer than the rule's interval plus lookback, so the rule cannot see whole sequences.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_nested_comment

Elasticsearch nests /* */ comments; the comment ends later than it looks.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_not_boolean

A string or number literal is used as a condition.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_parse_error

The EQL query does not parse.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_regex

The regular expression trips a Lucene RegExp pitfall.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_runs_ignored

A decimal runs count is truncated by Elasticsearch.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_unknown_function

The EQL function is not in the Elasticsearch function catalog.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_unsupported

Elasticsearch EQL does not support this construct (pipes, relationships, ...).

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## eql_until_term

runs or a missing-event term ![ ] is not allowed on until.

Reported by the analysis engine in an EQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [EQL reference](https://www.elastic.co/docs/reference/query-languages/eql) describes the syntax and the commands the engine checks against.

## esql_expression_depth

The expression nests deeper than Elasticsearch accepts.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_group_by_column

A suppression group_by field is not a column the ES|QL query returns.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_metadata_id

A non-aggregating ES|QL rule query has no METADATA _id, so alerts cannot be deduplicated.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_parse_error

The ES|QL query does not parse.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_pattern

A LIKE or RLIKE pattern escapes or matches differently than it reads.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_unavailable

The command, function or form is missing or in preview on a targeted stack version.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_unknown_command

The ES|QL command is not one Elasticsearch knows.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_unknown_function

The ES|QL function is not in the Elasticsearch function catalog.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## esql_unknown_type

The ::type cast names a type no Elasticsearch release can cast to.

Reported by the analysis engine in an ES|QL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [ES|QL reference](https://www.elastic.co/docs/reference/query-languages/esql) describes the syntax and the commands the engine checks against.

## exabeam_advanced_in_rule

A correlation rule sequence query uses Exabeam's advanced operators (SELECT, WHERE, pipes and the rest), which are Search only.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_bare_wildcard

A * alone is not an Exabeam query term.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_clause_order

Exabeam clauses are out of order, or one appears twice in a statement: SELECT, FROM, WHERE, AS, GROUP-BY, ORDER-BY, LIMIT.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_context_table_limit

An Exabeam query has more than two context table lookups.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_context_table_or

An Exabeam context table lookup is under OR; lookups combine with AND or AND NOT only.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_context_table_trigger

A sequence whose query looks a value up in a context table has a threshold.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). Exabeam requires "Trigger on first match" for a sequence with a context table lookup (`user IN "Privileged Accounts"`), so the sequence takes no `threshold`.

### Example

```yaml
sequences:
  - query: activity_type:"app-login" AND user IN "Privileged Accounts"
    threshold:
      function: count
      operator: more_than
      value: 5
      within: 1h
```

### How to fix

Remove the `threshold`, or move the lookup to a sequence of its own that triggers on any match and correlate the two.

## exabeam_correlation

An Exabeam block with two or more sequences has no `correlation`, or one with a single sequence has one.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). Two or more sequences correlate within a common window, `correlation.within`; one sequence has nothing to correlate with.

### Example

```yaml
configurations:
  exabeam:
    sequences:
      - query: activity_type:"process-create" AND process_name:"mshta.exe"
    correlation:
      within: 10m
```

### How to fix

With one sequence, remove `correlation`. With two or more, set `correlation.within` (`15m`) and, optionally, `correlation.group_by`.

## exabeam_correlation_window

`correlation.within` is not more than the time the ordered sequences need.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on an `exabeam` block with two or more sequences (exabeam-1.0). Exabeam evaluates the sequences in order: it waits one minute before it evaluates the next one, and an any-match sequence evaluates events for one minute. Its guide asks for a correlation window of more than the sum of the sequence windows (`threshold.within`, one minute for an any-match sequence) plus one minute for each sequence after the first: "more than nine minutes" for a 3-minute and a 5-minute sequence. A shorter window may never see every condition met. It is an advisory: the rule validates and deploys.

### Example

```yaml
sequences:
  - query: activity_type:"app-login" AND outcome:"fail"
    threshold: {function: count, operator: more_than, value: 10, within: 1h}
  - query: activity_type:"app-login" AND outcome:"success"
correlation:
  within: 15m
```

### How to fix

Make `correlation.within` more than the minutes the sequences need: 60 + 1 + 1 = 62 here, so `63m` or `2h`.

## exabeam_create_no_id

Exabeam answered a create without a rule UUID.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). The create returned `201`, but its `id` is not a UUID, so nothing was recorded in `.opentide/states/deployment/`. The rule may exist on the tenant with no binding.

### Example

```text illustrative
exabeam_create_no_id: the create of 'Password spraying from outside the network' answered no rule UUID (id None)
```

### How to fix

Find the rule by its name in the Exabeam console. Delete it and deploy again, or record its id under `platforms.exabeam.<tenant>` and commit it.

## exabeam_create_unconfirmed

An Exabeam create got no answer, or a server error, so it may or may not have happened.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). The create timed out, the connection was reset, or Exabeam answered `5xx`. Exabeam may have created the rule, but its id never reached opentide. Deploy never sends a create again, because it may not list rules to find the first one.

### Example

```text illustrative
exabeam_create_unconfirmed: the create of 'Password spraying from outside the network' got no answer, so Exabeam may have created it with an id opentide does not know
```

### How to fix

Look for the rule by its name in the Exabeam console. Delete it and deploy again, or record its id under `platforms.exabeam.<tenant>` in `.opentide/states/deployment/<uuid>.json` and commit it. If there is none, deploy again.

## exabeam_duration

A duration is not a whole number and a unit its field takes, or `delay` is outside 7 to 180 minutes.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). A duration is a positive whole number and one unit, no space: `m`, `h`, `d`, and `w` for `suppression.for` only. Compound (`1h30m`) and ISO 8601 durations are not durations. `delay` is 7 to 180 minutes (`7m` to `180m`, `1h` to `3h`).

### Example

```yaml
configurations:
  exabeam:
    delay: 5m
```

### How to fix

Write the duration in one unit (`90m`, not `1h30m`), and keep `delay` between `7m` and `3h`.

## exabeam_email

The block `email` has no recipients, a recipient that is not an address, a repeated recipient, or a blank subject.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). `email.recipients` is a non-empty list of distinct addresses (`local@domain`); `subject`, when set, is non-blank; `attach_csv` is `true` or `false`.

### Example

```yaml
configurations:
  exabeam:
    email:
      recipients: []
```

### How to fix

List at least one address, each once, or remove `email`.

## exabeam_feature_unavailable

The Exabeam tenant's subscription does not include the feature, so no rule deploys to it.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). Exabeam answered `409` ("Feature is not enabled for subscription"). Deploy stops the tenant.

### Example

```text illustrative
exabeam_feature_unavailable: tenant exabeam-eu answered POST /correlation-rules/v2/rules with HTTP 409: Feature is not enabled for subscription
```

### How to fix

Ask Exabeam to enable correlation rules (Threat Detection Management) for the tenant, or remove the tenant from `exabeam.toml`.

## exabeam_foreach_clause

An Exabeam FOREACH sub-query has GROUP-BY or ORDER-BY.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_foreach_position

An Exabeam FOREACH is the first statement; it runs on the result of a preceding query.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_foreach_reference

An Exabeam @field reference is outside a FOREACH sub-query.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_free_text_special

Unquoted Exabeam free text holds a character other than letters, digits, _, * and ?; put it in double quotes.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_function_arity

An Exabeam function gets the wrong arguments: a filter function takes one string, an aggregation one field (* for COUNT only), RGX_EXTRACT an optional field and a pattern.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_group_by

A `group_by` is not a list of one to three distinct field names.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). A sequence's and the suppression's `group_by` hold one to three distinct non-blank field names; `correlation.group_by` holds up to three and may be empty. Field names are not checked against a list: they come from the tenant's data.

### Example

```yaml
sequences:
  - query: activity_type:"app-login"
    group_by: [user, src_ip, host, dest_ip]
```

### How to fix

Keep at most three fields, each once, or remove `group_by`.

## exabeam_group_by_column

An Exabeam selected column is neither in GROUP-BY nor aggregated.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_group_by_select_star

An Exabeam GROUP-BY is combined with SELECT *.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_implicit_and

Two Exabeam terms, not both free text, stand side by side and are read as AND; write AND.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_implicit_operator

An Exabeam NOT stands between two terms with no AND or OR before it, which Exabeam calls invalid; write AND NOT or OR NOT.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_ipv6_range

An Exabeam range or CIDR block holds an IPv6 address; Exabeam ranges are IPv4 only.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_keyword_case

An Exabeam clause keyword, aggregation or RGX_EXTRACT is in mixed case; write it all upper or all lower case.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_leading_slash

An Exabeam query cannot start with /.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_legacy_regex

An Exabeam value between slashes may be read as a regular expression; write RGX("...") for a pattern, or drop the slashes for a path.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_mixed_boolean

Exabeam AND and OR are mixed at one level without parentheses; Exabeam does not document their precedence.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_name_conflict

An Exabeam rule with the block's name already exists, so deploy did not create a second one.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). Before a create, deploy lists the rules whose name holds the block's name (`nameContains`) and compares the names case-insensitively. A match fails the rule, naming the existing rule's id. Deploy never adopts it or records its id.

### Example

```text illustrative
exabeam_name_conflict: an Exabeam rule named 'Password spraying from outside the network' already exists (id 016dbc1d-a727-43df-a143-9546dcc81a5a); deploy does not adopt it
```

### How to fix

Rename the block (`configurations.exabeam.name`), or delete the old rule in the console. If it is this rule's own earlier create, record its id under `platforms.exabeam.<tenant>` in `.opentide/states/deployment/<uuid>.json` and commit it.

## exabeam_name_duplicate

Two enabled Exabeam blocks resolve to the same Exabeam rule name.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). The Exabeam rule name is the block's `name`, else the rule's `name`, compared under full Unicode case folding, as deploy compares them (`ﬁle Access` and `file access`, `Straße` and `STRASSE`, are one name). Exabeam's import refuses a rule whose name exists and Search links rules by name, so the second deploy would fail with `exabeam_name_conflict`.

### Example

```yaml
# rule-a.yaml and rule-b.yaml, both:
name: Password spraying from outside the network
configurations:
  exabeam:
    enabled: true
```

### How to fix

Give one of the blocks its own `configurations.exabeam.name`, or rename one of the rules.

## exabeam_name_length

The Exabeam rule name is longer than 128 characters.

Severity: error. Reported by `opentide validate` and `opentide deploy` on an `exabeam` block (exabeam-1.0). The Exabeam rule name is the block's `name`, else the rule's `name`; Exabeam takes at most 128 characters, and deploy never sends a longer one.

### Example

```yaml
name: A very long rule name that keeps going well past the one hundred and twenty-eight characters an Exabeam rule name may hold, and more
configurations:
  exabeam:
    enabled: true
```

### How to fix

Set a shorter `configurations.exabeam.name`, or shorten the rule's `name`.

## exabeam_not_equal

Exabeam filters have no != operator; write NOT field:value.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_outcome

The block `outcome` is not `alert`, `case` or `none`.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). `alert` sends an alert to Threat Center (the default), `case` creates a case, and `none` only writes a `rule-trigger` event. An email is the separate `email` table.

### Example

```yaml
configurations:
  exabeam:
    outcome: webhook
```

### How to fix

Use `alert`, `case` or `none`. Webhooks are set in the Exabeam console, not through the API.

## exabeam_outcome_silent

An Exabeam block has `outcome: none` and no `email`, so nobody is told when it triggers.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on an `exabeam` block (exabeam-1.0). The rule only writes a `rule-trigger` event. It is an advisory: the rule validates and deploys.

### Example

```yaml
configurations:
  exabeam:
    outcome: none
```

### How to fix

Use `outcome: alert` or `case`, add an `email`, or keep it if the trigger events are all you want.

## exabeam_parse_error

The Exabeam query does not parse: an unterminated string, an unbalanced bracket, a missing operand, an empty sequence query, or a comparison with a non-number.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_pipe_limit

An Exabeam query has more than five pipes.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_pipe_misuse

An Exabeam statement after a pipe follows no SELECT or uses none of its columns; write one query with AND or WHERE.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_range

The Exabeam range or CIDR block is invalid: a bound that is not a number, IPv4 address, datetime or *, mixed kinds, low above high, two open bounds, mismatched brackets, or a bad network.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_regex

The Exabeam regular expression is not valid RE2: a syntax error, a back-reference, look-around, an atomic group or a possessive quantifier.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_request_failed

An Exabeam call for one rule failed.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). A call answered an error other than the ones deploy handles itself: not `400` (`exabeam_request_rejected`), not a `404` deploy recovers from, and not a refusal that stops the tenant. The other rules still deploy.

### Example

```text illustrative
exabeam_request_failed: PUT /correlation-rules/v2/rules/016dbc1d-a727-43df-a143-9546dcc81a5a: HTTP 502: Bad Gateway
```

### How to fix

Deploy again later. If it keeps failing, check the tenant's status page and the message's details.

## exabeam_request_rejected

Exabeam refused the rule with HTTP 400.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). The answer's `errors[]` name what Exabeam refused (`code`, `message`, `fields`), and its `traceId` identifies the request for Exabeam support.

### Example

```text illustrative
exabeam_request_rejected: POST /correlation-rules/v2/rules: HTTP 400: INVALID_QUERY: query is invalid (fields: sequencesConfig.sequences[0].query) (traceId 5f1c…)
```

### How to fix

Fix the field the error names, run `opentide validate`, and deploy again. Send the `traceId` to Exabeam support if the rule looks right.

## exabeam_reserved_alias

An Exabeam AS name is one of the Search guide's reserved words.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_rgx_extract_limit

An Exabeam query has more than three RGX_EXTRACT calls.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_rule_adopted

An Exabeam rule with no recorded id was found on the tenant by its `opentide:` marker, and adopted: its id is recorded.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on an `exabeam` block (`platform::exabeam::1.0`), in every run, when deployment state (and, in a pull or merge request run, the inflight id record) holds no id for the rule on the tenant. Before creating anything, deploy lists the tenant's rules (`GET /correlation-rules/v2/rules`, unfiltered, one listing per tenant per run) and looks for the rule whose `description` ends with the line `opentide: <uuid>` with the rule's uuid (the last non-empty line, exact case). Exactly one rule held it, so deploy took that rule as the rule's: it was updated (or disabled, or deleted, as the strategy says) by its id, with no name check, and its id recorded as a create's. A staging run of a pull request whose recorded id was lost (a fork, a rerun before the record was published) therefore updates the rule it created before instead of creating a second one. A recorded rule whose `PUT` answers `404` is looked up the same way before it is created again.

### Example

```text illustrative
exabeam_rule_adopted rule_id=016dbc1d-a727-43df-a143-9546dcc81a5a
```

### How to fix

Nothing to fix. If the rule found is not this rule's (someone copied the marker line onto another rule), remove the line `opentide: <uuid>` from that rule's description in the Exabeam console, forget its id in `.opentide/states/deployment/<uuid>.json`, and deploy again.

## exabeam_rule_auto_disabled

Exabeam has stopped the rule on its own.

Severity: warning. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). The rule a `PUT` returned has `autoDisabled: true`. Exabeam stops a rule that matches more than 500 times or triggers more than 50 times in five minutes, or whose query or context table is broken.

### Example

```text illustrative
exabeam_rule_auto_disabled: Exabeam stopped rule 016dbc1d-a727-43df-a143-9546dcc81a5a (autoDisabled)
```

### How to fix

Narrow the query or raise the threshold, check the context tables it reads, then re-enable the rule in the console.

## exabeam_rule_duplicated

More than one rule of the tenant carries a rule's `opentide:` marker: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (`platform::exabeam::1.0`) for a rule with no recorded id on the tenant, or a recorded rule whose `PUT` answered `404`. The tenant's rule listing (`GET /correlation-rules/v2/rules`, unfiltered) held several rules whose `description` ends with the line `opentide: <uuid>` with the rule's uuid (the lookup that `exabeam_rule_adopted` reports when it finds one). Deploy records none, and sends nothing: the rule fails, naming every id.

### Example

```text illustrative
exabeam_rule_duplicated: 2 Exabeam rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000071: 7a1b2c3d-0000-4000-8000-00000000000a, 7a1b2c3d-0000-4000-8000-00000000000b. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In the Exabeam console, delete every rule the message names but one and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.

## exabeam_rule_lookup_failed

Listing the tenant's rules to find an Exabeam rule by its `opentide:` marker failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (`platform::exabeam::1.0`) for a rule with no recorded id on the tenant, or a recorded rule whose `PUT` answered `404`. Deploy looks the rule up by the last line of its `description` (`opentide: <uuid>`) before it creates it (`exabeam_rule_adopted`), in the unfiltered `GET /correlation-rules/v2/rules`. The listing was refused (a non-2xx answer other than a refused key), answered something that is not a list of rules, held rules and no `description` to read a marker from, carried a paging member (a next token or link), or counted (`total`, `count`) a number of rules other than the ones it listed. Deploy never reads such a listing as "no rule holds the marker", so the rule fails and nothing is written: a create then could make a second copy of a rule an earlier run made.

The same code is reported when Exabeam answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete or a disable, the same answer is `exabeam_request_failed`, and the id is kept too.

### Example

```text illustrative
exabeam_rule_lookup_failed: listing the tenant's rules to find the rule with the opentide marker of rule 00000000-0000-4000-8003-000000000071 failed, so it is not known whether Exabeam already holds it; nothing was created: GET /correlation-rules/v2/rules: HTTP 500
```

### How to fix

Read the listing's error at the end of the message. Check that the API key can read correlation rules, and that the tenant's rules carry a description. Once the listing answers whole, deploy again.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## exabeam_rule_missing

A rule to disable or delete was already gone from Exabeam, so its id was removed.

Severity: warning. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). Under `DISABLEMENT`, the `PUT` answered `404`; under `DELETION`, the `DELETE` did. Either way the tenant's rule list (`GET /correlation-rules/v2/rules`, unfiltered) holds no rule of the recorded id. A deletion's row is `skipped`, `already gone from the tenant`. Deploy creates nothing and removes the binding from `.opentide/states/deployment/`. A `404` the list does not confirm (it still holds the id, the listing fails, or it is not a list of rules) is not this warning: a wrong route (a tenant `url` that is not the API's) answers `404` too, so the rule fails (`exabeam_request_failed`) and keeps its id.

### Example

```text illustrative
exabeam_rule_missing: the recorded rule no longer exists on the tenant; its id is removed
```

### How to fix

Commit the updated deployment state. Nothing else is needed: the rule is not on the tenant.

## exabeam_rule_recreated

The recorded Exabeam rule was gone, so deploy created it again.

Severity: warning. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). The `PUT` answered `404`: someone deleted the rule in the console. Deploy first looks the rule up by its `opentide:` marker (`exabeam_rule_adopted` when one rule holds it, and its id replaces the stale one); finding none, it creates the rule again (after the name check) and replaces the id in `.opentide/states/deployment/`.

### Example

```text illustrative
exabeam_rule_recreated: the recorded rule no longer exists on the tenant; creating it again
```

### How to fix

Commit the updated deployment state. Delete rules through a `DELETION` status, not in the console.

## exabeam_schedule

A `schedule` recurrence is not one Exabeam takes.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). Each recurrence has `every` (`day`, `week`, `month` or `days`), `from` and `to` as UTC `HH:MMZ`, and exactly the day keys its `every` takes: `week` takes `days` (weekday names), `month` takes `days` (1 to 31) and `last_day`, `days` takes `first` and `last` (weekday names).

### Example

```yaml
schedule:
  - every: week
    days: [mon]
    from: "08:00Z"
    to: "18:00Z"
```

### How to fix

Write weekday names in full and lower case (`monday`), times as `H:MMZ` or `HH:MMZ` in quotes, and only the keys the recurrence takes.

## exabeam_schedule_retained

The Exabeam rule keeps a schedule the block no longer sets.

Severity: warning. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). The rule a `PUT` returned still has a `scheduleConfig`. Exabeam does not document whether a `PUT` without one clears it, so the rule may still run only at the old times.

### Example

```text illustrative
exabeam_schedule_retained: Exabeam rule 016dbc1d-a727-43df-a143-9546dcc81a5a keeps a schedule the block no longer sets; clear it in the console
```

### How to fix

Clear the schedule in the Exabeam console, or set `schedule` in the block again.

## exabeam_sequences

An Exabeam block has no sequences, or a sequence has no query.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). `sequences` is a non-empty list, and every sequence has a non-blank `query`: a filter in the Exabeam Query Language.

### Example

```yaml
configurations:
  exabeam:
    sequences:
      - name: Failed logins
        query: ""
```

### How to fix

Write the filter in `query`, such as `activity_type:"app-login" AND outcome:"fail"`, or remove the empty sequence.

## exabeam_severity

The block `severity` is not `none`, `low`, `medium`, `high` or `critical`.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). Exabeam's severities are lower case. Without `severity`, deploy derives it from `response.alert_severity` (`Informational` is `none`).

### Example

```yaml
configurations:
  exabeam:
    severity: High
```

### How to fix

Use `none`, `low`, `medium`, `high` or `critical`, or remove the key.

## exabeam_single_group

Parentheses hold a single Exabeam expression, which the Search guide calls an error; drop them.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_string_field_number

An unquoted number is matched against a field the Exabeam Common Information Model types as a string; Exabeam requires the number in double quotes.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_tenant_unauthorized

Exabeam refused the tenant's API key, so nothing more is sent to it.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). The token request was refused, or a call answered `401` after one new token, or `403`. Deploy stops the tenant. The key needs Correlation Rules at Read Write Delete; `validate query --live` and `opentide query` also need Search, Analyze and Export.

### Example

```text illustrative
exabeam_tenant_unauthorized: tenant exabeam-eu refused the API key: HTTP 401
```

### How to fix

Check the variables `client_id` and `client_secret` name, the tenant's `region` (or `api_url`), and the key's role in the Exabeam console (Settings, API Keys).

## exabeam_tenant_unreachable

An Exabeam tenant did not answer, so no rule deploys to it.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). A request other than a create got no answer (a timeout, a refused connection, a TLS failure), or the token could not be had. Deploy stops the tenant.

### Example

```text illustrative
exabeam_tenant_deployment_failed: code=exabeam_tenant_unreachable tenant=exabeam-eu error=exabeam tenant 'exabeam-eu' at https://api.eu.exabeam.cloud sent no complete answer within 30s
```

### How to fix

Check the network path to `https://api.<region>.exabeam.cloud`, the tenant's `region` or `api_url`, and the proxy settings, then deploy again.

## exabeam_threshold_function

A threshold's `function` is not an Exabeam function, or its `field` is missing or blank.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). `function` is `count`, `unique_count`, `value`, `max`, `min`, `sum` or `average`. Every function but `count` reads a field, so `field` is required; `count` without a field counts events.

### Example

```yaml
threshold:
  function: sum
  operator: more_than
  value: 1000000
  within: 1h
```

### How to fix

Set `field` to the field the function reads (`bytes_out`), or use another function.

## exabeam_threshold_operator

A threshold's `operator` is not one its function takes.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). `value` takes `in` or `not_in`; every other function takes `more_than` or `less_than`. Exabeam's `between` and `changed` are not supported in this revision: no published rule shows how their value is written.

### Example

```yaml
threshold:
  function: count
  operator: in
  value: [5, 10]
  within: 10m
```

### How to fix

Use `more_than` or `less_than` with a number, or the `value` function with `in` or `not_in`.

## exabeam_threshold_value

A threshold's `value` does not have the shape its operator takes.

Severity: error. Reported by `opentide validate` on an `exabeam` block (exabeam-1.0). `more_than` and `less_than` compare with a number (`count` and `unique_count`: a non-negative integer); `in` and `not_in` with a non-empty list of strings or numbers. A list item holds no comma, because Exabeam joins the list with commas.

### Example

```yaml
threshold:
  function: count
  operator: more_than
  value: 2.5
  within: 10m
```

### How to fix

Write a whole number for `count` and `unique_count`, a number for the other numeric functions, and a list for `in` and `not_in`.

## exabeam_time_exact

An Exabeam time field (time, approxLogTime, ingest_time, raw_log_time) is matched with an exact value; Search matches time with a range only.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_unknown_field

The field is not in Exabeam's Common Information Model, a platform field, a c_ or m_ field, or an AS name defined earlier in the query; a tenant's parsers may still define it.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_unknown_function

The call is not an Exabeam function: RGX, RGXi, WLD and WLDi in a filter, an aggregation or RGX_EXTRACT in SELECT.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_unknown_value

An Exabeam `activity_type`, `subject` or `outcome` value is not one the Common Information Model lists.

Severity: warning. Reported by the analysis engine in an Exabeam Query Language query (`exabeam`, language-exabeam 1.1), at the value: `opentide lint` (its `queries` check), `opentide validate query` and an editor running `opentide lsp start` show it, and `opentide validate` does not fail on it. A tenant's parsers may emit values the CIM lacks, so it is never an error, but a value no event carries makes the filter match nothing. Values compare without regard to case. Wildcards, `WLD`/`RGX` calls, values between slashes, `null`, an empty value, an unquoted number or IP address, a `@field` and an `AS` name defined earlier are not checked. Engines before language-server 0.16.1 do not report it.

### Example

```exabeam
activity_type:"network-connection" AND process_name:"powershell.exe"
```

### How to fix

Use the CIM's value, which the message suggests when one is close (`process_create` → `process-create`) and the editor completes: here `network-session` or `network-traffic`. An `activity_type` is `<subject>-<activity>`. If the tenant really emits the value, confirm it with `opentide query --platform exabeam` and keep it. Then run `opentide lint --check queries` again.

```exabeam
activity_type:"network-session" AND process_name:"powershell.exe"
```

## exabeam_unquoted_value

An Exabeam field value is a bare word that is not a number, boolean, null, IP address or @field; Exabeam documents string values in double quotes.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exabeam_wildcard_in_phrase

A quoted Exabeam value with a space holds * or ?, which Exabeam does not expand inside a phrase.

Reported by the analysis engine in an Exabeam Query Language query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Exabeam Query Language reference](https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html) describes the syntax and the commands the engine checks against.

## exclusion_adds_alerts

An enabled, unexpired exclusion is on a rule whose form does not show that removing events can only remove alerts. An exclusion asks for fewer alerts, and on a rule that alerts because something is missing, too few or never seen before, it can raise one.

Severity: error. Reported by `opentide validate` (check `schema`), by the language server on the entry, and by a deploy, which fails the rule on that tenant before it sends anything.

The message names the entry and the rule, the text of the rule that makes the entry unsafe, what would go wrong, and what to do instead. opentide judges the form of the rule, never the entry's values, and refuses a form it cannot read.

### Which rules take an exclusion

| Platform | Taken | Refused, among others |
|---|---|---|
| `microsoft_defender`, `crowdstrike`, `sentinel_one`, `carbon_black_cloud`, `harfanglab`, `sysdig` | every rule that takes exclusions: each alerts on a row, on an event, or on at least so many | |
| `sentinel` | no `trigger`, an NRT rule, or `trigger.operator: GreaterThan` | `LessThan`, `Equal`, `NotEqual` |
| `splunk` | a trigger on every result, or on a number that is `greater than` | the other comparators (`drops by` and `rises by` compare with an earlier run, which the filter changes too); a `custom` condition, which is a search of its own |
| `elastic` | `query`, `threshold`, `threat_match` and `esql`; `eql` with no missing event (`![...]`), no `until` and no pipe; and an entry on a key | the other `eql` rules, and `new_terms` |
| `google_secops` | a `condition` that neither negates the entry's event variable nor a group in parentheses, bounds a count only from below (`#e > 5`, `#e >= 5`), and reads an outcome variable of a rule with a `match` section only so, where it is one `count`, `count_distinct` or `max` | `!$e`, `#e = 0`, `#e < 3`, an outcome that is a sum, an average or a minimum |
| `exabeam` | every threshold is a `count`, `unique_count` or `max` that is `more_than`, or a `value` | `less_than`; `min`, `sum` and `average` |
| `datadog` | `threshold`, `sequence` and `third_party`, where every condition, of a case or a step, compares a query with a number by `>` or `>=`, and no query has a `sum` | `<`, `<=`, a query compared with a query; `new_value`, `anomaly` and `impossible_travel` |
| `graylog` | no `aggregation`, or a condition of `count`, `card` and `max` by `>` or `>=` | `<`, `<=`, `==`, `NOT`, and the other functions |

**An entry on a key.** On an Elastic `eql` sequence, a key is a field of the `by` right after `sequence`, which every step shares; on `new_terms`, a field of `new_terms.fields`. An entry whose `match` conditions are all on keys takes away everything about the values it names, the missing event and the history included, so it is taken, on a field that ECS defines with one value per event. A rule with an EQL pipe takes no entry, a key's included.

### Example

The entry, refused on a rule that asks for fewer than three results:

```yaml
configurations:
  sentinel:
    query: Heartbeat | where Computer startswith "dc-"
    trigger:
      operator: LessThan
      threshold: 3
    exclusions:
      - name: lab-hosts
        reason: The lab domain controllers are switched off at night.
        owner: soc-platform
        match: [{field: Computer, starts_with: dc-lab}]
```

### How to fix

Change what the rule detects in its query, or put the entry where removing events can only remove alerts. A change to the query applies to every tenant and is reviewed as one. A `raw` filter in place of `match` is held to the same rule. For an entry of `exclusions.toml`, leaving the rule out of its `rules` or `flags` also answers the finding.

#### Sentinel and Splunk triggers

Move the test into the query and alert on more than 0 results. The entry then removes result rows, on a column the query returns.

```yaml
# Before
query: Heartbeat | where Computer startswith "dc-" | distinct Computer
trigger:
  operator: LessThan
  threshold: 3
# After
query: |
  Heartbeat
  | where Computer startswith "dc-"
  | summarize Total = dcount(Computer)
  | where Total < 3
trigger:
  operator: GreaterThan
  threshold: 0
```

#### EQL missing events and `until`

Write the exception on a step that has to happen, or exclude on a key.

```yaml
# Before: exclusions on source.ip
query: |
  sequence by user.name with maxspan=1h
    [any where event.action == "user.mfa.factor.deactivate"]
    ![any where event.action == "user.mfa.factor.activate"]
# After
query: |
  sequence by user.name with maxspan=1h
    [any where event.action == "user.mfa.factor.deactivate" and not cidrMatch(source.ip, "192.0.2.0/24")]
    ![any where event.action == "user.mfa.factor.activate"]
```

#### EQL pipes

A pipe such as `tail` picks other events in place of the excluded ones. Remove it.

```yaml
# Before
query: process where process.name == "cmd.exe" | tail 5
# After
query: process where process.name == "cmd.exe"
```

#### `new_terms`

The history loses the excluded events too, so a value seen only in them looks new. Exclude on a field of `new_terms.fields`.

```yaml
type: new_terms
new_terms:
  fields: [host.name]
exclusions:
  # Before: {field: source.ip, is: 192.0.2.7}
  - name: build-host
    reason: The build host runs new tools every day.
    owner: soc-platform
    match: [{field: host.name, is: build-01}]
```

#### Google SecOps negated and bounded events

Exclude on an event variable the condition needs, not on the missing one.

```yaml
condition: $off and not $on
exclusions:
  # Before: {field: $on.principal.ip, is: 192.0.2.7}
  - name: office
    reason: The office network is expected.
    owner: soc-platform
    match: [{field: $off.principal.ip, is: 192.0.2.7}]
```

#### Counts from above, two counts compared, and `NOT`

Fewer events is what such a rule can alert on. Take the source out of the rule's query, if the rule is not to watch it at all.

```yaml
# Before: exclusions on source
query: source:vpn
aggregation:
  condition: count() == 0
# After, with no exclusion
query: source:vpn AND NOT source_host:lab
aggregation:
  condition: count() == 0
```

#### Averages, minimums and sums

The statistic can rise when an event is taken away. Alert on a count or a maximum, or write the condition in the query.

```yaml
# Before
aggregation:
  condition: avg(bytes) > 1000000
# After
aggregation:
  condition: max(bytes) > 1000000
```

#### Datadog `new_value`, `anomaly` and `impossible_travel`

What is normal is learned without the excluded events, so normal events can look new. Write the condition in the query, if the rule is not to learn from those events at all.

```yaml
# Before: exclusions on @usr.id
queries:
  - query: source:auth
    new_value: ['@network.client.ip']
# After, with no exclusion
queries:
  - query: source:auth -@usr.id:svc_scanner
    new_value: ['@network.client.ip']
```

## exclusion_duplicate

Two exclusions have the same `name`, so a finding or a deployment record could not say which one it means: twice in one block's `exclusions`, twice in one `exclusions.toml`, or in a block and in an entry of the file that targets it.

On Sysdig it is also a block's own exception whose name starts with `opentide_`, beside an entry: that is how opentide names the exceptions it writes.

Severity: error. Reported by `opentide validate` (check `schema`).

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match: [{field: Account, is: scanner}]
  - name: scanner
    reason: Second
    owner: soc-platform
    match: [{field: Account, is: probe}]
```

### How to fix

Rename one, or merge them: `is` takes a list. Rename a Sysdig exception that starts with `opentide_`.

## exclusion_expired

An exclusion's `expires` is past, so it is no longer applied: the next deploy of the rule sends the query without it.

Severity: warning. Reported by `opentide validate` (check `schema`).

It does not fail `opentide validate`, with `--strict` either.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2020-01-01
    match: [{field: Account, is: scanner}]
```

### How to fix

Delete the entry, or renew `expires` if the exclusion is still needed.

## exclusion_expiring

An exclusion expires within `warn_before` of `exclusions.toml` (14 days by default); from the day after its `expires`, a deploy no longer applies it.

Severity: warning. Reported by `opentide validate` (check `schema`).

It does not fail `opentide validate`, with `--strict` either.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2027-01-05
    match: [{field: Account, is: scanner}]
```

### How to fix

Renew `expires` if the exclusion is still needed, or delete the entry.

## exclusion_field

A condition's `field` is not a field name of the block's language.

Severity: error. Reported by `opentide validate` (check `schema`) and the language server.

In a Sentinel or Defender block a field is a column of the query's result (`DeviceName`), or a property of a dynamic column (`AdditionalFields.user_agent`): letters, digits and `_`, not starting with a digit, with `.` between a column and its properties.

The filter of a Sentinel, Defender or Elastic `esql` rule reads the rows the query returns, so a column the query removed (KQL `summarize`, `project`, `project-away`, `project-keep`, `project-rename`; ES|QL `STATS`, `KEEP`, `DROP`, `RENAME`) is refused too: the deployed rule would fail with an unknown column. Exclude on a column the query still has, or filter the value in the query before that stage.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: "DeviceName) or (1==1"   # not a field name
        is: scanner-01
```

### How to fix

Name one column or property. A condition on an expression is a `raw` filter.

## exclusion_field_unknown

An applicable exclusion's condition is on a field that opentide's catalogue of the platform does not have.

Severity: warning. Reported by `opentide validate` (check `schema`) and the language server.

A tenant can add fields, so the entry still deploys. If the field does not exist, the entry excludes nothing, or, on Sentinel and Defender, the deployed query fails.

The warning is given only where opentide can tell:

| Platform | What is looked up |
|----------|-------------------|
| Sentinel, Defender | The columns of the query's tables, with the columns the query adds and those `visibility.toml` declares. A custom or unknown table, a `_CF` column, a column starting with `_` and the rows of an ASIM parser say nothing |
| Elastic | A near miss of an ECS field, where every index of the rule holds ECS documents. `labels.*` and other custom fields say nothing |
| Splunk (data models), Carbon Black Cloud, Graylog, Exabeam, CrowdStrike, SentinelOne, HarfangLab | What the language's own check says of the field |

Google SecOps and Sysdig refuse an unknown field as an error (`exclusion_query`, `exclusion_field`). Datadog attributes are the tenant's own, so nothing is said.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: ScannerName   # not a column of SigninLogs
        is: scanner-01
```

### How to fix

Name a field of the platform, the near one the message offers when that is what you meant. Where your tenant does have the field, declare the column in `visibility.toml` (Sentinel, Defender and Elastic), or keep the entry as it is.

## exclusion_invalid

An entry of a platform block's `exclusions` is not written as an exclusion, so nothing is compiled from the list.

Severity: error. Reported by `opentide validate` (check `schema`) and the language server.

An entry is refused when:

- **A key is missing or unknown.** `name`, `reason`, `owner` and one of `match` and `raw` are required.
- **`name` does not match `^[a-z0-9][a-z0-9-]{0,62}$`.**
- **It has both `match` and `raw`, or neither.**
- **It is written in the form before exclusions 1.0,** with `query` or `tenant`. Neither key is read, and the rule does not deploy while it holds one.
- **A condition does not have exactly one of `is`, `contains`, `starts_with`, `ends_with` and `cidr`,** or a value or list is empty. A string value holds no control character.
- **A `cidr` network has host bits set (`10.20.0.7/24`) or is a `/0`.**
- **`let` stands without `raw`,** or on a block whose language is not KQL.
- **`expires` is not a `YYYY-MM-DD` date,** or `tenants` is an empty list.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: Account
        is: scanner
        contains: svc   # two operators
```

### How to fix

Follow the message: give each condition one operator and the entry exactly one of `match` and `raw`.

Rewrite a Sentinel or Defender entry that has `query` or `tenant`. `opentide migrate` does it for every rule; it is a dry run unless you add `--apply`:

```bash
opentide migrate --exclusions-owner <team> --exclusions-expire-in <n>d --apply
```

By hand:

| Before | After |
|--------|-------|
| `query` | `raw`, the same text |
| `tenant: a` | `tenants: [a]` |
| `let` | `let`, unchanged |
| no `name`, `owner` | add both (`migrate` writes `legacy-<n>` and the owner you give) |
| no `expires` | add one when the entry has `tenants` |

## exclusion_let

A `let` of an exclusion cannot be written into the query.

Severity: error. Reported by `opentide validate` (check `schema`).

A binding is refused when:

- its name is not a KQL identifier;
- its value is not a string, number or boolean;
- two entries that can apply to the same tenant bind the name to different values;
- the query already declares the name.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    let: {Limit: [1, 2]}
    raw: "| where Count > Limit"
```

### How to fix

Give each binding one name and one scalar value.

## exclusion_lifetime

An exclusion's `expires` is too far ahead to be reviewed.

Severity: error; a warning with no base to compare with. Reported by `opentide validate` (check `schema`) and the language server.

The limit is `max_lifetime` of `exclusions.toml` (365 days by default). Only an entry you add or change against the merge base with the default branch is checked, and it is compared with the date of the head commit, so a commit validates the same on any day. Any change to what the entry says counts, a wider `match` or a new name included; its layout does not. On a push to the default branch, where the merge base is the pushed commit itself, the entry is compared with the commit the branch held before the push (GitHub's `before`, GitLab's `CI_COMMIT_BEFORE_SHA`, or `OPENTIDE_PUSH_BASE`), which the checkout must hold. An unchanged entry is not checked again.

With no base to compare with (no git checkout, no default branch, or a shallow clone without the merge base), every entry is compared with today's date, and the finding is a warning. In CI, check out the full history to get the error.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2999-01-01
    match: [{field: Account, is: scanner}]
```

### How to fix

Set a date within `max_lifetime`, and renew it when it comes if the exclusion is still needed.

## exclusion_missing_expiry

An exclusion limited to some tenants, or an entry of `exclusions.toml`, has no `expires`.

Severity: error. Reported by `opentide validate`: check `schema` for a rule's entry, `configuration` for an entry of `exclusions.toml`.

A tenant-scoped exclusion is temporary by definition. One of a rule block without `tenants` may stay without a date; an entry of `exclusions.toml` always needs one.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    tenants: [prod]
    match: [{field: Account, is: scanner}]
```

### How to fix

Add `expires: YYYY-MM-DD`, the last day the exclusion applies.

## exclusion_not_a_filter

The `raw` text of an exclusion does more than remove rows from the query.

Severity: error. Reported by `opentide validate` (check `schema`).

On a language of stages the text starts with `|`, and each stage only removes rows: `where`, `filter`, `search` or `join kind=leftanti` in KQL, `search`, `where` or `regex` in SPL, `WHERE` in ES|QL. No `let`, control command or second statement. On the other languages that take `raw`, it is one expression with no pipe.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    raw: |
      | project-away Account
```

### How to fix

Write the exclusion as a filter stage, such as `| where Account != "scanner"`, or use `match`.

## exclusion_operator_unsupported

An exclusion has an operator, a value or a `raw` that its platform cannot compile, or cannot compare without case.

Severity: error. Reported by `opentide validate` (check `schema`), and by a deploy for the rule on that tenant.

opentide never compiles a filter that excludes more or less than the entry says.

| Platform | Refused |
|---|---|
| Splunk | an IPv6 `cidr`; a value with `*` or a backtick, which `search` cannot escape |
| Graylog | `cidr`; the analysed fields `message` and `full_message`; a value whose regular expression is longer than 1,000 characters |
| Carbon Black Cloud | every string comparison (`is` with text, `contains`, `starts_with`, `ends_with`); `cidr` on a field that is no netconn address field (`netconn_ipv4`, `netconn_ipv6` and their `local`, `remote` and `proxy` forms), or of the other IP version |
| SentinelOne | an IPv6 `cidr`, and `cidr` on a number, boolean or time field; a string compared with a number or a boolean field (write `is: 443`, without quotes) |
| CrowdStrike | `cidr` beside another condition: CQL joins no function to a filter, so a network is the one condition of its entry |
| Datadog | a string that has a letter: attributes compare case-sensitively |
| Elastic | `raw` on a rule that is not `esql`; on such a rule, a field ECS types as `text`; on an `esql` rule, `cidr` on an ECS field that is no `ip`, a number or boolean `is` on a field of another type, and a string its ECS type cannot hold |
| Exabeam | an IPv6 `cidr`, and `cidr` on a field that holds no IP address; a number or a boolean without quotes on a text field, which `:` matches as one word of the value (write `is: "4625"`); a string on a number, boolean or time field |
| HarfangLab | `raw`; a boolean in a list of values |
| Google SecOps | `is: 0` and `is: false`, which a missing field equals |
| Sysdig | `raw`; `cidr` on a field that is no network field (write `fd.snet`, not `fd.sip`); a number the field cannot hold, or an unquoted `1.10` on a text; on `evt.type`, all but `is` with the name of an event; on a `windows` rule, and on a tuning of a rule whose event source is not known (run `opentide sync sysdig`), a text with a letter except through `contains` |

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: CommandLine
        contains: "scan*"
```

### How to fix

Use an operator and a value the platform compares (its spec's "Exclusions" section), or write a `raw` filter in the rule.

## exclusion_query

The query compiled with an exclusion fails the platform's offline check, and the query without it passes.

Severity: error. Reported by `opentide validate` (check `schema`).

The message names the entry, the tenants and the first error of the compiled query.

On HarfangLab, a Sigma condition that asks for every selection, such as `all of them`, takes no exclusion either: it would ask for the exclusion's own selection too. Name the selections instead (`all of selection_*`).

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    raw: "| where Account =="
```

### How to fix

Fix the `raw` text, or the field or value the message names, so that the query with the exclusion passes the check of the platform's language.

## exclusion_state_unreadable

A record of applied exclusions is not the JSON shape opentide writes, or its name is not its `object_uuid`.

Severity: warning in `opentide deploy`, which goes on and replaces the file. In `opentide exclusions hygiene` and `opentide exclusions list` it is an error (exit 2): they cannot tell what is applied.

### Example

```json
{"schema": "exclusions.state::1.0", "object_uuid": "00000000-0000-4000-8003-000000000010", "platforms": {}}
```

### How to fix

After a deploy that warned: nothing, it rewrote the record with what it applied. Commit it. Where the hygiene job or `list` stopped: restore the file from git, or deploy the rule. The records of other tenants the file held are written again by the next deploy of the rule there.

## exclusion_targets

An entry of `.opentide/configurations/exclusions.toml` names no rule: its `conditions` has neither `rules` nor `flags`. An exclusion for every rule of a platform would name a field many of their queries do not have.

Severity: error. Reported by `opentide validate` (checks `configuration` and `schema`). A deploy fails every rule while the file has an error.

### Example

```toml
[[exclusions]]
name = "qualys-scanner"
reason = "The vulnerability scanner"
owner = "soc"
expires = 2027-03-31

[exclusions.conditions]
tenants = ["lab"]

[[exclusions.match.sentinel]]
field = "SourceIP"
cidr = "10.20.0.0/24"
```

### How to fix

Name the rules (`rules`, their UUIDs) or a flag they carry (`flags`):

```toml
[exclusions.conditions]
flags = ["network-scan"]
```

## exclusion_unknown_tenant

An entry's `tenants` names a tenant that the platform's configuration does not list, so the exclusion would never apply there. For an entry of `exclusions.toml`, each name of `conditions.tenants` must be a tenant of at least one platform of `match`.

Severity: error. Reported by `opentide validate` (check `schema`).

Judged for enabled platforms only.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2027-03-31
    tenants: [prdo]   # the file lists `prod`
    match: [{field: Account, is: scanner}]
```

### How to fix

Name a `[[tenants]]` entry of the platform's file, or leave `tenants` out to apply the exclusion to every tenant.

## exclusion_unsupported

An enabled, unexpired exclusion is on a platform, or a kind of rule, that compiles none, so its rule would deploy without it.

Severity: error. Reported by `opentide validate` (check `schema`).

The message says why: the platform cannot take exclusions (Bitdefender, HarfangLab YARA rules, Elastic `machine_learning` rules), or this opentide does not compile the platform's exclusions yet. `opentide info --json` prints each platform's mode and state in `platforms[].exclusions`: `available` where this opentide compiles it, `pending` where it does not yet.

### Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match: [{field: user, is: scanner}]
```

### How to fix

Write the filter in the block's `query`, or set `enabled: false` on the entry to keep it as a record.

## exclusion_unused

An entry of `.opentide/configurations/exclusions.toml` targets no rule block: no rule has a block for a platform of its `match` that meets its `rules`, `flags` and `status` conditions, so the entry removes nothing.

Severity: warning. Reported by `opentide validate` (check `schema`).

### Example

```toml
[exclusions.conditions]
flags = ["network-scna"]
```

### How to fix

Correct the UUID, flag or status, add the flag to the rules it is for, or delete the entry.

## external_id_in_rule

A rule still carries a vendor rule id key, which belongs in deployment state.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
configurations:
  sentinel:
    rule_id: 3f2a…           # not a key of the platform block
```

### How to fix

Run `opentide deploy migrate-state` and commit the rule together with `.opentide/states/deployment/`. Vendor ids live in one shard per rule there.

## external_id_shape

A vendor rule id in deployment state has the wrong form.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```json
{"object_uuid": "…", "platforms": {"microsoft_defender": {"prod": "-12"}}}
```

### How to fix

Write the id the platform returned. Defender and SentinelOne ids are canonical decimal integers (no sign, no leading zeroes); an id is never empty. A deploy writes these shards; edit them by hand only to repair one.

## falco_append_condition

An appended condition has to start with `and` or `or`; a new rule's condition must not.

Severity: error. Reported at the place in the condition:

- by the analysis engine in a rule's `append_to_rule` tuning and in a block macro's `condition`: the tuning's condition is appended to the tuned rule's, and a new rule's condition must not start with `and` or `or`. It is an error by `opentide validate` (its `queries` check) and `opentide validate query`, a warning or a note by `opentide lint`; an editor running `opentide lsp start` shows both;
- by `opentide validate` (its `configuration` check) at the `condition` of a `[[macros]]` entry of `platforms/sysdig.toml` with `append = true`: Sysdig joins a name's entries with a single space, base first.

### Example

```text illustrative
falco_append_condition: an appended macro's condition starts with `and` or `or`
```

### How to fix

Start an appended condition with `and` or `or`, such as `and proc.pname = make`.

## falco_bare_list_operand

In a Sysdig rule of source `k8s_audit`, `in`, `intersects` or `pmatch` takes a bare word or list name instead of a list in parentheses: libsinsp accepts it, but Sysdig's `k8s_audit` validator refuses the rule at deploy. Write `in (create)`.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_definition_cycle

The `[[macros]]` and `[[lists]]` entries of `platforms/sysdig.toml` name each other in a cycle on a tenant.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the first entry of the cycle: on one tenant, a macro's condition names another entry whose text names it back (a list through its items), so no order deploys them.

### Example

```text illustrative
falco_definition_cycle: the macro 'ci_shell' names itself through the entries of tenant 'sysdig-eu3'
```

### How to fix

Break the cycle: remove the name from one entry's text, or define the name for another tenant only.

## falco_definition_name

A Falco macro's or list's name is not a Falco identifier.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the `name` of a `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml`: the name has to match `[A-Za-z_][A-Za-z0-9_]*` and not be a Falco operator or keyword (`and`, `or`, `not`, `in`, `exists`, `val`, `contains`, and the rest).

### Example

```text illustrative
falco_definition_name: 'ci-runners' is not a Falco name
```

### How to fix

Write the name with letters, digits and underscores, not starting with a digit, such as `ci_runners`.

## falco_deprecated_field

A field Falco deprecates (`evt.dir`, `evt.latency`): it no longer carries the value it used to.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_exception

A rule exception Falco refuses: comparison operators, field and value counts, or a value the field's type cannot hold.

Reported by the analysis engine on the Sysdig block's `exceptions`, with the condition's findings, since Falco appends them to the condition when it loads the rule: as an error, an exception Falco would reject, by `opentide validate` (its `queries` check); as a warning, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both. An exception whose shape the model refuses (fields, comps and values that do not align) is `sysdig_exception_shape` instead, which `validate` names in its `schema_validation` finding: Falco's checks leave that exception to it.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_field_argument

A known Falco field is used with an argument it refuses, or without one it requires (libsinsp's field rules: `proc.aname[N]` takes an index, `evt.arg.NAME` an event argument).

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_field_as_value

A constant value that is a field name: compare with `val(field)` to read the field.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_invalid_regex

The `regex` pattern does not compile.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_misplaced_list

A list is used where its expansion breaks the condition: as a macro, or as a single value; a list belongs inside a value list, `in (name)`.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_modifier_unsupported

An operator modifier (`anyof`, `allof`, `oneof`) in a Sysdig rule: none of Sysdig's validators parses one, so Sysdig refuses the rule. Write `in (...)`, or expand the comparison with `or` or `and`.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_newer_syntax

Syntax that only recent libsinsp releases parse (operator modifiers, `join`, `concat`, `getopt`, transformer arguments); an older Falco or Sysdig agent refuses the rule.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_no_evttype

The rule cannot be narrowed to a few event types (`evt.type`), so it runs on every event; Falco and Sysdig warn about the performance penalty.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_operator_type

The operator does not apply to the field's type (libsinsp `flt_is_comparable`); Falco refuses to load the rule.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_output_syntax

The output template does not format: a `%` at the end, a length with no field, or a token that is no field or transformer.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_parse_error

The Falco condition does not parse.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_regex_simple

A `regex` check a plain operator (`=`, `contains`, `startswith`, `endswith`) could make, which libsinsp warns about: regex is the slowest check.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_rhs_field

A field cannot be compared with another field here (`val(...)` or a transformer on the right): not with `pmatch` or `regex`, not on networks, not on fields that refuse it, and only between fields of the same type.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_transformer

A field transformer cannot apply here: the field's type, a field that refuses transformers, or the arguments of `join`, `concat`, or `getopt`.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_transformer_as_value

A constant value that looks like a transformer call, compared as text.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_unknown_event

The event type is not in the driver's event table nor a syscall name; libsinsp refuses it.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_unknown_field

The field is not one Falco or its plugins define for the rule's event source; in a Sysdig rule, not one Sysdig serves for the block's source. A warning where Sysdig runs no field validator for the source (`azure_platformlogs`).

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_unknown_list

The name after a list operator, without parentheses, is not a list of the block or of the Falco default rules, so it is compared as a single value. With a committed Sysdig snapshot (`opentide sync sysdig`) a list name, bare or inside parentheses, must be a list of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_unknown_macro

The name is not a macro of the block or of the Falco default rules; the tenant may define it, as Sysdig does for its managed macros. With a committed Sysdig snapshot (`opentide sync sysdig`) the name must be a macro of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_unknown_rule

A tuning (`append_to_rule`) names a rule the Falco default rules do not define: Falco refuses the append, and on Sysdig the tenant must have that rule.

Reported by the analysis engine on the Sysdig block's `append_to_rule`, as a warning: `opentide lint` (its `queries` check) shows it. Since UC-2.6 an editor running `opentide lsp start` does not: it publishes what `opentide validate` reports on the object, and the block's advisories are lint's.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_unknown_source

Reserved: an event source the engine had no field catalogue for. No longer reported, since every source a Sysdig custom rule may name has one; an unknown source is `sysdig_source_unknown`.

Reserved, and no longer reported: every source a Sysdig custom rule may name has a field catalogue (#3454). A source Sysdig does not run is `sysdig_source_unknown`, and one only Sysdig-managed policies hold is `sysdig_source_managed_only`, both from the model.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_unsafe_na_check

A `ka.` or `jevt.` field compared with `<NA>`, which Falco warns about: the field may hold that text.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## falco_value_type

The value cannot be parsed as the field's type (a number, `true` or `false`, an IP address or network, a hex string for `bcontains`); Falco refuses to load the rule.

Reported by the analysis engine in a Falco condition query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Falco condition reference](https://falco.org/docs/concepts/rules/conditions/) describes the syntax and the commands the engine checks against.

## file_not_found

A `--file` path names a file that does not exist, so it was not validated.

Severity: error. Reported by `opentide validate`, with the path in `context.targets`. It fails the `uuid-format`, `schema` and `queries` checks, as `scope_no_match` does; `scope_no_match` stays for a path that exists but matches no object.

### Example

```bash
opentide validate --file objects/rules/does-not-exist.yaml
```

### How to fix

Fix the path: it is read relative to the working directory and to the workspace root, and whether its case matters depends on the filesystem. `--file` takes a path or a file name, not a glob: a quoted pattern such as `'objects/rules/*.yaml'` is reported here too, so let the shell expand it. Run `opentide validate` without `--file` to check every object.

## filename_mismatch

An object file's name is not the stem `lint.toml` `[filenames].style` (or its kind's `[filenames.<kind>].style`) asks for: `slugify(name)` by default.

Severity: warning. Reported by `opentide lint` (filenames check).

### Example

```text illustrative
objects/threats/Simulated Actor.yaml   # name: Simulated Actor → simulated-actor.yaml
```

With `style = "name"` the stem is the name, less the characters a file name cannot hold (`< > : " / \ | ? *`, control characters, and spaces or dots at either end):

```text illustrative
objects/threats/actor.yaml   # name: Simulated Actor → Simulated Actor.yaml
```

A stem Windows reserves for a device (`CON`, `PRN`, `AUX`, `NUL`, `CONIN$`, `CONOUT$`, `COM0`-`COM9`, `LPT0`-`LPT9`, in any case and with any extension) gets a `_` before it under either style:

```text illustrative
objects/rules/con.yaml   # name: CON → _con.yaml
```

### How to fix

Run `opentide lint --fix`, which renames the file. When another file already has the expected name (compared without regard to case), the object gets the first eight characters of its UUID as a suffix.

If the catalogue keeps another convention, set `style` in `.opentide/configurations/lint.toml`: `"name"` for the object's name as the file name, `"none"` to stop comparing the stem with the name. `pattern` checks the stem against a regular expression (`opentide explain filename_pattern`). `[filenames.threats]`, `[filenames.objectives]` and `[filenames.rules]` set either key for one kind of object.

## filename_pattern

An object file's name does not match the regular expression `lint.toml` sets for it.

Severity: warning, or the severity `[filenames]` sets. Reported by `opentide lint` (filenames check), only when `[filenames].pattern`, or the object kind's `[filenames.<kind>].pattern`, is set.

### Example

```toml
# .opentide/configurations/lint.toml
[filenames]
style = "name"
pattern = '^\[(SEN|XDR)\]\[[^\]]+\].+\[[^\]]+\]$'
```

```text illustrative
objects/rules/Some rule.yaml   # the stem is not [PLATFORM][GROUP]name[TENANT]
```

### How to fix

The pattern is matched against the whole file name without its extension (`re.fullmatch`), whatever `style` is. `lint --fix` cannot rename the file, because no name derives from a pattern: rename it so the stem matches, or change `pattern` in `.opentide/configurations/lint.toml` if the convention changed.

`pattern` applies together with `style`. When `style` asks for a stem and `lint --fix` renames the file to it, the pattern is checked against the new name. With `style = "name"` the stem is the object's `name`, so a stem that fails the pattern after `--fix` means the `name` itself does not fit it: change the name. With `style = "none"` only the pattern is checked.

## filename_slug

Retired in opentide 0.24.0; `opentide lint` reports a file name that is not the object's as `filename_mismatch`.

Severity: warning, while it was reported. The file name was not the one `lint.toml`'s `[filenames]` style derives from the object's name.

Until opentide 0.24.0, the language server reported it as a warning on an object's `name`, with a looser rule than `opentide lint` (any stem that started with the slug passed). The editor now reports what `opentide validate` reports, and `opentide lint` keeps the one file-name rule, `filename_mismatch` (KG-03).

### Example

```bash
opentide lint --check filenames
```

### How to fix

Nothing to fix: no command reports this code any more. A suppression list or SARIF baseline that names it can drop it.

## git

git is on `PATH`.

Reported by `opentide doctor`. Warns when it is missing: `--changed`, the default branch and the CI setup need it.

### Example

```text illustrative
✓ git 2.43.0 · git
```

### How to fix

Install git from your package manager or https://git-scm.com.

## git_repository

The workspace is in a git repository, and its default branch (`origin/HEAD`).

Reported by `opentide doctor`. Warns when it is not a repository, or `origin/HEAD` is not set.

### Example

```text illustrative
! ./ is not in a git repository · git_repository
  → git init ./
```

### How to fix

Run the command it prints: `git init` for a new repository, or `git remote set-head origin --auto` when `origin/HEAD` is unset.

## google_secops_compile_error

Google SecOps's compiler refuses a rule in a live query check.

Severity: error. Reported by `opentide validate query --platform google_secops --live` (google-secops-1.0). The rule's assembled text is compiled by `verifyRuleText`, which resolves the instance's reference lists and data tables and creates nothing. Each `ERROR` diagnostic is placed on the section key and line it falls in, with Google's message and documentation link.

### Example

```text illustrative
google_secops_compile_error: configurations.google_secops.condition line 1, column 1: event variable $success is not used
```

### How to fix

Fix the section and line the finding names, then run the check again.

## google_secops_compile_warning

Google SecOps's compiler accepts a rule with a warning in a live query check.

Severity: warning. Reported by `opentide validate query --platform google_secops --live`, and logged by `opentide deploy` (google-secops-1.0): `verifyRuleText` answered `success` with a `WARNING` diagnostic, placed on the section key and line it falls in. The rule still deploys.

### Example

```text illustrative
google_secops_compile_warning: configurations.google_secops.events line 2, column 5: reference lists are deprecated
```

### How to fix

Read Google's message and its documentation link; change the section when the warning applies.

## google_secops_create_no_id

A Google SecOps create answered without a rule id.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Google answered 2xx with a `name` that does not end in a rule id, or with a body that is not JSON. The `name` of the created rule must end in `rules/ru_<uuid>`, the id deploy records in `.opentide/states/deployment/`. Without it the rule may exist on the instance with no binding.

### Example

```text illustrative
google_secops_create_no_id: rules.create for password_spray answered name None, which does not end in a rule id
```

### How to fix

Find the rule in Google SecOps (Detection, Rules) by its name. Delete it, or record its `ru_` id under `platforms.google_secops.<tenant>` in the rule's `.opentide/states/deployment/<uuid>.json` and commit it.

## google_secops_create_unconfirmed

A Google SecOps create got no answer or a server error, so the rule may exist without a binding.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). The `rules.create` request timed out, its connection was reset, or Google answered a 5xx (`503` included), which can come after the rule was written. Google may have created the rule, but its id never reached opentide, so nothing was recorded, and deploy does not send the create again: a second rule with the same name would follow. The next deploy of the rule lists the instance's rules first and adopts the one whose `meta:` holds the rule's `opentide_uuid` (`google_secops_rule_adopted`): the create that landed.

### Example

```text illustrative
google_secops_create_unconfirmed: the create of rule password_spray got no answer (read timed out)
```

### How to fix

Find the rule in Google SecOps (Detection, Rules) by its name. Delete it and deploy again, or record its `ru_` id under `platforms.google_secops.<tenant>` in the rule's `.opentide/states/deployment/<uuid>.json` and commit it.

## google_secops_credentials_missing

opentide has no usable Google credentials for a Google SecOps tenant.

Severity: error. Reported by `opentide deploy`, `opentide validate query --live` and `opentide query` on a `google_secops` tenant (google-secops-1.0). The tenant's `credentials` variable is unset, names no file, or holds no service-account key; or the tenant names no `credentials` and Application Default Credentials are not set up.

### Example

```text illustrative
google_secops_credentials_missing: the credentials variable GOOGLE_SECOPS_CREDENTIALS is not set
```

### How to fix

Set the variable to a service-account key (its JSON, or the path to the file), or leave `credentials` out and set up Application Default Credentials (`gcloud auth application-default login`, or workload identity in CI).

## google_secops_delete_refused

Google SecOps refused to delete a rule, so deploy archived it.

Severity: warning. Reported by `opentide deploy` on a `google_secops` tenant with `deletion = "delete"` (google-secops-1.0). `DELETE` without `force` fails when the rule has detections or retrohunts. Google does not document the status it answers, so any 4xx but 401, 403, 404 and 429 counts as a refusal, and the warning carries Google's message. opentide never sends `force=true`, which deletes the detections too. The rule was disabled and archived instead, and its binding kept.

### Example

```text illustrative
google_secops_delete_refused: Google refused to delete rule ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1 because it has detections or retrohunts; it is archived instead
```

### How to fix

Nothing to do: an archived rule keeps its detections as the audit trail of what it found. Delete it in the console when they are no longer needed.

## google_secops_deployment_failed

A Google SecOps rule exists, but its run state could not be set.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). The rule text was created or updated and its id is recorded, but the update of its deployment (`enabled`, `alerting`, `runFrequency`, `archived`) failed. The binding is kept: the next deploy repairs the run state. A recorded rule that Google answers it no longer has (`404` with `NOT_FOUND`) is not this error: deploy looks it up by its `opentide_uuid`, then adopts it or creates it again.

### Example

```text illustrative
google_secops_deployment_failed: rule ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1 is bound, but its run state could not be set
```

### How to fix

Read Google's error in the message (a permission such as `chronicle.ruleDeployments.update`, a run frequency) and deploy again.

## google_secops_live_frequency_unavailable

A Google SecOps rule with two or more event variables asks for `run_frequency: LIVE`.

Severity: warning (an advisory). Reported by `opentide validate` and `opentide lint` on a `google_secops` block (google-secops-1.0). Google allows `LIVE` for single-event rules only: `verifyRuleText` does not list it for this rule, so deploy refuses it with `google_secops_run_frequency_not_allowed` before writing anything. Google also counts a single event variable with `match` and a count or outcome condition as multi-event; the advisory does not try to decide that, and deploy still refuses.

### Example

```yaml
configurations:
  google_secops:
    run_frequency: LIVE
    events: |
      $fail.metadata.event_type = "USER_LOGIN"
      $success.metadata.event_type = "USER_LOGIN"
```

### How to fix

Write `run_frequency: LIVE_CUSTOMIZABLE`, or remove `run_frequency`: deploy then sends none, and Google gives the rule its default frequency.

## google_secops_meta_key

A Google SecOps block's `meta` holds a key deploy cannot write.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `google_secops` block (google-secops-1.0). Each extra meta key is written after the derived meta as `key = "value"`: it must be an identifier that is not a YARA-L keyword, it must not be a key deploy derives (`author`, `description`, `severity`, `priority`, `technique`, `opentide_uuid`, `opentide_version`), and its value is a string. The finding is on `meta.<key>`.

### Example

```yaml
configurations:
  google_secops:
    meta:
      severity: Low        # deploy writes severity itself
      data_source: Okta
```

### How to fix

Remove the derived key (set `severity` on the block instead) or rename it; quote a value YAML would read as a number or a boolean.

## google_secops_name_duplicate

Two enabled Google SecOps blocks resolve to one YARA-L rule name.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `google_secops` block (google-secops-1.0). The rule name is the block's `name`, else the rule's title lower-cased with runs of other characters as `_`. Names are compared case-insensitively: a composite rule that matches a producer by `detection.detection.rule_name` would match both, and Google's own tooling treats names as unique regardless of case.

### Example

```yaml
# rule-a.yaml: name: Password spray
# rule-b.yaml:
configurations:
  google_secops:
    name: PASSWORD_SPRAY
```

### How to fix

Give one of the blocks its own `configurations.google_secops.name`, or rename one of the rules.

## google_secops_request_failed

A Chronicle API request for one Google SecOps rule failed.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Google answered an error other than the ones deploy handles itself, or stayed rate limited (`RESOURCE_EXHAUSTED` or HTTP 503) after three waits: `Retry-After` (seconds or a date, at most 120 seconds), else the `RetryInfo` delay Google names (at most 120 seconds), else 5, 15 and 60 seconds. The message carries Google's `error.status` and `error.message`. The other rules still deploy.

### Example

```text illustrative
google_secops_request_failed: INVALID_ARGUMENT: the rule text is too long
```

### How to fix

Read Google's status and message; deploy again once the cause is fixed.

## google_secops_risk_score_missing

A Google SecOps rule's `outcome` assigns no `$risk_score`.

Severity: warning (an advisory: the rule still validates and deploys). Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `google_secops` block (google-secops-1.0). Without `$risk_score`, Google gives every detection of the rule the instance's default score, 40 for an alert and 15 otherwise unless the instance's settings change them, whatever it detects.

### Example

```yaml
configurations:
  google_secops:
    outcome: |
      $host = $e.principal.hostname
```

### How to fix

Add a `$risk_score` line to `outcome`, an integer from 0 to 100 (`$risk_score = 70`), or an aggregation in a rule with `match` (`$risk_score = max(70)`).

## google_secops_rule_adopted

A Google SecOps rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Its `--json` row has `adopted: true` when the rule had no recorded id. Deploy writes `opentide_uuid = "<uuid>"` into every rule's `meta:` section.

Deploy looks the rule up by that marker, compared exactly, in two cases:

- before it creates a rule that has no binding for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others);
- when the recorded rule answers `404`.

To look, it lists the instance's rules (`GET rules?view=FULL`, every page). A rule whose id is bound to another rule in deployment state never counts. Exactly one other rule held the marker. Deploy updated it (or disabled it, archived it or deleted it, as the status says) instead of creating another, and recorded its `ru_` id as a create's. The listing is read once per tenant per run.

Every opentide release that deployed to Google SecOps (0.28.0 on) wrote the marker, so a copy an earlier run created without keeping its id is found too. A rule whose `opentide_uuid` was edited out in the console is not.

### Example

```text illustrative
google_secops_rule_adopted: rule_id ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1
```

### How to fix

Nothing to fix. Commit the updated deployment state wherever the run keeps it.

## google_secops_rule_compilation_failed

Google reports that a deployed Google SecOps rule no longer compiles.

Severity: warning. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0), from the rule it reads before an update. `compilationState` `FAILED` happens after a backwards-incompatible change to Google's compiler, or when a reference list or data table the rule uses is gone; the rule then does not run. Deploy goes on: a changed text is verified and sent as usual.

### Example

```text illustrative
google_secops_rule_compilation_failed: Google reports the rule's compilation as FAILED
```

### How to fix

Run `opentide validate query --platform google_secops --live` to see Google's diagnostics for the rule, fix the sections they name, and deploy again.

## google_secops_rule_conflict

A Google SecOps rule changed between deploy's read and its update.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). The text update carried the `etag` of the rule deploy had just read, and Google refused it (HTTP 409, `ABORTED`): someone or something changed the rule in between. Nothing was written, and deploy does not retry in the same run.

### Example

```text illustrative
google_secops_rule_conflict: rule ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1 changed between its read and the update (etag mismatch)
```

### How to fix

Deploy again. When it keeps happening, find what else edits the rule in Google SecOps.

## google_secops_rule_duplicated

Several Google SecOps rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Deploy looked the rule up by its `opentide_uuid` meta entry, either because the rule has no binding or because its recorded rule answered `404`. More than one of the instance's rules held it. Nothing was written. The error's `ids` field lists them.

### Example

```text illustrative
google_secops_rule_duplicated: 2 Google SecOps rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000061: ru_…b1, ru_…b2. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In Google SecOps (Detection, Rules), archive or delete every rule the message names but one, or all of them. Then deploy again.

## google_secops_rule_execution_limited

Google reports that it limits or pauses a Google SecOps rule's runs.

Severity: warning. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0), from the rule deployment it reads before an update. `executionState` `LIMITED` means Google does not guarantee the rule's runs, usually because it is expensive or produces too many detections; `PAUSED` means Google does not run it at all. Deploy goes on: the text and run state are still updated.

### Example

```text illustrative
google_secops_rule_execution_limited: Google reports the rule's execution as PAUSED: it is not run at all
```

### How to fix

Open the rule in Google SecOps (Detection, Rules) to see why. Narrow `events` (filter on `metadata.event_type` or `metadata.log_type`), shorten the `match` window, or reduce the detections it produces, then deploy again.

## google_secops_rule_id_literal

A Google SecOps rule matches a producer rule by a literal `ru_…` id.

Severity: warning (an advisory). Reported by `opentide validate` and `opentide lint` on a `google_secops` block (google-secops-1.0). A rule id differs on every instance and changes when the rule is recreated, so a composite rule that compares `detection.detection.rule_id` with a literal stops matching after a redeploy or on another tenant.

### Example

```yaml
configurations:
  google_secops:
    events: |
      $d.detection.detection.rule_id = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1"
```

### How to fix

Match the producer by its name, which opentide derives the same way on every instance: `$d.detection.detection.rule_name = "password_spray_then_success"`.

## google_secops_rule_lookup_failed

The instance's Google SecOps rules could not be listed to look the rule up by its opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0).

Deploy lists the instance's rules (`GET rules?view=FULL`) to find the one whose `meta:` holds `opentide_uuid = "<uuid>"`. It does so before it creates a rule with no binding, and before it creates again a recorded rule that answered `404`. The listing failed, for one of these reasons:

- Google refused a page;
- a page could not be read (a rule with no `name`, a `name` that ends with a malformed `ru_` id, a rule with no `text`, or a `nextPageToken` that is not text); a rule whose id is not a `ru_` one is left out, not a failure;
- a page token repeated;
- the listing passed its page limit.

An adoption whose rule id is not a UUID fails the same way: no marker can name it.

Deploy never creates a rule it could not look up, so a copy is never doubled. Credentials the instance refuses, or an instance that cannot be reached, stop the tenant instead (`google_secops_tenant_unauthorized`, `google_secops_tenant_unreachable`). A listing that failed is not kept: the tenant's next rule lists again.

The same code is reported when Google answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete, the same answer is `google_secops_request_failed`, and the id is kept too.

### Example

```text illustrative
google_secops_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000061 by its opentide marker failed, so nothing was written: the rules of the instance could not be listed (GET rules: HTTP 500 INTERNAL: backend error)
```

### How to fix

Run the deploy again. If it keeps failing, check that the credentials may list rules (`chronicle.rules.list`).

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## google_secops_rule_missing

The Google SecOps rule a binding names no longer exists, and the rule is being retired.

Severity: warning. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Under `DELETION`, its `DELETE`, or the archive's read and writes, answered `404` with `NOT_FOUND` in Google's error envelope, and the instance's rule list (`GET rules`, every page) answered without the rule; the rule's row is `skipped`, `already gone from the tenant`. Deploy created nothing and removed the binding. Under `DISABLEMENT`, reading or updating the recorded rule answered 404: deploy creates nothing, removes the binding and raises this warning. `opentide deploy` then looks the rule up by its `opentide_uuid`: it disables the one rule found (`google_secops_rule_adopted`) and records its id, or, when none carries it, skips the rule with `external_id_missing`. A project, location or instance that does not exist answers `NOT_FOUND` too, and its rule list fails: that is not this warning, nor a list that still names the rule, nor a `404` without Google's `NOT_FOUND` (a proxy's page, an endpoint that is not the Chronicle API). Each fails the rule and keeps the binding.

### Example

```text illustrative
google_secops_rule_missing: the recorded rule no longer exists on the instance; its id is removed
```

### How to fix

Nothing to do: commit `.opentide/states/deployment/`. If every rule of a tenant reports it, check that tenant's `project`, `location` and `instance`.

## google_secops_rule_name

A Google SecOps block's `name` is not a YARA-L rule name.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `google_secops` block (google-secops-1.0). The name is written as `rule <name> {`: it must be an identifier, `[A-Za-z_][A-Za-z0-9_]*`, and not a YARA-L keyword such as `match` or `rule`. An empty `name` is derived from the rule's title instead.

### Example

```yaml
configurations:
  google_secops:
    name: password-spray   # a hyphen is not allowed
```

### How to fix

Write the name with letters, digits and underscores (`password_spray`), or remove `name` to use the one derived from the rule's title.

## google_secops_rule_recreated

The Google SecOps rule a binding names no longer exists, so it was created again.

Severity: warning. Raised when reading or updating the recorded rule answers 404 (google-secops-1.0, Errors). `opentide deploy` first lists the instance's rules for one whose `meta:` holds the rule's `opentide_uuid`, leaving out the recorded id and ids bound to other rules. One found is adopted instead (`google_secops_rule_adopted`, not this warning). When none is, the rule is verified and created again, the binding is replaced with the new id, and this warning is raised. A request that names no rule UUID (the SDK's `deploy_rule`) creates it again without the lookup. Detections of the old rule are not carried over.

### Example

```text illustrative
google_secops_rule_recreated: the recorded rule no longer exists on the instance; creating it again
```

### How to fix

Nothing to do: commit `.opentide/states/deployment/` with the new id. Find out who deleted the rule if that was not intended.

## google_secops_run_frequency

A Google SecOps block's `run_frequency` is not one opentide deploys.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `google_secops` block (google-secops-1.0). `run_frequency` is `LIVE`, `LIVE_CUSTOMIZABLE`, `HOURLY_CUSTOMIZABLE` or `DAILY`. Google's legacy `HOURLY` is refused: Google remaps it, so the stored rule would never match the block.

### Example

```yaml
configurations:
  google_secops:
    run_frequency: HOURLY
```

### How to fix

Write `HOURLY_CUSTOMIZABLE` (or another of the four values), or remove `run_frequency`: deploy then sends none, and Google keeps the rule's frequency, or gives a new rule its default.

## google_secops_run_frequency_not_allowed

A Google SecOps block's `run_frequency` is not one Google allows for the rule.

Severity: error. Reported by `opentide deploy` before any write, and by `opentide validate query --platform google_secops --live` (google-secops-1.0). `verifyRuleText` answers the frequencies the rule can run at (`allowedRunFrequencies`): `LIVE` is for single-event rules, `LIVE_CUSTOMIZABLE` for multi-event windows under an hour, `HOURLY_CUSTOMIZABLE` up to two days, `DAILY` beyond.

### Example

```text illustrative
google_secops_run_frequency_not_allowed: run_frequency LIVE is not one Google allows for this rule (LIVE_CUSTOMIZABLE, HOURLY_CUSTOMIZABLE, DAILY); nothing was written
```

### How to fix

Set `run_frequency` to one of the frequencies the message lists, or remove it: deploy then sends no `runFrequency`, and Google keeps the rule's frequency, or gives a new rule its default.

## google_secops_schedule

A Google SecOps block's `schedule` cannot be sent with its run frequency, or holds a duration that is not one.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `google_secops` block (google-secops-1.0). Schedule customizations apply to `LIVE_CUSTOMIZABLE` and `HOURLY_CUSTOMIZABLE` rules only, and `late_arriving_data_adjustment` is a positive duration with unit `s`, `m`, `h` or `d` (`30m`, `2h`). The finding is on `schedule`, or on `schedule.late_arriving_data_adjustment`.

### Example

```yaml
configurations:
  google_secops:
    run_frequency: LIVE
    schedule:
      late_arriving_data_adjustment: half an hour
```

### How to fix

Set `run_frequency` to `LIVE_CUSTOMIZABLE` or `HOURLY_CUSTOMIZABLE`, or remove `schedule`; write the adjustment as a duration such as `30m`.

## google_secops_severity

A Google SecOps block's `severity` or `priority` is not one of Google's values.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `google_secops` block (google-secops-1.0). Both are written into the rule's meta and must be `Info`, `Low`, `Medium`, `High` or `Critical`, Google's community spelling. `Informational` is opentide's alert severity, not Google's.

### Example

```yaml
configurations:
  google_secops:
    severity: Informational
```

### How to fix

Use `Info`, `Low`, `Medium`, `High` or `Critical`, or remove the key: `severity` is derived from `response.alert_severity`, and `priority` defaults to the severity.

## google_secops_tenant_unauthorized

A Google SecOps instance refused opentide's credentials.

Severity: error. Reported by `opentide deploy` and `opentide validate query --live` on a `google_secops` tenant (google-secops-1.0). The instance answered HTTP 401 or 403, or no access token could be obtained (Google refused the credentials, or answered with no token): no rule on that tenant is deployed or checked. A token endpoint that cannot be reached, or that sends no answer in time, is `google_secops_tenant_unreachable`. A token failure happens before the request is sent, so it is never an unanswered create. User credentials from Application Default Credentials send their quota project (`x-goog-user-project`); Google refuses them without one.

### Example

```text illustrative
google_secops_tenant_unauthorized: tenant secops-eu refused the request (HTTP 403 PERMISSION_DENIED): Permission 'chronicle.rules.create' denied
```

### How to fix

Give the service account (or the Application Default Credentials principal) the permissions on the instance: `chronicle.rules.verifyRuleText`, `.create`, `.get`, `.update`, `.delete`, `chronicle.ruleDeployments.get`, `.update`, and `chronicle.events.udmSearch` for `opentide query`. Check `project`, `location` and `instance` in `platforms/google_secops.toml`. With user Application Default Credentials, set a quota project: `gcloud auth application-default set-quota-project <project>`.

## google_secops_tenant_unreachable

A Google SecOps instance did not answer, so no rule was deployed to it.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). A request to the instance's endpoint, or to Google's token endpoint, failed in transit (DNS, TLS, a refused or reset connection, a timeout). The tenant stops; the others go on.

### Example

```text illustrative
google_secops_tenant_unreachable: google_secops tenant 'eu' at https://eu-chronicle.googleapis.com sent no complete answer within 30s
```

### How to fix

Check the tenant's `location` (or `endpoint`), the network and proxy between the runner and Google, and `ssl`; then deploy again.

## google_secops_verify_failed

Google SecOps does not compile a rule, so deploy neither creates nor updates it.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Deploy sends the assembled rule to `verifyRuleText` before every create and every text update. Each of Google's diagnostics is reported at the section key and line it falls in (`configurations.google_secops.events line 3, column 5`), or on the block when it falls in the generated header or meta.

### Example

```text illustrative
google_secops_verify_failed: Google SecOps does not compile rule password_spray: configurations.google_secops.events line 3, column 5: field principal.nope does not exist
```

### How to fix

Fix the section the diagnostic names and run `opentide validate query --platform google_secops --live`, which asks the same compiler without deploying.

## graylog_aggregation

A Graylog aggregation condition does not parse, or a call has the wrong arguments.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `aggregation.condition` (or `aggregation` when it has no condition). The condition compares series with numbers: `count() >= 3 OR card(parent_image_lc) >= 2`. The functions are `avg`, `card`, `count`, `latest`, `max`, `min`, `percentage`, `percentile`, `stddev`, `sum`, `sumofsquares` and `variance`; `count` takes no field or one, `percentile` a field and a percentile from above 0 to 100, every other function one field. Operators `AND`, `OR` and `NOT` are upper case. Arguments are separated by one comma (`percentile(bytes, 95)`), and parentheses and `NOT` nest at most 32 deep.

### Example

```yaml
configurations:
  graylog:
    aggregation:
      condition: count() >= 3 or avg() > 1
```

### How to fix

Write the condition in the grammar: `count() >= 3 OR avg(bytes) > 1`.

## graylog_alias_unknown

A Graylog block names a stream or notification alias the tenant does not define.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0), before any call for that rule, and by `opentide deploy --dry-run`. Blocks name streams and notifications by alias; each tenant maps the aliases to ids in `stream_ids` and `notification_ids`.

### Example

```text illustrative
graylog_alias_unknown: tenant 'graylog-prod': stream alias(es) sysmon are not in the tenant's stream_ids table
```

### How to fix

Add the alias to the tenant's table in `platforms/graylog.toml`, or change the block.

## graylog_all_streams

A Graylog definition names no stream, so it searches every stream.

Severity: warning. Reported by `opentide validate` on a `graylog` block (graylog-1.0); never fails a rule. The block sets no `streams` and no `stream_categories`, and a tenant it deploys to sets no default `streams`: Graylog then searches every stream the token's user can read.

### Example

```yaml
configurations:
  graylog:
    query: EventID:1
```

### How to fix

Set `streams` on the block, or default `streams` on the tenant's `[tenants.setup]`.

## graylog_analyzed_field

A regex, wildcard or range applies to Graylog's analysed message field.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. `message`, `full_message` and the Graylog Schema's `text/standard` fields (`http_url_analyzed`, `http_user_agent_analyzed`) are tokenised and lower-cased, so a regex or wildcard matches single tokens, never the whole value. A field declared in the `columns` of a `graylog` log source in `visibility.toml` takes its declared type instead: `text` is analysed, any other type is not, even when the schema types that name as `text` (see [Columns](../usage/configuration.md#columns)); `message` and `full_message` stay analysed.

### Example

```yaml
configurations:
  graylog:
    query: message:/.*powershell -enc.*/
```

### How to fix

Match a keyword field the pipeline extracts, or search the words as a phrase (`message:"powershell -enc"`).

## graylog_create_unconfirmed

A Graylog create got no answer, so the definition may exist without a binding.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). `POST /api/events/definitions` got no answer (a timeout, a reset), or answered no id. The create may have succeeded, but its id never reached opentide, so nothing was recorded. Titles are not unique, so deploy does not retry in the run, which could create a second definition, and the listing it made before the create cannot settle it. The definition carries the rule's opentide marker (the tag `opentide.<uuid>` on 7.2 and later, the description's last line `opentide: <uuid>` before), so the next run finds it by that marker and adopts it (`graylog_rule_adopted`), or creates it if Graylog kept none.

### Example

```text illustrative
graylog_create_unconfirmed: the create of "mshta remote script" got no answer, so Graylog may have saved the definition with an id opentide does not know. It was not sent again, since titles are not unique and a second create could make a copy. The definition carries the tag opentide.00000000-0000-4000-8003-000000000061: the next deploy finds it by that marker and adopts it, or creates it if Graylog kept none
```

### How to fix

Deploy again. Nothing is deleted or recorded by hand: the rerun adopts the definition if Graylog kept it. If the rerun reports `graylog_rule_duplicated`, delete all but one of the definitions it names.

## graylog_definition_immutable

Graylog refuses to change or delete an event definition outside the default scope.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). The definition's `_scope` is not `DEFAULT` (a content pack or Illuminate installed it). Deploy reads the scope before an update and stops there, sending nothing; Graylog's own answer to a change ("Immutable entity cannot be modified", 7.x's HTTP 500 "Entity scope cannot be modified.") and to a delete ("Non-deletable entity cannot be deleted") is this error too. Deploy always sends `_scope: DEFAULT` and never changes a scope.

### Example

```text illustrative
graylog_definition_immutable: Immutable entity cannot be modified; deploy never changes a definition's scope
```

### How to fix

Point the rule's binding in `.opentide/states/deployment/<uuid>.json` at a definition opentide created, or remove it so deploy creates one.

## graylog_definition_in_use

Graylog refuses to delete an event definition another one depends on.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0) under `DELETION`. Another definition (a correlation) depends on this one, so Graylog keeps it, and the binding stays.

### Example

```text illustrative
graylog_definition_in_use: another definition depends on this one: ...
```

### How to fix

Remove or change the dependent definitions named in the message, then deploy again.

## graylog_definition_invalid

Graylog refused an event definition, naming the fields at fault.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). Graylog answered 400 with `{"errors": {<field>: [<message>]}}`: a value it does not accept. Graylog saves a definition that names a notification it does not hold, so before a create or an update deploy reads each notification (`GET /api/events/notifications/<id>`, which needs `eventnotifications:read`); one Graylog answers "doesn't exist" for is this error on `notifications`, and nothing is written. A notification deploy cannot read (a token without `eventnotifications:read`, a route's 404, a 5xx) does not fail the rule: Graylog decides, and deploy warns `graylog_notification_unchecked`.

### Example

```text illustrative
graylog_definition_invalid: notifications: Notification 65f0c0ffee0123456789abcf doesn't exist; nothing is saved
```

### How to fix

Fix the field Graylog names: for an id, the tenant's `stream_ids` or `notification_ids` table.

## graylog_definition_missing

The recorded Graylog event definition was gone when deploy came to disable it.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0) under `DISABLEMENT`. The scope read or `PUT` answered 404; deploy looks the rule up by its opentide marker, and when no definition carries it there is nothing to disable, so it creates nothing and removes the id from `.opentide/states/deployment/` (a definition that carries it is adopted and disabled instead: `graylog_rule_adopted`).

### Example

```text illustrative
graylog_definition_missing: the recorded definition no longer exists on the tenant; its id is removed
```

### How to fix

Commit the updated deployment state.

## graylog_definition_recreated

The recorded Graylog event definition was gone, so deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). The scope read or `PUT /api/events/definitions/{id}` answered 404 (`Event definition <id> doesn't exist`): someone deleted the definition in Graylog. Deploy looks the rule up by its opentide marker in the tenant's definitions first; when none carries it, it creates the definition again and replaces the id in `.opentide/states/deployment/` (when one does, it adopts that one: `graylog_rule_adopted`).

### Example

```text illustrative
graylog_definition_recreated: the recorded definition no longer exists on the tenant; creating it again
```

### How to fix

Commit the updated deployment state. Delete definitions through a `DELETION` status, not in Graylog.

## graylog_double_backslash

A Graylog query holds four backslashes in a row.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. In a Graylog query, `\\` is one literal backslash, so `\\\\` matches two, which a Windows path does not have.

### Example

```yaml
configurations:
  graylog:
    query: 'image_lc:/.*\\\\\\\\mshta\.exe/'
```

### How to fix

Write one literal backslash as `\\` in the query text (in single-quoted YAML, as written).

## graylog_event_field

A Graylog event field has an invalid name or value.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `event_fields.<name>`. A name matches `[A-Za-z0-9_.@-]+`. A value is a bare message field name (copied from the message that fired the event), a string containing `${` (a Graylog template), `{template: ...}`, or `{lookup: {table, key_field}}`.

### Example

```yaml
configurations:
  graylog:
    event_fields:
      family: two words
```

### How to fix

Write constant text as `{template: "two words"}`, or name a message field.

## graylog_event_key

A Graylog event_key item is not an event field of the block.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `event_key`. Graylog builds the event key from event fields, and refuses a key field `event_fields` does not define.

### Example

```yaml
configurations:
  graylog:
    event_fields: {host: source}
    event_key: user
```

### How to fix

Add the field to `event_fields`, or key on one that is there.

## graylog_event_limit

A Graylog block's event_limit is out of range, or set on an aggregation.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `event_limit`. `event_limit` caps the events one run of a filter creates: an integer from 1 to 1,000. An aggregation creates one event per group and takes none.

### Example

```yaml
configurations:
  graylog:
    event_limit: 5000
```

### How to fix

Set a value from 1 to 1,000, or remove `event_limit` from an aggregation.

## graylog_field_name

A Graylog aggregation groups by a name that is not a field name.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `aggregation.group_by`. A Graylog field name matches `[A-Za-z0-9_.@-]+`.

### Example

```yaml
configurations:
  graylog:
    aggregation:
      group_by: [src ip]
      condition: count() > 1
```

### How to fix

Group by the field's real name (`src_ip`).

## graylog_field_unsupported_version

A Graylog block sets a field the tenant's version cannot take.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). `summary` (the event summary template) needs Graylog 7.1, and block `tags` need 7.2. Deploy leaves the field out of the request rather than let Graylog 6.3 drop it silently or 7.x refuse it.

### Example

```text illustrative
graylog_field_unsupported_version: summary is left out: Graylog 6.3.5 has no event summary template (7.1 and later)
```

### How to fix

Upgrade the tenant, or remove the field from the block.

## graylog_forbidden

Graylog refused a request for want of a permission.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). Graylog answered 403; the rule fails and the next one is sent. The token's user needs `eventdefinitions:create`, `eventdefinitions:read`, `eventdefinitions:edit` and `eventdefinitions:delete`, and `streams:read` on every stream a definition names. `eventdefinitions:read` is needed on every definition: without it a rule with no recorded id fails before any write, as `graylog_rule_lookup_failed`. Nothing else is needed (`eventnotifications:read` is optional: without it deploy warns `graylog_notification_unchecked` and cannot refuse a notification id the tenant does not hold): deploy reads the server's version from `GET /api/`, which asks for no permission.

### Example

```text illustrative
graylog_forbidden: POST /api/events/definitions?schedule=true was refused (HTTP 403)
```

### How to fix

Grant the token's user the permissions, most often `streams:read` on the definition's streams.

## graylog_leading_wildcard

A Graylog query term starts with `*` or `?`.

Severity: error. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. Graylog passes the query to `query_string` with `allow_leading_wildcard` from the server's `allow_leading_wildcard_searches`, `false` by default, and refuses the query ("'*' or '?' not allowed as first character"). opentide drops the finding when every tenant the block deploys to sets `allow_leading_wildcard = true`; offline, with no tenant, it is an error.

### Example

```yaml
configurations:
  graylog:
    query: image_lc:*\\mshta.exe
```

### How to fix

Write a regex with a leading `.*` (`image_lc:/.*\\mshta\.exe/`), or set `allow_leading_wildcard = true` on every tenant whose server allows leading wildcards.

## graylog_list_shape

A Graylog list field is not a string or a list of distinct, non-blank strings.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at the list field: `tags`, `streams`, `stream_categories`, `event_key`, `notifications` or `aggregation.group_by`. Each takes one string or a list of strings; a string is a one-item list.

### Example

```yaml
configurations:
  graylog:
    streams: [sysmon, sysmon]
```

### How to fix

Write one string, or a list whose items are non-blank and not repeated.

## graylog_notification_unchecked

Deploy could not read a notification a Graylog event definition names, so nothing checked that it exists.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0), once per rule that names such a notification, listing each id and the answer Graylog gave. Before a create or an update deploy reads each notification (`GET /api/events/notifications/<id>`, which needs `eventnotifications:read`) to refuse an id Graylog does not hold (`graylog_definition_invalid`). Graylog itself saves a definition that names an unknown notification, so when the read fails (HTTP 403 for want of `eventnotifications:read`, which the documented least-privilege token does not have; a 404 that is not Graylog's "doesn't exist", such as a proxy's; a 5xx) the id is unchecked, and a wrong one deploys without an error and notifies nothing. The check stays optional so that a token without the permission still deploys: deploy goes on.

### Example

```text illustrative
graylog_notification_unchecked: could not read the notification(s) the definition names: 65f0c0ffee0123456789abcf (HTTP 403: the token lacks `eventnotifications:read`); opentide does not check that they exist, and Graylog will not check them either, so an id Graylog does not hold is saved without an error; grant `eventnotifications:read` to check them before saving
```

### How to fix

Grant the deploy token `eventnotifications:read` so that deploy refuses an unknown notification before anything is written, or check by hand that each id in the tenant's `notification_ids` table is a notification the tenant holds. For a 404 or a 5xx, check the tenant's address, proxy and health, then deploy again.

## graylog_open_range

A Graylog range has an open end, which Graylog's validator refuses.

Severity: error. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. `[1 TO *]` and `{* TO 5}` are refused by `POST /api/search/validate`, so deploy would never save the definition.

### Example

```yaml
configurations:
  graylog:
    query: EventID:[4624 TO *]
```

### How to fix

Write the bound as a comparison (`EventID:>=4624`), or give both ends.

## graylog_overlapping_window

A Graylog filter searches a window longer than its interval.

Severity: warning. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `schedule`; never fails a rule. With `window` longer than `every`, consecutive runs search overlapping time ranges, and a filter (no `aggregation`) creates an event for each message once per run that sees it.

### Example

```yaml
configurations:
  graylog:
    schedule: {every: 5m, window: 15m}
```

### How to fix

Make `window` equal to `every` (the default), or turn the filter into an aggregation.

## graylog_priority

A Graylog block's priority is not one of Graylog's priorities.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `priority`. The priorities are `Informational`, `Low`, `Medium`, `High` and `Critical`.

### Example

```yaml
configurations:
  graylog:
    priority: Urgent
```

### How to fix

Write one of the five, or leave `priority` out to derive it from `response.alert_severity`.

## graylog_priority_collapsed

Graylog before 7.1 has no Informational priority: the definition is sent as Low.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). The priority comes from the block's `priority`, else `response.alert_severity`. Graylog 7.1 added priority 0 (Informational); before it, deploy sends 1 (Low).

### Example

```text illustrative
graylog_priority_collapsed: Graylog 7.0.16 has no Informational priority: sent as Low (1)
```

### How to fix

Upgrade the tenant to 7.1 or later, or set `priority: Low` on the block.

## graylog_query_blank

A Graylog block has no query, or an empty one.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `query`. Every event definition searches with a query; an empty one would search every message.

### Example

```yaml
configurations:
  graylog:
    status: STAGING
    query: ""
```

### How to fix

Write the Graylog search query, for example `query: EventID:1 AND image_lc:/.*mshta\.exe/`.

## graylog_query_invalid

Graylog refused a query, so deploy saved nothing.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). Before every create and every update but a `DISABLEMENT`, deploy sends the query to `POST /api/search/validate`; Graylog stores a query it cannot parse without complaint, so an `ERROR` verdict fails the rule and no request saves it.

### Example

```text illustrative
graylog_query_invalid: Graylog refuses the query, so nothing is saved: Query parsing error:
Cannot parse query, cause: incomplete query, query ended unexpectedly (line 1, column 0)
```

### How to fix

Fix the query at the line and column Graylog names, and check it with `opentide validate query --platform graylog --live`.

## graylog_query_warning

Graylog has a reservation about a query.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0) and `opentide validate query --live`: a `WARNING` or `INFO` explanation of `POST /api/search/validate` that is neither an unknown field nor a value type, such as `INVALID_OPERATOR`.

### Example

```text illustrative
graylog_query_warning: Invalid operator: Query contains invalid operator "and" (line 1, column 10)
```

### How to fix

Read Graylog's explanation and change the query; an operator is upper case (`AND`).

## graylog_regex_operator

A Graylog regex holds a character Lucene reads as a regex operator.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. An unescaped `#`, `&`, `@`, `<`, `>` or `~`, other than a numeric interval `<n-m>`, is an operator in Lucene's regex syntax, and Graylog's validator still says OK. `@` is "any string": `/.*@contoso\.com/` also matches `alicecontoso.com`; write `\@`.

### Example

```yaml
configurations:
  graylog:
    query: url_lc:/.*#section.*/
```

### How to fix

Escape the character (`\#`) when you mean it literally.

## graylog_regex_quote

A Graylog regex holds an unescaped double quote.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. Lucene reads a paired `"…"` in a regex as a literal string, so the quotes are not matched as characters: `/.*"c:".*/` matches `c:`, not `"c:"`. An unpaired `"` is the error `lucene_regexp` instead (Graylog's own answer is `expected '"'`).

### Example

```yaml
configurations:
  graylog:
    query: 'command_line_lc:/.*"c:".*/'
```

### How to fix

Escape each quote (`\"`) to match it as a character, or drop the quotes when the text between them is what you mean.

## graylog_regex_unsupported

A Graylog regex uses syntax Lucene's regex engine does not have.

Severity: error. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. An inline flag such as `(?i)`, `\b`, `\B`, lookahead or lookbehind, or a backreference: Lucene's regex engine accepts none of them, and Graylog matches nothing without saying so.

### Example

```yaml
configurations:
  graylog:
    query: command_line:/(?i).*mimikatz.*/
```

### How to fix

Match a lower-cased copy of the field instead (`command_line_lc:/.*mimikatz.*/`), written by a tenant pipeline; see the case section of the Graylog platform spec.

## graylog_request_failed

A Graylog request failed for a reason the failure table does not name.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0): an answer that is not 2xx and none of 400 with field errors, 401, 403, 404 on update, an immutable entity or a definition in use, such as a 500.

### Example

```text illustrative
graylog_request_failed: PUT /api/events/definitions/65f1c0de2a3b4c5d6e7f8091?schedule=true: HTTP 500: ...
```

### How to fix

Read Graylog's message and server log, then deploy again.

## graylog_rule_adopted

A Graylog rule with no recorded id was found on the tenant by its opentide marker, and adopted: its id is recorded.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `graylog` block (`platform::graylog::1.0`), in every run, when deployment state (and, in a pull or merge request run, the inflight id record) holds no id for the rule on the tenant, or holds one whose definition Graylog answers `404 Event definition <id> doesn't exist`. Before it creates anything, deploy lists the tenant's event definitions (`GET /api/events/definitions/paginated`, 100 a page, unfiltered, one listing per tenant per run) and looks for the rule's marker: the tag `opentide.<uuid>` (7.2 and later), or the description's last line `opentide: <uuid>` (every version; before 7.2 the only marker). Exactly one definition held it, so deploy took that definition as the rule's: its scope was read, it was updated (or disabled, or deleted, as the strategy says), and its id recorded as a create's. A staging run of a pull request whose recorded id was lost (a fork, a rerun before the record was published) therefore updates the definition it created before instead of creating a second one.

### Example

```text illustrative
graylog_rule_adopted rule_id=65f1c0de2a3b4c5d6e7f0001
```

### How to fix

Nothing to fix. If the definition found is not this rule's (someone copied the marker onto another definition), remove the tag or the last description line from that definition in Graylog, forget its id in `.opentide/states/deployment/<uuid>.json`, and deploy again.

## graylog_rule_duplicated

More than one of the tenant's event definitions carries a rule's opentide marker: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on a `graylog` block (`platform::graylog::1.0`) for a rule with no recorded id on the tenant, or whose recorded definition is gone. The listing of the tenant's definitions found several holding the marker: the tag `opentide.<uuid>` or the description's last line `opentide: <uuid>` on 7.2 and later (a tag on one definition and the line on another are two), the line before 7.2. One definition holding both is one. Deploy records no id, and sends nothing.

### Example

```text illustrative
graylog_rule_duplicated: 2 Graylog rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000060: 65f1c0de2a3b4c5d6e7f0001, 65f1c0de2a3b4c5d6e7f0002. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In Graylog, delete every definition the message names but one and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.

## graylog_rule_lookup_failed

Listing the tenant's event definitions to find a Graylog rule by its opentide marker failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `graylog` block (`platform::graylog::1.0`) for a rule with no recorded id on the tenant, or whose recorded definition is gone. Deploy looks the rule up by its marker before it creates it (`graylog_rule_adopted`), with `GET /api/events/definitions/paginated`, page after page of 100 until the definitions read reach the answer's `pagination.total`. Graylog leaves out of that listing, and of its total, each definition the token's user may not read, and still answers 200, so deploy first reads an id no definition has (`GET /api/events/definitions/000000000000000000000000`): a user that may read every definition is answered Graylog's own 404 (`Event definition <id> doesn't exist`), one that may read none, or only some, 403. Any answer but that 404 is a failed lookup. So is a listing that was refused (a non-2xx answer other than a refused token), that answered something that is not a page of definitions (no `elements` list, or no `pagination.total`), that came back short or empty with fewer definitions read than the largest `pagination.total` a page gave (also when definitions were created or deleted while it was read), or that needed more than 50 pages (5,000 definitions). Deploy never reads a failed lookup as "no definition carries the marker", so the rule fails and nothing is written: a create then could make a second copy of a definition an earlier run made.

The same code is reported when Graylog answers that the recorded definition does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the definition, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

### Example

```text illustrative
graylog_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000060 by its opentide marker failed, so nothing was written: GET /api/events/definitions/000000000000000000000000: HTTP 403: the token's user may not read every event definition (eventdefinitions:read), and Graylog leaves the ones it may not read out of its listing: Not authorized to access resource id <000000000000000000000000>
```

### How to fix

Read the error at the end of the message. For an HTTP 403, give the token's user a role with `eventdefinitions:read`, not limited to one definition (`eventdefinitions:read:<id>`): Graylog's `Event Definition Creator` role and definitions shared with the user are not enough. `opentide doctor --live` checks it. For a 404 that is not Graylog's own, check the tenant's `url` and any proxy in front of it. Once the lookup answers, deploy again. A tenant of more than 5,000 definitions cannot be looked up: remove the definitions it does not need.

When the message says that the tenant still lists the recorded definition, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## graylog_schedule

A Graylog block's schedule is invalid.

Severity: error. Reported by `opentide validate` on a `graylog` block (graylog-1.0), at `schedule` or the offending `schedule.<key>`. Exactly one of `every` and `cron` is set (or neither); `every` and `window` are durations greater than zero (`5m`, `1h10m`, `PT15M`); `cron` is a Quartz expression of 6 or 7 fields with `?` in day of month or day of week; `timezone` is an IANA zone name; `window` is set when `cron` is.

### Example

```yaml
configurations:
  graylog:
    schedule: {cron: "0 */5 * * * ?"}
```

### How to fix

Fix the key the finding names: with `cron`, also set `window` (`schedule: {cron: "0 */5 * * * ?", window: 5m}`).

## graylog_schema_field

A field in a Graylog query is one letter away from a field of the Graylog Schema, or the field in another case, and is not that field.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`, at the field name, with the schema field it is close to as the suggestion. Graylog Illuminate normalises log sources to the Graylog Schema, so a misspelt schema field matches nothing. The schema is open: a name far from every schema field is a custom field and is not reported, and neither are Graylog's built-in message fields, `_exists_` or a name with a wildcard. A name is a near miss when it is the schema field in another case, or one edit from it (a swapped pair is one edit), and is not likely a field of its own: a plural or singular of the field (`source_ips`), the field without or with an underscore (`username`), the HTTP header's spelling `http_referer`, a digit added or changed, and a letter added, removed or replaced in a word of four letters or fewer (`event_id` beside `event_uid`) are not reported. A field declared in the `columns` of a `graylog` log source in `visibility.toml` is not reported, whatever its spelling relative to the schema (the match is exact and case-sensitive); see [Columns](../usage/configuration.md#columns). This is the offline counterpart of `graylog_unknown_field`, which the tenant reports when no index maps the field.

### Example

```yaml
configurations:
  graylog:
    query: soruce_ip:10.0.0.1
```

```text illustrative
`soruce_ip` is not a field of the Graylog Schema; did you mean `source_ip`? A field the schema lacks matches nothing unless the messages hold it
```

### How to fix

Use the suggested field (`source_ip:10.0.0.1`). If the name is right and your messages hold it, it is a custom field that happens to sit one edit from a schema field: declare it in the `columns` of a `graylog` log source in `.opentide/configurations/visibility.toml` (`soruce_ip = { type = "ip" }`), and the check leaves it alone. The values of the GIM fields (`gim_event_category`, `gim_event_type`) are not checked.

## graylog_tenant_unauthorized

A Graylog tenant refused the access token.

Severity: error. Reported by `opentide deploy` on a `graylog` tenant (graylog-1.0). Graylog answered 401; no rule on the tenant deploys. The token is sent as HTTP Basic, the token as user name and `token` as password.

### Example

```text illustrative
graylog_tenant_unauthorized: tenant graylog-prod refused the access token: HTTP 401
```

### How to fix

Set the token's environment variable (`token = "$GRAYLOG_TOKEN"`) to a valid access token; access tokens expire after 30 days by default.

## graylog_tenant_unreachable

A Graylog tenant did not answer.

Severity: error. Reported by `opentide deploy` on a `graylog` tenant (graylog-1.0): DNS, a refused or reset connection, TLS or a timeout on a request other than a create. No further rule on the tenant deploys.

### Example

```text illustrative
graylog_tenant_unreachable: Cannot reach graylog tenant 'lab' at https://graylog.example.com: connection refused
```

### How to fix

Check the tenant's `url`, the network path, and `ssl`.

## graylog_title_duplicate

Two enabled Graylog blocks resolve to one event definition title.

Severity: warning. Reported by `opentide validate` on a `graylog` block (graylog-1.0); never fails a rule. The title is the block's `name`, else the rule's `name`. Graylog allows two definitions with one title, and its alert list cannot tell them apart.

### Example

```yaml
# rule-a.yaml and rule-b.yaml, both:
name: Office application spawns PowerShell
configurations:
  graylog:
    enabled: true
```

### How to fix

Give one of the blocks its own `configurations.graylog.name`, or rename one of the rules.

## graylog_unknown_field

Graylog does not know a field the query names, on the streams it searches.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0) and `opentide validate query --live`. Graylog's `UNKNOWN_FIELD`: no index of the definition's streams maps the field, so the query matches nothing until messages carry it. Field names are case-sensitive.

### Example

```text illustrative
graylog_unknown_field: Unknown field: Query contains unknown field: command_line_lc (line 1, column 12)
```

### How to fix

Check the field's spelling and case, the streams the definition searches, and the pipeline that writes the field.

## graylog_value_type

A query compares a Graylog field with a value of the wrong type.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0) and `opentide validate query --live`. Graylog's `INVALID_VALUE_TYPE`: the field is mapped as a number or a date, and the value is not one.

### Example

```text illustrative
graylog_value_type: Invalid value type: Type of EventID is long, cannot use value abc (line 1, column 30)
```

### How to fix

Compare the field with a value of its type.

## graylog_version_unsupported

A Graylog tenant runs a version opentide does not deploy to.

Severity: error. Reported by `opentide deploy` on a `graylog` tenant (graylog-1.0). Deploy reads `GET /api/` once per tenant, before any write, and builds every request for that version. Graylog below 6.3, or a server that reports no version, stops the tenant.

### Example

```text illustrative
graylog_version_unsupported: tenant graylog-prod runs Graylog '6.2.4+1a2b3c4'; opentide deploys to Graylog 6.3 and later
```

### How to fix

Upgrade the server to Graylog 6.3 or later, or remove the tenant from `platforms/graylog.toml`.

## graylog_version_vulnerable

A Graylog tenant runs a version affected by the access-token revocation flaw.

Severity: warning. Reported by `opentide deploy` on a `graylog` tenant (graylog-1.0), once per run. Graylog below 6.3.12, 7.0.16 or 7.1.12 is affected by GHSA-j769-9gv9-65gr: a revoked access token may keep working. Deploy goes on.

### Example

```text illustrative
graylog_version_vulnerable: Graylog 6.3.5 does not revoke access tokens reliably (GHSA-j769-9gv9-65gr)
```

### How to fix

Upgrade the server to 6.3.12, 7.0.16, 7.1.12 or later.

## harfanglab_block_not_stable

A HarfangLab block blocks or quarantines, but its maturity is not `Stable`, so the agent only alerts.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `harfanglab` block (harfanglab-1.0), at `configurations.harfanglab.action`. HarfangLab blocks or quarantines only with a stable rule; a rule deployed as testing or experimental never does. The warning fires when `action` is `Alert & Block` or `Alert, Block & Quarantine` and `maturity` is anything but `Stable`, including the default `Experimental` when the key is left out. Any other `action` deploys as an alert and earns no warning. It is an advisory: the rule validates and deploys.

### Example

```yaml
configurations:
  harfanglab:
    action: Alert & Block
    # maturity is left out: it defaults to Experimental
```

### How to fix

Set `maturity: Stable` when the rule should block or quarantine, or set `action: Alert` when it should only alert. Then run `opentide lint --check queries` again.

```yaml
configurations:
  harfanglab:
    action: Alert & Block
    maturity: Stable
```

## harfanglab_rule_adopted

A HarfangLab YARA file that carries the rule's marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `harfanglab` block with a `yara` rule (harfanglab-1.0). HarfangLab gives a YARA file its own id and ignores the one sent, so `.opentide/states/deployment/` records the id of each file. For a rule with none for the tenant, or whose recorded file is gone, deploy lists the tenant's YARA files (every page, once per tenant per run) and looks for the meta `id = "<uuid>"` of a rule in their `content`, among the files of the tenant's YARA source (`yara_source_id`, else `source_id`). A file whose id is bound to another rule never counts. Exactly one file carried it, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another.

A Sigma rule is addressed by its uuid and never adopted.

### Example

```text illustrative
harfanglab_rule_adopted: rule_id 42
```

### How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.

## harfanglab_rule_duplicated

Several HarfangLab YARA files carry the rule's marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `harfanglab` block with a `yara` rule (harfanglab-1.0). Deploy looked the rule's file up by its meta `id = "<uuid>"` (a rule with no recorded id, or a recorded file that is gone) and more than one file of the tenant's YARA source held it. Nothing was written; the error's `ids` field lists them.

### Example

```text illustrative
harfanglab_rule_duplicated: 2 HarfangLab rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000061: 41, 42. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In the HarfangLab console, delete every YARA file the message names but one, or all of them, and deploy again.

## harfanglab_rule_kind

A HarfangLab block sets both sigma and yara; a block is one kind.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_rule_leftover

A HarfangLab tenant still holds a rule of the other kind under the uuid of a rule that opentide deploys there: a change of kind left the old rule live, a Sigma rule beside a YARA rule or a YARA file beside a Sigma rule.

Severity: warning. Reported by `opentide deploy`, and as a finding note by `opentide drift` (harfanglab-1.0 1.20, drift 1.18). A Tide rule is one HarfangLab kind, Sigma or YARA, written at that kind's own endpoint. When a rule's `sigma` block is replaced by a `yara` block, deploy writes the YARA file and HarfangLab keeps the Sigma rule of the same uuid, and the same name, running beside it. After each YARA write or delete, deploy reads `SigmaRule/<uuid>/` once. A Sigma rule of the tenant's Sigma source (`sigma_source_id`, or the deprecated `source_id` where that is not set) is this warning. A Sigma rule of another source, or of none, is logged at information level under the same name and does not raise the run's warnings. Any other answer reports nothing. The read never fails the rule, deletes or writes anything, or changes deployment state, and a dry run does not make it. `opentide drift` makes the same read for each YARA rule it expects on the tenant and adds the note to the rule's finding without changing its state. After a Sigma write or delete, deploy looks in the YARA listing the run already made for its YARA rules (harfanglab-1.0 1.23); the Sigma rule never makes one. A file there that carries the rule's marker, meta `id = "<uuid>"`, is this warning, naming the file's id, when it is in the tenant's YARA source (`yara_source_id`, or the deprecated `source_id`), and is logged at information level otherwise. It looks only when the run's YARA rules made a complete listing: a run that deploys no YARA rule, whose listing did not complete, or whose YARA rules are all already bound (each written by `PUT` at its recorded id, with no lookup) does not look.

### Example

```text illustrative
harfanglab_rule_leftover: HarfangLab tenant soc still holds the Sigma rule 00000000-0000-4000-8003-000000000018, of this YARA rule's uuid: a change of kind leaves the old rule live. Delete it on the tenant if the YARA file replaces it; deploy never deletes it
```

### How to fix

If the rule is retired, the warning came with its delete: delete what the warning names too, or it goes on detecting. If the YARA rule replaces the Sigma rule, delete the Sigma rule of that uuid in the HarfangLab console (Threat Intelligence, Sigma rules). If the Sigma rule replaces the YARA rule, delete the YARA file the warning names (Threat Intelligence, YARA files). If both should run, give them separate Tide rules: one uuid deploys one kind.

## harfanglab_rule_lookup_failed

What the tenant holds of the rule's YARA file is not known, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `harfanglab` block with a `yara` rule (harfanglab-1.0). One of:

- The list of YARA files is not complete: a page failed or did not read, a file has no `id`, `content` or `source_id` member, fewer files were read than the list's `count`, or it passed 1000 pages. Deploy never creates a file it could not look up.
- The recorded file answered `404`, but the tenant still lists it, in another source for instance. A `404` alone does not prove a file is gone: the recorded id is kept.
- The tenant has no YARA source (`yara_source_id`, else `source_id`): nothing is looked up or proven gone, and no YARA file is deleted there.

A refused token stops the tenant instead.

### Example

```text illustrative
harfanglab_rule_lookup_failed: YARA file 42 answered 404, but the tenant lists it in source 7: check `yara_source_id`. Nothing was written and the recorded id is kept.
```

### How to fix

Set the tenant's `yara_source_id` to the source that holds its YARA files, or run the deploy again if the list failed. Check that the API token may read `/api/data/threat_intelligence/YaraFile/`.

## harfanglab_rule_name_duplicate

Two HarfangLab rules of one kind share a `name`.

Severity: warning. Reported by `opentide validate` on the later rule's `name`, in index order (harfanglab-1.0); never fails a rule. Two rules whose `harfanglab` blocks are both `sigma`, or both `yara`, have the same `name`, compared exactly as written. HarfangLab lets two rules of one kind share a name, so both live on the tenant and nothing tells them apart. A Sigma rule and a YARA file of one name do not count. The check reads the whole workspace, so a run narrowed to one rule reports it when the earlier rule is outside the run.

### Example

```yaml
# rules/a.yaml and rules/b.yaml, both:
name: Command shell started
configurations:
  harfanglab:
    sigma:
      logsource:
        category: process_creation
        product: windows
      selections:
        - name: selection
          field: Image
          value: cmd.exe
          modifiers: [endswith]
      condition: selection
```

### How to fix

Rename one of the two rules.

## harfanglab_sigma_empty

A HarfangLab Sigma block's logsource.service or a selection's group is the empty string, which names nothing; write it, or leave the key out.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_sigma_group_mixed

A HarfangLab Sigma selection name has entries both with and without a group; either every entry of a name has a group or none does.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_sigma_name

A HarfangLab Sigma rule's name is longer than the 100 characters the tenant stores; `opentide deploy` and its dry run refuse the rule.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_source_id_deprecated

A HarfangLab tenant's `[tenants.setup]` still sets `source_id`, which `sigma_source_id` and `yara_source_id` replace.

Severity: warning. Reported by `opentide validate` (check `configuration`) at the tenant's `source_id` key. A HarfangLab source takes one kind of rule: HarfangLab answers 404 for a Sigma rule sent to a YARA source's id, and for a YARA file sent to a Sigma source's id. While `source_id` is set, deploy sends it for both kinds in place of a kind's own key, so it can serve only one of them.

### Example

```toml
[[tenants]]
name = "Production"
[tenants.setup]
url = "https://harfanglab.example.com"
api_token = "$HARFANGLAB_API_TOKEN"
source_id = "3f1c2a54"   # deprecated
```

### How to fix

Set `sigma_source_id` to the id of the source that takes Sigma rules and `yara_source_id` to the id of the source that takes YARA files (either one alone, if the tenant deploys one kind), then delete `source_id`:

```toml
sigma_source_id = "3f1c2a54"
yara_source_id = "9b07d6e1"
```

## harfanglab_source_missing

`opentide doctor --live` found that a HarfangLab tenant setup names a source that is not on the tenant, or is a source of the other kind.

Severity: error, which fails `tenant_setup`, except for the deprecated `source_id`: it stands for both kinds, so a `source_id` that is a source of the other kind is a warning naming the kind's own key, since a workspace of the other kind alone deploys with it. Reported by `opentide doctor --live` (its `tenant_setup` check) after the tenant's `connectivity` passed. The check reads the Sigma source (`sigma_source_id`, else `source_id`) at `GET /api/data/threat_intelligence/SigmaSource/{id}/` and the YARA source (`yara_source_id`, else `source_id`) at `GET /api/data/threat_intelligence/YaraSource/{id}/`, and never writes. A JSON `404` with a `detail` is this error, reported at the key that named the source. HarfangLab answers the same way for a source of the other kind, so the check then reads the id at the other kind's endpoint. When a source is found there, the message names it with the key that takes it. `opentide deploy` of that kind to the tenant is refused (a YARA file whose source is a Sigma source is answered with an HTTP `500`).

### Example

```text illustrative
harfanglab_source_missing: yara_source_id = "1d0c…" names no YARA source on the tenant: a deploy of YARA files to it would be refused; it is a Sigma source, which sigma_source_id names
```

### How to fix

Set the key to the id of a source of its kind, as the HarfangLab console lists it. For a source of the other kind, move the id to the key the message names and set the key it was in to the right source. Then run `opentide doctor --live` again.

## harfanglab_source_unchecked

`opentide doctor --live` could not check a source a HarfangLab tenant setup names.

Severity: warning. Reported by `opentide doctor --live` (its `tenant_setup` check) when the read of a source (`GET /api/data/threat_intelligence/SigmaSource/{id}/` or `.../YaraSource/{id}/`) answers anything other than the source (a `2xx` JSON object) or a JSON `404` that says it is missing (`harfanglab_source_missing`). That includes a refusal (`401`, `403`), a `404` that is not JSON (a route the tenant does not serve), `429` once the retries are spent, and a server error. It is never a pass: the source may or may not be there. What HarfangLab answers a token without permission to read a source is not yet recorded.

### Example

```text illustrative
harfanglab_source_unchecked: the YARA source yara_source_id = "1d0c…" could not be checked: reading it answered HTTP 403
```

### How to fix

Check that the source is listed in the HarfangLab console under the id the tenant setup names. If the answer was a refusal, give the API token's user a role that may read the sources ("YARA, Sigma EDR, IOC & driver block list engines", under "Threat intelligence"). Then run `opentide doctor --live` again.

## harfanglab_unknown_setting

A HarfangLab `action`, `maturity` or `confidence` is not a word opentide knows, so the rule deploys with another one.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `harfanglab` block (harfanglab-1.0), at the key it is about. The words are matched exactly, capitals included. Any other string deploys as the last column says, so `action: Block` only alerts.

| Key | Words | Any other string deploys as |
|---|---|---|
| `action` | `Alert`, `Alert & Block`, `Alert, Block & Quarantine` | `Alert` |
| `maturity` | `Stable`, `Testing`, `Experimental` | `Experimental` |
| `confidence` | `Weak`, `Moderate`, `Strong` | `Moderate` |

It is an advisory: the rule validates and deploys.

### Example

```yaml
configurations:
  harfanglab:
    action: Block
    maturity: stable
```

### How to fix

Write one of the words in the table. Then run `opentide lint --check queries` again.

```yaml
configurations:
  harfanglab:
    action: Alert & Block
    maturity: Stable
```

## harfanglab_write_unconfirmed

`opentide doctor --live` could not confirm that a HarfangLab tenant's API token may write Sigma rules or YARA files.

Severity: warning. Reported by `opentide doctor --live` (its `tenant_setup` check) after the tenant's `connectivity` passed. The check never writes: it sends `OPTIONS` to the Sigma rules endpoint (`/api/data/threat_intelligence/SigmaRule/`) and to the YARA files endpoint (`/api/data/threat_intelligence/YaraFile/`), and reads the `actions` the answer lists. A `POST` action there confirms the token may create rules of that kind. An answer without it (no `actions`, or an answer that is not JSON) confirms nothing and denies nothing, so it is a warning, not a failure: `opentide deploy` is what finds out, and a token that may not write is refused there with HTTP 403. Another status (`403`, `404`, `405`, `429`) is named as such (`OPTIONS answered HTTP 405`) and is a warning too. A server error (`5xx`) or a refused token (`401`) is not this warning: it fails `tenant_setup`, which says the tenant setup could not be checked.

### Example

```text illustrative
harfanglab_write_unconfirmed: the API token's permission to write YARA files is not confirmed: the tenant's OPTIONS answer (HTTP 200) lists no POST action
```

### How to fix

Give the API token's user a role that may create, update and delete Sigma rules and YARA files in the HarfangLab console, then run `opentide doctor --live` again. A tenant whose answer never lists its actions keeps this warning: confirm the role in the console, then deploy.

## harfanglab_yara_context

A HarfangLab YARA rule's meta `context` is not a comma-joined list of the scan contexts HarfangLab uses.

Severity: warning. Reported by `opentide lint` (its `queries` check) on a HarfangLab rule (`harfanglab`). In the signature form, a rule that is not `private` sets meta `context` to something other than a comma-joined list, without blanks, of `file`, `memory`, `file.pe`, `file.elf`, `file.macho`, `file.pdf`, `process`, and `thread` (`file,memory` and `file.pe,memory` are lists), or to a value that is not a string (`context = 1`). In the decomposed form, the `context` deploy writes from `meta.context` and `meta.os` is checked the same way. `opentide validate` does not fail on it. `process` and `thread` are the defaults HarfangLab 6.3.25's documentation gives; `file`, `memory`, `file,memory` and `file.pdf` are values HarfangLab's published rules use; `file.pe`, `file.elf`, and `file.macho` are what the decomposed form writes for `file`. Another value may be accepted and never scanned.

### Example

```yaml
configurations:
  harfanglab:
    yara:
      signature: |
        rule Cmd_String {
          meta:
            context = "disk"   # not a HarfangLab context
          strings:
            $a = "cmd.exe" ascii
          condition:
            $a
        }
```

### How to fix

Set `context` to where the agent should scan: `process`, `thread`, `file`, `memory`, or several (`file,memory`), or a file type (`file.pe`, `file.elf`, `file.macho`, `file.pdf`), joined with commas and no spaces. In the decomposed form, list them under `meta.context`. Then run `opentide lint --check queries` again.

```yaml
          meta:
            context = "file,memory"
```

## harfanglab_yara_form

A HarfangLab yara object sets signature together with decomposed keys (meta, strings, condition or imports).

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_yara_import

A decomposed HarfangLab YARA imports entry is not a module the YARA language knows.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_yara_os

A decomposed HarfangLab YARA meta.os system is not Windows, MacOS or Linux (spelled so; a value may join several with commas and no blanks), or the list is empty or names a system twice.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_yara_rule_name

The YARA rule name deploy derives from the rule name is a YARA keyword or keeps a character other than an ASCII letter, digit or underscore.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_yara_score

A decomposed HarfangLab YARA meta.score number is outside 0 to 100.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_yara_section_header

A decomposed HarfangLab YARA fragment contains a strings:, condition: or rule header, which deploy writes itself.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## harfanglab_yara_unreadable

`opentide doctor --live` found that a HarfangLab tenant's API token may not read YARA files.

Severity: warning. Reported by `opentide doctor --live` (its `tenant_setup` check) after the tenant's `connectivity` passed, which reads the Sigma rules. The check reads one YARA file (`GET /api/data/threat_intelligence/YaraFile/?limit=1`) and never writes. A refusal (HTTP `401` or `403`) is this warning, not a failure, since a workspace may deploy Sigma rules alone; `opentide deploy` of a YARA rule with the token is refused. Another error status fails `tenant_setup`. The token's write permission on YARA files is then not checked (`harfanglab_write_unconfirmed`).

### Example

```text illustrative
harfanglab_yara_unreadable: the API token may not read YARA files (HTTP 403): a deploy of YARA rules with it would be refused
```

### How to fix

For a workspace with YARA rules, give the API token's user a role that may read, create, update and delete YARA files in the HarfangLab console, then run `opentide doctor --live` again. A workspace with Sigma rules alone may leave the warning.

## internal

opentide stopped on an exception it did not handle: a bug in opentide, not in your input.

Exit 1, as `failure.code`. Under `--json` the document also carries `failure.crash_log`, the path of a redacted crash log. On stderr, `error[internal]: <Type>: <message>` is followed by that path and a link that opens a pre-filled GitHub issue. Under `opentide mcp start` nothing is written to stdout.

### Example

```text illustrative
error[internal]: RuntimeError: index exploded
  note: crash log, with credentials and tenant names redacted: ~/.local/state/opentide/crash-20261023T110335102704Z-648.log
  help: this is a bug in opentide; report it: https://github.com/opentidehq/opentide/issues/new?…
  help: add --debug to see the traceback
```

### How to fix

Open the issue from the link, and attach the crash log after reading it: opentide removes the secrets and tenant names it recognises, but not a value it cannot tell is one. Add `--debug` (or `OPENTIDE_DEBUG=1`) to print the traceback on stderr too. See [Troubleshooting](../usage/troubleshooting.md#opentide-stops-with-errorinternal).

## interrupted

The command was stopped before it finished: an `opentide serve` client cancelled the run.

Exit 130, as Ctrl-C at a terminal exits. The command's own cleanup ran first (an open search is stopped, a file being written is not left half-written), so whatever it had not done yet was not done. A command stopped this way prints no document of its own, so `opentide serve` answers with one that carries this code.

### Example

```json
{"jsonrpc": "2.0", "method": "$/cancelRequest", "params": {"id": 7}}
```

### How to fix

Nothing is broken. Run the command again when you need its result; a `validate` or `lint` that was cancelled wrote nothing.

## invalid_cve

A threat lists CVE identifiers Vulnerability-Lookup does not know.

Severity: error. Reported by `opentide validate --check cve`.

### Example

```yaml
threat:
  cve: [CVE-2024-99999999]
```

### How to fix

Check each identifier on https://vulnerability.circl.lu and correct or remove the ones it does not find. The check needs network access to the lookup service.

## invalid_ref

A reference names an object that does not exist.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
detection_model: 00000000-0000-4000-8002-DEADBEEF0000   # no such objective
```

### How to fix

Point the field at an object that exists: `detection_model` takes an objective or signal UUID (`opentide info objectives`), `objective.threats` and `threat.chaining[].vector` take threat UUIDs (`opentide info threats`). When the value is close to the name of an object, `help` names that object's UUID. On an `objective::1.1`, `reuse` of a binding takes the UUID of a signal definition in the workspace, and a definition's `parent` takes one too: a UUID found nowhere, or first used by an objective, a rule, a threat or an earlier definition, is this code, at `objective.signals[i].reuse` or `.parent`. A UUID in a reference compares without regard to the case of its ASCII letters (RFC 0011): `detection_model: 00000000-0000-4000-8002-00000000ABCD` finds the objective written in lower case, and is this code only when no object has the UUID in any case. A reference field is also a vocabulary field, but a dangling value is reported once, under this code.

## invalid_uuid

An object's `metadata.uuid` is not a UUID v4, or, for a rule, not a UUID of a version from 1 to 8.

Severity: error. Reported by `opentide validate` (uuid-format check). A rule may keep the id it was imported with, such as a Sigma rule's `id` (HarfangLab's stock rules include version 1 UUIDs): its `metadata.uuid` is any UUID of version 1 to 8 written `8-4-4-4-12`, never the nil or the max UUID. Every other object's is a UUID v4. On an `objective::1.1`, a signal binding's `reuse`, and a signal definition's `uuid`, that is not a UUID v4 is reported by the same check, at `objective.signals[i].reuse` or `objective.signals[i].uuid`. A binding that already has another error (`binding_requires_1_1`, `signal_entry_mixed` or an unknown key) is reported for that error only.

### Example

```yaml
metadata:
  uuid: 1234-abcd
```

```yaml
objective:
  signals:
    - reuse: not-a-uuid       # objective::1.1 binding
```

### How to fix

Replace it with a UUID v4, or, for a rule, any UUID of version 1 to 8, such as the id it was imported with (`objective::1.0` does not check a definition's `uuid`); a binding's `reuse` is the UUID of the signal it reuses. If other objects already point at the old value, update those references in the same change.

## invalid_value

A `sharing.toml` value has the wrong type.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
enabled = "yes"           # must be a boolean
```

### How to fix

Use the type the message names: `true`/`false` for flags, a list of strings for lists.

## issues_found

The command ran and failed on what it found.

Exit 1, as `failure.code`. Set by `validate` (errors, or under `--strict` warnings, or a full run that found no detection objects), `lint --strict` (findings), `info --strict` (load errors) and `deploy` (a rule the platform refused). The findings are in the same document, each with its own code; a `deploy` lists every rule in `results` with its `status`, the platform's message in `error`, and the rules it never reached as `not_attempted`.

### Example

```bash
opentide validate
```

### How to fix

Fix the findings the command printed. Each one names its code: `opentide explain <code>` says how to fix it. When `validate --strict` failed because it found no detection objects, it printed no finding: check the folder it names (run it inside the workspace or pass `--repo`), or add a first object with `opentide new rule`. A commit hook written by an earlier release fails a new workspace this way: re-run `opentide setup hooks`, whose hook passes `--allow-empty`. After a failed `deploy`, fix the rule on the `✗ failed` line, or the tenant it names, then run the command again: the rules before it were deployed, and the ones marked `not attempted` were not sent.

## kql_asim_parameter

An ASIM parser is called with a misspelling of one of its parameters, or with a value of the wrong type.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_control_command_unsupported

A KQL control command (.show, .create, ...) is not a detection query; rules cannot run it.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_deprecated_function

The KQL function is a deprecated alias; Microsoft Learn names its replacement.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_deprecated_operator

The KQL scalar operator is a legacy spelling (containscs); use the current name (contains_cs).

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_function_unavailable

A KQL query calls a function that exists in another product's dialect, not in this one: a Microsoft Defender advanced hunting function in a Microsoft Sentinel query.

Severity: warning. Reported by the analysis engine in a KQL query under the Sentinel dialect (a `sentinel` block, or a Sentinel hunt), at the function's name: `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it; `opentide validate` does not fail on it. `lint --strict` fails on it, as on every warning; `kql_function_unavailable = "info"` under `[queries.codes]` in `lint.toml` keeps it reported without failing. The functions are advanced hunting's own, which Microsoft documents for advanced hunting in the Microsoft Defender portal: [`FileProfile()`](https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-fileprofile-function), [`DeviceFromIP()`](https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-devicefromip-function) and [`SeenBy()`](https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-seenby-function), each called with `invoke`, and [`AssignedIPAddresses()`](https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-assignedipaddresses-function). A Log Analytics workspace, where Sentinel's analytics rules run, does not have them, so a rule that calls one fails to run. It is a warning, not an error, because a workspace can save a function of its own under the same name: declare it as a log source in `visibility.toml` under its exact name, as any workspace function is declared, and the call is not reported (a pattern such as `Device*` declares tables, not the function). Declaring a first `sentinel` log source turns on the log-source check for that platform: every other table the queries read must be declared too, or it is `kql_table_not_declared`. A function the query defines with `let` is not reported either.

### Example

```kql
DeviceFileEvents
| where Timestamp > ago(1d)
| project SHA1
| invoke FileProfile()
```

### How to fix

Run the query in Microsoft Defender: move it to a `microsoft_defender` block. In Sentinel, read the same data from the workspace's own tables instead, or save a workspace function under that name and declare it as a log source in `visibility.toml` with the tables the queries read.

## kql_join_summarize_before_project

A `join` runs while the pipeline it sits in still carries every column, and a later `project` would have narrowed it.

Severity: warning, a cost hint and never an error. Reported by the analysis engine on a KQL query: `opentide lint` (its `queries` check), an editor running `opentide lsp start`, the MCP tool `validate_query` and the TUI show it; `opentide validate` and `opentide validate query` drop engine warnings, so they never report it. The query is legal and returns the same rows: only the amount of data the join moves changes.

The warning is about the **left** side of the join, the pipeline the `join` operator sits in. It does not look at the right side: a `let` or sub-query on the right that ends in `project`, `summarize` or `distinct` is narrow already, and making it narrower changes nothing here. The right side's shape does not matter; to clear the warning, narrow the left side before the `join`.

It fires when the `join` comes before any `project` / `project-keep` / `project-away`, `summarize`, `distinct`, `count` or `make-series` in that pipeline, and a `project` / `project-keep` / `project-away` comes after it. It stays quiet when no `project` follows the `join`, when the pipeline starts from a `let` (or a `union` of `let`s) that ends in one of those operators, and for `summarize` itself, which returns only the columns it names.

### Example

```kusto
let Admins = IdentityInfo
| summarize by AccountUPN;               // the right side is already narrow
AzureActivity                            // the left side carries every column
| join kind=inner Admins on $left.Caller == $right.AccountUPN
| project TimeGenerated, Caller, OperationNameValue
```

The warning points at the `join`: `AzureActivity` carries every column into it, however small `Admins` is.

### How to fix

Project the columns the rest of the query needs on the left side, before the `join`:

```kusto
let Admins = IdentityInfo
| summarize by AccountUPN;
AzureActivity
| project TimeGenerated, Caller, OperationNameValue
| join kind=inner Admins on $left.Caller == $right.AccountUPN
| project TimeGenerated, Caller, OperationNameValue
```

Keep every column the `join` key and the later operators read. If the query needs all columns, for instance `arg_max(TimeGenerated, *)`, leave it: the warning is a hint about cost, and a rule can accept it.

## kql_parse_error

The KQL query does not parse.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_render_not_valid

render draws a chart; it has no effect in a detection rule.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_rule_search_star

A Microsoft Sentinel analytics rule's query contains `search *`, which Microsoft does not allow in a scheduled rule.

Severity: error. Reported by the analysis engine on the query of a `sentinel` block (the KQL rule profile), at the `search` keyword: `opentide validate` (its `queries` check) and an editor running `opentide lsp start` show it. Microsoft's [scheduled analytics rules docs](https://learn.microsoft.com/en-us/azure/sentinel/scheduled-rules-overview) (read 2026-11-27) say: "The query length should be between 1 and 10,000 characters and can't contain "`search *`" or "`union *`"." It is `search` with no `in (...)` list and a bare `*`. A hunt's search (`response.procedure.searches`) may use it: there, an unscoped `search` is the performance warning `kql_unscoped_search`, which this error replaces in a rule. A Microsoft Defender block is not checked: Defender's custom detection docs set no such limit.

### Example

```yaml
configurations:
  sentinel:
    query: |
      search * | where Account == "admin"
```

### How to fix

Start from the tables the rule needs (`SecurityEvent | where Account == "admin"`), or scope the search: `search in (SecurityEvent, SigninLogs) "admin"`.

## kql_rule_too_long

A Microsoft Sentinel analytics rule's query is longer than the 10,000 characters Microsoft allows.

Severity: error. Reported by the analysis engine on the query of a `sentinel` block (the KQL rule profile), on its first line: `opentide validate` (its `queries` check) and an editor running `opentide lsp start` show it. Microsoft's [scheduled analytics rules docs](https://learn.microsoft.com/en-us/azure/sentinel/scheduled-rules-overview) (read 2026-11-27) say: "The query length should be between 1 and 10,000 characters", and suggest user-defined functions to stay under it. The query is counted in characters, not bytes, without the blank lines and spaces around it. The `exclusions` deploy appends for a tenant are not counted, so a query just under the limit passes this check and can still be refused once deploy adds them. A hunt's search is not checked, nor a Microsoft Defender block: Defender's custom detection docs set no such limit.

### Example

A `sentinel` block whose `query` holds 10,001 characters or more.

### How to fix

Move parts of the query into a saved workspace function and call it from the rule ("a single function can replace dozens of lines of code"), or split the rule in two.

## kql_rule_union_star

A Microsoft Sentinel analytics rule's query contains `union *`, which Microsoft does not allow in a scheduled rule.

Severity: error. Reported by the analysis engine on the query of a `sentinel` block (the KQL rule profile), at the `*`: `opentide validate` (its `queries` check) and an editor running `opentide lsp start` show it. Microsoft's [scheduled analytics rules docs](https://learn.microsoft.com/en-us/azure/sentinel/scheduled-rules-overview) (read 2026-11-27) say: "The query length should be between 1 and 10,000 characters and can't contain "`search *`" or "`union *`"." It is a bare `*` among a `union`'s tables; a pattern such as `Sec*` names only the tables it matches and is not reported. A hunt's search (`response.procedure.searches`) may use it: there it is the performance warning `kql_unscoped_union`, which this error replaces in a rule. A Microsoft Defender block is not checked: Defender's custom detection docs set no such limit.

### Example

```yaml
configurations:
  sentinel:
    query: |
      union * | where EventID == 4625
```

### How to fix

Name the tables the rule reads: `union SecurityEvent, WindowsEvent | where EventID == 4625`.

## kql_table_misspelt

A KQL table is not one the engine knows or the workspace declares, but is a near miss of one that is (one edit for a name of up to seven characters, two for a longer one, and not a custom `_CL` table): most likely a typo, unless the workspace saved a function of that name.

Severity: error where the workspace declares its `sentinel` log sources in `visibility.toml`, or where only the case is wrong; warning otherwise, because nothing then tells a typo from a function the workspace holds (`ADOAuditLogs`, a function one of Microsoft's solutions saves, is two letters from `AEWAuditLogs`). Reported by the analysis engine in a KQL query under `sentinel`, at the table's name: the error by `opentide validate` (its `queries` check) and `opentide validate query`, the warning by `opentide lint` (its `queries` check); an editor running `opentide lsp start` shows both. It never applies to a `_CL` table, to a `let` binding or a function the engine knows, or to a name further from every known table than the bound: those are `kql_unknown_table`, a warning, because a Sentinel workspace holds tables and functions no catalog lists (`Sysmon` is a parser function two edits from `Syslog`, so it is not reported here). A match that differs only in case, `_`, `-` or spaces counts as no edit at all, so `SIGNINLOGS` is reported. Under `microsoft_defender` an unknown table is already an error, `kql_unknown_table`, with the same suggestion.

KQL names are case-sensitive ([#3405](https://github.com/opentidehq/opentide/issues/3405)). A catalog table or ASIM parser written in another case is this error under every dialect, with the exact name as the suggestion. That includes names that start with a lowercase letter (`securityevent`, `_im_networksession`). Without `visibility.toml`, other lowercase names are left alone, because they may be workspace functions. A `let` binding of that name is not reported, nor is a log source the workspace declares by exactly that name (a pattern such as `Sec*` does not count). If a workspace saves a function whose name is a catalog table's in another case, declare it in `visibility.toml`.

The nearest table comes from the tables the workspace declares in visibility.toml first, then from the engine's catalog. Only a name a query can write bare (`[A-Za-z_][A-Za-z0-9_]*`) is suggested: a declared display name such as `Azure Activity` is never offered.

### Example

```kusto
SecurityEvnt   // one letter from SecurityEvent
| where EventID == 4625
```

### How to fix

Correct the name to the table in the message (`did you mean 'SecurityEvent'?`). If the workspace really holds a table or function by that name, declare it as a log source in `visibility.toml` so it is known (the editor offers this as a quick fix), or, for a workspace that already declares some, run `opentide validate --queries warn` to report it as a warning:

```toml
[[logsources]]
name = "SecurityEvnt"
description = "A workspace table whose name is this close to a known one."
system = "sentinel"
```

## kql_table_not_declared

The table is one the engine knows for the platform, but no log source of the workspace declares it in visibility.toml.

Severity: warning. Reported by the analysis engine on a KQL query (`sentinel`, `microsoft_defender`): `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it; `opentide validate` does not fail on it. It is opt-in per system: only a workspace whose `visibility.toml` has at least one log source for that platform gets it. It applies to a table the engine's catalog knows (a built-in table such as `SigninLogs`) that no log source names; a table the catalog does not know and no log source names is `kql_unknown_table` instead. Every name a query reads from counts (a pipeline's first source, a `union` leg, a `join` or `lookup` right side), whatever its case, except a `let` binding, a query parameter or a function the engine knows, so a workspace function is declared as a log source too. `*` in a declared name matches any run of characters.

### Example

```toml
[[logsources]]
name = "NTANetAnalytics"
description = "Traffic analytics on the production VNet flow logs."
system = "sentinel"
```

```kusto
NTAIpDetails   // known to the engine, not declared for sentinel
| where FlowType == "MaliciousFlow"
```

### How to fix

Declare the table: add a log source whose `name` is the table (or a pattern such as `*_CL` that covers it) in `visibility.toml`. The editor applies the change as you type it; the CLI reads the file on its next run. See [The datasets a log source fills](../usage/configuration.md#the-datasets-a-log-source-fills).

```toml
[[logsources]]
name = "NTAIpDetails"
description = "IP details from traffic analytics."
system = "sentinel"
```

opentide offers no rename for this code: the table is a real one, so a declared log source's name is never a correction. A declared name that is not a bare KQL identifier (a display name such as `Azure Activity`) is never suggested for any table.

## kql_type_mismatch

The operator cannot apply to the column's documented or declared type.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_unknown_column

The column is not in the documented schema of the table or ASIM parser it comes from, or in the columns visibility.toml declares for the table.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_unknown_function

The KQL function is not in the Kusto function catalog.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_unknown_operator

The KQL tabular operator is not one Kusto knows.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_unknown_table

The table is neither one the engine knows for the platform nor one the workspace declares in visibility.toml: a warning under Sentinel, whose workspaces hold tables no catalog lists; an error under Defender's advanced hunting schema. Declaring it in visibility.toml makes it known.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_unknown_value

A string compared with an ASIM column that has enumerated values is not one of them.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_unscoped_search

search without a table scans every table in the workspace.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_unscoped_union

union * or an unscoped union reads every table.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_where_not_first

A filter comes after a more expensive operator; filtering first scans fewer rows.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kql_wildcard_table

A wildcard table name reads every matching table.

Reported by the analysis engine in a KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [KQL reference](https://learn.microsoft.com/kusto/query/) describes the syntax and the commands the engine checks against.

## kuery_escape

A character needs escaping in Kibana KQL (kuery).

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## kuery_free_text

A value with no field searches every field.

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## kuery_looks_like_lucene

The query reads like Lucene; language: lucene may be meant.

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## kuery_lucene_syntax

Lucene syntax inside a Kibana KQL (kuery) query.

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## kuery_mixed_operators

`and` and `or` are mixed without parentheses in the string of `KQL()`, and Elasticsearch groups them otherwise than Kibana.

Elasticsearch reads the string of `KQL("…")` with a grammar of its own. There `and` and `or` bind equally and group to the right, so `a:1 and b:2 or c:3` is `a:1 and (b:2 or c:3)`. Kibana's search bar and a `language: kuery` rule read the same text as `(a:1 and b:2) or c:3`. In a list of values they group to the left: `a:(1 or 2 and 3)` is `a:((1 or 2) and 3)`. Only a query the two read differently is reported.

Reported by the analysis engine in an ES|QL query, at the operator: as a warning, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows it too.

### Example

```esql
FROM logs-* METADATA _id
| WHERE KQL("host.name:a and user.name:b or user.name:c")
```

### How to fix

Add parentheses around the clauses that belong together: `KQL("host.name:a and (user.name:b or user.name:c)")` or `KQL("(host.name:a and user.name:b) or user.name:c")`. Then run `opentide lint --check queries` again.

## kuery_parse_error

The Kibana KQL (kuery) query does not parse.

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## kuery_question_mark

? is a literal in Kibana KQL (kuery), not a single-character wildcard.

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## kuery_quoted_wildcard

A wildcard inside quotes is a literal * in Kibana KQL (kuery).

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## kuery_range_type

A range compares a value of the wrong type.

Reported by the analysis engine in a Kibana KQL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Kibana KQL reference](https://www.elastic.co/docs/reference/query-languages/kql) describes the syntax and the commands the engine checks against.

## leql_bad_cidr

A LEQL `IP()` stands outside a key-value condition, or is not an IPv4 block with a prefix from /1 to /32.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`IP()` is the value of a key, holding an IPv4 block with a prefix from `/1` to `/32`.

### Example

```leql
where(source_address = IP(10.0.0.0/33))
where(IP(10.0.0.0/8))
```

### How to fix

Name the key and write a valid block: `source_address = IP(10.0.0.0/8)`.

## leql_bad_negation

A LEQL `!` stands before an operator family, or `NOT` before `=`, `>`, `<` or `==`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`!` negates `=` alone (`!=`), and `NOT` negates a term or an operator family, not a comparison.

### Example

```leql
where(user !ICONTAINS admin)
where(user NOT = admin)
```

### How to fix

Write `user NOT ICONTAINS admin`, or `user != admin`.

## leql_bad_regex

A LEQL regular expression is one RE2 refuses, or has a flag other than `i`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

LEQL's regular expressions are RE2's, between slashes, with the one flag `i`. RE2 has no lookaround and no backreference.

### Example

```leql
where(user = /(?=a)/)
where(user = /admin/g)
```

### How to fix

Rewrite the pattern without what RE2 refuses, and keep only `/i`.

## leql_catalogue_not_synced

The LEQL event type, key and value checks did not run: no Rapid7 catalogue is synced, or the event type is not known.

Severity: information. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`, as a warning that `--strict` does not count; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

Without the catalogue the engine cannot check event types, keys or values, and says so, rather than report nothing.

### Example

```leql
from(event_type = asset_auth) where(user = admin)
```

### How to fix

Sync the catalogue (the `opentide catalogs sync rapid7` command arrives with the Rapid7 wiring, #5159), or give the query an event type the catalogue knows.

## leql_clause_in_rule

A Rapid7 detection rule's query or exception uses `select`, `groupby`, `calculate`, `having`, `sort`, `limit` or `timeslice`, or an exception uses `from`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A rule's query takes `from` and `where` only, an exception `where` only. The other clauses shape a search's results.

### Example

```leql
from(event_type = asset_auth) where(user = admin) groupby(user)
```

### How to fix

Remove the clause. Aggregate in a log search instead.

## leql_clause_order

LEQL clauses are out of the reference's order (`where`, `groupby`, `calculate`, `having`, `sort`, `limit`, `timeslice`), or one is written twice.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The reference writes the clauses in one order.

### Example

```leql
where(a = 1) limit(5) sort(asc)
```

### How to fix

Order them `where`, `groupby`, `calculate`, `having`, `sort`, `limit`, `timeslice`.

## leql_groupby_keys

A LEQL `groupby` takes more than 5 keys.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`groupby` takes at most 5 keys.

### Example

```leql
where(a = 1) groupby(a, b, c, d, e, f)
```

### How to fix

Keep 5 keys or fewer.

## leql_having

A LEQL `having` names a function with a key that the query does not calculate.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profile `search`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`having` filters groups by a value the query's `calculate` produces. `count` and `bytes` need no `calculate`: `groupby(user) having(count > 15)` is complete.

### Example

```leql
where(a = 1) groupby(a) calculate(count) having(sum:b > 5)
```

### How to fix

Calculate the function: `calculate(sum:b) having(sum:b > 5)`.

## leql_implicit_and

Two terms of a Rapid7 detection rule or exception have no `AND` or `OR` between them.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A search reads two terms side by side as an `AND`. Rapid7 does not support that in a detection rule.

### Example

```leql
from(event_type = asset_auth) where(user = admin result = SUCCESS)
```

### How to fix

Write the operator: `user = admin AND result = SUCCESS`.

## leql_keyword_in_rule

A Rapid7 detection rule's query or exception searches by keyword: a word, a string or a regular expression with no key.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A detection rule tests keys. A word, a string or a regular expression on its own searches the whole entry, which a rule cannot do.

### Example

```leql
from(event_type = asset_auth) where("mimikatz")
```

### How to fix

Name the key to test: `where(process.cmd_line ICONTAINS "mimikatz")`.

## leql_loose_in_rule

A Rapid7 detection rule uses `loose`, which Rapid7 documents for searches only.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in profile `rule`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`loose` turns a comparison into a partial, case-insensitive match. Rapid7 documents it for searches.

### Example

```leql
from(event_type = asset_auth) where(user = admin, loose)
```

### How to fix

Remove `loose` and write the whole value, or a partial-match operator such as `ICONTAINS`.

## leql_not_precedence

A LEQL `NOT` stands before an `OR` that no parentheses close: Rapid7 does not document which binds first.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

Rapid7 documents no precedence between `NOT` and `OR`.

### Example

```leql
where(NOT a = 1 OR b = 2)
```

### How to fix

Write the parentheses you mean: `(NOT a = 1) OR b = 2`, or `NOT (a = 1 OR b = 2)`.

## leql_parse_error

The LEQL query does not parse: an unbalanced bracket or quote, a missing operator or value, an unknown clause or function, a `limit` or percentile out of range, a second `from`, `where` or `select`, or a `from` in a search.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The engine reports where the query stops reading as LEQL. It also refuses a `limit` that is not a whole number above 0, a percentile outside (0, 100], a repeated `from`, `where` or `select`, a `from` after `where`, and a `from` in a search, whose log sets come from the request.

### Example

```leql
where(user = "admin"
where(a = 1) where(b = 2)
```

### How to fix

Close the bracket or quote, or write each clause once: `where(user = "admin" AND b = 2)`.

## leql_rule_needs_from

A Rapid7 detection rule's query has no `from(event_type = …)`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profile `rule`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A custom detection rule watches one event type, which its query names with `from`.

### Example

```leql
where(user = "admin")
```

### How to fix

Name the event type: `from(event_type = asset_auth) where(user = "admin")`.

## leql_rule_needs_where

A Rapid7 detection rule's query or exception has no `where(…)` that tests a key.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A rule's query and an exception each need a `where` that tests at least one key.

### Example

```leql
from(event_type = asset_auth)
```

### How to fix

Add the condition: `from(event_type = asset_auth) where(user = "admin")`.

## leql_select

A LEQL `select` is not the first clause, or stands with `groupby` or `calculate`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`select` chooses the keys a search returns. It is the first clause, and an aggregating query has none.

### Example

```leql
where(a = 1) select(a)
select(a) where(a = 1) groupby(a)
```

### How to fix

Put `select` first, or remove it beside `groupby` and `calculate`.

## leql_timeslice

A LEQL `timeslice` is neither 1 to 200 intervals nor a positive number of `s`, `m`, `h` or `d`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`timeslice` takes a number of intervals from 1 to 200, or the length of each: a positive whole number of `s`, `m`, `h` or `d`, in lower case.

### Example

```leql
where(a = 1) calculate(count) timeslice(201)
where(a = 1) calculate(count) timeslice(1w)
```

### How to fix

Write `timeslice(60)` or `timeslice(7d)`.

## leql_type_mismatch

A LEQL condition compares a text key with `>` or `<`, or `IP()` with a key that is not an address.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The key's type does not take the operator.

### Example

```leql
from(event_type = asset_auth) where(user > 5)
from(event_type = asset_auth) where(user = IP(10.0.0.0/8))
```

### How to fix

Compare a number key, or test an address key with `IP()`.

## leql_unknown_event_type

A LEQL `from(event_type = …)` names no event type of the synced Rapid7 catalogue.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in profile `rule`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The synced catalogue has no event type of that name. The finding suggests the nearest one.

### Example

```leql
from(event_type = asset_authentication) where(user = admin)
```

### How to fix

Use the event type's name, or sync the catalogue again: it may be older than the type.

## leql_unknown_key

A LEQL key is not listed by the schema of the query's event type.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The event type's schema does not list the key. Keys under `source_json` and `custom_data` are not checked. A search checks the keys of all the event types of its log sets.

### Example

```leql
from(event_type = asset_auth) where(usr = admin)
```

### How to fix

Use the key the schema lists, or sync the catalogue again.

## leql_unknown_value

A LEQL value is outside the closed list of its key, or a prefix or substring that matches none of it.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The event type's schema lists the values the key takes. The condition matches none of them, so it matches nothing.

### Example

```leql
from(event_type = asset_auth) where(result = OK)
```

### How to fix

Write one of the listed values. Rapid7's schema for the event type lists them.

## leql_value_case

A LEQL `=` or `IN` value is in the closed list of its key only in another letter case.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

Rapid7 does not document whether `=` and `IN` fold letter case. If they do not, the condition matches nothing.

### Example

With `GRANTED` in the list of `result`:

```leql
from(event_type = asset_auth) where(result = granted)
```

### How to fix

Write the value as the list writes it, or use `IIN`, which ignores case.

## lookback_long

The Elastic rule's lookback exceeds an hour; it is added to the interval, not the whole window.

Reported by the analysis engine on an Elastic rule block (elastic-1.0): `opentide lint` (its `queries` check) shows it, and `opentide validate query --platform elastic --live` checks the same settings. Since UC-2.6 an editor running `opentide lsp start` does not: it publishes what `opentide validate` reports on the object, and the block's advisories are lint's.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the block's setting the frame points at, then run `opentide lint --check queries` again.

## lookback_zero

The Elastic rule's lookback is zero, so events that arrive late are missed.

Reported by the analysis engine on an Elastic rule block (elastic-1.0): `opentide lint` (its `queries` check) shows it, and `opentide validate query --platform elastic --live` checks the same settings. Since UC-2.6 an editor running `opentide lsp start` does not: it publishes what `opentide validate` reports on the object, and the block's advisories are lint's.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the block's setting the frame points at, then run `opentide lint --check queries` again.

## lsp_catalog

opentide can generate the language server's catalog for this workspace, and a committed copy is current.

Reported by `opentide doctor`. `opentide lsp start`, the `opentide-lsp` binary on its own and `opentide tui` check objects with the catalog they generate in memory, each time they start, from the models they were built with and the workspace's configuration; nothing is cached. No program reads the copy `opentide generate schemas` writes to `.opentide/lsp/catalogs/generated/`: it is there for other tools. Warns when a committed copy does not parse, comes from another opentide version, is missing a file (`fields.json` or `deprecations.json`) or differs from what `opentide generate schemas` writes now. Line endings and a byte order mark are not compared.

### Example

```text illustrative
! The language-server catalog committed in .opentide/lsp/catalogs/generated is from opentide 0.18.0, not 0.19.0 · lsp_catalog
  → opentide generate schemas
```

### How to fix

For a committed copy, run `opentide generate schemas` (or `opentide generate`) and commit the files it writes, so a tool that reads them sees this opentide's catalog, or delete the folder: opentide and its language server do not read it.

## lucene_bare_term

A term with no field searches every field.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_elasticsearch_only

The syntax works in Elasticsearch but not in Carbon Black Cloud.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_escape

A character needs escaping in Lucene.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_fuzzy

Elasticsearch accepts only 0, 1, 2 or AUTO as a fuzziness.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_kuery_syntax

Kibana KQL (kuery) syntax inside a Lucene query.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_looks_like_kuery

The query reads like Kibana KQL (kuery); language: kuery may be meant.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_lowercase_operator

Lucene operators are upper case; lowercase and/or/not are search terms.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_mixed_operators

AND and OR mixed without parentheses do not bind as they read.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_parse_error

The Lucene query does not parse.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_range_operator

f:> 10 searches f for the text >; the value must follow the operator.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_regexp

The /regexp/ body is rejected by, or too costly for, Lucene's RegExp.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## lucene_unescaped_slash

An unescaped / starts a regular expression.

Reported by the analysis engine in a Lucene query string query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Lucene query string reference](https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query) describes the syntax and the commands the engine checks against.

## max_tlp_unknown

A `sharing.toml` block's `max_tlp` is not a TLP value.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
max_tlp = "white"
```

### How to fix

Use a value of the TLP vocabulary: `clear`, `green`, `amber`, `amber+strict` or `red`.

## mcp_config

An MCP configuration from `opentide setup mcp` runs `opentide mcp start`. Claude Desktop's configuration counts when its server's `OPENTIDE_REPO_ROOT` is this workspace.

Reported by `opentide doctor`. Warns when no configuration has such a server, or its command is not on `PATH`; skipped when there is no configuration. Passes without one when `.vscode/extensions.json` recommends the opentide VS Code extension under its Marketplace id (`opentide.opentide-vscode`; the Open VSX id `opentidehq.opentide` alone does not count, since VS Code does not suggest it), which provides the opentide MCP server to VS Code; with both, the message says so, since `.vscode/mcp.json` then serves teammates without the extension.

### Example

```text illustrative
○ No MCP configuration: agents in editors cannot call opentide tools · mcp_config
  → opentide setup mcp --vscode (or --cursor, --claude-code, --claude-desktop, --generic)
```

### How to fix

Run `opentide setup mcp` with your editor's flag (`--claude-desktop` for Claude Desktop).

## metadata_recommended

An object has no `metadata.author` or `metadata.organisation`.

Severity: note. Reported by `opentide lint` (metadata check). The editor (`opentide lsp start`) and `opentide tui` report the same finding, at the severity `[metadata]` sets.

### Example

```yaml
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
  # author and organisation are missing
```

### How to fix

Add the missing keys under `metadata`. They are optional, so the note never fails a run, `lint --strict` included, and prints only with `--verbose`. To require them, set `severity = "warning"` or `"error"` under `[metadata]` in `.opentide/configurations/lint.toml`; to stop asking for them, set `required = []`.

## microsoft_defender_action_kind

A key of a Microsoft Defender block's `actions` is not an automated action.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). The actions are Graph's sixteen, such as `isolate_devices`, `collect_investigation_packages`, `block_files`, `disable_users` and `soft_delete_emails`. The finding is on `actions.<action>`.

### Example

```yaml
configurations:
  microsoft_defender:
    actions:
      isolate_device:
        - device_id: DeviceId
```

### How to fix

Use the action's name (`isolate_devices`).

## microsoft_defender_action_target

A Microsoft Defender automated action has no target, or a target is empty or names a field its action does not take.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). Each action holds a non-empty list of targets; a target names at least one of its action's fields, and `device_groups`, when set, is a non-empty list of device group names. The finding is on `actions.<action>.<N>`, or on its `device_groups`.

### Example

```yaml
configurations:
  microsoft_defender:
    actions:
      block_files:
        - sha256: SHA256
          device_id: DeviceId
```

### How to fix

Keep only the action's fields: `block_files` takes `sha1`, `sha256` and `device_groups`.

## microsoft_defender_column

A Microsoft Defender column name is blank or not a string.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). Entity fields, action columns and custom detail values name a column of the query's output, sent verbatim (`DeviceId`). Whether the query returns the column is `microsoft_defender_column_not_in_output`, which the analysis engine checks offline against the query's inferred output. The finding is on the field.

### Example

```yaml
configurations:
  microsoft_defender:
    entities:
      hosts:
        - device_id: ""
```

### How to fix

Name the result column (`device_id: DeviceId`), or remove the field.

## microsoft_defender_column_not_in_output

A column a Microsoft Defender block names is not a column of its query's output.

Severity: error. Reported by the analysis engine on a `microsoft_defender` block (microsoft-defender-1.0), with its query's findings: `opentide validate` and `opentide lint` (their `queries` check) and an editor running `opentide lsp start` show it, without a tenant. Every column the block names is a column of what the query returns: an `entities` field, an action's column (not `isolation_type` or `device_groups`), an `alert.custom_details` value, and a `{{Column}}` placeholder in `alert.title` or `alert.description`. A column the query does not return cannot be filled from its results: Defender refuses the rule at deploy, or maps nothing. Column names compare as KQL's do: case-sensitively, so `deviceid` is not `DeviceId`. The finding is on the field (on the placeholder, in a title or description), with the output column it most likely means; an editor offers to replace it.

The engine infers the output offline: the columns after the query's last operator. A query names its columns once a `project`, a `project-keep` without a pattern, a `summarize` (one without `arg_max(..., *)` or `arg_min(..., *)`, which copies a table's columns), `distinct` or `count` sets them and nothing after it adds a column the engine cannot name; any other name is then reported. Otherwise the query returns every column of its tables, and a table can have columns its reference does not list yet: only a near miss of a documented column is reported then (`DevicId`). When the engine cannot infer the output (a table or function it does not know, an `evaluate` plugin, `bag_unpack`, an expression whose column name it does not model, a `union` with such a leg, several tabular statements), nothing is reported. `opentide validate query --live` checks what the tenant returns.

### Example

```yaml
configurations:
  microsoft_defender:
    query: |
      DeviceProcessEvents
      | where FileName =~ "powershell.exe"
      | project Timestamp, ReportId, DeviceId, AccountUpn
    alert:
      title: Encoded PowerShell on {{DeviceName}}   # not projected
    entities:
      hosts:
        - device_id: DevicId                         # did you mean DeviceId?
```

### How to fix

Name a column the query returns, spelled as it is (`device_id: DeviceId`), or add the column to the query's final `project`.

## microsoft_defender_column_type

A Microsoft Defender entity or action is mapped from a column that holds no identifier, name or address.

Severity: warning. Reported by the analysis engine on a `microsoft_defender` block (microsoft-defender-1.0), with its query's findings: `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it; `opentide validate` does not fail on it. An entity field (`hosts.device_id`, `ips.address`, `files.sha256`, ...) or an action's column holds an identifier, a name or an address, which Defender reads as text. The engine reports a mapping from an output column whose type it knows is `dynamic`, `datetime`, `bool` or `timespan`, none of which holds an identifier, a name or an address; a number may (`cloud_applications.app_id` from `ApplicationId`), and is not reported. Custom details and alert placeholders show any type and are not checked. When the engine does not know the column's type, or cannot infer the query's output, nothing is reported. The finding is on the field.

### Example

```yaml
configurations:
  microsoft_defender:
    query: |
      DeviceNetworkEvents
      | extend Remote = parse_json(AdditionalFields)
      | project Timestamp, ReportId, DeviceId, Remote
    entities:
      ips:
        - address: Remote   # a dynamic column
```

### How to fix

Map the column that holds the identifier, or extract it as text in the query: `| extend RemoteAddress = tostring(Remote.ip)`, then `address: RemoteAddress`.

## microsoft_defender_custom_details

A Microsoft Defender block's `alert.custom_details` is not a mapping of non-blank names to result columns.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). Each key is the custom detail's name, and each value the result column it shows. The finding is on `alert.custom_details`, or on the detail whose value is not a string.

### Example

```yaml
configurations:
  microsoft_defender:
    alert:
      custom_details: [ProcessCommandLine]
```

### How to fix

Write a mapping: `custom_details: {CommandLine: ProcessCommandLine}`.

## microsoft_defender_custom_details_limit

A Microsoft Defender block's `alert.custom_details` is past the limits Graph and Microsoft set.

Severity: error. Reported by `opentide validate` (its `schema` check) and `opentide lint` (its `queries` check) on a `microsoft_defender` block (microsoft-defender-1.0), at `alert.custom_details`, when it has more than 20 details, or when the details' names alone take more than 4 KB (4096 bytes). Graph refuses a 21st detail when it creates the rule (`HTTP 400`, "customDetails cannot contain more than 20 entries (received 21).", observed on 2026-12-11); 20 are accepted at create and at enable. Microsoft's [custom detection docs](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules) (read 2026-11-26) say: "Each rule is limited to up to 20 key-value pairs of custom details. The combined size limit for all custom details and their values in a single alert is 4 KB. If the custom details array exceeds this limit, the whole custom details array is dropped from the alert." The values are the query's results, known only when the rule runs, so opentide reports the size only when the names fill the limit on their own. It was a warning until opentide 1.3.0 (microsoft-defender-1.0 1.6, #3500); `opentide validate` now fails on it.

### Example

```yaml
configurations:
  microsoft_defender:
    alert:
      custom_details:
        Detail1: Column1
        # Detail2 to Detail20
        Detail21: Column21
```

### How to fix

Keep the details an analyst needs first, at most 20, and keep their values short: a long command line or a JSON column can push one alert past 4 KB, and then the alert shows no custom detail at all.

## microsoft_defender_entity_identifier

A Microsoft Defender entity mapping sets more than the four identifier fields Graph accepts.

Severity: error. Reported by `opentide validate` (its `schema` check) and by an editor running `opentide lsp start`, on a `microsoft_defender` block (microsoft-defender-1.0), at `entities.<kind>.<N>`. Graph maps between one and four identifiers to an entity. It creates a rule whose mapping has five, six or seven fields (`201`) and refuses it when the rule is enabled (`400`), observed on 2026-12-11:

```text illustrative
Entity 'Machine' must be mapped with between 1 and 4 identifiers, but has 5.
```

(`'User'` for `accounts`.) So a rule with such a mapping deploys disabled and fails on the deploy that enables it. Only `hosts` (five fields) and `accounts` (seven) have more than four fields, so only a mapping that names most of them breaks it. The count is of the fields the mapping sets, whichever they are. The message names the kind and the number of fields.

No kind requires a field now. Until opentide 1.3.0 a `registry_values` mapping had to set `key` (opentide#1884), but a mapping with `value_name` alone was created and enabled on 2026-12-11, so it is valid (microsoft-defender-1.0 1.6, #3500). A mapping needs any one of its kind's fields (`microsoft_defender_entity_mapping`).

### Example

```yaml
configurations:
  microsoft_defender:
    entities:
      hosts:
        - device_id: DeviceId
          name: DeviceName
          dns_domain: DeviceDnsDomain
          netbios_name: DeviceNetBiosName
          nt_domain: DeviceNtDomain
```

### How to fix

Split the mapping in two, each with at most four fields: `hosts: [{device_id: DeviceId, name: DeviceName, dns_domain: DeviceDnsDomain}, {netbios_name: DeviceNetBiosName, nt_domain: DeviceNtDomain}]`. Or drop the fields Defender does not need to find the entity.

## microsoft_defender_entity_kind

A key of a Microsoft Defender block's `entities` is not an entity kind.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). The kinds are Graph's seventeen: `hosts`, `accounts`, `mailboxes`, `files`, `processes`, `ips`, `urls`, `dns`, `registry_values`, `mail_messages`, `mail_clusters`, `cloud_applications`, `oauth_applications`, `security_groups`, `azure_resources`, `amazon_resources`, `google_cloud_resources`. The finding is on `entities.<kind>`.

### Example

```yaml
configurations:
  microsoft_defender:
    entities:
      devices:
        - device_id: DeviceId
```

### How to fix

Use the kind's name (`hosts`, not `devices`).

## microsoft_defender_entity_mapping

A Microsoft Defender entity mapping is empty, is not a mapping, or names a field its kind does not have.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). Each kind holds a list of mappings; a mapping names at least one of its kind's fields (`hosts`: `device_id`, `name`, `dns_domain`, `netbios_name`, `nt_domain`), each a result column. The finding is on `entities.<kind>.<N>`.

### Example

```yaml
configurations:
  microsoft_defender:
    entities:
      hosts:
        - device_id: DeviceId
          sid: AccountSid
```

### How to fix

Move the field to the kind that has it (`sid` is an `accounts` field), or remove it.

## microsoft_defender_frequency

A Microsoft Defender block's `schedule.frequency` is not `NRT`, `<n>H` or `<n>D`.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `n` is a positive whole number without a leading zero. Deploy sends it as an ISO 8601 duration: `NRT` as `PT0S`, `1H` as `PT1H`, `1D` as `P1D`. Which frequencies a tenant accepts is Defender's to say at deploy; the portal offers `NRT`, `1H`, `3H`, `12H` and `24H`. The finding is on `schedule.frequency`.

### Example

```yaml
configurations:
  microsoft_defender:
    schedule:
      frequency: PT1H
```

### How to fix

Write the frequency as `NRT`, `1H`, `3H`, `12H`, `24H` (or another `<n>H` or `<n>D`).

## microsoft_defender_grouping

A Microsoft Defender block's `alert.grouping` is not `alert_per_event` or `single_alert`.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `grouping` is beta-only and is sent as Graph's `eventGroupingKind` (`alertPerEvent`, `singleAlert`). The finding is on `alert.grouping`.

### Example

```yaml
configurations:
  microsoft_defender:
    alert:
      grouping: singleAlert
```

### How to fix

Write `single_alert` or `alert_per_event`, or remove the key: Defender then creates one alert per event.

## microsoft_defender_impacted_asset_identifier

A Microsoft Defender device or user mapping sets no strong identifier of its impacted asset.

Severity: warning; `opentide validate --strict` fails on it, as on every warning. Reported by `opentide validate`, `opentide lint` (its `queries` check) and an editor running `opentide lsp start`, on a `microsoft_defender` block (microsoft-defender-1.0). `hosts` and `accounts` map the alert's impacted devices and users. Microsoft's custom detection page lists the result columns its rule wizard maps to an impacted asset by itself, each a strong identifier: for a device `DeviceId` (`device_id`) or `DeviceName`, `RemoteDeviceName` (`name`); for a user `AccountObjectId` (`aad_user_id`), `AccountSid`, `InitiatingProcessAccountSid` (`sid`) or `AccountUpn`, `InitiatingProcessAccountUpn` (`upn`). Microsoft Sentinel's entity reference adds the strong combinations: a user's `name` with `nt_domain`, `dns_domain` or `upn_suffix`, and a device's `netbios_name` with `nt_domain` or `dns_domain`. A mapping with none of these (an account's `name` alone, a device's `dns_domain` alone) may not tell Defender which device or user the alert is about. Neither page says Graph refuses such a mapping, so the rule validates and deploys. The finding is on `entities.<kind>.<N>`.

### Example

```yaml
configurations:
  microsoft_defender:
    entities:
      accounts:
        - name: AccountName
```

### How to fix

Add an identifier to the mapping, and have the query return its column: `accounts: [{upn: AccountUpn}]`, or `accounts: [{name: AccountName, nt_domain: AccountDomain}]`.

## microsoft_defender_incident

A Microsoft Defender block's `incident` is not a mapping whose `exclude_from_correlation` is `true` or `false`.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `incident` is beta-only and is sent as Graph's `incidentConfiguration`. The finding is on `incident`.

### Example

```yaml
configurations:
  microsoft_defender:
    incident:
      exclude_from_correlation: yes please
```

### How to fix

Write `exclude_from_correlation: true` (each alert opens its own incident) or `false`.

## microsoft_defender_isolation_type

A Microsoft Defender `isolate_devices` target's `isolation_type` is not `full` or `selective`.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). It is sent as Graph's `isolationType`. The finding is on `actions.isolate_devices.<N>.isolation_type`.

### Example

```yaml
configurations:
  microsoft_defender:
    actions:
      isolate_devices:
        - device_id: DeviceId
          isolation_type: Full
```

### How to fix

Write `full` or `selective`, lower case.

## microsoft_defender_lookback

A Microsoft Defender block's `schedule.lookback` is not a duration, is set on a near-real-time rule, is shorter than its frequency, or is over 30 days.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `lookback` is beta-only and is `<n>H` or `<n>D`. Graph requires it to be at least `frequency` does not take it with `frequency: NRT` (`1D` counts as `24H`), and refuses one over 30 days (43,200 minutes: `30D` and `720H` pass, `31D` and `721H` do not) when it enables the rule, not when it creates it (`P31D` at `PT1H` was created and refused at its enable, observed on 2026-12-11). The finding is on `schedule.lookback`.

### Example

```yaml
configurations:
  microsoft_defender:
    schedule:
      frequency: NRT
      lookback: 1H
```

### How to fix

Remove `lookback` from a near-real-time rule, make it at least the frequency (`frequency: 1H`, `lookback: 4H`), and keep it to 30 days (`720H`) at most.

## microsoft_defender_no_entities

A Microsoft Defender block maps no entity.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `microsoft_defender` block (microsoft-defender-1.0) whose `entities` is unset, empty, or holds only empty kinds. The alert then names no device, user or mailbox, so it cannot be triaged or acted on by entity. It is an advisory: the rule validates and deploys.

### Example

```yaml
configurations:
  microsoft_defender:
    query: DeviceProcessEvents | where FileName =~ "powershell.exe"
    schedule:
      frequency: 1H
```

### How to fix

Map the columns the query returns: `entities: {hosts: [{device_id: DeviceId}]}`.

## microsoft_defender_nrt_query

A Microsoft Defender rule runs continuously (`frequency: NRT`), and its query is one Microsoft documents NRT cannot run.

Severity: warning. Reported by the analysis engine on the KQL query of a `microsoft_defender` block whose `schedule.frequency` is `NRT`: `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it; `opentide validate` does not report it. `lint --strict` fails on it, as on every warning; `microsoft_defender_nrt_query = "info"` under `[queries.codes]` in `lint.toml` keeps it reported without failing. Microsoft's [custom detection docs](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules) (read 2026-11-26) say "You can run a query continuously as long as: The query references one table only. [...] The query doesn't use joins, unions, or the externaldata operator. The query doesn't include any comments line or information.", list the tables near real-time detections support, and leave out `EmailEvents`' `LatestDeliveryLocation` and `LatestDeliveryAction` columns. Each finding is where the query breaks one of these: a second table, a table off the list, each `join`, `union` and `externaldata`, the first comment (the message counts them), or an excluded `EmailEvents` column.

The check is conservative. A query with a syntax error, a table read through a function or another database's table, and the docs' list of supported KQL operators are not judged. A `let` or a parameter name is not a table, and a column the query defines (`extend LatestDeliveryAction = ...`, a `project-rename`'s new name) is not `EmailEvents`' own. What Graph does with such a rule is not documented.

The tables: `AlertEvidence`, `CloudAppEvents`, `DeviceEvents`, `DeviceFileCertificateInfo`, `DeviceFileEvents`, `DeviceImageLoadEvents`, `DeviceLogonEvents`, `DeviceNetworkEvents`, `DeviceNetworkInfo`, `DeviceInfo`, `DeviceProcessEvents`, `DeviceRegistryEvents`, `EmailAttachmentInfo`, `EmailEvents`, `EmailPostDeliveryEvents`, `EmailUrlInfo`, `IdentityDirectoryEvents`, `IdentityLogonEvents`, `IdentityQueryEvents` and `UrlClickEvents` from Defender XDR; `ABAPAuditLog_C`, `ABAPChangeDocsLog_CL`, `AuditLogs`, `AWSCloudTrail`, `AWSGuardDuty`, `AzureActivity`, `CommonSecurityLog`, `GCPAuditLogs`, `MicrosoftGraphActivityLogs`, `OfficeActivity`, `Okta_CL`, `OktaV2_CL`, `ProofpointPOD`, `ProofPointTAPClicksPermitted_CL`, `ProofPointTAPMessagesDelivered_CL`, `SecurityAlert`, `SecurityEvent` and `SigninLogs` from Microsoft Sentinel.

### Example

```yaml
configurations:
  microsoft_defender:
    schedule:
      frequency: NRT
    query: |
      // PowerShell on servers
      DeviceProcessEvents
      | where FileName =~ "powershell.exe"
      | join (DeviceInfo | where DeviceType == "Server") on DeviceId
```

### How to fix

Move comments to the rule's description, and filter one table from the list without a join, a union or `externaldata`. A detection that needs more than that runs on a schedule: `frequency: 1H`, `3H`, `12H` or `24H`.

## microsoft_defender_placeholder_limit

A Microsoft Defender alert title or description references more than the three columns Graph accepts.

Severity: error. Reported by `opentide validate` (its `schema` check) and `opentide lint` (its `queries` check) on a `microsoft_defender` block (microsoft-defender-1.0), at `alert.title` or `alert.description`, when the field references more than three distinct columns as `{{Column}}`. Only an identifier between the braces, with no space, counts (`{{AccountName}}`, the form the docs show): JSON or prose in braces, and `{{ AccountName }}`, whose substitution is not documented, do not. Microsoft's [custom detection docs](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules) (read 2026-11-26) say of a dynamic alert title and description: "You can reference up to three columns in each field." A column referenced twice counts once. Graph creates a rule with a fourth (`201`) and refuses it when the rule is enabled (`400`, "Dynamic properties in alertTitle and alertDescription must not exceed 3 fields.", observed on 2026-12-11), so a deploy that enables the rule fails. It was a warning until opentide 1.3.0 (microsoft-defender-1.0 1.6, #3500); `opentide validate` now fails on it.

### Example

```yaml
configurations:
  microsoft_defender:
    alert:
      title: "{{AccountName}} ran {{FileName}} on {{DeviceName}} from {{FolderPath}}"
```

### How to fix

Keep three columns in the field, and show the others as custom details (`alert.custom_details`), which the alert side panel lists.

## microsoft_defender_required_columns

A Microsoft Defender query's output lacks a column a custom detection needs.

Severity: error. Reported by the analysis engine on a `microsoft_defender` block's `query` (microsoft-defender-1.0), at its last operator: `opentide validate` and `opentide lint` (their `queries` check) and an editor running `opentide lsp start` show it, without a tenant. A custom detection's results need `Timestamp`; `DeviceId` and `ReportId` when the query reads a device table (`DeviceProcessEvents`, `DeviceEvents`, ...); `ObservationId` for an observation table; `ReportId` for the other Defender XDR tables, with a column that identifies the impacted asset (`AccountUpn`, `RecipientEmailAddress`, `DeviceName`, ...); and `Timestamp` or `TimeGenerated`, `ReportId` and an asset column when the query reads none of them. It is the offline twin of the check `opentide validate query --live` makes on the columns the tenant returns, from the same table. The engine reports it only when the query names its output columns (a query names its columns once a `project`, a `project-keep` without a pattern, a `summarize` (one without `arg_max(..., *)` or `arg_min(..., *)`, which copies a table's columns), `distinct` or `count` sets them and nothing after it adds a column the engine cannot name): otherwise the query returns every column of its tables. Offline, the table family is read from the Defender XDR tables the query names anywhere, a `join`, a `union` or a `let` included, as the live check reads it; a query that names none of them (only a custom table, a function, `datatable`) gets nothing offline, and its columns are checked by `opentide validate query --live`. A table named only in a `let` the query does not use still counts. When the engine cannot infer the output, nothing is reported.

### Example

```yaml
configurations:
  microsoft_defender:
    query: |
      DeviceProcessEvents
      | where FileName =~ "powershell.exe"
      | project Timestamp, AccountUpn   # lacks DeviceId and ReportId
```

### How to fix

Keep the columns the message names in the query's output: `| project Timestamp, ReportId, DeviceId, AccountUpn`.

## microsoft_defender_route_not_found

Graph answered `404` to a Microsoft Defender rule call, but not with its own not-found for the rule, so the rule was not read as gone or absent and nothing was written.

Severity: error. Reported by `opentide deploy` on a `microsoft_defender` tenant (microsoft-defender-1.0, 1.11): a `DELETE` (a `REMOVED` rule, or `--prune`), or a `DISABLEMENT`'s `GET` or `PATCH`, of `{base}/opentide-<uuid>` was answered `404`. `opentide deploy retire-staging` never shows this code: a staging copy's `DELETE` answered the same way is `staging_retire_failed`, whose message is this one's. Only a JSON body whose `error.message` names the rule id, and not its path `/opentide-<uuid>`, is Graph's not-found for the rule. Any other `404` (an empty body, an HTML page, or a message that echoes the request URI, such as ASP.NET's `No HTTP resource was found that matches the request URI '…'`) is a route's: a proxy, a wrong base URL or an API version Graph does not serve there. Behind it the rule may still run, so the rule fails on that tenant instead of being skipped. A staging copy's binding is kept for the next run.

### Example

```text illustrative
microsoft_defender_route_not_found: Graph refused to delete detection rule opentide-00000000-0000-4000-8003-0000000000d5 on tenant contoso: HTTP 404 (No HTTP resource was found that matches the request URI 'https://graph.microsoft.com/beta/security/rules/detectionRules/opentide-00000000-0000-4000-8003-0000000000d5'.); the answer is not Graph's JSON not-found naming the rule, so it is the route's: the rule is kept
```

### How to fix

Check what answers the tenant's Graph requests: a proxy in front of `graph.microsoft.com` that rewrites or blocks the path, or a network that serves its own `404` page. Run the deploy again once Graph itself answers; a rule that is really gone then reads as skipped.

## microsoft_defender_rule_absent

A Microsoft Defender rule to disable is not on the tenant, so nothing was disabled or created.

Severity: warning. Reported by `opentide deploy` on a `microsoft_defender` tenant (microsoft-defender-1.0). A `DISABLEMENT` status sends `PATCH {base}/opentide-<uuid>` with `status: disabled`; Graph answered `404`, so the tenant has no rule with the id deploy gives the rule, `opentide-` and its `metadata.uuid`. Deploy does not create a rule only to disable it. The rule is reported as skipped.

### Example

```text illustrative
microsoft_defender_rule_absent: rule opentide-00000000-0000-4000-8003-0000000000d0 is not on tenant 'contoso': nothing to disable
```

### How to fix

Nothing to do if the rule was never deployed to that tenant. If it was, it was deleted in the portal, deployed under another uuid (check the rule's `metadata.uuid`), or deployed by an earlier opentide release: 1.0.0 deployed under the bare uuid, without the `opentide-` prefix, and this deploy does not touch that rule. Delete it in the portal, or rename it: Graph keeps a disabled rule's name reserved, so a later create of the rule fails with `microsoft_defender_rule_conflict` while it is there.

## microsoft_defender_rule_conflict

Graph refused to create a Microsoft Defender rule because another rule most likely holds its display name or alert title.

Severity: error. Reported by `opentide deploy` on a `microsoft_defender` tenant (microsoft-defender-1.0). Deploy addresses each rule as `opentide-<uuid>`: its `PATCH` found no rule with that id, so it sent a `POST` to create one, and Graph answered `409` (`A detection rule with this name, title, or rule ID already exists.`). The `PATCH` deploy sends after a `409` found no rule with the id either, so the conflict is another rule with the same display name or alert title. Most often it is one an earlier opentide release created: 1.0.0 deployed under the bare uuid, without the `opentide-` prefix, and 0.x under ids of its own. It can also be a rule created by hand in the portal. Graph keeps the name and alert title of a disabled rule reserved, so disabling that rule is not enough, and the alert title defaults to the rule's name, so renaming the rule alone may not be either. The rule fails, with the code before its message in the row's `error`; the others are deployed.

### Example

```text illustrative
microsoft_defender_rule_conflict: Graph refused to create detection rule opentide-8f3c4a7e-1b2d-4c3e-9f0a-1234567890ab on tenant contoso: HTTP 409 (A detection rule with this name, title, or rule ID already exists.). No rule has this id, so another rule most likely holds its display name or alert title: one an earlier opentide release created (under the bare uuid in 1.0.0, or in 0.x), or one created by hand. Graph keeps them reserved for a disabled rule too: delete that rule in the Defender portal (or rename both its name and its alert title), then deploy again
```

### How to fix

In the Defender portal (Investigation & response > Hunting > Custom detection rules), find the rule with the same name or alert title: delete it (the simplest fix), or rename both its name and its alert title, then deploy again. A rule that an earlier opentide release created is replaced by the one this deploy creates. To keep the other rule, give the opentide rule another display name (`configurations.microsoft_defender.name`, else the rule's `name`) and alert title (`alert.title`).

## microsoft_defender_schema

A Microsoft Defender block's `schema` names another schema.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `schema` may be left out; when set it is `platform::microsoft_defender::1.0`. The finding is on `schema`.

### Example

```yaml
configurations:
  microsoft_defender:
    schema: platform::microsoft_defender::2.0
```

### How to fix

Write `schema: platform::microsoft_defender::1.0`, or remove the key.

## microsoft_defender_scope

A Microsoft Defender block's `scope` is not a non-empty list of device group names.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `scope` is `{device_groups: [...]}`. With no `scope` the rule applies to every device; an empty list would apply to none. The finding is on `scope`.

### Example

```yaml
configurations:
  microsoft_defender:
    scope:
      device_groups: []
```

### How to fix

List the device groups, or remove `scope` to cover every device.

## microsoft_defender_severity

A Microsoft Defender block's `alert.severity` is not one of opentide's five severities.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `alert.severity` is `Informational`, `Low`, `Medium`, `High` or `Critical`, exact case. Deploy sends it lower-cased, and `Critical` as `high`, Graph's highest. The finding is on `alert.severity`.

### Example

```yaml
configurations:
  microsoft_defender:
    alert:
      severity: high
```

### How to fix

Write the severity with its capital (`High`), or remove it: deploy then uses `response.alert_severity`, else `Medium`.

## microsoft_defender_unprojected_output

A Microsoft Defender query returns columns nothing in its block uses.

Severity: note. Reported by the analysis engine on a `microsoft_defender` block's `query` (microsoft-defender-1.0), at its last operator: `opentide lint` (its `queries` check) shows it with `--verbose` and counts it otherwise, and an editor running `opentide lsp start` shows it; a note never fails `validate` or `lint --strict`. It applies when the query's output has a column that no entity, action, custom detail or alert `{{placeholder}}` names and a custom detection does not require, typically because the query ends without a `project` and returns every column of its table. Defender derives entity mappings of its own from a rule's result columns (IP addresses, files, processes, URLs, registry values), beyond the ones the block declares. They are stored on the rule, opentide never sees them, and Graph can later refuse them when the rule is enabled: a rule could be disabled and then not enabled again until its `entityMappings` were rewritten by hand. Projecting only the columns the rule uses prevents it. When the engine cannot infer the output, nothing is reported.

### Example

```yaml
configurations:
  microsoft_defender:
    query: |
      DeviceProcessEvents
      | where FileName =~ "powershell.exe"
    entities:
      accounts:
        - upn: AccountUpn
```

### How to fix

End the query with a `project` of the columns a custom detection needs and the ones the block names. The finding suggests it, and an editor offers to append it after the query's last operator: `| project Timestamp, DeviceId, ReportId, AccountUpn` (not after a final `render`, nor in a single-quoted YAML query where a bracketed column name would need escaping). Applying every suggestion of a file at once leaves it out: it changes what the rule returns.

## microsoft_defender_xdr_schedule

Retired in opentide 1.3.0; Graph accepts a frequency or lookback outside the ones Microsoft documents, so nothing reports one (microsoft-defender-1.0 1.6).

Severity: warning, while it was reported. A Microsoft Defender rule whose query reads Defender XDR data had a `schedule.frequency` Defender does not run it at, or a `schedule.lookback` Defender does not take.

Until opentide 1.3.0, the analysis engine reported it as a warning on the KQL query of a `microsoft_defender` block that names a Defender XDR table, in `opentide lint` and an editor running `opentide lsp start`. Write probes of disabled rules on a production tenant (#3500) showed Graph creating and enabling `PT2H`, `PT6H` and `P2D` as `period: Custom`, and `PT1H` with a lookback of `P7D` as sent, so the warning was wrong. No command reports `microsoft_defender_xdr_schedule` now.

### Example

```bash
opentide explain microsoft_defender_lookback
```

### How to fix

Nothing to fix: no command reports this code any more. A suppression list or SARIF baseline that names it can drop it.

## missing_author

Retired in opentide 0.24.0; `opentide lint` reports a missing recommended metadata field as `metadata_recommended`.

Severity: warning, while it was reported. The recommended `metadata.author` field was missing.

Until opentide 0.24.0, the language server reported it as a warning on every object without an author, where `opentide validate` reported nothing and `opentide lint` reported `metadata_recommended` (KG-05).

### Example

```bash
opentide lint --check metadata
```

### How to fix

Nothing to fix: no command reports this code any more. A suppression list or SARIF baseline that names it can drop it.

## missing_field

A configuration file is missing a required key, once it is merged with the bundled file and the parent instance.

Severity: error. Reported by `opentide validate` (check `configuration`) for the files under `.opentide/configurations/`, and by `opentide validate --check sharing-config` and `opentide share` for a `sharing.toml` block. A file that only overrides some keys is not reported for the keys it inherits. A HarfangLab tenant needs a source for each kind of rule it receives: one that sets none of `sigma_source_id`, `yara_source_id` and `source_id` is reported at `sigma_source_id`, and one that sets a source of one kind only is reported at the other kind's key while a rule of the workspace deploys that kind (its status not mapped to `DELETION` or `INERT`), naming those rules; the deploy would fail each with `compile_missing_field`. `context.tenant` names the tenant.

### Example

```toml
[[misp]]
name = "misp-prod"
# url, max_tlp and api_key are required
```

### How to fix

Add the key the message names. `context.file` names the file and `field_path` the table it belongs to.

## missing_organisation

Retired in opentide 0.24.0; `opentide lint` reports a missing recommended metadata field as `metadata_recommended`.

Severity: warning, while it was reported. The recommended `metadata.organisation` field was missing.

Until opentide 0.24.0, the language server reported it as a warning on every object without an organisation, where `opentide validate` reported nothing and `opentide lint` reported `metadata_recommended` (KG-05).

### Example

```bash
opentide lint --check metadata
```

### How to fix

Nothing to fix: no command reports this code any more. A suppression list or SARIF baseline that names it can drop it.

## missing_uuid

An object file has no UUID, so it cannot be indexed.

Severity: error. Reported by `opentide validate` (schema and queries checks).

### Example

```yaml
name: Sentinel KQL Rule
metadata:
  schema: rule::1.0
  # uuid: is missing
```

### How to fix

Add `metadata.uuid` with a fresh UUID v4 from any UUID v4 generator (`uuidgen`; PowerShell `[guid]::NewGuid()`). Never reuse the UUID of another object: references and deployment state follow it.

## modifier_invalid

A platform file's `[[modifiers]]` entry cannot apply as written. The message says which part and why.

Severity: error. Reported by `opentide validate` (check `configuration`) and the language server. `opentide deploy`, its dry run and `validate query --live` refuse to run on an enabled platform whose file has one, so no modifier is ever applied in part, and none is ever silently skipped.

A modifier is refused when:

- **A field is not in the platform's block.** Every key under `set`, `fill`, `prefix`, `suffix` and `unset` is a field of the rule's block for that platform, nested as the block nests it. The message lists the fields at that level.
- **A value has the wrong type,** or is not one of a field's closed set of values.
- **A `prefix` or `suffix` targets a field that is not free text,** or its value is not a string.
- **An `unset` entry is not `<field> = true`,** or it names a field the block requires.
- **It edits `status`, `enabled`, `flags`, `tenants` or `schema`.** A modifier is chosen by these fields, and they decide where and whether the rule is sent.
- **Two of its edits reach one field,** for example `set` and `prefix` on `query`, or `scheduling` and `scheduling.frequency`.
- **Its operation tables are missing or empty.** A modifier with none, or with an empty table, changes nothing.
- **Its `conditions` are wrong:**
  - they are missing, or set nothing;
  - a list is empty;
  - `default` is not `true` alone;
  - a `status` is not a `deployment.toml` status;
  - a `tenants` entry is not one of the file's `[[tenants]]`.

### Example

```toml
[[modifiers]]
conditions = { status = ["STAGNG"] }      # no such status
[modifiers.prefix]
alert.title = "Staging "                  # CrowdStrike's block has no `alert`
```

### How to fix

Follow the message: name a field of the block (`details.description` on CrowdStrike), use the field's type, give each field one edit, and name statuses and tenants that exist. The block's fields are listed in the platform's page of the docs and completed by the language server.

## modifier_invalid_block

A rule's block is invalid as a tenant receives it: a `[[modifiers]]` entry of the platform's file changes it into a block its model refuses, though the rule as written and the modifier on its own are both valid. The message ends with the tenants and the modifiers.

Severity: error. Reported by `opentide validate` (check `schema`) and the language server, on the field the model refuses. `opentide validate` reads each rule's block as each tenant of an enabled platform receives it (a `manual` tenant only when the block names it), so the error is found before `opentide deploy` sends the block.

What a modifier writes is checked against its field when the configuration loads ([`modifier_invalid`](#modifier_invalid)). This code is what only the rule and the modifier make together: a value that contradicts another field of the rule, a `prefix` or `suffix` that makes a value too long or malformed, or an `unset` the rest of the block needs.

### Example

```toml
# .opentide/configurations/platforms/sentinel.toml
[[modifiers]]
name = "slow lab"
[modifiers.conditions]
tenants = ["lab"]
[modifiers.set]
scheduling.frequency = "2h"   # the rule's lookback is 1h
```

### How to fix

Change the rule or the modifier so the block is valid on that tenant: here, set the lookback in the same modifier (`scheduling.lookback = "2h"`), or narrow its `conditions` to the rules it suits.

## modifier_legacy_syntax

A platform file's `[[modifiers]]` entry has a `modifications` table, which opentide no longer reads. Nothing in it is applied.

Severity: error. Reported by `opentide validate` (check `configuration`) and the language server. `opentide deploy`, its dry run and `validate query --live` refuse to run on an enabled platform whose file has one.

`modifications` mixed the operation into the value: `"prefix::Staging "`, or `"NONE"` to remove a field. So a value that held `::`, like an ES|QL cast `x::long` or an IPv6 address, was read as an operation, and the word `NONE` could not be written. Each operation is now a table of its own.

### Example

```toml
[[modifiers]]
conditions = { status = ["STAGING"] }
[modifiers.modifications]
alert.severity = "Informational"
alert.title = "prefix::Staging "
template = "NONE"
```

### How to fix

Move each value to the table of its operation. Write the value as it should be sent, with no `prefix::`, `suffix::` or `NONE`:

```toml
[[modifiers]]
conditions = { status = ["STAGING"] }
[modifiers.set]
alert.severity = "Informational"
[modifiers.prefix]
alert.title = "Staging "
[modifiers.unset]
template = true
```

| Was | Now |
|---|---|
| `key = "value"` | `[modifiers.set]` `key = "value"` |
| `key = "prefix::text"` | `[modifiers.prefix]` `key = "text"` |
| `key = "suffix::text"` | `[modifiers.suffix]` `key = "text"` |
| `key = "NONE"` or `"NULL"` | `[modifiers.unset]` `key = true` |
| Splunk `"dispatch.latest_time" = "now"` | `[modifiers.set]` `advanced."dispatch.latest_time" = "now"` |
| Splunk `allowed_actions = ["notable"]`, `false` | `[modifiers.set]` `actions.allowed = ["notable"]`, `[]` |
| A `default = true` modifier's values on Splunk | `[modifiers.fill]`, which sets a field only where the rule leaves it unset |

## name_invalid

A `sharing.toml` block name is not 1-64 lowercase letters, digits, `-` or `_`.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
[[misp]]
name = "MISP Prod"
```

### How to fix

Rename the block, for example `misp-prod`.

## name_missing

An object has no `name`, so lint cannot derive its file name.

Severity: error. Reported by `opentide lint` (filenames check).

### Example

```yaml
name: ""
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
```

### How to fix

Give the object a `name`. The file name is derived from it.

## needs_human_decision

`migrate` cannot finish a rewrite without a decision of yours: `migrate vocab-scope` left values that only a person can place, or an old exclusion entry needs an owner or an end.

Exit 2, as `failure.code`. The document lists the values, or the options in `missing_options`.

### Example

```bash
opentide migrate vocab-scope
opentide migrate
```

### How to fix

For `vocab-scope`, edit each listed value by hand, then run the migration again. For exclusions, run `opentide migrate` with `--exclusions-owner <team>` and, where a tenant's entry has no `expires`, `--exclusions-expire-in <n>d`; nothing is written until both are there.

## nested_object_file

A YAML file sits in a subfolder of an object folder, so it is not an object and no command reads it.

Severity: warning. Reported by `opentide validate` and `opentide lint`, and named in the `warnings` of `share`, `generate docs` and `export`. `validate --strict` and `lint --strict` fail on it. Only files placed directly in `objects/rules/`, `objects/threats/` and `objects/objectives/` (or the configured folders) are objects: a file one folder down is not indexed, validated, shared, documented or deployed ([#584](https://github.com/opentidehq/opentide/issues/584)).

### Example

```text illustrative
objects/rules/team-a/rule.yaml is in a subfolder of objects/rules and is not an object instance
```

### How to fix

Move the file up into its object folder (`git mv objects/rules/team-a/rule.yaml objects/rules/`), or delete it if it is a stale copy.

## no_tenant_reached

`validate query --live` sent no query, because no configured tenant takes the rules.

Exit 2, as `failure.code`.

### Example

```bash
opentide validate query --live --platform sentinel
```

### How to fix

Add a tenant for the platform in `.opentide/configurations/platforms/<platform>.toml`, or pass the `--strategy` the tenants deploy.

## not_a_configuration_file

The file is not one opentide reads as configuration, or it has no configuration model to check it against.

Severity: warning. Reported by the configuration file check an editor runs (`configuration_file_issues`) for a file under `.opentide/configurations/` that no model covers, such as `resources.toml` or `lint.toml` (which `opentide lint` checks itself), and for a file under `.opentide/schemas/`, which holds generated artifacts.

### Example

```text illustrative
.opentide/configurations/deployement.toml   # misspelt: opentide reads deployment.toml
```

### How to fix

Rename a misspelt file to the name opentide reads. A file opentide does not read can be removed.

## not_implemented

The command is reserved and does nothing yet.

Exit 2, as `failure.code`.

### Example

```bash
opentide deploy metadata --platform sentinel
```

### How to fix

Use the command the message names instead, if any.

## not_run

The command was skipped, and says why in its message.

Exit non-zero, as `failure.code`. Nothing was changed.

### Example

The document of a skipped run, trimmed to the keys that say so:

```json illustrative
{"status": "skipped", "exit_code": 2, "failure": {"code": "not_run", "message": "…"}}
```

### How to fix

Read `message`: it names what the command needed to run.

## object_type_unknown

A `sharing.toml` block lists an object type opentide cannot share.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
object_types = ["rule", "detection"]
```

### How to fix

List object families opentide shares: `threat`, `objective` and `rule`.

## opentide_latest

Whether PyPI has a newer opentide release than the one installed.

Reported by `opentide doctor`. Warns when a newer release exists or PyPI did not answer (3-second timeout, through the proxy); skipped with `--offline`.

### Example

```text illustrative
! opentide 0.19.0 is available; 0.18.0 is installed · opentide_latest
  → pip install --upgrade opentide
```

### How to fix

Upgrade with the command it prints (or `uv tool upgrade opentide` for a uv tool install). Read the changelog first: a release can rename or deprecate a key.

## opentide_version

The installed opentide version.

Reported by `opentide doctor`. Always passes: it records the version the other checks ran with.

### Example

```text illustrative
✓ opentide 0.18.0 · opentide_version
```

### How to fix

Nothing to fix. Quote it when you report a problem.

## organisation_uuid_invalid

A `sharing.toml` block's `organisation_uuid` is not a UUID.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
organisation_uuid = "acme"
```

### How to fix

Use the UUID of the MISP organisation, as MISP shows it.

## organisation_uuid_mismatch

The organisation configured for a sharing target is not the one its API key belongs to.

Exit 1, as `failure.code` and `preflight`. Nothing was sent.

### Example

```bash
opentide share push --target misp-prod
```

### How to fix

Set the target's organisation UUID in `sharing.toml` to the one the API key belongs to, or use that organisation's key.

## path_exists

`opentide new` would write a file that already exists, and it never overwrites one.

Exit 1, as `failure.code`. Raised when `--path` names an existing file, or when a file appears at the chosen path while `new` runs.

### Example

```bash
opentide new threat --name "Credential Dumping" --path objects/threats/credential-dumping.yaml
```

### How to fix

Pass another `--path`, or leave `--path` out: without it, `new` appends `-<uuid[:8]>` to the file name when the name is taken. To start over, delete or move the existing file first.

## path_not_writable

`opentide new` could not create the folder or the file it scaffolds, because the operating system refused the write: a read-only checkout, a folder another user owns, or a full disk.

Exit 1, as `failure.code`. The message names the file and the system's reason (`Permission denied`, `Read-only file system`).

### Example

```text illustrative
error: Could not write objects/threats/credential-dumping.yaml: Permission denied
```

### How to fix

Make the folder writable (`ls -ld objects/threats` shows its owner and mode), run `opentide new` from a checkout you can write, or pass `--path` to write the file somewhere you can and move it later.

## placeholder

A value still holds the stand-in `opentide new` wrote for a required field nobody chose yet.

Severity: warning. Reported by `opentide lint` (placeholders check).

### Example

```yaml
threat:
  mitre_attack:
    - T1548  # opentide:placeholder
  description: |  # opentide:placeholder
    ...
```

### How to fix

Replace the value with the real one, then delete the `# opentide:placeholder` comment on that line. The object validates with the stand-in, so only `lint` notices it; `lint --strict` fails until every marker is gone. A placeholder query (`...`) is not sent to the analysis engine either: `validate`'s and `validate query`'s queries checks skip it, and `lint`'s `queries` check leaves it to this one.

## platform_not_enabled

A rule has a block for a platform this workspace has not enabled, so it will not deploy there.

Severity: warning. Reported by `opentide validate` (schema check); does not fail `--strict`.

### Example

```yaml
configurations:
  splunk:               # splunk is disabled in this workspace
    enabled: true
```

### How to fix

Enable the platform with the command the message names (`opentide setup platforms --<platform>`) when this workspace should deploy there. Otherwise leave the block: it is still validated and travels with the rule.

When the platform file sets a misspelling of `enabled` (`enabeld = true`, `Enabled = true`), the platform reads as disabled and the message names the file and the key instead: rename the key to `enabled`.

## platform_sdk

Each enabled platform's SDK imports.

Reported by `opentide doctor`. Fails when it does not, with `subject` naming the platform.

### Example

```text illustrative
✗ splunk: cannot import splunklib (ModuleNotFoundError) · platform_sdk
  → pip install --force-reinstall opentide
```

### How to fix

Reinstall opentide with the command it prints, in a clean environment (`uv tool install --reinstall opentide` for a uv tool install). The platform SDKs are dependencies of opentide, so a failed import means a broken or mixed environment.

## platforms_enabled

Which platforms the workspace enables.

Reported by `opentide doctor`, each platform with its `backtest` capability: `no, target <fidelity>` while a backtest is planned but none has shipped, plain `no` where no backtest exists, the fidelity itself once one has shipped. Warns when none is enabled: rules validate but nothing deploys.

### Example

```text illustrative
✓ Enabled: sentinel (backtest no, target replayed) · platforms_enabled
```

### How to fix

Enable one with `opentide setup platforms --<platform>` (`--sentinel`, `--splunk`, …).

## promotion_target_unknown

`deployment.toml` `[promotion] promotion_target` is not the name of a `[[statuses]]` entry.

Severity: error. Reported by `opentide validate` (check `configuration`).

### Example

```toml
[promotion]
enabled = true
promotion_target = "LIVE"   # no [[statuses]] entry is named LIVE
```

### How to fix

Set `promotion_target` to a status name declared in the merged `deployment.toml`, or declare the status.

## proxy

The proxy in `--proxy`, `OPENTIDE_PROXY` or `HTTPS_PROXY` accepts a connection.

Reported by `opentide doctor`. Fails when it does not (3-second timeout); skipped when no proxy is set or with `--offline`. The proxy is shown without its user and password.

### Example

```text illustrative
✗ Cannot connect to proxy http://proxy.example:3128 (Connection refused (os error 111)) · proxy
  → check --proxy, OPENTIDE_PROXY or HTTPS_PROXY, and that the proxy is up
```

### How to fix

Check the host and port, and that the proxy is reachable from this machine. Hosts in `NO_PROXY` are reached directly.

## python_version

The Python interpreter running opentide.

Reported by `opentide doctor`. Fails when it is older than 3.11.

### Example

```text illustrative
✓ Python 3.13.16 · python_version
```

### How to fix

Install Python 3.11 or later and reinstall opentide with it (`uv tool install opentide`, or `pipx install --python python3.12 opentide`).

## query_check_timeout

`validate query --live` failed because a tenant did not answer a query's check within the check timeout.

Exit 1, as `failure.code` when every failed check timed out; as the `code` of each entry under `timed_out` otherwise. Only that rule's check fails: the other rules are still checked. A tenant is reported unreachable only after 3 queries in a row get no answer.

A read timeout, a gateway or proxy's HTTP 502, 503 or 504 page, or a SentinelOne PowerQuery still running at the deadline all count. The default timeout is 120 seconds. An API's own server error or rate limit is not a timeout: see `query_unverified`.

### Example

A live check of 403 Splunk rules where one parse took longer than 120 seconds, trimmed to the keys that say so (illustrative: it needs a tenant):

```json illustrative
{"status": "failed", "exit_code": 1, "message": "Queries rejected on splunk · 403 checked on 1 tenant · 1 with no answer within 120s", "check_timeout": 120.0, "timed_out": [{"code": "query_check_timeout", "…": "…"}], "failure": {"code": "query_check_timeout", "message": "…"}}
```

### How to fix

Raise the timeout with `--check-timeout SECONDS` or `OPENTIDE_QUERY_CHECK_TIMEOUT`, or make the query cheaper. When a gateway answered (HTTP 504), its own timeout may be shorter than the check's: raise the gateway's timeout too.

## query_folded_comment

A `//` comment in a query that YAML folds into one line comments out the lines after it.

Severity: error. Reported by the analysis engine on a rule or hunt query written as a `>` block, or as a plain or quoted value on several lines: YAML joins those lines with spaces, so the query the platform runs is one line, and a `//` comment on one of them runs to its end. The lines after the comment are then part of it: the filter you read is not the one deployed, and the rule can match every event. `opentide validate` (its `queries` check) and `opentide validate query` fail on it, and an editor running `opentide lsp start` shows it. It applies to the query languages opentide checks offline whose comments are `//`: KQL (Sentinel, Defender), ES|QL and EQL (Elastic), CQL (CrowdStrike), YARA (HarfangLab, Bitdefender, the HarfangLab rule assembled from its fields included), YARA-L (Google SecOps) and S1QL (SentinelOne, a hunt's PowerQuery included). A comment followed only by blank or comment lines loses nothing and is not reported, nor is a line that is more indented than the comment, which YAML keeps on a line of its own.

### Example

```yaml
configurations:
  sentinel:
    query: >-
      SecurityEvent
      // only failed handles
      | where EventID == 4656
```

The query that deploys is `SecurityEvent // only failed handles | where EventID == 4656`: every `SecurityEvent` matches.

### How to fix

Write the query as a literal block (`|` or `|-`), which keeps each line a line, so the comment ends where its line does:

```yaml
    query: |-
      SecurityEvent
      // only failed handles
      | where EventID == 4656
```

Or remove the comment.

## query_position_needs_platform

A query on its own is to be checked as a rule's query, but no platform says whose rule block it is.

Severity: error. Reported by the analysis engine on a query checked on its own at position `rule` with no platform: the Rust SDK's `opentide::analysis::analyze_query_at` answers this one error and checks nothing else. The command line and MCP refuse the same request before any check: `opentide validate query --position rule` without `--platform` exits `2` with `usage_missing_option` (`failure.argument` `--platform`), and MCP `validate_query` requires `platform`. Python's `opentide.analysis.check_query(..., position="rule")` without a `platform` raises `ValueError`.

A rule block is a platform's: Exabeam's sequence filter refuses Search's operators, and CrowdStrike's query is a Next-Gen SIEM correlation rule. Without the platform there is no block to check the query as, and checking it as a search instead would pass a query the rule would refuse ([#1993](https://github.com/opentidehq/opentide/issues/1993), ADR 0015 §4).

### Example

```rust
use opentide::analysis::{LanguageId, QueryPosition, QueryRequest, analyze_query_at};

let request = QueryRequest::new(LanguageId::Exabeam, r#"SELECT user WHERE vendor:"x""#);
let diagnostics = analyze_query_at(&request, QueryPosition::Rule); // [query_position_needs_platform]
```

### How to fix

Name the platform whose rule block the query is for (`.with_platform(Some("exabeam"))`, `--platform exabeam`), or check it as a search: `analyze_query`, or position `search`.

## query_rejected

`validate query --live` failed because a tenant refused a rule's query as invalid.

Exit 1. As `failure.code` when at least one query was rejected and the run did not fail only on timeouts. When a tenant also fails the run, the code is that tenant's. A tenant that refuses the check itself (`authentication_failed`) does not stop the run: its remaining queries are not sent, the next tenant is checked, and `rejected` lists every query any tenant refused as invalid. A tenant that cannot be reached (`tenant_unreachable`) or whose credential is unset (`credential_unset`) stops it, and `rejected` lists the queries refused before it. Each rejected check is an entry of `rejected` in `--json`, with the rule's `file` and the `line` of its query, the `platform`, the `tenant` and the platform's own `message`. In CI the same rejections are annotations on the rule file (`::error file=…,line=…::` on GitHub Actions) and rows of the job summary. A check that got no answer is not a rejection: see `query_check_timeout`. Nor is a server error or a rate limit, which says nothing about the query: see `query_unverified`. Only a 4xx about the query, or an answer that carries a query error, is a rejection.

The other rules are still checked, so one run lists every rejected query.

### Example

A Splunk rule whose search the tenant refused, trimmed to the keys that say so (illustrative: it needs a tenant):

```json illustrative
{"status": "failed", "exit_code": 1, "message": "Queries rejected on splunk · 1 checked on 1 tenant", "rejected": [{"rule": "…", "name": "…", "tenant": "prod", "platform": "splunk", "file": "rules/example.yaml", "line": 14, "message": "…", "errors": ["…"]}], "failure": {"code": "query_rejected", "message": "…"}}
```

### How to fix

Read `message` for what the platform refused, edit the query at `file` and `line`, and run the check again. `opentide validate query --file <rule>` checks the query's syntax without a tenant.

## query_unverified

`validate query --live` could not verify a query, because the tenant answered its check with a server error or a rate limit.

Exit 2, as `failure.code` when no query was rejected and no check timed out; as the `code` of each entry under `unverified` otherwise. A server error (HTTP 5xx), or a 408 or 429 still there after the retries, says nothing about the query, so it is neither a pass nor a rejection. A rejected query wins: a run with both exits 1 with `query_rejected`. The other rules are still checked, and the check counts as an answer, so it never reports the tenant unreachable.

A query check that only reads (a Log Analytics query, a Defender advanced hunting query, the Splunk parser, Carbon Black Cloud's search validation, Graylog's query check, Elastic's searches) is sent again on a 408, a 429 or a gateway's 502, 503 or 504, up to three times, honouring `Retry-After`. A 500 is not sent again. A gateway or proxy's HTML page after a slow request is a timeout, not this: see `query_check_timeout`.

### Example

A Sentinel run where Log Analytics answered one query with HTTP 503 four times, trimmed to the keys that say so (illustrative: it needs a tenant):

```json illustrative
{"status": "failed", "exit_code": 2, "message": "Queries unverified on sentinel · 585 checked on 3 tenants · 1 unverified", "unverified": [{"rule": "…", "name": "…", "tenant": "…", "status": "unverified", "code": "query_unverified", "errors": ["Log Analytics answered HTTP 503 (ServiceUnavailable) on …: Unexpected Error"]}], "failure": {"code": "query_unverified", "message": "…"}}
```

### How to fix

Nothing in the rule: run the check again later. When the tenant keeps answering 429, it is rate limiting the run: check fewer rules at once (`--uuid`, `--file`) or ask the platform for a higher limit.

## rapid7_action

The `action` of a `rapid7` block is not one Rapid7 takes.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `action` is `alert` (the default), `investigation`, `notable` or `assess`.

### Example

```yaml
configurations:
  rapid7:
    action: block
```

### How to fix

Write one of `alert`, `investigation`, `notable` or `assess`, or leave `action` out.

## rapid7_assess_expires

A `rapid7` rule with `action: assess` does not stay on.

Severity: warning. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). Rapid7 switches an assessing rule off after 7 days.

### Example

```yaml
configurations:
  rapid7:
    action: assess
```

### How to fix

Use `assess` to try a query, then change `action` to `alert`, `investigation` or `notable`.

## rapid7_count_by

A `rapid7` threshold counts distinct values of more than one key.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `count_by` lists at most 1 key.

### Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      within: 10m
      count_by: [account, service]
```

### How to fix

Keep one key.

## rapid7_group_by

A `rapid7` threshold groups by too many keys.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `group_by` lists at most 3 keys.

### Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      within: 10m
      group_by: [source_ip, account, service, asset]
```

### How to fix

Keep at most 3 keys.

## rapid7_priority

The priority of a `rapid7` rule, written or derived, is one Rapid7 does not take.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `priority` is `info`, `low`, `medium`, `high` or `critical`. `notable` and `assess` take no priority. An investigation is never `info`, also when the priority is derived from `response.alert_severity` (`Informational`, the default).

### Example

```yaml
configurations:
  rapid7:
    action: notable
    priority: high
```

### How to fix

Remove `priority` from a `notable` or `assess` rule. For an investigation, write `priority: low` or higher, or raise `response.alert_severity`.

## rapid7_threshold

The counts of a `rapid7` threshold are not ones Rapid7 takes.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). A threshold has `min`, `max` or both, each a whole number from 1 to 5000, with `min` not above `max`.

### Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      max: 10
      within: 10m
```

### How to fix

Set `min`, `max` or both, from 1 to 5000, `min` first.

## rapid7_window

The window of a `rapid7` threshold is not one Rapid7 takes.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `within` is required: a whole number of minutes or hours (`5m`, `2h`), at most `24h` (`1440m`).

### Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      within: 2d
```

### How to fix

Write the window in minutes or hours, at most 24 hours.

## recommended_field_missing

A field the templates ask for is missing; `opentide validate` accepts the object without it.

Severity: note. Reported by `opentide lint` (recommended check). Today it is a rule's `configurations` or `response`. The editor (`opentide lsp start`) and `opentide tui` report the same finding, at the severity `[recommended]` sets.

### Example

```yaml
name: Suspicious sign-in
metadata:
  uuid: 00000000-0000-4000-8001-000000000002
  schema: rule::1.0
# no configurations: nothing to deploy yet
# no response: no alert guidance for the analyst
```

### How to fix

Add the field when the rule is ready for it: `configurations` with a block per platform to deploy to, `response` with the alert guidance. The note never fails a run, `lint --strict` included, and prints only with `--verbose`. To require them in `opentide lint`, set `severity = "warning"` or `"error"` under `[recommended]` in `.opentide/configurations/lint.toml`; to stop reporting them, set `enabled = false`.

## reference_not_found

`--objective` or `--threat` names a UUID that no object in the catalogue carries.

Exit 2, as `failure.code`, with `failure.argument` naming the option. `opentide new` checks the reference before it writes anything; a malformed UUID is `usage_invalid_value` instead. `--objective` also accepts the UUID of a signal an objective defines (`objective.signals[].uuid`), and `detection_model` then names that signal.

### Example

```bash
opentide new rule --name "LSASS Access" --objective 00000000-0000-4000-8000-000000000000
```

### How to fix

Copy the UUID from the object's `metadata.uuid`, or the signal's `uuid` under `objective.signals`, or create that objective or threat first with `opentide new objective` or `opentide new threat`. `opentide info` lists the catalogue.

## retired_configuration_file

A file or folder under `.opentide/configurations/` that opentide does not read.

Severity: error. Reported by every command that reads the configuration (`validate`, `deploy`, `generate`, …), which then stops with exit 1 and `failure.code` `retired_configuration_file`, for these entries of the workspace's (or the parent instance's) `.opentide/configurations/`:

| Entry | What replaces it |
|-------|------------------|
| `global.toml` | `paths.toml`: workspace paths and artifact names |
| `schema.toml` | Nothing: template defaults are not configurable, and vocabularies are not extended locally |
| `systems/` | `platforms/<platform>.toml` |

Loading such a file and ignoring it would leave the workspace believing it is configured by settings that have no effect.

### Example

```text illustrative
.opentide/configurations/
├── global.toml
└── systems/
    └── splunk.toml
```

### How to fix

Move the settings you need into the file the diagnostic names (`paths.toml`, `platforms/<platform>.toml`), in its current format, then delete the retired file or folder. `opentide validate --check configuration` then checks what you moved.

## retract_unconfirmed

`share retract` would delete a remote event, and was not confirmed.

Exit 1, as `failure.code` and `preflight`. Nothing was deleted.

### Example

```bash
opentide share retract --uuid 00000000-0000-4000-8003-000000000001
```

### How to fix

Pass `--yes` to delete the remote event.

## reviewed_before_modified

A rule's `metadata.reviewed` date is earlier than its `metadata.modified` date: the rule changed after its last review.

Severity: warning. Reported by `opentide lint` (metadata check), and by the editor (`opentide lsp start`, `opentide tui`) at the severity `[metadata]` sets. `opentide validate` does not report it. Nothing is compared when either date is missing or is not a valid date (the `schema` check reports those), or when the object's schema has no `reviewed` (a `rule::1.0` rule, a threat, an objective).

### Example

```yaml
metadata:
  modified: 2026-11-20
  reviewed: 2026-09-01   # earlier than modified
```

### How to fix

Review the rule again, then set `metadata.reviewed` to the day of that review (the same day as `modified`, or later). The comparison is by calendar day, as written: an offset is not applied, and a rule reviewed and modified on one day is not reported. To change the severity, set `severity = "info"` or `"error"` under `[metadata]`, or `reviewed_before_modified = "info"` under `[metadata.codes]`; to stop the warning, set `reviewed_before_modified = "off"` there, or `enabled = false` under `[metadata]` to turn the whole check off.

## risk_band

The risk score is outside the band of the rule's severity.

Reported by the analysis engine on an Elastic rule block (elastic-1.0): `opentide lint` (its `queries` check) shows it, and `opentide validate query --platform elastic --live` checks the same settings. Since UC-2.6 an editor running `opentide lsp start` does not: it publishes what `opentide validate` reports on the object, and the block's advisories are lint's.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the block's setting the frame points at, then run `opentide lint --check queries` again.

## rule_status_unknown

A `sharing.toml` block lists a rule status your configuration does not declare.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
rule_statuses = ["PRODUCTON"]
```

### How to fix

Use a status from your deployment configuration's statuses.

## s1ql_all_field_search

`* contains …` or `* matches …` in an S1QL query: valid, but it searches every field, which is slow in a rule body.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_ambiguous_hyphen

A hyphen without spaces in a SentinelOne hunt joins names of which the query already uses one (`total-errors` after `total`), so SentinelOne cannot tell a name from a subtraction and refuses it (HTTP 400 `Identifier is ambiguous`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

A hyphen is a character of a name in S1QL (`user-agent`). Reported in `let`, `group` and `columns`, when the first or the second part of the name is one that the same pipeline read or defined before. A catalogued field, or a name the pipeline defined whole, is not reported.

### Example

```s1ql
event.type = 'Login'
| group total = count(), errors = count(event.login.loginIsSuccessful = false) by src.process.user
| let ok = total-errors
```

### How to fix

Put spaces around the minus: `| let ok = total - errors`.

## s1ql_any_quoted_field

A string literal in the field list of `any()` or `all()`, which SentinelOne refuses (HTTP 400 `Expected ")"`): the list takes bare field names, with an escaped space for a name that holds one.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_anycase_eq

`=:anycase` or `==:anycase` in an S1QL query, which matches nothing on a populated field: write `in:anycase ('value')`.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_backtick

A backtick-quoted name in an S1QL query, which SentinelOne refuses (`Don't understand [`]`): write the dotted field name bare.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_bare_star

A SentinelOne rule body is `*`, or starts with a `*` that is not the left side of `contains` or `matches`: the console refuses it (`Don't understand [*]`).

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_bracket_key

A bracketed key (`field['key']`) in an S1QL query, which SentinelOne refuses (HTTP 400).

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_columns_star

A SentinelOne hunt asks for every column with `columns *`, which SentinelOne refuses (HTTP 400).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

`columns` takes the fields to show, by name; there is no wildcard.

### Example

```s1ql
event.type = 'Login'
| columns *
```

### How to fix

Name the fields: `| columns event.time, src.process.user`.

## s1ql_command_position

A command of a SentinelOne hunt stands where SentinelOne refuses it.

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

`join` and `union` read their rows from the queries in their parentheses, so each is the first command of its query, with no filter before it. `transpose` and `compare` reshape the final table, so each is the last command, and a `limit` or a `nolimit` goes before it. The rule holds in each query of its own: a branch of a `join` or a `union` may start with a `union`.

### Example

```s1ql
event.type = 'Login'
| union (event.type = 'Logout'), (event.type = 'DNS Resolved')
```

### How to fix

Start with the command (`| union (event.type = 'Login'), (event.type = 'Logout')`), or end with it.

## s1ql_contradiction

An S1QL query ANDs one field with `=` to two different literals: no event carries both, so it matches nothing. Write `field in ('a', 'b')`.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_dot_quote

A `columns`, `group` or `let` of a SentinelOne hunt names a field with a quoted key after a dot (`unmapped."user id"`), which SentinelOne refuses there (HTTP 400).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The form is not reported in the other stages, where no refusal of it is known.

### Example

```s1ql
event.type = 'Login'
| columns unmapped."user id"
```

### How to fix

Write the flattened name, with a backslash before a character that ends a name: `| columns unmapped.user\ id`.

## s1ql_duplicate_let

A `let` of a SentinelOne hunt defines a name that a `let` of the same pipeline has already defined, which SentinelOne refuses (HTTP 400 `duplicate definition of field`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

A name is defined once in a pipeline, in one `let` stage or in two. The queries in parentheses of a `join`, a `union` or an `in` are pipelines of their own, and may use the name again.

### Example

```s1ql
event.type = 'Login'
| let score = 1
| let score = score + 1
```

### How to fix

Give the second value a name of its own: `| let total_score = score + 1`.

## s1ql_event_type_case

An S1QL `event.type` or `event.category` compared to a value that equals a documented one only without regard to case: `event.type` is matched exactly, so the rule matches nothing.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_field_near_miss

A field in an S1QL query that SentinelOne's documented schema does not list but is one edit (two for names of 16 characters or more) from one it does: a hint, since third-party sources carry fields of their own.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_first_last_without_sort

A `group` of a SentinelOne hunt uses `first()` or `last()` with no `sort` before it, which SentinelOne refuses (`requires a previous sort command`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The rows of a hunt have no order until a `sort` gives them one, so there is no first or last row to take.

### Example

```s1ql
event.type = 'Login'
| group latest = last(src.process.user) by endpoint.name
```

### How to fix

Sort first (`| sort event.time` before the `group`), or ask for the value at an extreme: `max_by(src.process.user, event.time)`.

## s1ql_hyphen_field

A hyphen without spaces joins two dotted field names into one name in an S1QL query (`a.b-c.d`), which is null when no such field exists: write `a.b - c.d` to subtract.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_indexed_array

An indexed array field (`resources[0].name`, or the name quoted) in an S1QL query, which SentinelOne refuses (HTTP 400): use the `[*]` wildcard accessor.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_legacy_operator

An S1QL 1.0 operator (`ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains`, `In AnyCase`) in a 2.0 rule body, which SentinelOne accepts and never matches; `In (` is the 1.0 spelling of `in (` (warning).

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_literal_backslash

A single backslash in an S1QL string literal that is not a `matches` pattern: the engine reads a backslash as an escape and drops it, so the value is not the path written. Double it, or use a raw string `r'…'`.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_named_subquery

A `let`, a `columns` or a `group` of a SentinelOne hunt gives a name to a query in parentheses, which SentinelOne does not support.

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

A query in parentheses stands on the right of `in` (`src.process.user in (event.type = 'Login' | columns src.process.user)`), and as a branch of `join` and `union`. It is not a value.

### Example

```s1ql
event.type = 'Login'
| let admins = (event.type = 'Group Creation' | columns src.process.user)
```

### How to fix

Put the query where it is used, on the right of `in`, or join the two with `join`.

## s1ql_nolimit_subquery

A SentinelOne hunt has a `nolimit` and a membership subquery (`field in (filter | ...)`), which SentinelOne refuses together.

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

It is one finding for the whole query, wherever the two stand, on the first `nolimit`.

### Example

```s1ql
src.process.user in (event.type = 'Login' | columns src.process.user)
| nolimit
| columns src.process.user
```

### How to fix

Drop `nolimit` (a `limit` sets the number of rows), or write the values in place of the subquery.

## s1ql_not_star

`field != *` in an S1QL query, which SentinelOne refuses (HTTP 400): absence is `!(field = *)`.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_null_comparison

`field = null` or `field == null` in an S1QL query, which SentinelOne refuses in a rule body and in a hunt's filters before its first `limit`, `group` or `lookup` (HTTP 500 `Illegal value [null]`): absence is `!(field = *)`.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_ocsf_field

A field path in an S1QL query is not an OCSF attribute path but is one edit from one: OCSF fixes its attribute names, so a misspelling never matches an OCSF-normalised event.

Severity: hint. Reported by the analysis engine on an S1QL 2.0 query (profile `rule`): on a `sentinel_one` block's `single_event.query` and `sub_queries[].query` in `opentide validate` and the editor, and on a `.s1ql` file. A hint never fails a run.

SentinelOne AI SIEM normalises third-party data to the Open Cybersecurity Schema Framework and stores the OCSF attributes at the event root, with no prefix (`actor.user.name`, `severity_id`, `src_endpoint.ip`), next to SentinelOne's own fields and the producer's `unmapped.*`. That root is shared, so its namespace is open and a path OCSF does not know is not reported for that alone. The hint is for the near miss only: a path of two or more segments, not under a root SentinelOne's own fields use (`src`, `tgt`, `event`, `url`, ...), in which one segment is one edit (two from 16 characters, counted as written, case significant) from an attribute of OCSF 1.10 at that place (the event root for the first segment, otherwise the attributes of the object above it), and which resolves whole once corrected. A one-segment name, a path below a plain value (`severity_id.foo`), a path with an accessor, an escape, a hyphen join or a `:`, and a path far from every attribute get no hint. A path under SentinelOne's own roots that is near a catalogued field is `s1ql_field_near_miss` instead; a field has one finding.

### Example

```s1ql
actor.usr.name = 'alice'
```

### How to fix

Write the attribute the hint names (`actor.user.name`). If the field is the producer's own, it is not an OCSF attribute: leave it, or write it under `unmapped.` where the data source puts its own fields.

## s1ql_ocsf_value

A literal compared with an OCSF enum attribute in an S1QL query (`severity_id`, `class_uid`, any `*_id`) is not one of the numbers OCSF defines for it, so no OCSF-normalised event carries it.

Severity: hint. Reported by the analysis engine on an S1QL 2.0 query (profile `rule`): on a `sentinel_one` block's `single_event.query` and `sub_queries[].query` in `opentide validate` and the editor, and on a `.s1ql` file. A hint never fails a run.

SentinelOne AI SIEM normalises third-party data to the Open Cybersecurity Schema Framework and stores the OCSF attributes at the event root, with no prefix. An OCSF `*_id` attribute holds one number of a fixed list (`severity_id`: 0 to 6 and 99; `class_uid`: the uid of an event class, `3002` for Authentication; `type_uid`: `class_uid * 100 + activity_id`). A rule does not name the class it reads, so at the event root a value is reported only when no class has it. The root is shared with other sources, which may have a field of the same name, so this is a hint and not a warning.

Each literal of `=`, `==`, `!=`, `in` and `in:anycase` is checked, those of a list one by one. A quoted number is the number (`'4'` is `4`). A string that is the caption of one number (`severity_id = 'High'`) has that number suggested. An ordering (`severity_id >= 4`), `true`, `false`, `null`, `*`, another field, a call and arithmetic are not checked, nor is a field with an accessor or one under a root SentinelOne's own fields use (`src`, `tgt`, `event`, `url`, ...). The name attributes (`class_name`, `severity`) are not checked either: other sources write their own text under those names. The uids of a vendor's own OCSF extension (a `class_uid` from 400000, such as SentinelOne's alerts at `99602001`, a `type_uid` from 40000000, a `category_uid` from 30) are not checked, because OCSF's catalog does not hold them.

### Example

```s1ql
severity_id = 7
```

### How to fix

Use a number OCSF lists (`severity_id in (4, 5)`), and write a caption as its number (`severity_id = 4` for High). If the field is the producer's own and not the OCSF attribute, leave it.

## s1ql_parse_error

The S1QL query does not parse: an unbalanced bracket or parenthesis, a dangling operator, an empty group, a comparison with no right side, a list that holds a non-literal, an operator modifier the operator does not take, an unterminated string, a digit-led word that is not a number, or `->`.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_pipe_in_rule

A SentinelOne rule body holds a single `|`: a rule body is one filter expression, and the console refuses a pipeline (`Don't understand [|]`).

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_presence_in_expression

A SentinelOne hunt uses `field = *` as a value: in `let`, in `columns`, or in the argument of an aggregate. SentinelOne refuses it there (HTTP 400 `Don't understand [*]`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

`= *` tests that a field is present in a filter: the start of a query and `| filter`. In a value the test is a comparison with `null`, which is the form a filter refuses (`s1ql_null_comparison`). The `where` of an aggregate's argument is not checked.

### Example

```s1ql
event.type = 'Login'
| group named = count(src.process.user = *) by endpoint.name
```

### How to fix

Compare with `null`: `count(src.process.user != null)` for presence, `== null` for absence.

## s1ql_regex_backslash

A single backslash in the pattern of an S1QL `matches`: the string drops it before the regex sees it (`\d` reaches the regex as `d`). Error before a letter, a digit, a regex operator or at the end; warning before a dot or other punctuation. Double the backslash.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_regex_dot

An unescaped dot between two word characters in the pattern of an S1QL `matches`, which matches any character.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_regex_too_long

The pattern of an S1QL `matches` is longer than 1,000 bytes, SentinelOne's ceiling for a regular expression.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_shortcut_field

A `#name` shortcut field (`#hash`, `#cmdline`, `#ip`, …) in an S1QL rule body, where SentinelOne auto-disables the rule, or after a `|` in a hunt, which it refuses (`Don't understand [#]`). Name the fields.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_sort_direction

A key of `sort` in a SentinelOne hunt is followed by `asc` or `desc`, which SentinelOne refuses (HTTP 400).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

PowerQuery writes the direction before the key: `-` sorts downwards, and nothing (or `+`) upwards.

### Example

```s1ql
event.type = 'Login'
| group logins = count() by src.process.user
| sort logins desc
```

### How to fix

Write the sign before the key: `| sort -logins`.

## s1ql_subquery_leading_not

A SentinelOne correlation sub-query starts with `!`: the API accepts it and the rule misbehaves. Start with a positive term.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_subquery_position

A membership subquery (`field in (filter | ...)`) of a SentinelOne hunt stands after a `group`, a `sort` or a `limit`, which SentinelOne refuses (HTTP 400 `subqueries can't be used after group, sort, or limit`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The stages counted are those of the pipeline the subquery stands in: a `group` inside the parentheses is right.

### Example

```s1ql
event.type = 'Login'
| group logins = count() by src.process.user
| filter src.process.user in (event.type = 'Logout' | columns src.process.user)
```

### How to fix

Filter with the subquery first, then group.

## s1ql_subquery_too_long

A SentinelOne correlation sub-query is longer than 8,192 characters, which the API refuses.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_unknown_command

A stage of a SentinelOne hunt starts with a word that is no PowerQuery command, so SentinelOne refuses the query (HTTP 400 `Unknown command`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The commands are those SentinelOne's PowerQuery reference documents: `filter`, `columns`, `let`, `group`, `sort`, `limit`, `nolimit`, `parse`, `lookup`, `dataset`, `savelookup`, `datasource`, `join`, `union`, `transpose`, `compare` and `top`, in any case. A near miss of one of them has it suggested, and `head` and `take`, other languages' names for it, have `limit`. What follows an unknown command, up to the next `|`, is not checked.

### Example

```s1ql
event.type = 'Login'
| head 10
```

### How to fix

Use the command SentinelOne documents: `| limit 10`.

## s1ql_unknown_function

A call to a name the S1QL function reference does not list, which SentinelOne refuses (HTTP 400 `Unknown function`).

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## s1ql_unparenthesised_negation

A `!` or `not` in an S1QL query negates the bare field, not the comparison that follows (or stands before `in` or a word operator): the rule matches nothing, or every event. Write `!(field contains 'x')`.

Reported by the analysis engine in a S1QL 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [S1QL 2.0 reference](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) describes the syntax and the commands the engine checks against.

## schema_missing

An object has no `metadata.schema`, so no schema can check it.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  # schema: rule::1.0 is missing
```

### How to fix

Add `metadata.schema` with the identifier of the revision the object follows, for example `rule::1.0`, `threat::1.0` or `objective::1.0`. opentide does not fall back to the newest revision.

## schema_validation

An object does not match the schema its `metadata.schema` names.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
metadata:
  schema: rule::1.0
severity: 3          # must be one of the severity names
```

### How to fix

The message is the schema's own (a missing required field, a wrong type, an unknown key). The location points at the field, or at the mapping it belongs in when the field is missing. Compare the object with the template under `.opentide/templates/`, or let the opentide VS Code extension check it as you type (install it with `code --install-extension opentide.opentide-vscode`; `opentide setup vscode` recommends it to the team). A `metadata.schema` that names no registered revision, or another object type, is reported with this code as well.

## schemas_fresh

Every JSON schema this opentide version generates exists and matches what `opentide generate schemas` writes now.

Reported by `opentide doctor`. Warns when one is missing or its text differs from what the phase would write: the schemas are built from the workspace's objects (a rule's `detection_model` offers their names), its visibility, statuses and enabled platforms, so a changed object or configuration makes them stale, as does a schema another opentide version wrote. Line endings and a byte order mark are not compared. If the workspace does not open, only the presence of each schema is checked, and the message says so.

### Example

```text illustrative
! 1 schema(s) differ from what `generate schemas` writes now (objects or configuration changed, or another version wrote them): rule.1.0.schema.json · schemas_fresh
  → opentide generate schemas
```

### How to fix

Run `opentide generate schemas`.

## scope_no_match

A `--file`, `--uuid` or `--type` selection matched no object, so nothing was validated.

Severity: error. Reported by `opentide validate`. `opentide share` also sets it as `failure.code` and `preflight` when no sharing target matches `--target` or none is enabled.

### Example

```bash
opentide validate --file objects/rules/sentinel-kql-rul.yaml
```

### How to fix

Fix the path, file name or UUID. A `--file` path that does not exist on disk is reported as `file_not_found` instead. A path matches only that file; a bare file name matches every object file with that name. Every `--file` target must match. For `share`, name a target `opentide share targets` lists, and enable it in `sharing.toml`.

## search_language

A search under `response.procedure.searches` sets `language` with a `system` other than `elastic`, or to a value that is not one of Elastic's languages.

Severity: error. Reported by `opentide validate` (schema check) and an editor running `opentide lsp start`, at the search's `language`. Elastic is the one system with several query languages, so its searches name theirs: `kuery` (Kibana KQL), `lucene`, `eql` or `esql` (ES|QL). With any other platform the `system` alone gives the language, and a system opentide does not know has none to check.

### Example

```yaml
response:
  procedure:
    searches:
      - purpose: Parent processes of the alerting process
        system: elastic
        language: kql        # Kibana KQL is written `kuery`
        query: 'process.name : "cmd.exe"'
      - purpose: The same process in Sentinel
        system: sentinel
        language: kuery      # Sentinel searches are always KQL
        query: DeviceProcessEvents | where FileName == "cmd.exe"
```

### How to fix

With `system: elastic`, write `kuery`, `lucene`, `eql` or `esql`. With any other `system`, remove `language`. An Elastic search without `language` is valid, but `opentide validate` cannot check its query.

## self_signal

An entry of `objective.signals` on an `objective::1.1` document binds a signal (`reuse`) that the same objective defines: the UUID is the `uuid` of one of its own definition entries.

Severity: error. Reported by `opentide validate` (schema check), at `objective.signals[i].reuse`, on the binding.

### Example

```yaml
metadata:
  schema: objective::1.1
objective:
  signals:
    - name: Delta
      uuid: 00000000-0000-4000-8099-000000000204
      # ...
    - reuse: 00000000-0000-4000-8099-000000000204   # this objective defines it
```

### How to fix

An objective lists a signal once. Remove the binding: the definition above it already counts. UUIDs compare without regard to case, so a `reuse` that differs from the definition's `uuid` only in case is the same signal.

## sentinel_custom_details_limit

A Microsoft Sentinel block's `alert.custom_details` has more than 20 details.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `sentinel` block (sentinel-1.0), on `alert.custom_details`. A repeated `key` counts once, as deploy sends it. Microsoft's [custom details docs](https://learn.microsoft.com/en-us/azure/sentinel/surface-custom-details-in-alerts) (read 2026-12-24) say: "You can define up to 20 custom details in a single analytics rule", as do its [service limits](https://learn.microsoft.com/en-us/azure/sentinel/sentinel-service-limits). The check rests on these pages: the answer a workspace gives a rule past them was not observed. Microsoft also drops the values past 2 KB per alert, which opentide cannot check: they are known only when the rule runs.

### Example

```yaml
configurations:
  sentinel:
    alert:
      custom_details:
        - {key: Detail1, column: Column1}
        # Detail2 to Detail20
        - {key: Detail21, column: Column21}
```

### How to fix

Keep the details an analyst needs first, at most 20. Several columns can share one detail: join them in the query (`extend Process = strcat(FileName, " ", CommandLine)`) and map the new column.

## sentinel_entity_mapping_limit

A Microsoft Sentinel block has more than 10 entity mappings, or an entity mapping has more than 3 identifiers.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `sentinel` block (sentinel-1.0): on `entities` for more than 10 mappings, on `entities.<n>.mappings` for more than 3 identifiers. Microsoft's [entity mapping docs](https://learn.microsoft.com/en-us/azure/sentinel/map-data-fields-to-entities) (read 2026-12-24) say: "You can define up to 10 entity mappings in a single analytics rule", and "You can define up to three identifiers for a given entity mapping." Its [service limits](https://learn.microsoft.com/en-us/azure/sentinel/sentinel-service-limits) list the first too. The check rests on these pages: the answer a workspace gives a rule past them was not observed.

### Example

```yaml
configurations:
  sentinel:
    entities:
      - entity: Host
        mappings:
          - {identifier: FullName, column: Computer}
          - {identifier: HostName, column: HostName}
          - {identifier: DnsDomain, column: DnsDomain}
          - {identifier: AzureID, column: _ResourceId}
```

### How to fix

Keep the strongest identifiers of each entity, at most 3 (for a host, `FullName`, or `HostName` with `DnsDomain`), and at most 10 mappings: those an analyst would pivot on first. A column that identifies no entity can go in `alert.custom_details`.

## sentinel_frequency

A Microsoft Sentinel block's `scheduling.frequency` is shorter than 5 minutes or longer than 14 days.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `sentinel` block (sentinel-1.0), on `scheduling.frequency`. Microsoft's [scheduled analytics rules docs](https://learn.microsoft.com/en-us/azure/sentinel/scheduled-rules-overview) (read 2026-11-27) say of the query interval and the lookback period: "The allowed range for both of these parameters is from 5 minutes to 14 days." Sentinel refuses a rule outside that range at deploy. A near-real-time rule (`scheduling.nrt: true`) is not checked, because deploy sends no frequency for it. A value that is not a duration is reported by the `schema` check as `schema_validation` instead.

### Example

```yaml
configurations:
  sentinel:
    scheduling:
      frequency: 1m
      lookback: 1h
```

### How to fix

Run the rule every 5 minutes or more, at most every 14 days (`frequency: 5m`, `PT1H`, `P1D`). For a rule that must fire as events arrive, set `scheduling.nrt: true` instead.

## sentinel_lookback

A Microsoft Sentinel block's `scheduling.lookback` is shorter than 5 minutes, longer than 14 days, or shorter than its frequency.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `sentinel` block (sentinel-1.0), on `scheduling.lookback`. Microsoft's [scheduled analytics rules docs](https://learn.microsoft.com/en-us/azure/sentinel/scheduled-rules-overview) (read 2026-11-27) say: "The allowed range for both of these parameters is from 5 minutes to 14 days", and "The query interval must be shorter than or equal to the lookback period": a lookback shorter than the frequency would leave gaps between runs. Sentinel refuses such a rule at deploy. Durations are compared in seconds (`1h` equals `PT60M`). A near-real-time rule (`scheduling.nrt: true`) is not checked, because deploy sends no lookback for it. A value that is not a duration is reported by the `schema` check as `schema_validation` instead.

### Example

```yaml
configurations:
  sentinel:
    scheduling:
      frequency: 1h
      lookback: 30m
```

### How to fix

Make the lookback at least the frequency and at most 14 days (`frequency: 1h`, `lookback: 2h`).

## sentinel_one_rule_adopted

A SentinelOne STAR rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `sentinel_one` block (sentinel-one-1.0); its `--json` row has `adopted: true` when the rule had no recorded id. Deploy ends every STAR rule's description with the line `opentide: <uuid>`.

Deploy looks the rule up by that line, compared exactly, in two cases:

- before it creates a rule with no id for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others);
- when the recorded rule is gone.

To look, it lists the STAR rules of the scope it writes into, the site if the tenant names one, else the account (`GET /web/api/v2.1/cloud-detection/rules`, every page). A rule of another scope is left out. The marker must be the description's last non-empty line. A rule whose id is bound to another rule in deployment state never counts. Exactly one other rule held the marker, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another, and recorded its id as a create's. The listing is read once per tenant per run.

A rule deployed by an earlier release has no marker line until its next update writes one, so a copy such a release left without an id is not found. Neither is a rule whose marker line was removed or edited in the console.

### Example

```text illustrative
sentinel_one_rule_adopted: rule_id 1234567890123456781
```

### How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.

## sentinel_one_rule_duplicated

Several SentinelOne rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `sentinel_one` block (sentinel-one-1.0). Deploy looked the rule up by its `opentide: <uuid>` description line (a rule with no recorded id, or a recorded rule that is gone) and more than one of the STAR rules of the tenant's site or account held it. Nothing was written; the error's `ids` field lists them.

### Example

```text illustrative
sentinel_one_rule_duplicated: 2 SentinelOne rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000051: 1234567890123456781, 1234567890123456782. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In the SentinelOne console, delete every rule the message names but one, or all of them, and deploy again.

## sentinel_one_rule_lookup_failed

The tenant's SentinelOne rules could not be looked up by the rule's opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `sentinel_one` block (sentinel-one-1.0).

Deploy lists the STAR rules of the scope it writes into, the site if the tenant names one, else the account (`GET /web/api/v2.1/cloud-detection/rules`, every page) to find the one whose description ends with `opentide: <uuid>`; a rule of another scope is left out. It does so before it creates a rule with no recorded id, and when the recorded rule is gone. The listing failed, for one of these reasons:

- SentinelOne answered a page with a status other than 2xx (a `401` stops the tenant instead);
- a page could not be read (no `data` list, a non-empty `errors`, no `pagination` object, a rule with no readable `id`, or a `nextCursor` that is neither text nor `null`);
- a cursor repeated;
- the listing still had a next cursor after 100 pages;
- it ended short of the `pagination.totalItems` SentinelOne counts (a rule deleted while the pages were read does this too).

The same code is reported when:

- the adoption's rule id is not a UUID: it "is not a UUID, so no marker can name it";
- the ids other rules bind on the tenant are not known, so a rule carrying the marker could be another rule's;
- a rule found by its marker answered not found when the request was sent to it.

Deploy never creates a rule it could not look up, so a copy is never doubled. A refused API token (`401`) stops the tenant instead (`sentinel_one_unauthorized`), as does a tenant that does not answer (`tenant_unreachable`, `tenant_timeout`). A listing that failed is not kept: the tenant's next rule lists again.

The same code is reported when SentinelOne answers that the recorded rule does not exist, yet still lists it (in any scope or group the token reads). A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

### Example

```text illustrative
sentinel_one_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the SentinelOne STAR rules of tenant "s1-eu" could not be listed (SentinelOne refused the listing of the STAR rules on s1-eu (HTTP 500))
```

### How to fix

Run the deploy again. If it keeps failing, check that the API token may list the STAR rules of the site or account.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## share_failed

`share` reached the destination, and every object failed.

Exit 1, as `failure.code`. Each record in the document says why its object failed.

### Example

```bash
opentide share push
```

### How to fix

Read the failed records, fix the objects or the target configuration, then share again.

## share_partial

`share` shared some objects, and others failed.

Exit 3, as `failure.code`. Each record in the document says what happened to its object.

### Example

```bash
opentide share push
```

### How to fix

Fix the failed records, then share again: objects already shared are updated, not duplicated.

## share_unreachable

`share` could not authenticate to, or reach, any destination.

Exit 2, as `failure.code`.

### Example

```bash
opentide share push
```

### How to fix

Check the API key, the URL and the network path (proxy, `NO_PROXY`) of the target in `sharing.toml`.

## sharing_config

`sharing.toml` failed validation, so `share` did not run.

Exit 1, as `failure.code` and `preflight`. The document lists the issues.

### Example

```bash
opentide share push
```

### How to fix

Run `opentide validate --check sharing-config`: each issue has its own code and page.

## sharing_directory

A `sharing/` configuration directory exists; sharing is configured in one `sharing.toml` file.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```text illustrative
.opentide/configurations/sharing/misp.toml
```

### How to fix

Move the blocks into `.opentide/configurations/sharing.toml` and remove the directory.

## sigma_aggregation

A Sigma condition uses the Sigma 1 aggregation (`| count(field) by group > 5`) or `near`, which Sigma 2 removed: an error under the standard dialect; under HarfangLab's, an error for `count()`, which the tenant refuses, and a warning for the others, whose support is not documented.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_all_of_them

A Sigma condition says `all of them`, which the specification discourages: downstream users cannot filter unwanted matches; use `all of <pattern>`.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_attribute_type

A Sigma attribute has the wrong type or value: a `status`, `level` or correlation `type` outside its enumeration, an `id` that is not a UUID, a `date` or `modified` that is not YYYY-MM-DD, a `logsource` that is not a mapping, a `related` entry without its `id` or `type`, a `condition` that is null or not a string (a filter's cannot be a list), a field value that is an unquoted date, `.inf`, `.nan`, a number too large for a float or `!!binary` data, a `timespan` that is not `<n>[smhdMy]`, or, anywhere in the file, what YAML cannot load: a date the calendar does not have, or a tag it does not know or that does not fit its value.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_comparison_decimal

A Sigma `gt`, `gte`, `lt` or `lte` value is a decimal, which HarfangLab's tenant refuses (HarfangLab dialect only).

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_duplicate_key

A Sigma mapping repeats a key: YAML 1.2 forbids it and PyYAML silently keeps the last, so a selection loses a test.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_invalid_cidr

A Sigma `cidr` value is not an IPv4 or IPv6 CIDR block, or is one with host bits set (`10.0.0.1/8` for `10.0.0.0/8`).

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_invalid_regex

A Sigma `re` value is not a regular expression that compiles (an error), or uses metacharacters the specification calls unsupported (a warning).

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_missing_attribute

A required key of a Sigma rule, correlation rule or filter is missing: `title`, `logsource` (with a `category`, a `product` or a `service`), `detection` and its `condition`, or the correlation and filter keys the specification marks mandatory.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_modifier_combination

A Sigma field's modifiers do not combine or do not suit the value: `i`, `m` or `s` without `re`, `utf16*` or `wide` without `base64` or `base64offset`, `all` on a single value, `exists` with a non-boolean, a numeric modifier on a non-number, a text modifier (`contains`, `cidr`, `base64`) on a number, a boolean or null, two value-type modifiers that conflict, or HarfangLab's `version` alone (an error the tenant refuses), beside a modifier other than `lt`/`lte`/`gt`/`gte`, or on a value that is not a quoted version (`'3.10'`).

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_modifier_unsupported

A Sigma field uses a modifier the specification defines but the dialect's list lacks (HarfangLab's closed list of modifiers, less those a 6.3.25 tenant refuses although its documentation lists them): an error, since the tenant refuses the rule.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_parse_error

The Sigma file does not parse: broken YAML (a tab in indentation, an unclosed quote or bracket, a mis-indented line, an escape YAML does not have in a double-quoted string) or a condition with a syntax error; only the first is reported.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_pattern_matches_none

A Sigma condition's `1 of` or `all of` pattern matches no search identifier of the detection.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_unknown_attribute

A Sigma rule has a top-level key the specification does not define (custom attributes are allowed).

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_unknown_field

A Sigma field is not among the fields of its log source (under HarfangLab's catalogue: an error for one its tenant refuses, such as a field of another category, and a warning for a name not known to have been tried; a hint under the standard taxonomy, only where it lists that log source's fields).

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_unknown_identifier

A Sigma condition names a search identifier the detection does not define.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_unknown_logsource

A Sigma log source's product, category or service is outside the dialect's catalogue (under HarfangLab's, which also needs a `product`, and a `category` or a listed `service`: an error where its tenant refuses the log source, and a warning where that is not known; a hint under the standard taxonomy).

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_unknown_modifier

A Sigma field uses a value modifier the specification does not define.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## sigma_unused_identifier

A Sigma search identifier is defined but no condition reaches it: not named, not covered by `them` or a pattern, and not prefixed with an underscore.

Reported by the analysis engine in a Sigma specification 2.1.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [Sigma specification 2.1.0 reference](https://sigmahq.io/sigma-specification/) describes the syntax and the commands the engine checks against.

## signal_entry_mixed

An entry of `objective.signals` on an `objective::1.1` document is not exactly one of a binding and a definition: it has `reuse` and a definition field, or it has neither.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
metadata:
  schema: objective::1.1
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001
      name: Suspicious logon        # a definition field beside `reuse`
```

### How to fix

An entry is one or the other. A binding is `reuse` alone: the name, description, severity and data come from the signal it names. To define a signal here, remove `reuse` and write the definition in full; to reuse one, remove every other key. An entry with no keys, or with none of the definition fields and no `reuse`, is neither: write the definition or the binding it was meant to be.

## signal_tlp

An `objective::1.1` binds a signal whose owning objective has a more restrictive `metadata.tlp` than its own. A binding may not widen the signal's distribution.

Severity: error. Reported by `opentide validate` (schema check), at `objective.signals[i].reuse`. The context holds `owner` (the owning objective's UUID), `tlp` and `owner_tlp`.

TLP is ranked `clear` &lt; `green` &lt; `amber` &lt; `amber+strict` &lt; `red`. The check reads the two objectives' `metadata.tlp`, not `sharing.toml`. When either value is not a `tlp` vocabulary value, the vocabulary error is the one reported.

### Example

```yaml
metadata:
  schema: objective::1.1
  tlp: clear                                         # the owner is green
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-00000000020a   # signal_tlp
```

### How to fix

Raise the consumer's `metadata.tlp` to the owner's or above, lower the owner's if it may be shared as widely, or define the signal on this objective instead of reusing it. Note that raising an owner's TLP can make an objective that binds its signals invalid without touching that objective: a full `opentide validate` reports it on the consumer.

## spl_command_arguments

An argument of a command that Splunk refuses, such as a field listed twice.

Reported by the analysis engine in an SPL query (`splunk`), at the argument. It is an error, a query the platform would reject: `opentide validate` (its `queries` check) and `opentide validate query` fail on it, and an editor running `opentide lsp start` shows it. Splunk checks these arguments before a search runs, and refuses the whole search.

These commands are checked:

- `stats`, `eventstats`, `streamstats`, `chart`, `timechart`, `tstats`, `geostats` and the summary-index forms (`sistats` and others): an aggregate that does not exist or has no field, two results with one name, a result named as a field of `by`, a field given twice in `by`, an `eval(...)` with no name after `as`, wildcards that do not match between a field and its new name, and an option the command does not take.
- `dedup`, `rename` and `sort`: a field twice, wildcards that do not match, two numbers of results, an option value that is no boolean.
- `head` and `tail`: a number of results below 1, a condition split by a space outside parentheses.
- `accum`, `delta`, `autoregress` and `reverse`: more arguments than they take.
- `rex`: a pattern with no named group, and with `mode=sed` an expression that is not `s/from/to/` or `y/abc/xyz/`.

Nothing is reported about an argument that comes from a macro or a `$token$`.

#### Example

```spl
index=main | stats count(eval(action="failure")) by user
```

#### How to fix

The message says what Splunk refuses and, where there is one way to write it, how. Here the aggregate needs a name: `stats count(eval(action="failure")) as failures by user`. Remove a field or an option given twice, and give each result a name of its own (`stats count as events, dc(host) as hosts by user`).

## spl_command_without_pipe

The query starts with a command name but no |, so Splunk searches for the word instead of running the command.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_datamodel_value

The value is not one the CIM data model lists for the field (a hint: add-ons emit others).

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_dataset_not_declared

The sourcetype is not one the workspace declares in visibility.toml.

Severity: warning. Reported by the analysis engine on an SPL search (`splunk`): `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it; `opentide validate` does not fail on it. It is opt-in: only a workspace whose `visibility.toml` has at least one `splunk` log source gets it, for a sourcetype no log source names, whether or not the engine knows it otherwise. A Splunk log source's `name` is its sourcetype; indexes and macros are not declared. Names match regardless of case, and `*` matches any run of characters.

### Example

```toml
[[logsources]]
name = "WinEventLog:Security"
description = "Security event log of the domain controllers."
system = "splunk"
```

```spl
sourcetype=XmlWinEventLog:Security EventCode=4688   # not declared
```

### How to fix

Correct the sourcetype, or declare it: add a `splunk` log source whose `name` is the sourcetype (or a pattern that covers it) in `visibility.toml`. The editor applies the change as you type it; the CLI reads the file on its next run. See [The datasets a log source fills](../usage/configuration.md#the-datasets-a-log-source-fills).

```toml
[[logsources]]
name = "XmlWinEventLog:Security"
description = "Security event log, XML rendering."
system = "splunk"
```

## spl_empty_command

A command with no arguments: Splunk runs it, but it does nothing, returns no results, or fails at run time.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_empty_stage

A trailing | with no command; Splunk ignores it.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_function_arguments

An eval function with too few or too many arguments, which Splunk refuses.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_leading_not

A base search that starts with NOT scans every event before excluding any.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_parse_error

The SPL search does not parse.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_search_operator

A search clause compares with an operator search does not have (`==`, `<>`, `=>`, `=<`, `!~`): Splunk accepts it but the comparison never matches, or `=~`, which compares with a value that starts with `~`.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_subsearch_truncation

A subsearch is silently truncated at its result or time limit.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_type_mismatch

An eval or where expression with a value of the wrong type, which Splunk refuses.

Reported by the analysis engine in an SPL query (`splunk`), at the value or the operator. It is an error, a query the platform would reject: `opentide validate` (its `queries` check) and `opentide validate query` fail on it, and an editor running `opentide lsp start` shows it. Splunk checks these types before a search runs and answers `Type checking failed` or `The arguments to the 'len' function are invalid`.

A field can hold a number or a text, so a field alone is never reported where either fits. What a function or an operator returns has one type: `strftime` and `substr` return a text, `round` and `len` a number, `isnull` and `match` a condition (true or false).

A name with a point is a text too: outside single quotes `.` joins two values, so `foo.bar > 5` joins the fields `foo` and `bar` and compares a text with a number.

Nothing is reported about a macro, a `$token$` or a subsearch, nor about what is made of one.

#### Example

```spl
index=main | eval hour=strftime(_time, "%H") | where strftime(_time, "%H") > 18
```

#### How to fix

Make both sides one type: `tonumber(strftime(_time, "%H")) > 18`, or `substr(code, 1, 2)="10"` with the number in quotes. Write a field whose name has a point in single quotes (`'foo.bar' > 5`). Give `where` a comparison (`where isnotnull(user)`, not `where user`), and give `eval` a value: `eval ok=if(a=1, 1, 0)`, not `eval ok=(a=1)`.

## spl_unknown_command

The SPL command is not in the Splunk Search Reference or a catalogued app such as MLTK: a warning, since an app on the search head can add commands, or an error when the name is one edit from a known command or a subsearch starts with search terms.

Reported by the analysis engine in an SPL query (`splunk`), at the place in the query. One edit from a known command (`stas` for `stats`), it is an error, a query the platform would reject: `opentide validate` (its `queries` check) and `opentide validate query` fail on it, and the help names the command. A subsearch that starts with search terms is an error too: Splunk implies `search` at the start of a query only, so it takes the first word of `append [ index=main ]` for a command and fails the search; write `[ search index=main ]`. Further from every known command, a name is a warning: a command an app on the search head provides (`decrypt`, `mispsearch`) looks the same, so `validate` passes and `opentide lint` (its `queries` check) reports it. An editor running `opentide lsp start` shows both.

opentide has no setting that declares a search head's app commands yet: neither `visibility.toml` nor `platforms/splunk.toml` takes a list of them. What `lint.toml` can do is change the warning's severity, under [Severity per code](lint.md#severity-per-code). That reaches the warning only: `[queries.codes]` changes the engine's warnings and notes, never an error, so a typo's error stays whatever `lint.toml` says. It changes `opentide lint` and `lint --strict`; the editor shows the engine's own severity.

### Example

```spl
index=main sourcetype=misp | mispsearch value=evil.example | table value
```

### How to fix

When the name is a typo, correct it; the error cannot be lowered in `lint.toml`. When an app on the search head provides the command, the warning is expected and the query deploys as written. `opentide lint --strict` fails on a warning, so lower this one code and keep the check's other findings:

```toml
# .opentide/configurations/lint.toml
[queries.codes]
spl_unknown_command = "info"   # a note: --strict no longer fails on it ("off" drops it)
```

Or narrow the gate to the files a change touches (`opentide lint --strict --changed`).

## spl_unknown_datamodel

The CIM data model or dataset is not one Splunk CIM defines.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_unknown_datamodel_field

The field is not in the CIM data model the search reads.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_unknown_function

A function Splunk's eval and where do not have.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## spl_wildcard

A leading or mid-token wildcard in a base search that nothing else narrows (no index, sourcetype, source, host, TERM() or macro) cannot use the index and scans every event.

Reported by the analysis engine in a SPL query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [SPL reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference) describes the syntax and the commands the engine checks against.

## splunk_frequency

A Splunk block's `scheduling.schedule.frequency` is not 1 to 60 minutes, 1 to 24 hours or 1 to 30 days, so Splunk refuses the rule.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## splunk_frequency_uneven

A Splunk block's `scheduling.schedule.frequency` does not divide its hour or day, or is more than one day, so the rule's runs are not that far apart.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## splunk_macro_adopted

A pull-request run bound a Splunk search macro the tenant's inflight record lists.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml`, in a pull or merge request run (splunk-macros 1.2, "Pull-request staging"). The tenant's state file does not record the macro's identity (app, name, arity), and its inflight record (`.opentide/inflight/splunk-macros/<tenant>.json`) does, whatever change put it there. Deploy read the stanza in its app, updated it when it differed, and added this run's change to the record's entry. The state file was not written.

### Example

```text illustrative
splunk_macro_adopted: the macro 'corp_hosts' in app search on tenant prod is bound by the inflight record; this run's change is listed on it
```

### How to fix

Nothing: this is how a staging run finds what an earlier run staged. The macro is folded into the state file after the merge, and `opentide deploy retire-staging` deletes it once no open or merged change holds it.

## splunk_macro_args

An argument name of a `[[macros]]` entry is not valid, or is given twice.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the argument. Each name of `args` matches `^[A-Za-z0-9_-]+$` and appears once, as Splunk's `macros.conf` requires.

### Example

```text illustrative
splunk_macro_args: the argument 'site' of macro 'corp_hosts' is named twice
```

### How to fix

Rename the argument with letters, digits, `_` and `-` only, and give each argument a name of its own.

## splunk_macro_arity

A Splunk rule calls a macro with an argument count that no macro of that name has.

Severity: an error; a warning when only the bundled catalogue knows the name. Splunk treats `name(1)` and `name(2)` as different macros, so this is an unknown macro that names its likely cause. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check), by `opentide validate query` and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

### Example

```text illustrative
splunk_macro_arity: `corp_hosts` takes 1 argument(s) on tenant 'prod', not 0: `corp_hosts` is not defined there
```

### How to fix

Call the macro with the arguments its `args` lists, or define the macro with this many.

## splunk_macro_call

A backtick in a Splunk search starts a macro call that is not `name` or `name(arguments)`.

Severity: error. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written. The arguments are split at the commas outside double quotes and nested parentheses; an empty argument, `name()`, unbalanced parentheses or quotes, or a backtick that is never closed is refused.

### Example

```text illustrative
splunk_macro_call: the call's parentheses are not balanced
```

### How to fix

Close the call with a backtick, balance its parentheses and quotes, and give every argument a value.

## splunk_macro_changed

A Splunk search macro was written on the tenant since the last deploy, and deploy overwrites it.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Splunk's configuration endpoints have no optimistic concurrency. Deploy reads the stanza just before its update: an `updated` other than the one the state file recorded, with content other than the file's, means someone changed it in Splunk Web or another tool. Deploy writes the file's content all the same: the file is the source of truth.

### Example

```text illustrative
splunk_macro_changed: the macro 'corp_hosts' in app search was changed on tenant prod since the last deploy; it is overwritten with the file's
```

### How to fix

If the change on the tenant was wanted, copy it into the entry of `platforms/splunk.toml` (`opentide drift` shows it) and deploy again.

## splunk_macro_config

`macros` of `platforms/splunk.toml`, or one of its `[[macros]]` entries, breaks its shape.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the key or entry. An entry holds only `name`, `args`, `definition`, `iseval`, `validation`, `errormsg`, `description`, `app`, `sharing`, `tenants` and `enabled`; `name`, `definition` and `tenants` are set, `definition` is not blank, `tenants` is a non-empty array of strings, `sharing` is `app` or `global` (`private` is refused: a private macro is no one's to deploy), and `errormsg` needs a non-blank `validation`.

### Example

```text illustrative
splunk_macro_config: [[macros]] needs `definition`
```

### How to fix

Give the entry the keys it lacks, with the types above; remove a key Splunk macros do not have.

## splunk_macro_cycle

Search macros call each other in a cycle.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the first entry of the cycle, when the enabled entries on a tenant call each other in a cycle (a call in a definition resolves in the entry's own app). Also reported by the analysis engine at a rule's outermost call when expanding it reaches a macro that is already being expanded: Splunk refuses such a search.

### Example

```text illustrative
splunk_macro_cycle: the macros on tenant 'prod' call each other in a cycle: `a` → `b` → `a`
```

### How to fix

Break the cycle: inline what one of the macros needs instead of calling the other.

## splunk_macro_definition

A macro's `definition`, or its `validation`, does not parse on its own.

Severity: error. Reported by the analysis engine on the `definition` (or `validation`) of a `[[macros]]` entry of `platforms/splunk.toml`, by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. Each `$arg$` is replaced by the neutral token `opentide_arg`; a plain definition is parsed as the arguments of a `search` command, and an `iseval` definition and a `validation` as an eval expression. A definition that is valid alone but breaks where it is called is `splunk_macro_expansion`, on the rule.

### Example

```text illustrative
splunk_macro_definition: the definition of `corp_hosts(1)` does not parse as a search fragment: spl_parse_error: SPL syntax error: unexpected ')'
```

### How to fix

Fix the definition so that it parses alone, such as by balancing its parentheses and quotes.

## splunk_macro_depth

Expanding a Splunk rule's macro call nests deeper than 16 macros, or grows past the search's budget of 10000 expanded calls or 1048576 added bytes.

Severity: error, at the outermost call. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The budget holds for the whole search on a tenant, the calls of an expansion that was stopped included: a macro that calls another several times multiplies the calls at every level, so a fan-out a few levels deep reaches it well within the 16 levels; the call that reaches it, and every outermost call after it, stays as written. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

### Example

```text illustrative
splunk_macro_depth: the expansion of `a` on tenant 'prod' nests deeper than 16 macros
splunk_macro_depth: the expansion of `b` on tenant 'prod' grows past 10000 calls or 1048576 bytes
```

### How to fix

Flatten the macros: inline the innermost definitions into their callers. For the budget, call a macro once where it is called many times (a subsearch or an `eval` over its result), or split the search.

## splunk_macro_duplicate

Two enabled `[[macros]]` entries define one macro on a tenant.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the second entry's `name`. A macro is its name, its argument count and its app (the entry's `app`, else the tenant's): one enabled entry per tenant for each. And a name and argument count can be shared globally by one entry only.

### Example

```text illustrative
splunk_macro_duplicate: the macro `corp_hosts(1)` is defined twice in app 'search' on tenant 'prod'
```

### How to fix

Remove or disable (`enabled = false`) one of the entries, or narrow their `tenants` so that they do not meet.

## splunk_macro_expansion

With its macro calls expanded, a Splunk rule's search does not parse.

Severity: error, at the outermost call in the rule, naming the macro chain and the SPL engine's own code and message. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written. Each call is replaced by its definition with every `$arg$` substituted (an `iseval` macro by a placeholder string), recursively, and the SPL engine checks the whole search.

### Example

```text illustrative
splunk_macro_expansion: with `corp_piped` expanded on tenant 'prod', the search does not parse: spl_parse_error: SPL syntax error: expected a command before '|'
```

### How to fix

Fix the definition so that it fits where it is called, or call the macro where its definition is valid.

## splunk_macro_failed

Splunk refused a search macro's write, so the saved searches that call it are held back.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A create, update or sharing call was refused (`400`, with Splunk's message), or the state file could not be written. For the rest of the run, every saved search that calls the macro on that tenant, directly or through another macro, is not sent, and fails with this code too.

### Example

```text illustrative
splunk_macro_failed: create macro 'corp_hosts' in app search: Splunk answered HTTP 400 Bad Request: Bad definition
```

### How to fix

Read Splunk's message, fix the entry, and deploy again. `opentide validate` checks each definition with the SPL engine first (`splunk_macro_definition`).

## splunk_macro_in_use

A Splunk search macro to retire is still called.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Before it deletes a macro, deploy checks that nothing calls its name and arity where it is visible: no workspace rule that deploys to the tenant, no entry of the file for the tenant, no macro of the snapshot, and, read live just before the delete, no saved search and no macro of the tenant. The message names each caller. Nothing is deleted.

### Example

```text illustrative
splunk_macro_in_use: the macro 'corp_old' in app search is still called by: saved search 'Corp - Old' (app search)
```

### How to fix

Change or remove each caller, deploy, then retire the macro.

## splunk_macro_lookup_failed

A pull-request run could not read the stanza of a Splunk search macro it would create, so it did not create it.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml`, in a pull or merge request run (splunk-macros 1.2, "Pull-request staging"), for a macro that neither the tenant's state file nor its inflight record lists. The read of its stanza in its app, which tells whether the tenant already holds it, failed with an answer other than not-found. A create sent without it could take a stanza that is someone else's, so none is sent and nothing is written.

### Example

```text illustrative
splunk_macro_lookup_failed: the read of the macro 'corp_hosts' in app search on tenant prod failed (HTTP 500); nothing was created
```

### How to fix

Rerun once the tenant answers. A refused token or an unreachable tenant is reported by its own code on the tenant's other calls too.

## splunk_macro_managed

A Splunk search macro to retire is shipped by an app, so it is not deleted.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). The stanza answers `acl.removable` false: an app ships it in its `default/macros.conf`, and Splunk refuses to delete it (`400` `cannot be deleted in config=macros`), even once a deploy has written the app's `local/` copy over the default. Such a macro, adopted into the state file, is updated but never deleted.

### Example

```text illustrative
splunk_macro_managed: the macro 'security_content_ctime' in app DA-ESS-ContentUpdate is shipped by its app and cannot be retired
```

### How to fix

Remove its entry from `.opentide/states/splunk-macros/<tenant>.json` to stop managing it (the tenant keeps the definition deploy last wrote), or keep an entry for it in `platforms/splunk.toml`. To return it to the app's own definition, set the entry's `definition` (and `description`) back to the app's and deploy.

## splunk_macro_name

A `[[macros]]` entry's `name` is not a Splunk macro name.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the `name`. A name matches `^[A-Za-z0-9_-]+$`: no space, no backtick and no argument count. The stanza name, such as `corp_hosts(1)`, is derived from `args`.

### Example

```text illustrative
splunk_macro_name: 'corp_hosts(1)' is not a macro name (`[A-Za-z0-9_-]+`): write the arguments in `args`, not the count in the name
```

### How to fix

Write the bare name, and list the arguments in `args`: `name = "corp_hosts"`, `args = ["site"]`.

## splunk_macro_name_taken

A Splunk search macro deploy would create is already on the tenant, and the state file does not record it.

Severity: error; offline, only on a tenant with a committed snapshot. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Before its first write of an entry on a tenant, deploy reads the stanza of its identity (app, name, arity) in its app. A stanza of that app that `.opentide/states/splunk-macros/<tenant>.json` does not record is someone else's: an app's own (ES, ESCU, the CIM add-on) or one made in Splunk Web. Nothing is written for the entry. A `409` to the create says the same. The dry run, and a run before it sends anything, report it from the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), and then nothing is sent for Splunk.

### Example

```text illustrative
splunk_macro_name_taken: the macro 'corp_hosts' in app search is on tenant prod (its snapshot holds it) and the state file does not record it
```

### How to fix

Rename the entry, or adopt the macro: record it by hand in `.opentide/states/splunk-macros/<tenant>.json` as `{app, name, arity, owner, sharing}`. The next deploy then updates it like any macro it wrote.

In a pull or merge request run, a macro the tenant's inflight record lists is the workspace's, not this code (`splunk_macro_adopted`). A stanza neither file names is still this code, and the message names the tenant and says what to do: it may be one an earlier run of this change created without publishing its record, from a fork's pipeline for example. Rerun from a branch of the repository instead of a fork, or delete the macro on the staging tenant and rerun.

## splunk_macro_not_deployed

A Splunk rule calls a macro that `platforms/splunk.toml` defines for other tenants, not for one the rule reaches.

Severity: error. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

### Example

```text illustrative
splunk_macro_not_deployed: `corp_hosts(1)` is a macro that `platforms/splunk.toml` defines for other tenants, not for tenant 'dr'
```

### How to fix

Add the tenant to the entry's `tenants`, or limit the rule's `tenants` to those that have the macro.

## splunk_macro_not_visible

A Splunk rule calls a macro that exists only in another app, shared with that app alone.

Severity: error. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written. A macro with `sharing = "app"` is visible to searches of its own app; the rule's saved search runs in the tenant's `app`.

### Example

```text illustrative
splunk_macro_not_visible: `corp_hosts(1)` is shared only in another app on tenant 'prod': a search in app 'search' cannot see it
```

### How to fix

Share the macro globally (`sharing = "global"`), or define it in the rule's app.

## splunk_macro_overwritten

A Splunk search macro read back after deploy's write is not what deploy sent.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). After each write deploy reads the stanza back and compares it with what it sent, as its unchanged check does (the definition with trailing white space ignored, `args`, `iseval`, `validation`, `errormsg`, `description`, the sharing, the owner `nobody`, enabled). Another writer won the race, or Splunk changed the value.

### Example

```text illustrative
splunk_macro_overwritten: the macro 'corp_hosts' in app search read back with another definition than deploy sent
```

### How to fix

Find who else writes the macro, stop them, and deploy again.

## splunk_macro_recreated

A Splunk search macro the state file records was gone from the tenant, and deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). The stanza of a recorded identity answered Splunk's not-found (`404`, `Could not find object id=<stanza>`): someone deleted it. Deploy creates it again from the file and records the new one.

### Example

```text illustrative
splunk_macro_recreated: the macro 'corp_hosts' in app search is gone from the tenant, so it is created again
```

### How to fix

Nothing, if the macro should exist. If it should not, remove its entry from `platforms/splunk.toml` (or set `enabled = false`).

## splunk_macro_retirable

A Splunk search macro the state file records is no longer in the file for the tenant, and is kept until a run retires definitions.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A full run (with `RELEASE`, not narrowed by `--uuid` or `--file`) reconciles each tenant with the file. A recorded macro whose entry is gone, disabled, renamed, moved to another app or given another argument count is not deleted: Splunk does not refuse to delete a macro a saved search calls, and opentide cannot see every caller. The `--json` row (`action` `retirable`) lists the callers the workspace and the snapshot show.

### Example

```text illustrative
splunk_macro_retirable: the macro 'corp_old' in app search left platforms/splunk.toml; it is kept on tenant prod until a run retires definitions
```

### How to fix

When nothing calls it any more, run `opentide sync splunk`, commit the snapshot, and deploy with `--strategy RELEASE --retire-definitions`.

## splunk_macro_retire_skipped

A Splunk search macro was not retired because a saved search of the run failed on the tenant.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A run with `--retire-definitions` retires macros only on a tenant where every saved search of the run deployed: a saved search that failed or was held back may still call the macro.

### Example

```text illustrative
splunk_macro_retire_skipped: a saved search of the run failed on tenant prod, so the macro 'corp_old' in app search is not retired
```

### How to fix

Fix the failed saved search and deploy again.

## splunk_macro_tenant

A `[[macros]]` entry of `platforms/splunk.toml` names a tenant that is not one of its `[[tenants]]`.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the entry's `tenants`. An entry is defined on the tenants it names, and Splunk only has the ones the workspace configures.

### Example

```text illustrative
splunk_macro_tenant: the macro 'corp_hosts' names tenant 'dr', which is no Splunk tenant of platforms/splunk.toml
```

### How to fix

Name a tenant by the `name` of a `[[tenants]]` table of `platforms/splunk.toml`, or add the tenant there.

## splunk_macro_unconfirmed

A Splunk macro create got no answer, or a server error, and a read did not show it landed.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A create (`POST .../configs/conf-macros`) that timed out, lost its connection once sent, or was answered `5xx` is followed by one read of the stanza: a stanza of the app with the content sent is the create landing, whatever its owner (a create through `servicesNS/nobody` leaves the token's user as the owner, which the sharing call that follows every create gives to `nobody`), and is recorded. Anything else is this code, and the create is never sent again, which could make two writes race. Nothing is recorded in the state file.

### Example

```text illustrative
splunk_macro_unconfirmed: create macro 'corp_hosts' in app search: no answer, and the tenant does not show it
```

### How to fix

Look at the macro in Splunk Web (Settings, Advanced search, Search macros). If it is there as the entry says, record it in `.opentide/states/splunk-macros/<tenant>.json`; if not, deploy again.

## splunk_macro_unknown

A Splunk rule calls a macro that no step of the resolution holds.

Severity: an error when the tenant has a snapshot, a warning without one (the tenant may hold the macro). Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check), by `opentide validate query` and in an editor running `opentide lsp start`. The warning is shown in every `--queries` mode but `off`, with no note, and fails the run only under `--strict`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

### Example

```text illustrative
splunk_macro_unknown: `corp_nope` is not a known macro on tenant 'prod': the file does not define it and the tenant has no snapshot (`opentide sync splunk`)
```

### How to fix

Define the macro in a `[[macros]]` entry of `platforms/splunk.toml`, fix the name, or refresh the tenant's snapshot.

## splunk_macro_unverified

A Splunk search macro to retire is on a tenant with no committed snapshot.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Retiring a macro reads the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/`) to find the macros that call it. Without one, nothing is retired on the tenant.

### Example

```text illustrative
splunk_macro_unverified: tenant prod has no committed snapshot, so deploy cannot check what calls the macro 'corp_old' in app search; run opentide sync splunk and commit it
```

### How to fix

Run `opentide sync splunk --tenant <tenant>`, commit the snapshot, and deploy again.

## splunk_real_time_bounds

A Splunk `Real Time` rule writes an `earliest` or `latest` time that is not a real-time one, so it never runs.

Reported by the analysis engine for an object file: an editor running `opentide lsp start` shows it. `opentide validate` and `opentide lint` are the authority for objects and name the same problem with their own code.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## splunk_snapshot_drift

A Splunk tenant's snapshot in the workspace differs from the tenant.

Severity: error. Reported by `opentide sync splunk --check` (exit `1`) when a tenant's snapshot under `.opentide/catalogs/splunk/<tenant>/` is missing, or would change if synced: a macro changed on the tenant, or `meta.json` names another tenant or URL. `--check` writes nothing. Each drifted row of the `--json` document's `tenants` lists the files that would change in `changed`. Line endings alone (a checkout with `core.autocrlf`) are no difference. A deploy that changes macros leaves the snapshot behind until the next sync.

### Example

```text illustrative
The Splunk snapshot of prod differs from the tenant: run opentide sync splunk
```

### How to fix

Run `opentide sync splunk --tenant <tenant>`, review what changed on the tenant with `git diff .opentide/catalogs/splunk/`, and commit the snapshot. After a deploy that changes macros, sync and commit the snapshot with the state.

## splunk_sync_failed

A Splunk tenant's snapshot could not be read from the tenant, or written into the workspace.

Severity: error. Reported by `opentide sync splunk` (exit `1`) when a tenant refuses the token, cannot be reached, answers the listing of its macros (`GET /servicesNS/-/-/configs/conf-macros`) with an error or with something that is not Splunk's entry envelope, or when its snapshot's folder cannot be written. The tenant's name must also name a folder on every system. The tenant's snapshot under `.opentide/catalogs/splunk/<tenant>/` is left as it was. The other tenants of the run are still synced. Each failed row of the `--json` document's `tenants` has the reason in `error`.

### Example

```text illustrative
Splunk sync failed on prod: list macros: Splunk answered HTTP 403 Forbidden
```

### How to fix

Read the row's `error`. For a refused token, check `token` in `.opentide/configurations/platforms/splunk.toml` and the variable it names; it needs read access to `macros.conf` in every app. Then run `opentide sync splunk --tenant <tenant>` again.

## sysdig_create_unconfirmed

A Sysdig rule create got no answer, or a server error, so whether the rule exists is unknown.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Failure handling). A create (`POST /api/secure/rules`) that timed out, whose connection was lost once the request was sent, whose answer could not be read, or that Sysdig answered `5xx` may have created the rule. Deploy never sends it again, which could make two rules. The rule fails in this run and nothing is recorded in deployment state. The next run's lookup finds the rule by the `opentide_uuid` tag the create sent and adopts it (`sysdig_rule_adopted`). A tuning carries no tag and is not adopted: its next create is `sysdig_rule_name_taken`.

### Example

```text illustrative
sysdig_create_unconfirmed: create rule: HTTP 503: Service Unavailable; Sysdig may have created the rule, so it is not sent again (the lookup before the create cannot see it). If it did, the next deploy finds it by its opentide marker tag and adopts it: there is nothing to delete or record by hand
```

### How to fix

Deploy again: the lookup finds a rule the create made by its `opentide_uuid` tag and adopts it, and creates the rule when there is none. Nothing is deleted or recorded by hand. A tuning that was created has no tag: find it in Sysdig Secure (Policies > Rules), record its id in the rule's deployment state or delete it, then deploy again.

## sysdig_definition_duplicate

A name is defined more than once across the block's macros and lists.

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## sysdig_definition_name

A block macro or list name is not `[A-Za-z_][A-Za-z0-9_]*`, or is a Falco operator or keyword.

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## sysdig_definition_order

A block macro uses itself or a macro defined after it: Falco gives a macro no view of itself or later macros, and refuses it as an undefined macro.

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## sysdig_deploy_partial

Some of a Sysdig rule's writes landed and some did not.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Diagnostics). A deploy writes a rule in steps: create or update the rule, then join or leave each policy. When a later step fails, the earlier ones stay on the tenant: a rule created but in no policy, updated but not joined, or a replacement stopped before its delete. A replacement (Sysdig keeps a rule's name on update, so a renamed rule, or one that becomes a tuning or stops being one, is created anew) adds what it still has to do to the message; until its old rule is deleted, deployment state records it as `replaces`, the old rule keeps running in the policies that still hold it, and the next deploy finishes the replacement before anything else. A token the tenant refuses, or a tenant that stops answering, after a write landed is reported here too, its `cause` `sysdig_tenant_unauthorized` or `sysdig_tenant_unreachable`, so the write is not lost from the report; the tenant stops at its next rule. The message lists what was applied and what was not, and the failure's `cause` field is the code of the step that failed (`sysdig_policy_write_conflict`, `sysdig_request_failed`, ...). A rule created keeps its id in deployment state, so the next deploy finishes the steps that did not land.

### Example

```text illustrative
sysdig_deploy_partial: applied: rule 20482 created; not applied (sysdig_policy_write_conflict): update policy 'opentide runtime detections': adding rule 'Shell in container' did not hold after a retry (the policy read back without it): the policy is being changed on the tenant meanwhile; deploy again; the next deploy finishes it
```

### How to fix

Fix what the cause names, then deploy again: the rule is updated (or left as it is) and its policies joined. Until then a rule in no policy does not run.

## sysdig_exception_shape

An exception's fields, comps, and values do not have a shape Falco's rule loader accepts (`validate_exception_info`).

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## sysdig_falco_base_missing

An append to a Falco macro or list has no base on the Sysdig tenant or in the run.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). On an entry with `append = true`, before its create: `GET /api/secure/falco/macros/groups?name=<name>` (lists likewise) holds no entry that is not an append, and no workspace base of that name deploys to the tenant earlier in the run. Sysdig refuses such an append (`400`, `could not find the parent`), and deploy matches that message to the same code. Nothing is written.

### Example

```text illustrative
sysdig_falco_base_missing: the macro 'user_hook' appends to a definition that is on neither the tenant nor this run; Sysdig refuses an append with no base (could not find the parent)
```

### How to fix

Deploy the base first: add it to the file as an entry of its own (`append = false`) on the tenant, or, if Sysdig ships the name, check the spelling and that the tenant has the Sysdig rules that define it.

## sysdig_falco_changed

A Falco entry on the tenant was changed since the last deploy, and deploy overwrites it.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). Before an update, deploy reads the entry: its `version` is above the one the state file records, so someone wrote it since the last deploy. Sysdig does not check `version`, so deploy goes on and replaces the entry with the workspace's content. A state entry with no `version` (an adopted entry) gives no warning.

### Example

```text illustrative
sysdig_falco_changed: the list 'ci_runners' (id 5120) is at version 5 on the tenant, above the 3 deploy last left: it was changed since, and is overwritten with the workspace's
```

### How to fix

If the console edit should stay, copy it into the entry in `sysdig.toml` before the next deploy.

## sysdig_falco_config

A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` has a shape the entry does not allow.

Severity: error. Reported by `opentide validate` (its `configuration` check) and every command that loads the configuration, at the key or table it concerns: an unknown key, a missing or mistyped `name`, `tenants`, `condition` or `items`, an empty `tenants`, a macro with `items`, a list with `condition`, an appended list with no item, a flag that is no boolean, or a `macros` or `lists` that is no array of tables. The rest of the file is its model's to check (`unknown_key`, `missing_field`). Deploy sends nothing for Sysdig while one stands.

### Example

```text illustrative
sysdig_falco_config: unknown key `status` in [[lists]]; it takes name, tenants, items, description, append, enabled
```

### How to fix

Give each `[[macros]]` entry a `name`, its `tenants` and a `condition`, and each `[[lists]]` entry a `name`, its `tenants` and `items`; remove the key the message names. `append` and `enabled` are `true` or `false`.

## sysdig_falco_duplicate

Two enabled `[[macros]]` or `[[lists]]` entries of `platforms/sysdig.toml` are one entry on a tenant.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the second entry's `name`: two entries of one kind, name and `append` flag name the same tenant, or a macro and a list of one name do. A name has one base and one append per tenant.

### Example

```text illustrative
sysdig_falco_duplicate: the list 'ci_runners' is defined for tenant 'sysdig-eu3' in another entry
```

### How to fix

Give each variant of a name its own tenants (`tenants = ["sysdig-eu3"]` in one entry, `["sysdig-us2"]` in the other), merge the two, or set `enabled = false` on the one you do not want.

## sysdig_falco_entry_adopted

A pull-request run bound a Falco macro or list by the id the tenant's inflight record names.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml`, in a pull or merge request run (sysdig-falco 1.3, "Pull-request staging"). The tenant's state file does not bind the entry, and its inflight record (`.opentide/inflight/sysdig-falco/<tenant>.json`) does, whatever change put it there: a rerun of this change, or another open change that staged the same entry. Deploy read the entry by that id, checked it is the same kind, name and append flag and not managed by Sysdig, updated it when it differed, and added this run's change to the entry's `changes`. The state file was not written.

### Example

```text illustrative
sysdig_falco_entry_adopted: the macro 'noisy_shell' on tenant eu3 is bound by the inflight record (id 7); this run's change is listed on it
```

### How to fix

Nothing: this is how a staging run finds what an earlier run staged. The entry is folded into the state file after the merge, and `opentide deploy retire-staging` deletes it once no open or merged change holds it.

## sysdig_falco_entry_duplicated

A pull-request run found more than one Falco entry it could take for a macro or list, and wrote nothing.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml`, in a pull or merge request run (sysdig-falco 1.3, "Pull-request staging"), for an entry that neither the tenant's state file nor its inflight record binds. Before its create, the lookup (`GET /api/secure/falco/macros/groups?name=<name>`, or `lists`) found two or more bases of the name, or, for an append, an append of the same text that no file binds. The run cannot tell which is this change's, so it neither creates another nor takes one. The message names every id.

### Example

```text illustrative
sysdig_falco_entry_duplicated: the tenant eu3 holds more than one macro 'noisy_shell' that no state binds (ids 9, 10); nothing was written
```

### How to fix

Delete the extra entries in Sysdig on the staging tenant, keeping the one to use, and rerun. To keep one, write its id into the tenant's state file, or let the next run create a fresh one once none is left.

## sysdig_falco_entry_lookup_failed

A pull-request run could not look a Falco macro or list up by name, so it did not create it.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml`, in a pull or merge request run (sysdig-falco 1.3, "Pull-request staging"), for an entry that neither the tenant's state file nor its inflight record binds. The lookup that tells whether the tenant already holds the entry (`GET /api/secure/falco/macros/groups?name=<name>`, or `lists`) failed. A create sent without it could make a second entry, so none is sent and nothing is written.

### Example

```text illustrative
sysdig_falco_entry_lookup_failed: the lookup of the macro 'noisy_shell' on tenant eu3 failed (HTTP 502); nothing was created
```

### How to fix

Rerun once the tenant answers. A refused token or an unreachable tenant is reported by its own code on the tenant's other calls too.

## sysdig_falco_failed

Sysdig refused a Falco entry's write, so the rules that name it are held back.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). An entry's create, update or delete was refused with a `400` that no other `sysdig_falco_*` code names, or the entry recorded in the state file is not the entry's (its name or append flag differs). The message carries Sysdig's own. For the rest of the run, every rule that names the entry on that tenant is not sent, and fails with this code too.

### Example

```text illustrative
sysdig_falco_failed: create macro 'm': Sysdig refused it (HTTP 400): syntax error near 'and'
```

### How to fix

Read Sysdig's message, fix the entry, and deploy again. Sysdig does not validate a macro's fields, so `opentide validate` checks them first (`falco_unknown_field`).

## sysdig_falco_file_moved

The workspace still has `platforms/sysdig-falco.toml`, whose Falco macros and lists now belong in `platforms/sysdig.toml`.

Severity: error. Reported by `opentide validate` (its `configuration` check), by `opentide deploy` and in an editor running `opentide lsp start`, at the start of `.opentide/configurations/platforms/sysdig-falco.toml`. opentide 1.3.0 kept an organisation's Falco macros and lists for Sysdig in that file; since 1.3.1 they are the top-level `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, beside the `[[tenants]]` they name. The old file is never read, whatever it holds, so its entries are not deployed, and deploy sends nothing for Sysdig while it stands. The deploy state of the entries, in `.opentide/states/sysdig-falco/`, stays where it is.

### Example

```text illustrative
sysdig_falco_file_moved: `platforms/sysdig-falco.toml` is no longer read: move its `[[macros]]` and `[[lists]]` into `platforms/sysdig.toml`, then delete it
```

### How to fix

Copy every `[[macros]]` and `[[lists]]` table of `.opentide/configurations/platforms/sysdig-falco.toml`, unchanged, to the end of `.opentide/configurations/platforms/sysdig.toml`, then delete `sysdig-falco.toml`. Each entry keeps its keys (`name`, `tenants`, `condition` or `items`, `description`, `append`, `enabled`); `opentide validate --check configuration` then checks them where they are.

## sysdig_falco_in_use

A Falco base to delete is still named, or Sysdig refused the delete.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). On `--retire-definitions`, a base the file dropped is deleted only when nothing names it: no workspace rule, no entry of the file, no macro of the snapshot, and, read live just before the `DELETE`, no append someone else made. The message lists each referrer. Separately, Sysdig refuses to delete a macro a rule names (`400`, `Undefined macro`), also reported with this code: the state entry stays, and the next deploy tries again.

### Example

```text illustrative
sysdig_falco_in_use: the base list 'old_images' (id 5004) is still named by rule 00000000-0000-4000-8099-000000000310 (Shell), append 7312 (not made by this workspace); it is not deleted
```

### How to fix

Remove the references, or leave the base where it is. A rule only the console holds is not seen by these checks: retiring a base is the operator's decision.

## sysdig_falco_managed

A Falco macro or list that deploy would write is managed by Sysdig.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). The entry the tenant's state file records, or one adopted by hand, has `origin` `Sysdig`. Deploy never creates, updates or deletes a Sysdig-managed entry; it may append to one. Nothing is written.

### Example

```text illustrative
sysdig_falco_managed: the list 'ci_runners' (id 5120) is managed by Sysdig; opentide never writes one. Append to it with an entry of your own
```

### How to fix

Remove the entry from the tenant's state file and make it an append to the managed entry (`append = true`), or give it a name of your own.

## sysdig_falco_name_taken

A Falco macro or list base is already defined on the Sysdig tenant.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). On an entry that is not an append, before its create: `groups?name=` holds a base of that name, Sysdig's own included, other than the one deployment state binds. Sysdig refuses a second base (`400`, `without append flag`), and deploy matches that message to the same code. Deploy never adopts an entry by itself. Nothing is written.

### Example

```text illustrative
sysdig_falco_name_taken: the list 'ci_runners' is already defined on the tenant (id 5120); Sysdig refuses a second base of a name. Append to it, or adopt it by recording its id in deployment state
```

### How to fix

Make the entry an append (`append = true`) to the base the tenant has, rename it, or adopt the existing entry by writing it into the tenant's state file `.opentide/states/sysdig-falco/<tenant>.json` as `{"append": false, "id": "5120", "kind": "list", "name": "ci_runners"}`; the next deploy reads it and updates it from then on.

In a pull or merge request run, an entry the tenant's inflight record binds is the workspace's, not this code (`sysdig_falco_entry_adopted`). A base neither file binds is still this code, and the message names the tenant and says what to do: it may be one an earlier run of this change created without publishing its record, from a fork's pipeline for example. Rerun from a branch of the repository instead of a fork, or delete it in Sysdig on the staging tenant and rerun.

## sysdig_falco_not_deployed

A Sysdig rule names a macro or list that `platforms/sysdig.toml` defines for other tenants, not for one the rule reaches.

Severity: error. Reported by the analysis engine on the rule's condition (and a macro's), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A bare name resolves for each tenant the rule deploys to (its `tenants`, else every Sysdig tenant of `platforms/sysdig.toml`): the block's own macros and lists, then that tenant's enabled entries, then its snapshot, then (only without a snapshot) the Falco defaults. The finding names each tenant where none of them defines the name.

### Example

```text illustrative
sysdig_falco_not_deployed: `ci_runners` is a Falco list that `platforms/sysdig.toml` defines for other tenants, not for tenant `sysdig-us2`
```

### How to fix

Add the tenant to the entry's `tenants`, or define the name for it in another entry, or limit the rule's `tenants` to those that have it.

## sysdig_falco_overwritten

A Falco entry was written by someone else right after deploy's update.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). After a `PUT`, deploy read the entry back: its `version` is above the one the `PUT` answered, or its content differs from what was sent. Sysdig does not check a definition's `version`, so the last writer wins, and this is the only way a later write is seen. The state entry is left as it was, so the next deploy warns `sysdig_falco_changed` and writes the workspace's content again.

### Example

```text illustrative
sysdig_falco_overwritten: the list 'ci_runners' (id 5120) was written by someone else right after the update: it is at version 5, above the 4 the update answered
```

### How to fix

Find who edits the entry in the console, and make the workspace its only writer; then deploy again.

## sysdig_falco_recreated

A Falco entry was gone from the tenant, and deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). The entry deployment state binds answered `404`, so deploy created it again and recorded the new id (for an entry the file no longer holds, it only removes the state entry).

### Example

```text illustrative
sysdig_falco_recreated: the list 'ci_runners' (id 5120) is gone from the tenant, so it is created again
```

### How to fix

Nothing, unless the entry was deleted on purpose: then remove it from the file.

## sysdig_falco_retirable

A Falco base is kept on the tenant until a run retires definitions.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). A base the file no longer holds for a tenant (the entry was removed, set `enabled = false`, or lost the tenant) is never deleted as a side effect: Sysdig deletes a list a macro names inside a value list, with its appends, and a deploy cannot read the tenant's rule conditions. A full run reports it, and the dry run and `--json` list it with its known `referrers`.

### Example

```text illustrative
sysdig_falco_retirable: the base list 'old_images' (id 5004) is kept on the tenant and in the state file until a run retires definitions (`opentide deploy --retire-definitions`)
```

### How to fix

Check the `referrers`, then run `opentide deploy --strategy RELEASE --all --retire-definitions` once a committed snapshot of the tenant is current.

## sysdig_falco_retire_skipped

A Falco base was not retired because a rule of the run failed on the tenant.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). `--retire-definitions` deletes a base only when no rule of the run on the tenant failed, was held back, or ended in `sysdig_deploy_partial`: a rule that fails may be the one that names it.

### Example

```text illustrative
sysdig_falco_retire_skipped: a rule failed, was held back, or ended partial on this tenant, so no Falco base is retired there
```

### How to fix

Fix the failed rule and deploy again.

## sysdig_falco_tenant

A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` names a tenant that is not one of its `[[tenants]]`.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the entry's `tenants`. An entry is defined on the tenants it names, and Sysdig only has the ones the workspace configures.

### Example

```text illustrative
sysdig_falco_tenant: the list 'ci_runners' names tenant 'sysdig-eu9', which is no Sysdig tenant of platforms/sysdig.toml
```

### How to fix

Name a tenant by the `name` of a `[[tenants]]` table of `platforms/sysdig.toml`, or add the tenant there.

## sysdig_falco_unverified

A Falco base to retire is on a tenant with no committed snapshot.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). `--retire-definitions` checks that no macro of the tenant names the base, which it reads from the tenant's committed snapshot (`opentide sync sysdig`). Without one deploy cannot check, and sends nothing.

### Example

```text illustrative
sysdig_falco_unverified: tenant sysdig-eu3 has no committed snapshot, so deploy cannot check that nothing names the base 'old_images'; run opentide sync sysdig and commit it
```

### How to fix

Run `opentide sync sysdig`, commit `.opentide/catalogs/sysdig/`, and deploy again.

## sysdig_list_in_value

A block list name appears in an exception value where Falco's expansion would not produce a value list.

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## sysdig_list_self_reference

A block list names itself as one of its items, so its own name stays in the expanded condition.

Severity: warning. Reported by the analysis engine on a Sysdig rule (`sysdig`): an item of one of the block's `lists` is that list's own name. `opentide lint` (its `queries` check) shows it; `opentide validate` does not fail on it, and since UC-2.6 an editor running `opentide lsp start` does not show it either: the editor publishes what `opentide validate` reports on the object, and the block's advisories are lint's. Falco loads the rule: it flattens a list with the lists defined before it only, and its `resolve_list` pass never re-scans the items it has just inserted, so the name is left in the text as a literal value. On Sysdig Secure that literal then resolves against any tenant list of the same name, or matches the bare string. A list naming a later block list is not this advisory: the later list's own pass expands it, as Falco does.

### Example

```yaml
configurations:
  sysdig:
    condition: spawned_process and proc.name in (shells)
    lists:
      - name: shells
        items: [bash, zsh, shells]   # deploys as proc.name in ( bash, zsh, shells )
```

### How to fix

Remove the item, or name the other list you meant. To extend a list with another, define that list before it in the block, or after it if you prefer: both expand.

```yaml
    lists:
      - name: more_shells
        items: [fish, ksh]
      - name: shells
        items: [bash, zsh, more_shells]   # deploys as proc.name in ( bash, zsh, fish, ksh )
```

## sysdig_policy_disabled

A policy a Sysdig rule joins is disabled on the tenant.

Severity: warning. Reported by `opentide deploy` on a `sysdig` block (its preflight, before the rule is written) and by `opentide doctor --live` (its `tenant_setup` check) for a policy the tenant setup names; an editor running `opentide lsp start` shows it from the tenants' snapshots (`opentide sync sysdig`). A policy whose `enabled` is `false` takes the rule, so deploy carries on and the rule joins it, but a disabled policy raises no event: the rule cannot alert there until the policy is enabled. A rule being disabled leaves its policies and is not warned. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

### Example

```text illustrative
sysdig_policy_disabled: policy 101 ('opentide runtime detections') is disabled on tenant sysdig-eu3: the rule joins it, but raises no event there until the policy is enabled
```

### How to fix

Enable the policy in Sysdig Secure (Policies > Runtime Policies), or name an enabled policy of the same type in the block's or the tenant's `policies`.

## sysdig_policy_id

An item of a Sysdig block's `policies` is not a Sysdig policy id, or an id is named twice.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`), at the item of `configurations.sysdig.policies`, and shown by an editor running `opentide lsp start`. A Sysdig policy id is an integer of at least 1; a policy name, a quoted number (`'101'`), a boolean, a fraction, zero or a negative number is none, and an id named twice joins the rule to the policy once.

### Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies: [101, 101, 0, opentide managed detections]
```

### How to fix

Name each policy once, by its Sysdig id: `policies: [101]`. The Sysdig Secure console and API show each policy's id.

## sysdig_policy_managed

A runtime policy a Sysdig rule should join is managed by Sysdig.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before any write for the rule, and by `opentide doctor --live` (its `tenant_setup` check); an editor running `opentide lsp start` shows it at a rule's `configurations.sysdig.policies` item, from the tenants' snapshots (`opentide sync sysdig`). A policy whose `isDefault` is `true` or whose `templateId` is not 0 is one of Sysdig's own (the "Sysdig Runtime Threat Detection" family): it takes no custom rule, and writing it may detach it from Sysdig's updates. Deploy never writes one. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

### Example

```text illustrative
sysdig_policy_managed: preflight on tenant sysdig-eu3: policy 10018804 ('Sysdig Runtime Threat Detection') is Sysdig-managed (isDefault, or a templateId other than 0), and takes no custom rule; nothing was written. Name a policy of the tenant that has the type the rule's source joins and that Sysdig does not manage, in the block's or the tenant's policies
```

### How to fix

Create a custom runtime policy of the right type in Sysdig Secure (or use one you made), and name its id in the block's or the tenant's `policies`.

## sysdig_policy_missing

A runtime policy a Sysdig rule should join is not on the tenant.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before any write for the rule, and by `opentide doctor --live` (its `tenant_setup` check) for a policy the tenant setup names. Deploy lists the tenant's runtime policies once per run (`GET /api/v2/policies`) and looks each desired policy up by its id: the block's `policies`, else the tenant setup's. A policy that is not there fails the rule before anything is written, so no rule is created that joins no policy. A policy deleted between the listing and the write (`GET /api/v2/policies/{id}` answers `404`) is reported the same way. An editor running `opentide lsp start` reports it as a warning, from the tenants' snapshots (`opentide sync sysdig`), which may predate the policy: at a rule's `configurations.sysdig.policies` item, naming the tenants whose snapshot lacks the id, and at a `[tenants.setup.policies]` entry's `id` in `sysdig.toml`.

### Example

```text illustrative
sysdig_policy_missing: preflight on tenant sysdig-eu3: policy 101 is not on the tenant; nothing was written. Name a policy of the tenant that has the type the rule's source joins and that Sysdig does not manage, in the block's or the tenant's policies
```

### How to fix

Find the policy's id in Sysdig Secure (Policies > Runtime Policies; the id is in the policy's URL) or with `opentide sync sysdig`, then correct the block's `policies` or the tenant setup's. If the policy was deleted, create it again in Sysdig Secure first.

## sysdig_policy_renamed

A runtime policy has another name on the tenant than its label in the tenant setup.

Severity: warning. Reported by `opentide deploy`, once a tenant run, for a rule that joins the tenant setup's listed policies (its block names none), when the run read the tenant's policies; and by `opentide doctor --live` (its `tenant_setup` check) on a `sysdig` tenant (sysdig-1.1, Tenant setup). A tenant setup names each policy by its `id`; the `name` beside it is only a label for readers of the file (its `description` is never compared). Deploy addresses the policy by id, so a rename in the Sysdig Secure console changes nothing it does; the warning only says the label is out of date, or was written wrong. An editor running `opentide lsp start` shows it too, at the entry's `name` in `sysdig.toml`, from the tenant's snapshot (`opentide sync sysdig`).

### Example

```toml
[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"   # Sysdig now calls 101 "Runtime detections"
```

### How to fix

Change the label in the tenant setup to the policy's name on the tenant, or leave it: nothing depends on it. Check that `101` is still the policy you meant: Sysdig Secure shows each policy's id in its URL.

## sysdig_policy_required

A new Sysdig rule joins no runtime policy.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`) whose `configurations.sysdig.policies` is an empty list, and shown by an editor running `opentide lsp start`. A rule whose block names no `policies` joins the policies the tenant lists in `[[tenants.setup.policies]]` whose type is the one its source joins (`falco` for `syscall`, any other source its own name), the type being the tenant's own. `opentide deploy` reports it before any write for the rule when the tenant's policy listing has no listed policy of that type, `opentide deploy --dry-run` and `opentide doctor --live` likewise (the dry run from the tenant's snapshot, `opentide sync sysdig`). `opentide validate`'s compile check, `opentide lint` and an editor running `opentide lsp start` report it only when a snapshot gives the tenant's policy types, apart from the certain case of a tenant that lists no policy at all, which `validate` reports without one. A rule to disable (status `DISABLEMENT`) is exempt. Sysdig runs only the rules a policy holds, so a rule in no policy never alerts. A block's `policies` replaces the tenant's, so an empty list does not mean "the tenant's": leave `policies` out to take them. A tuning (`append_to_rule`) joins no policy and is exempt. `opentide deploy` neither creates such a rule nor takes it out of the policies it is in.

### Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies: []
```

### How to fix

Name at least one Sysdig policy id (`policies: [101]`), or leave `policies` out so the rule joins the tenant's policies, and list in each tenant a policy of the source's type:

```toml
[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"
```

## sysdig_policy_type_mismatch

A runtime policy a Sysdig rule should join has a type that does not run the rule's source.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before any write for the rule, and by `opentide doctor --live` (its `tenant_setup` check). A Sysdig policy runs only rules of the sources its type holds: a `syscall` rule joins a `falco` policy, an `awscloudtrail` rule an `awscloudtrail` policy, and every other source the policy type of its own name (the source registry of sysdig-1.1). `awscloudtrail_stateful` and `malware` policies hold no Falco rule at all. Sysdig itself refuses such a join with `400 refers to a rule that does not exist`, which deploy reports under this code too: that message also means the rule was deleted meanwhile. An editor running `opentide lsp start` reports it from the tenants' snapshots (`opentide sync sysdig`): at a rule's `configurations.sysdig.policies` item whose policy's type does not fit the block's `source`.

### Example

```text illustrative
sysdig_policy_type_mismatch: preflight on tenant sysdig-eu3: policy 102 ('opentide AWS detections') is a 'awscloudtrail' policy, and a 'syscall' rule joins a 'falco' policy; nothing was written. Name a policy of the tenant that has the type the rule's source joins and that Sysdig does not manage, in the block's or the tenant's policies
```

### How to fix

Name a policy of the type the block's `source` joins, or correct the `source`. It concerns a block's own `policies` only: a policy the tenant setup lists is joined only by the rules whose source has its type, and a rule of another type simply does not join it.

## sysdig_policy_unrecorded

A runtime policy holds the Sysdig rule, but deployment state does not record it and the block does not name it: deploy leaves it alone.

Severity: warning. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Reconcile). Deployment state records, per rule and tenant, the policies deploy put the rule in. Every deploy joins each policy the block (or the tenant) wants, leaves each recorded policy no longer wanted, and records the wanted ones. A policy that holds the rule and is in neither set was joined by hand in the Sysdig Secure console: deploy never takes a rule out of a policy it did not put it in, so the rule keeps running there. For a disabled rule (a `DISABLEMENT` status), the warning says the rule is still active in those policies. The warning names each policy by id and name. A delete or a prune does not report it: it takes the rule out of every policy that holds it. A replacement (a renamed rule, which Sysdig cannot rename) takes the old rule out of every policy that holds it so that it can delete it, and adds the new rule only to the wanted policies: it reports each such policy, whose membership is not carried to the new name.

### Example

```text illustrative
sysdig_policy_unrecorded: the rule is also in policies deployment state does not record, which deploy leaves alone: 10150201 ('Legacy runtime policy')
```

### How to fix

If the rule belongs in that policy, add its id to the block's `policies` (or the tenant's): the next deploy records it, and a later change of `policies` that drops it takes the rule out. If it does not, remove the rule from the policy in the Sysdig Secure console.

## sysdig_policy_write_conflict

A runtime policy changed on the tenant while deploy added the rule to it or took it out, and the retry did not land either.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.0`). Sysdig applies a policy update that names a version older than the policy's (a lost update), so deploy reads each policy by id just before it writes it, with the version it read, and reads it back after. When the read-back lacks the rule's join or leave, or Sysdig answers `409`, deploy reads, writes and reads back once more, then fails the rule. The read-back confirms only deploy's own edit: an edit someone else made between deploy's read and its write can still be lost, and the short gap between the two is what keeps that unlikely. A rule created before the failure keeps its id in deployment state.

### Example

```text illustrative
sysdig_policy_write_conflict: update policy 'opentide managed detections': adding rule 'Shell in container' did not hold after a retry (the policy read back without it): the policy is being changed on the tenant meanwhile; deploy again
```

### How to fix

Something else is editing the policy at the same time: someone in the Sysdig Secure console, Terraform, or another deploy. Wait for it to finish, then deploy again; the next deploy joins or leaves the policy where this one did not.

## sysdig_priority

`priority` is not one of Falco's eight priorities (or `INFO`), compared case-insensitively.

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## sysdig_rate_limited

Sysdig's rate limit held after the waits a deploy allows.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.0`). Sysdig answers `429` when a token has spent its requests for the window (the `X-Ratelimit-*` headers). A rate-limited request was not executed, so it is sent again whatever its method, a create or a policy update included, after the seconds its `Retry-After` gives, else until its `X-RateLimit-Reset`, else after 5 seconds, at most three times and never more than 120 seconds at once. The rule fails; the next rule is tried.

### Example

```text illustrative
sysdig_rate_limited: create rule: still rate limited after 3 retries: Too many requests, retry in 5 seconds
```

### How to fix

Deploy again later, or deploy fewer rules in one run. Other clients that share the token (Terraform, scripts) spend the same limit.

## sysdig_request_failed

A Sysdig request failed for a reason no other Sysdig code names.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Failure handling): an answer to a rule's or a policy's request that is not a success and none of the answers with a code of their own (`400` on a rule write is `sysdig_rule_invalid`, a `5xx` on a create `sysdig_create_unconfirmed`, `401` and `403` `sysdig_tenant_unauthorized`), such as a `500` to a read, or an answer without what deploy needs (no rule id). A read or a delete a gateway answered (`502`, `503`, `504`) is sent again first; a create and an update are sent once.

### Example

```text illustrative
sysdig_request_failed: read policy 'opentide runtime detections': HTTP 500: internal error
```

### How to fix

Read Sysdig's message, then deploy again.

## sysdig_rule_adopted

A Sysdig rule with no recorded id was found on the tenant by its `opentide_uuid` tag, and adopted: its id is recorded.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`), in every run, when deployment state (and, in a pull or merge request run, the inflight id record) holds no id for the rule on the tenant. Before creating anything, deploy looks the rule up with `GET /api/secure/rules/groups?name=<name>` (the call the name check sends; one a tenant and name per run). A rule of that name is the rule's when its `tags` hold `opentide_uuid:<uuid>` as a whole tag, in exact case, it is not Sysdig's own (`origin`), it is not a tuning (`details.append`), and no other rule's binding names its id. Exactly one rule qualified, so deploy took it as the rule's: it was read, updated when it differed (or disabled, or deleted, as the strategy says), joined to its policies, and its id and name recorded as a create's. A staging run of a pull request whose recorded id was lost therefore updates the rule it created before instead of failing `sysdig_rule_name_taken`. A recorded rule gone from the tenant is looked up the same way before it is created again. So is the new name of a renamed rule, before the replacement creates it: a pull or merge request run that cannot persist state leaves the rule it created unrecorded, so a rerun, and the production run after the merge, take that rule as the new one instead of creating another or failing `sysdig_rule_name_taken`. A tuning is never adopted.

### Example

```text illustrative
sysdig_rule_adopted rule_id=20482
```

### How to fix

Nothing to fix. If the rule found is not this rule's (someone copied the tag onto another rule), remove the tag `opentide_uuid:<uuid>` from it in Sysdig Secure, forget its id in `.opentide/states/deployment/<uuid>.json`, and deploy again.

## sysdig_rule_duplicated

More than one rule on the Sysdig tenant carries a rule's `opentide_uuid` tag: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) for a rule with no recorded id on the tenant (or a recorded rule gone from it, or a renamed rule under its new name): the lookup by name (`GET /api/secure/rules/groups?name=<name>`) found several custom rules of that name, none a tuning, that hold the tag `opentide_uuid:<uuid>`. Sysdig keeps custom rule names unique, so this is a tenant where it did not, or two rules that carry one marker. Deploy records none of them, sends nothing, and the error's `ids` field lists them.

### Example

```text illustrative
sysdig_rule_duplicated: 2 Sysdig rules on this tenant carry the opentide marker of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11: 20482, 20511. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

### How to fix

In Sysdig Secure, delete every rule the message names but one (take it out of its policies first) and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.

## sysdig_rule_in_use

Sysdig refused to delete a rule because a runtime policy still holds it.

Severity: error. Reported by `opentide deploy` on a `sysdig` block with a `DELETION` status, by `opentide deploy --prune` for a rule whose file is gone, and as the `cause` of [`sysdig_deploy_partial`](#sysdig_deploy_partial) when a replacement retires a renamed rule's old one (sysdig-1.1, Delete and prune, Replacement). Sysdig refuses to delete a rule a policy holds (`400`, `still being used by policies`), so before the delete, deploy takes the rule out of every policy whose rule names hold it, recorded in deployment state or not, from the policy listing it read at the start of the tenant's run. A policy that joined the rule after that listing (someone in the console, Terraform, another deploy) still holds it, and the delete is refused. The rule stays on the tenant and its id stays in deployment state; in a replacement, the old rule stays pending (`replaces`), and the next deploy retires it again.

### Example

```text illustrative
sysdig_rule_in_use: delete rule 10188564: a policy still holds the rule (HTTP 400: Rule is still being used by policies: Runtime policy): it joined the rule after the policies were read; deploy again
```

### How to fix

Deploy again: the next run lists the policies afresh and takes the rule out of the one that joined it. If it keeps failing, something keeps adding the rule to a policy; stop it first.

## sysdig_rule_invalid

Sysdig's server-side validation refused the rule.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Failure handling) when a create or an update answers `400`. Sysdig compiles a custom rule with the engine of its source before it takes it: the Linux agent's Falco for `syscall`, the Windows agent for `windows`, falcocloud for the agentless sources. The message is Sysdig's, as given. Nothing is recorded for a refused create; a refused update leaves the rule as it was.

### Example

```text illustrative
sysdig_rule_invalid: create rule: Sysdig refused the rule (HTTP 400): Error parsing condition: unexpected token at position 12
```

### How to fix

Read Sysdig's message and fix the block's condition, exceptions, macros or lists; `opentide validate` checks most of what Sysdig does offline. A field or syntax newer than the agent the tenant runs is refused here even when Falco upstream takes it.

## sysdig_rule_lookup_failed

Looking up a Sysdig rule by its name and `opentide_uuid` tag failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) for a rule with no recorded id on the tenant, a recorded rule gone from it, or a renamed rule before its new name is created. Deploy looks the rule up before it creates it (`sysdig_rule_adopted`), with `GET /api/secure/rules/groups?name=<name>`. The request was refused (a non-2xx answer other than a refused token), or its answer is not a list of objects that each have an `id` and a `tags` list. Deploy never reads a failed lookup as "no rule holds the tag": a create then could make a second copy of a rule an earlier run made. The rule fails and nothing is written.

Every retire sends the same lookup before a rule that is not a tuning leaves its policies (sysdig-1.25, Retire one rule): a delete (`DELETION`, `--prune`), the old rule of a replacement, and `opentide deploy retire-staging`'s staging copies. A retire needs no `tags`: the lookup fails when it is refused, or its answer is not a list of objects that each have an `id`, or a rule's `name` is not text. A lookup that lists no rule with the retired id finds the rule already gone, and counts it as retired, only when no read found the rule (the old rule of a pending replacement, which is not read). After a read that found it (a delete, a `--prune`, `retire-staging`), the read and the lookup disagree: that fails with this code, its message saying the lookup does not list the rule. On a failure the rule is not taken out of its policies or deleted, and its id stays in deployment state. On a replacement the old rule stays pending (`replaces`), and the run reports `sysdig_deploy_partial` with this code as its cause, since the new rule was already created; while it is pending, the new rule gets no later update until the lookup answers and the old name is the old rule's alone. In `retire-staging` the entry fails with `staging_retire_failed`, and the record keeps the entry for the next run.

The same code is reported when Sysdig answers that the recorded rule does not exist, yet still lists it, under its name or the one it was deployed under. A tuning is checked too. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete, the same answer is `sysdig_request_failed`, and the id is kept too.

### Example

```text illustrative
sysdig_rule_lookup_failed: the lookup of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11 by its opentide marker failed, so nothing was written: look up rule name 'Terminal shell in container': HTTP 500: boom
```

### How to fix

Read the lookup's error at the end of the message. A rate limit passes: deploy again. Check that the token's role can read rules. Once the lookup answers, deploy again.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.

## sysdig_rule_name_taken

Another rule on the Sysdig tenant already has the name of the rule deploy would create.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before a create, a recreate, or the create of a replacement. Sysdig keeps rule names unique (a create of a taken name fails), and has no dry run, so deploy asks first: `GET /api/secure/rules/groups?name=<name>`, matched as written. A tuning (`append_to_rule`) shares its base rule's name, which is no clash, and the rule bound in deployment state does not count; a rule that carries the rule's own `opentide_uuid` tag is adopted (`sysdig_rule_adopted`) rather than refused, the new name of a renamed rule included. A rule the same run created holds its name against every other rule. A tuning with no binding is refused when a custom tuning of its name exists that no deployment state binds, since a tuning carries no tag and by name alone deploy cannot tell its own earlier tuning from a hand-made one; the message names their ids. Sysdig's own rules count: a custom rule cannot take the name of one of them.

Every retire makes the same check before a rule that is not a tuning leaves the policies that hold its name (sysdig-1.25, Retire one rule): a delete (`DELETION`, `--prune`), the old rule of a replacement, and `opentide deploy retire-staging`'s staging copies. Policies hold rules by name, so another rule of the name, custom or Sysdig's own and not a tuning, would leave them too. When the lookup still lists the rule's id beside such a rule, the rule fails, its message naming the other ids: it is not taken out of its policies or deleted, and its id stays in deployment state. On a replacement the old rule stays pending (`replaces`), and the run reports `sysdig_deploy_partial` with this code as its cause, since the new rule was already created; while it is pending, the new rule gets no later update until the old name is the old rule's alone. In `retire-staging` the entry fails with `staging_retire_failed`, and the record keeps the entry. A lookup that lists no rule with the id, for the old rule of a pending replacement (which is not read), finds that rule already gone, whoever else holds the name: it counts as retired, with no policy left and no `DELETE` sent. After a read that found the rule, such a lookup fails with `sysdig_rule_lookup_failed` instead.

### Example

```text illustrative
sysdig_rule_name_taken: preflight on tenant sysdig-eu3: the rule name 'Terminal shell in container' is taken by rule 10187330 (Sysdig's own); nothing was written. Rename the block's rule, or, if that rule is this one, record its id in deployment state
```

### How to fix

Give the block's rule another `name`. If the rule that holds it is this one (created by an earlier deploy whose answer never came, `sysdig_create_unconfirmed`, or made in the console), record its id in the rule's deployment state instead, so deploy updates it. To change a Sysdig rule, tune it with `append_to_rule`.

For a retire, delete or rename the other rule in Sysdig when it is custom, then deploy again. A rule of Sysdig's own cannot be deleted or renamed. Take the name out of the policies that hold it, delete the rule being retired in Sysdig, then add the name back to those policies, so that Sysdig's rule of that name stays in them; the next deploy reads the rule gone.

## sysdig_rule_shape

A Sysdig block is a new rule with a non-blank `condition`, or a tuning (`append_to_rule`) that appends a condition, exceptions, or both.

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## sysdig_rule_write_dropped

Sysdig answered a rule update without applying it.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.0`). Deploy reads the rule and sends the update with the version it read. Sysdig answers `200` to an update whose version is no longer the rule's and keeps the rule as it was, so deploy checks the answer: it must carry a higher version and the rule sent, compared as sysdig-1.1 normalises it: text with trailing white space ignored, `tags` as a set, a missing `source` as `syscall`, `priority` without case, exceptions with Falco's defaults, and Sysdig's own additions left out. An answer without them, or a `409`, fails the rule rather than report it updated. Sysdig also keeps a rule's name on update, so a renamed rule is never updated: deploy replaces it ([`sysdig_deploy_partial`](#sysdig_deploy_partial)).

### Example

```text illustrative
sysdig_rule_write_dropped: update rule 10188574: the tenant answered HTTP 200 without the update (its details.output is not the one sent): the rule changed on the tenant since it was read; deploy again
```

### How to fix

Deploy again: the next deploy reads the rule's current version. If it keeps failing, something else changes the rule between the read and the write (the console, Terraform, another deploy); stop it first.

## sysdig_snapshot_drift

A Sysdig tenant's snapshot in the workspace differs from the tenant.

Severity: error. Reported by `opentide sync sysdig --check` (exit `1`) when a tenant's snapshot under `.opentide/catalogs/sysdig/<tenant>/` is missing, or would change if synced: a policy, rule, macro or list changed on the tenant, or `meta.json` names another tenant or URL. `--check` writes nothing. Each drifted row of the `--json` document's `tenants` lists the files that would change in `changed`. Line endings alone (a checkout with `core.autocrlf`) are no difference.

### Example

```text illustrative
The Sysdig snapshot of prod differs from the tenant: run opentide sync sysdig
```

### How to fix

Run `opentide sync sysdig --tenant <tenant>`, review what changed on the tenant with `git diff .opentide/catalogs/sysdig/`, and commit the snapshot. In CI, run `--check` to know when the committed snapshot is out of date.

## sysdig_source

Retired in opentide 1.3.0; `sysdig_source_unknown`, at the block's `source`, with the source to write (sysdig-1.1).

Severity: error, while it was reported. The Sysdig block's `source` was not an event source name (`[a-z][a-z0-9_]*`).

Until opentide 1.3.0, `opentide validate` named it in the Sysdig block's `schema_validation` finding (`SysdigConfig validation failed with code(s): ...`). sysdig-1.1 names the sources Sysdig runs, so any other value, malformed or not, is `sysdig_source_unknown` at `configurations.sysdig.source`, with the closest source suggested (`K8s-Audit`: `k8s_audit`). No command reports `sysdig_source` now.

### Example

```bash
opentide explain sysdig_source_unknown
```

### How to fix

Nothing to fix: no command reports this code any more. A suppression list or SARIF baseline that names it can drop it.

## sysdig_source_managed_only

The Sysdig block's `source` is one only Sysdig-managed policies hold.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`), at `configurations.sysdig.source`, and shown by an editor running `opentide lsp start`. Sysdig's `observation` rules (`obs.occurs`, `obs.link`) belong to the policies Sysdig maintains; Sysdig refuses to create or change a custom rule of that source (`400 Rules with a source=observation can not be created in or modified by individual updates`), so the deploy would fail.

### Example

```yaml
configurations:
  sysdig:
    source: observation
    condition: obs.occurs["..."]
```

### How to fix

Write the rule against a source a custom rule may name, usually `syscall` (its process, file and network fields), and leave Sysdig's managed `observation` rules to Sysdig.

## sysdig_source_unknown

The Sysdig block's `source` is not an event source Sysdig runs.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`), at `configurations.sysdig.source`, and shown by an editor running `opentide lsp start`. Sysdig runs these sources: `syscall` (the default), `awscloudtrail`, `azure_platformlogs`, `azure_entra`, `gcp_auditlog`, `k8s_audit`, `okta`, `github`, `guardduty` and `windows`. The commonest case is `aws_cloudtrail`, the upstream Falco plugin's name: Sysdig accepts a rule of that source with `200`, but never validates nor runs it, hides it from its rule summaries, and refuses to join it to an `awscloudtrail` policy, so the deploy that follows fails too. A malformed name (`K8s-Audit`) is the same finding: since sysdig-1.1 it replaces `sysdig_source`, which only checked the name's shape. When the name is that alias or a near miss of a source, the finding suggests the source; `opentide validate --fix` applies a suggestion that spells the same name in another case or with other separators (`aws_cloudtrail` to `awscloudtrail`, `AzureEntra` to `azure_entra`); one with a digit in it (`K8s-Audit` to `k8s_audit`), or a near miss with other letters (`gcp_auditlogs`), is offered as a fix to review, not applied.

### Example

```yaml
configurations:
  sysdig:
    source: aws_cloudtrail   # the upstream plugin's name; Sysdig never runs it
    condition: ct.name = "DeleteTrail"
```

### How to fix

Write the source as Sysdig names it, or run `opentide validate --fix`:

```yaml
configurations:
  sysdig:
    source: awscloudtrail
    condition: ct.name = "DeleteTrail"
```

## sysdig_sync_failed

A Sysdig tenant's snapshot could not be read from the tenant, or written into the workspace.

Severity: error. Reported by `opentide sync sysdig` (exit `1`) when a tenant refuses the API token, cannot be reached, stays rate limited (30 resends of one request, or ten minutes of waits in all), answers a request with an error or with something that is not Sysdig's listing, or when its snapshot's folder cannot be written. The tenant's name must also name a folder on every system. The tenant's snapshot under `.opentide/catalogs/sysdig/<tenant>/` is left as it was: nothing of a partial read is written. The other tenants of the run are still synced. Each failed row of the `--json` document's `tenants` has the reason in `error`.

### Example

```text illustrative
Sysdig sync failed on prod: GET /api/secure/falco/lists/groups?name=shells: HTTP 500: down
```

### How to fix

Read the row's `error`. For a refused token, check `api_token` in `.opentide/configurations/platforms/sysdig.toml` and the variable it names; it needs read access to policies, rules, macros and lists. For a rate limit, sync later, or when other clients that share the token (Terraform, scripts) are idle. For a tenant name such as `../x`, `CON` or `prod.`, rename the tenant. Then run `opentide sync sysdig --tenant <tenant>` again.

## sysdig_tenant_policies

A Sysdig tenant's `policies` is not a flat list of `{ id, name, description }` tables.

Severity: error. Reported by `opentide validate` (its `configuration` check) on `.opentide/configurations/platforms/sysdig.toml`, at the value it concerns. A tenant lists the runtime policies a custom rule may join, one `[[tenants.setup.policies]]` table each (an inline array is read the same): an integer `id` of at least 1, distinct within the tenant, and optional string `name` and `description`, labels for readers of the file. The policy's type is the tenant's, not the file's: a rule whose block names no `policies` joins the listed policies whose type is the one its source joins. The table keyed by policy type of earlier releases (`falco = [{ id = 101 }]`), a list of policy names (the sysdig-1.0 form) and any other key of a policy are this error too.

### Example

```toml
[[tenants.setup.policies]]
id = 101
[[tenants.setup.policies]]
id = 101                                  # an id twice
[[tenants.setup.policies]]
name = "no id"                            # id is required
```

```toml
[tenants.setup.policies]                  # keyed by policy type: replaced by the list
falco = [{ id = 101 }]
```

### How to fix

List each policy once, without its type:

```toml
[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"
description = "Custom syscall detections"

[[tenants.setup.policies]]
id = 102
name = "opentide AWS detections"
```

## sysdig_tenant_unauthorized

A Sysdig tenant refused the API token.

Severity: error. Reported by `opentide deploy` on a `sysdig` tenant (sysdig-1.1, Failure handling). Sysdig answered `401` (a token it does not accept) or `403` (a role without rule or policy rights); no further rule on the tenant deploys. The token is sent as `Authorization: Bearer <api_token>`. `opentide doctor --live` reports the same refusal as `authentication_failed`, as for every platform.

### Example

```text illustrative
sysdig_tenant_unauthorized: Tenant sysdig-eu3 refused the API token: HTTP 403: Forbidden: missing permission secure.rules.read
```

### How to fix

Set the token's environment variable (`api_token = "$SYSDIG_SECURE_API_TOKEN"`) to a Sysdig Secure API token whose role can read and write custom rules and edit runtime policies (Advanced User or Admin on the team that owns the policies), and check that `url` is the region of the account.

## sysdig_tenant_unreachable

A Sysdig tenant could not be reached.

Severity: error. Reported by `opentide deploy` on a `sysdig` tenant (sysdig-1.1, Failure handling): DNS, TLS, the connection or a timeout failed, so no further rule on the tenant deploys. A create whose answer timed out is `sysdig_create_unconfirmed` instead, since Sysdig may have taken it.

### Example

```text illustrative
sysdig_tenant_unreachable: sysdig tenant 'sysdig-eu3' could not be reached at https://app.eu3.sysdig.com: dns error
```

### How to fix

Check the tenant setup's `url` (the account's region: `https://app.eu3.sysdig.com`, `https://secure.sysdig.com`, ...), the network and the proxy (`--proxy`, `HTTPS_PROXY`), and `ssl` with the CA bundle for an on-premises URL; then deploy again.

## sysdig_tuning_keys

A tuning (`append_to_rule`) inherits `output`, `priority`, `policies`, `source`, and `name` from the rule it tunes, so it must not set them.

Named by `opentide validate`: the Sysdig block's model check reports a `schema_validation` finding on the object whose message lists the codes it broke (`SysdigConfig validation failed with code(s): ...`), and an editor running `opentide lsp start` shows that finding. The analysis engine reported it a second time until UC-2.6; `opentide validate` is the one authority for the block's constraints.

### Example

```bash
opentide validate
```

### How to fix

Change the file where the frame points, then run `opentide validate` again.

## technique_not_enterprise

The ATT&CK technique is not in the Enterprise matrix that Elastic maps.

Reported by the analysis engine on an Elastic rule block (elastic-1.0): `opentide lint` (its `queries` check) shows it, and `opentide validate query --platform elastic --live` checks the same settings. Since UC-2.6 an editor running `opentide lsp start` does not: it publishes what `opentide validate` reports on the object, and the block's advisories are lint's.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the block's setting the frame points at, then run `opentide lint --check queries` again.

## template_missing

`opentide new` found no generated template or schema for the object type it was asked for.

Exit 1, as `failure.code`. `new` runs the generation it needs first when the workspace has no template; this code means that run wrote none for the family either.

### Example

```bash
opentide new threat --name "Credential Dumping"
```

### How to fix

Run `opentide generate templates schemas` and read its output for the failing phase, then run `opentide new` again. `opentide doctor` reports a missing template as `templates_fresh`.

## templates_fresh

Every template this opentide version generates exists and matches what it would write.

Reported by `opentide doctor`. Warns when a template is missing or differs, usually after an upgrade. The comparison renders the `metadata` keys `lint.toml` requires (`[metadata].required`) as live keys, as `opentide generate templates` does. It also warns, naming the key, when `lint.toml` parses but holds a value opentide rejects: the templates cannot be compared until it is fixed.

### Example

```text illustrative
! 2 template(s) differ from what this version generates: rule, threat · templates_fresh
  → opentide generate templates
```

### How to fix

Run `opentide generate templates`. When the warning names a `lint.toml` key, fix that key first: `generate` fails on the same file, so regenerating does not clear it. A `lint.toml` that is not valid TOML is reported by the `configuration` check instead, and this check is skipped.

## tenant_duplicate_name

Two `[[tenants]]` of one platform file have the same `name`.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the second table's `name`. Every command that reads the platform files refuses the configuration with this code before it sends a request, also when the platform is disabled: a name is how a run, a rule's `tenants` list and deployment state pick a tenant, so it must name one.

Names are compared exactly, white space at either end aside (see [`tenant_name_padded`](#tenant_name_padded)). One name on two platforms is two tenants.

### Example

```toml
[[tenants]]
name = "lab"
[tenants.setup]
url = "$SPLUNK_EU_URL"

[[tenants]]
name = "lab"
[tenants.setup]
url = "$SPLUNK_US_URL"
```

### How to fix

Give each tenant its own `name`, and name the renamed one wherever it is meant: rules' `tenants` lists and `[[modifiers]]` conditions.

## tenant_name_padded

A tenant `name` has white space at the start or the end.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the table's `name`. Every command that reads the platform files refuses the configuration with this code before it sends a request, also when the platform is disabled: deployment state is kept under the name without that white space, while a tenant is looked up by the name as written.

### Example

```toml
[[tenants]]
name = "lab "
```

### How to fix

Remove the white space, here and wherever the tenant is named: rules' `tenants` lists and `[[modifiers]]` conditions. What opentide recorded of the tenant is already under the name without it.

## tenant_unreachable

A tenant did not answer, so nothing was checked on it.

Exit 1, as `failure.code` of `validate query --live`, after three queries in a row get no answer or when the tenant answers none. `tenant` and `host` name it, `advice` says what to check, and `rejected` lists the queries refused as invalid before it. `doctor` and the SDKs use the same code for the same failure.

`opentide deploy` reports it as `failure.code` when no rule failed and every tenant that failed could not be reached (a refused or dropped connection, an unknown host, a proxy, a certificate it does not trust): `tenant` names the first tenant, `unreachable_tenants` names them all when there are several, and `failures` holds each tenant's own entry. A tenant that answered too slowly (a timeout, a gateway's error) is not one that could not be reached; a tenant that failed another way too (one that refused the credential, an unset variable) makes the run `command_failed`; a rule that failed is `issues_found` ([a real run](./deploy-results.md#a-real-run)). Earlier releases reported it as `command_failed`.

### Example

```bash
opentide validate query --live --platform splunk
```

### How to fix

Check the tenant's URL in `.opentide/configurations/platforms/<platform>.toml` and the network path to its host; behind a proxy, pass `opentide --proxy`. If the tenant is up and only slow, raise `--check-timeout` or `OPENTIDE_QUERY_CHECK_TIMEOUT`.

## threshold_lookback

A threshold rule's lookback exceeds its interval, so windows overlap and alerts repeat.

Reported by the analysis engine on an Elastic rule block (elastic-1.0): `opentide lint` (its `queries` check) shows it, and `opentide validate query --platform elastic --live` checks the same settings. Since UC-2.6 an editor running `opentide lsp start` does not: it publishes what `opentide validate` reports on the object, and the block's advisories are lint's.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the block's setting the frame points at, then run `opentide lint --check queries` again.

## unknown_connector

`sharing.toml` has a top-level array that names a sharing connector opentide does not have; it was skipped.

Severity: warning. Reported by `opentide validate --check sharing-config` and `opentide share`. The exported `sharing.toml` schema accepts the array, so an editor does not flag it as an error.

### Example

```toml
[[opencti]]
name = "cti"
```

### How to fix

Remove the block. The only sharing connector is `[[misp]]`.

## unknown_key

A configuration file has a key opentide does not read, usually a misspelling.

Severity: error. Reported by `opentide validate` (check `configuration`) for the files under `.opentide/configurations/`, by every command that reads the file, and by `opentide validate --check sharing-config` and `opentide share` for `sharing.toml`. The message names the file and the key, never its value.

### Example

```toml
# deployment.toml
[promotion]
enabeld = false        # the key is enabled
```

### How to fix

Remove the key or correct its spelling. The keys each configuration file accepts are in [Configuration](../usage/configuration.md); `opentide setup platforms` writes a template that shows the keys of the platform files, and an editor on `opentide lsp start` offers each file's keys as you type.

## url_invalid

A `sharing.toml` block's `url` is not an http(s) URL.

Severity: error. Reported by `opentide validate --check sharing-config` and `opentide share`.

### Example

```toml
url = "misp.example.org"
```

### How to fix

Write the full URL, scheme included: `https://misp.example.org`.

## usage_error

The command line cannot be used as written, for a reason no other usage code covers.

Exit 2, as `failure.code`. For example, options that cannot be combined.

### Example

```bash
opentide generate docs --changed --rules
```

### How to fix

Read the message, then run `opentide <command> --help` for the options and how they combine.

## usage_invalid_choice

An option or argument has a value outside the ones it accepts.

Exit 2, as `failure.code`. Raised for `--platform`, `--type`, `--target`, `--strategy`, an `info` section, an `info vocab` name and a `generate` phase. `failure.suggestion` names the closest valid value.

### Example

```bash
opentide validate --type rulez
```

### How to fix

Use one of the values the message lists.

## usage_invalid_value

An option has a value that cannot be used, although it is spelled correctly.

Exit 2, as `failure.code`. The message says why, for example a removed option such as `--plan`.

### Example

```bash exit=2
opentide deploy --plan plan.json
```

### How to fix

Do what the message says: drop the option, or pass the replacement it names.

## usage_missing_option

A required option or argument is missing.

Exit 2, as `failure.code`. `failure.argument` names it (`--platform`, `--strategy`, `--technique`).

### Example

```bash
opentide info coverage
```

### How to fix

Add the option the message names. `opentide <command> --help` shows what it takes.

## usage_needs_input

The command would ask a question, but nobody can answer it.

Exit 2, as `failure.code`. Raised under `--json`, without a terminal, or when a coding agent runs the command.

### Example

```bash
opentide --json setup
```

### How to fix

Pass the flags the message names, which answer the prompt, or run the command in a terminal.

## usage_tui_needs_tty

`opentide tui` ran where it cannot draw: it needs a person at a terminal.

Exit 2, as `failure.code`. Raised under `--json`, in a pipe, in CI, under a coding agent, and at a terminal whose settings select `plain` output (`NO_COLOR`, `--no-color`, `TERM=dumb`); the error names the setting.

### Example

```bash
opentide --json tui
```

### How to fix

Run `opentide tui` in an interactive terminal. When a `plain` setting such as `NO_COLOR` refused it, set `OPENTIDE_OUTPUT=human` to open it anyway. For a script, run the commands the UI runs (`opentide validate`, `opentide generate`, `opentide deploy --dry-run`) directly, with `--json`.

## usage_unknown_command

The command line names a command that does not exist.

Exit 2, as `failure.code`. `failure.suggestion` names the closest command.

### Example

```bash exit=2
opentide valdiate
```

### How to fix

Run the command named by the tip (`a similar subcommand exists`) or by `failure.suggestion`, or `opentide --help` for the list. In an agent, `opentide commands --json` prints the whole command tree.

## usage_unknown_option

The command line passes an option the command does not take.

Exit 2, as `failure.code`. `failure.argument` is the option; `failure.suggestion` the closest one.

### Example

```bash exit=2
opentide validate --strictt
```

### How to fix

Fix the spelling, or run `opentide <command> --help` to see the options the command takes.

## usage_watch_needs_tty

`validate --watch` ran where nobody can watch it.

Exit 2, as `failure.code`. Raised under `--json`, when a coding agent runs the command, or with `OPENTIDE_OUTPUT=agent`: the watch redraws a terminal until Ctrl-C.

### Example

```bash
opentide --json validate --watch
```

### How to fix

Run `opentide validate --watch` in a terminal, or run `opentide validate` once (with `--json` for a document).

## vocab_unknown

A value is not in the vocabulary its field uses.

Severity: error. Reported by `opentide validate` (schema check).

### Example

```yaml
metadata:
  tlp: clearr          # tlp::1.0 has clear, green, amber, amber+strict, red
```

### How to fix

Use a value from the vocabulary the label names. When a close value exists, `help` names it and `fix` carries the edit; the edit is marked `safe` only when the two spell the same word (they differ in case, spaces, `-` or `_`) and hold no digit, so an ATT&CK id is never replaced unreviewed. The opentide VS Code extension completes vocabulary values (install it with `code --install-extension opentide.opentide-vscode`; `opentide setup vscode` recommends it to the team).

## vscode_settings

The workspace recommends the opentide VS Code extension in `.vscode/extensions.json` under both its ids (`opentide.opentide-vscode` on the VS Code Marketplace, `opentidehq.opentide` on Open VSX), and `.vscode/settings.json` maps no object files to opentide's JSON schemas in `yaml.schemas`.

The extension's language server checks object files. A `yaml.schemas` mapping to `.opentide/schemas/opentide.schema.json`, which earlier releases wrote, makes a YAML extension report the same problems a second time.

Reported by `opentide doctor`. Warns when `settings.json` maps objects to opentide's schemas (the globs written as a string or as a list, as the YAML extension accepts both), when `extensions.json` does not recommend the extension or names only one of its ids, or when either file is not valid JSON; skipped when there is no `.vscode/extensions.json`.

### Example

```text illustrative
! .vscode/settings.json maps objects to .opentide/schemas/opentide.schema.json in yaml.schemas: a YAML extension would report what the opentide extension already does · vscode_settings
  → opentide setup vscode
```

### How to fix

Install the extension, the recommended way to use opentide in VS Code: `code --install-extension opentide.opentide-vscode` (it bundles opentide). To have `.vscode/extensions.json` recommend it to the team, and remove opentide's `yaml.schemas` entries earlier releases wrote, run `opentide setup vscode`; your other settings are kept.

## vscode_snippets

The editor snippet file `opentide generate snippets` writes exists.

Reported by `opentide doctor`. Skipped when it does not.

### Example

```text illustrative
○ No snippets at .vscode/model-templates.code-snippets · vscode_snippets
  → opentide generate snippets
```

### How to fix

Run `opentide generate snippets`.

## workspace

Where the workspace is, and how it was found.

Reported by `opentide doctor`. Fails when neither `.opentide/` nor `objects/` is in the folder; warns when there is `objects/` without `.opentide/`.

### Example

```text illustrative
✓ Workspace ./ has .opentide/ (found from the current directory) · workspace
```

### How to fix

Run `opentide doctor` from inside your detection repository, or pass `--repo`. Run `opentide setup` to create `.opentide/` in a new or legacy repository.

## workspace_not_found

`opentide new`, `opentide generate` or `opentide migrate vocab-scope` ran outside a workspace: neither `.opentide/` nor `objects/` is there. Or the MCP server has no workspace to serve: it was started in an Agent Plugin's directory, or in any folder that is not in a workspace, and nothing named one, or `OPENTIDE_REPO_ROOT` names a folder that does not exist.

Exit 1, as `failure.code`. `new`, `generate` and `migrate` write only into a workspace, the folder `--repo` names or the one discovery finds, so a stray run in your home directory cannot make it a workspace that every folder below it would discover.

The MCP server reports it as an error from every tool and resource that reads the catalogue (`search`, `validation_report`, `deploy_rule`, `opentide://rules`, ...). An Agent Plugins client starts a plugin's server in the plugin's directory; the server never serves that directory, such as the opentidehq/skills package, as the catalogue. `explain` and offline `validate_query` still answer.

### Example

```bash
cd ~ && opentide new threat --name "Credential Dumping"
```

### How to fix

Run it from inside your detection repository, or pass `--repo path/to/detections`. To start a new one, run `opentide setup`. `opentide doctor` applies the same test as its `workspace` check.

For the MCP server, set `OPENTIDE_REPO_ROOT` to the detection repository in the host's settings for the `opentide` server, or start the host from inside the repository, so its `PWD` (or Claude Code's `CLAUDE_PROJECT_DIR`) lies in it. `opentide setup mcp`, run in the repository, writes the host's MCP file with the project directory filled in.

## yaml_parse

An object file is not valid YAML, or not one mapping, so it could not be loaded.

Severity: error. Reported by `opentide validate` (schema and id-uniqueness checks) and `opentide lint`. `opentide deploy` stops on a rule file whose YAML is a list or a single value, with exit 1 and `failure.code` `yaml_parse`.

### Example

```yaml
metadata:
  tlp: [clear        # the flow list is never closed
  author: Tutorial Author
```

### How to fix

Open the file at the line and column the diagnostic names. The note says what the parser was reading when it gave up, and where that started: an unclosed `[` or `{`, a missing quote, a tab used for indentation, or a key indented under a scalar. A key repeated in the same mapping is reported here too. A file whose top level is a list (`- name: …`) or a single value is reported as "expected a mapping at the top of the file": an object file is one mapping of keys such as `name`, `metadata` and `description`. The file is not indexed until it parses, so no other check can see it.

## yara_duplicate_rule

Two YARA rules in one signature have the same name.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_duplicate_string

Two strings of one YARA rule have the same identifier.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_duplicate_tag

A YARA rule repeats a tag.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_empty_signature

The YARA signature has no rule, or only private or global rules.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_engine_version

This YARA uses a feature newer than the YARA engine the platform's oldest agents run: those agents do not load the rule.

Severity: warning. Reported by `opentide lint` (its `queries` check) on a HarfangLab rule (`harfanglab`). HarfangLab's agents run YARA 4.5 (agent 3.7 or later), 4.3 or 4.2, so what YARA added after 4.2 is flagged, and the message names the agents that do not load the rule. `opentide validate` does not fail on it.

- From YARA 4.3: the not operator `~` in a hex string, a set of strings `at` an offset (`any of ($a*) at 0`), a `for … in` loop over text strings, the `string` module, `math.to_string`, `elf.telfhash`, `elf.import_md5`, `dotnet.classes`, `dotnet.number_of_classes`, `pe.import_rva`, `pe.delayed_import_rva`, `pe.delayed_import_details` (YARA 4.2 names it `delay_import_details`) and the `rva` of `pe.import_details[i].functions[j]`.
- From YARA 4.4: `pe.export_details[i].rva`.
- From YARA 4.5: a `$_` string the condition does not use.

The module members are what libyara's modules declare at one release and not at the one before. A use of a structure warns once, at the structure.

### Example

```yaml
configurations:
  harfanglab:
    yara:
      signature: |
        import "elf"
        rule Elf_Telfhash {
          meta:
            context = "file"
          condition:
            elf.telfhash() == "t1abc"
        }
```

### How to fix

Write the condition with what YARA 4.2 has, or keep the feature if every agent the rule is meant for runs a newer YARA (agent 3.7 or later runs 4.5). Then run `opentide lint --check queries` again.

```yaml
        import "elf"
        rule Elf_Sections {
          meta:
            context = "file"
          condition:
            elf.number_of_sections > 3
        }
```

## yara_entrypoint_deprecated

entrypoint is deprecated in libyara and refused by YARA-X (yara_undefined_identifier); use pe.entry_point or elf.entry_point.

Reported by the analysis engine in a YARA rule query, at the place in the query, as a warning that names the replacement, together with the error `yara_undefined_identifier` at the same place: YARA-X refuses `entrypoint`, so `opentide validate` (its `queries` check) and `opentide validate query` fail on the rule; `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show both.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_hex_string

A YARA hex string is invalid: an odd number of nibbles, a bad jump, or unbalanced alternatives.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_include

A YARA signature uses an include directive, which no platform resolves: each API takes one text with no file system behind it.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_meta_missing

A HarfangLab YARA rule has no meta `context`, which the HarfangLab profile recommends on every rule that is not private.

Severity: warning. Reported by `opentide lint` (its `queries` check) on a HarfangLab rule (`harfanglab`). In the signature form, a rule that is not `private` has no `meta:` section, or one without `context`. `opentide validate` does not fail on it. Deploy sends the signature verbatim and adds no meta, so the agent receives the rule without saying where to scan. In the decomposed form, an empty `meta.context: []` is the same finding: deploy then writes the rule with no `context` line.

### Example

```yaml
configurations:
  harfanglab:
    yara:
      signature: |
        rule Cmd_String {
          strings:
            $a = "cmd.exe" ascii
          condition:
            $a
        }
```

### How to fix

Add a `meta:` section with `context` to the rule (`file`, `memory`, or `file,memory`), then run `opentide lint --check queries` again. A `private` helper rule needs none.

```yaml
        rule Cmd_String {
          meta:
            context = "file"
          strings:
            $a = "cmd.exe" ascii
          condition:
            $a
        }
```

## yara_module_not_imported

A YARA module field or function is used without importing its module.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_module_unconfirmed

The YARA module is known but not confirmed on the platform's agents.

Reported by the analysis engine in a YARA rule query, at the place in the query, always as a warning: the platform takes the rule, so `opentide validate` does not fail on it, and `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_number_out_of_range

A YARA integer, size suffix, jump bound or string index is outside the range YARA-X accepts.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_parse_error

The YARA signature does not parse as YARA-X 1.x reads it.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_regexp

A YARA regular expression is invalid.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_rule_identifier_conflict

A YARA rule is named like a keyword, a built-in or an imported module.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_signature_alias

A `yara.signature` is a YAML alias of text anchored elsewhere in the file instead of YARA written in the block.

Severity: error. Reported by `opentide validate` (its `schema` check) on a rule whose `configurations.harfanglab.yara.signature` or `configurations.bitdefender.yara.signature` is `*name` (yara-1.0). What a block deploys must be readable in the block: an alias makes a change to the anchored text, under any other key, change the deployed rule too, and a signature in two platform blocks is checked once under each platform's profile. The YAML loader cannot tell an alias from text written in place, so `opentide validate` reads the file's node graph.

### Example

```yaml
configurations:
  harfanglab:
    yara:
      signature: &shared_yara |
        rule Cmd_String { condition: true }
  bitdefender:
    yara:
      signature: *shared_yara
```

### How to fix

Write the YARA text under each `signature` with a block scalar (`|`), then run `opentide validate` again.

```yaml
configurations:
  bitdefender:
    yara:
      signature: |
        rule Cmd_String {
          condition:
            true
        }
```

## yara_slow_pattern

libyara warns that this YARA string or loop may slow scanning down.

Reported by the analysis engine in a YARA rule query, at the place in the query, always as a warning: the platform takes the rule, so `opentide validate` does not fail on it, and `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_string_modifier

YARA-X refuses this combination of YARA string modifiers, or an xor or base64 argument is out of range.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_suspicious_expression

A YARA condition is invariant, unsatisfiable or not boolean, or compares an integer with a boolean.

Reported by the analysis engine in a YARA rule query, at the place in the query, always as a warning: the platform takes the rule, so `opentide validate` does not fail on it, and `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it.

### Example

```bash
opentide lint --check queries
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_type

A YARA operator or function is applied to a value of the wrong type.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_undefined_identifier

A YARA identifier is neither a rule defined earlier in the signature nor an imported module, or is used as YARA-X refuses: a module field called as a function, a module function named without a call, or `entrypoint`.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_undefined_string

A YARA condition names a string ($id, #id, @id, !id or $prefix*) that the rule does not define.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_unknown_module

A YARA import names a module opentide does not know: it knows YARA-X's default modules except vt, and refuses magic, which YARA-X does not build by default.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_unknown_module_member

The YARA module has no such field or function, or the function takes other arguments.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_unreferenced_string

A YARA string is never used in the condition, which YARA-X refuses unless the condition uses them.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yara_x_incompatible

Retired in opentide 0.29.0; YARA-X is the YARA language: what it refuses is an error with its own code (`yara_regexp`, `yara_type`, `yara_parse_error`, ...), and syntax only YARA-X has is `yara_x_only_syntax` under a profile that refuses it.

Severity: warning, while it was reported. libyara 4.5 compiled the YARA signature, but YARA-X 1.x refused it.

Until opentide 0.29.0, the analysis engine reported it as a warning on a YARA signature (a HarfangLab or Bitdefender `yara` block, a `.yar` file), where libyara 4.5 was the language and YARA-X a second opinion. YARA-X is the language now (#1225): the same signature gets an error with the code of what is wrong, and `opentide validate` fails on it. No command reports `yara_x_incompatible` now.

### Example

```bash
opentide explain yara_x_only_syntax
```

### How to fix

Nothing to fix: no command reports this code any more. A suppression list or SARIF baseline that names it can drop it.

## yara_x_only_syntax

This YARA uses syntax only YARA-X has, and the platform profile has yara_x_syntax refused: the platform may not accept it.

Reported by the analysis engine in a YARA rule query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA rule reference](https://virustotal.github.io/yara-x/) describes the syntax and the commands the engine checks against.

## yaral_condition_shape

The condition is not one Google compiles: `not` or a comma on event terms, `or` across too many event variables or in an unbounded condition, or non-existence without a window and a bounded event.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_deprecated_field

The UDM field is deprecated.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_enum_value

The value is not one of the enumerated UDM field's values.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_export_value

An `export` `write_row` value is not an outcome variable: Google exports outcome variables only.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_function_unavailable

The function exists, but not in this profile (rules or search).

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_leading_wildcard_regex

The regular expression starts with `.*` without an anchor: RE2 matches anywhere already, and the prefix only costs time.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_match_shape

A YARA-L `match` is not a `YaraLMatch` object.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `configurations.google_secops` block (yara-l-1.0). `match` takes `group_by` (a non-empty list of distinct `$placeholders`), `window`, `type` (`hop`, `tumbling` or `sliding`), and, for `sliding` only, `pivot` (an `$event`) and `direction` (`before` or `after`). The finding is on `match` or on the field at fault.

### Example

```yaml
configurations:
  google_secops:
    match:
      group_by: [$user]
      window: 5m
      type: sliding
```

### How to fix

Add the event the sliding window is anchored on and its direction, or use a hop window:

```yaml
configurations:
  google_secops:
    match:
      group_by: [$user]
      window: 5m
      type: sliding
      pivot: $login
      direction: after
```

## yaral_match_variable

A `match` name is not a placeholder bound in `events`.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_match_window

A YARA-L `match` window is not a duration in `m`, `h` or `d`, or is longer than its kind allows.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `configurations.google_secops` block (yara-l-1.0). A hop or sliding window in a rule is 1 minute to 14 days; a tumbling window (`type: tumbling`) at most 72 hours. Seconds are not a window unit.

### Example

```yaml
configurations:
  google_secops:
    match:
      group_by: [$user]
      window: 15d
```

### How to fix

Write a window within the bounds, such as `30m`, `12h` or `14d`.

## yaral_meta_duplicate

A meta key appears twice, or a meta value is not a double-quoted string.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_multi_event_match

A rule with two or more event variables has no `match` section.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_nocase_on_enum

`nocase` is applied to a comparison with an enumerated UDM field.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_option

A YARA-L `options` key is unknown, or its value is of the wrong kind.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `configurations.google_secops` block (yara-l-1.0). `options` takes `allow_zero_values` (`true` or `false`) and `suppression_window` (a duration in `m`, `h` or `d`). The finding is on `options.<key>`.

### Example

```yaml
configurations:
  google_secops:
    options:
      suppression_window: 1 hour
```

### How to fix

Write `suppression_window: 1h`, and `allow_zero_values: true` without quotes.

## yaral_outcome_aggregation

With `match`, an outcome reads an event field, or a placeholder that is not a `match` variable, outside an aggregation; or it aggregates an outcome variable.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_outcome_limit

A rule or search assigns more than 20 outcome variables.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_parse_error

The YARA-L text does not parse, or a text holds a second rule.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_reference_list_deprecated

Reference lists are deprecated from May 2027 and migrate to data tables by July 2027: use a data table (`%table.column`).

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_reference_list_limit

More `in` statements than the profile allows (rules: 10, 5 with regex, 5 with cidr; search: 7, 4, 2).

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_regex

The regular expression is not valid RE2.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_reserved_identifier

A YARA-L keyword is used as a rule name, meta key or variable, or a variable is named `$window_start` or `$window_end`.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_section_alias

A YARA-L section key is a YAML alias instead of its own text.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `configurations.google_secops` block (yara-l-1.0). What a block deploys must be readable in the block: an alias makes a change to the anchored text, under any other key, change the deployed rule too. The YAML loader cannot tell an alias from text written in place, so `opentide validate` reads the file's node graph.

### Example

```yaml
description: &shared |
  $e
configurations:
  google_secops:
    condition: *shared
```

### How to fix

Write the section text under its key with a block scalar (`|`).

## yaral_section_empty

A YARA-L section key is present with no text.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `configurations.google_secops` block (yara-l-1.0). The key loaded as YAML `null` or blank text, or as a YAML list or mapping instead of text. A plain YAML scalar that starts with `#` is a YAML comment, so `condition: #fail > 3` loads as null.

### Example

```yaml
configurations:
  google_secops:
    condition: #e > 5
```

### How to fix

Write each section as a block scalar (`|`), which YAML keeps verbatim:

```yaml
configurations:
  google_secops:
    condition: |
      #e > 5
```

## yaral_section_header

A YARA-L section text holds a section label, a `rule` header or a rule's braces.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `configurations.google_secops` block (yara-l-1.0). Each section is its own key, and deploy writes the `rule <name> {` header, the `meta` section and the labels itself. A label or a header inside a comment or a string does not count.

### Example

```yaml
configurations:
  google_secops:
    events: |
      rule office_powershell {
        events:
          $e.metadata.event_type = "PROCESS_LAUNCH"
        condition:
          $e
      }
```

### How to fix

Move each section's lines under its own key and drop the header, `meta` and braces:

```yaml
configurations:
  google_secops:
    events: |
      $e.metadata.event_type = "PROCESS_LAUNCH"
    condition: |
      $e
```

## yaral_section_missing

A YARA-L rule has no `events` or no `condition` section.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `configurations.google_secops` block (yara-l-1.0). A rule needs both: `events` names what to match, `condition` when it fires. The finding is on the missing key.

### Example

```yaml
configurations:
  google_secops:
    events: |
      $e.metadata.event_type = "NETWORK_DNS"
```

### How to fix

Add the missing key, as a block scalar:

```yaml
configurations:
  google_secops:
    condition: |
      $e
```

## yaral_section_order

A YARA-L section is repeated or out of order (meta, setup, events, match, outcome, condition, options, export).

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_section_unavailable

The section is not part of this profile: `dedup`, `order`, `limit`, `select` and `unselect` are search sections; `meta`, `setup` and `options` are rule sections.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_string_escape

A double-quoted string holds an escape Google does not document (only backslash, double quote, n, r and t); the tenant decides whether it compiles.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_type

An operator or function is applied to a value of the wrong type: a count compared with a string, `any` or `all` on a map key, `nocase` on a number.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_undefined_variable

A variable in `match`, `outcome` or `condition` is not defined by `events` or `outcome`, or an event variable of `events` is absent from `condition`.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_unfiltered_event

An event variable has no equality on `metadata.event_type`, `metadata.log_type` or `metadata.product_name`, so the rule scans every event.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_unknown_function

The function is not in Google's YARA-L function list, or it takes a different number of arguments.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_unknown_udm_field

The field path is not in the Unified Data Model.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.

## yaral_window_bound

`window_start` or `window_end` is used in `events`, or in a rule or search with no `match` window.

Reported by the analysis engine in a YARA-L 2.0 query, at the place in the query: as an error, a query the platform would reject, by `opentide validate` (its `queries` check) and `opentide validate query`; as a warning or a note, style, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows both.

### Example

```bash
opentide validate query
```

### How to fix

Change the query where the frame points, then run `opentide validate query` (`--file` for one rule or query file) or `opentide lint --check queries` again. The [YARA-L 2.0 reference](https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax) describes the syntax and the commands the engine checks against.
