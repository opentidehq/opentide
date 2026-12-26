---
title: "Falco conformance"
description: "The Falco language engine (`crates/opentide-falco`) checks a Sysdig Secure / Falco rule (`configurations.sysdig`, sysdig-1.0) against the sources Falco itself runs, not against documentation."
---

# Falco conformance

The Falco language engine (`crates/opentide-falco`) checks a Sysdig Secure / Falco rule (`configurations.sysdig`, sysdig-1.0) against the sources Falco itself runs, not against documentation:

| Layer | Source of truth | Engine |
|-------|-----------------|--------|
| Syntax | falcosecurity/libs `userspace/libsinsp/filter/parser.{h,cpp}`, `escaping.cpp` | `cst.rs`, a grammar that follows `parser.cpp` to its verdict, message and cursor, and is proved to refuse exactly the conditions that `grammar.rs`, `parser.cpp`'s rules as a specification, refuses, but for a nesting limit, which the refusal names (#4821); `lower.rs` reads libsinsp's AST (`expr.rs`) off its tree. Until #1612, `parser.rs` was a step-for-step port, the tree held to it on over 800,000 texts before it was deleted |
| Compile checks | libs `filter.cpp`, `filter_compare.cpp`, `value_parser.cpp`, `sinsp_filtercheck*.cpp`, `plugin_filtercheck.cpp`, `sinsp_filter_transformers/`, `sinsp_filtercheck_multivalue_transformer.cpp`, `filter/ppm_codes.cpp` | `compile.rs` |
| Rule loading | falcosecurity/falco `userspace/engine/rule_loader_{reader,collector,compiler}.cpp`, `filter_warning_resolver.cpp`, `falco_load_result.cpp`, `falco_common.cpp` | `loader.rs`, `check.rs`, `event_types.rs`, `exceptions.rs` |
| Fields, events | libs field tables, `driver/event_table.c`, `driver/ppm_events_public.h`; plugin READMEs | `data/catalogs/falco/` (`scripts/engine/sync_falco_catalog.py`) |

Pinned revisions: libs `f13bc241815d463be433e947b90f42713df1abf9`, falco `b3c37fe82155ce58b6c4fb440b2a72559bb7453f`, plugins `9064e9d620538aebf32912fa00f6b9ef95d46a37`, rules `e7b066bfbc8d81226ca5fa3e95ffd4dee38a2428`.

## Conformance results

| Suite | Fixtures | Agreement | Harness |
|-------|----------|-----------|---------|
| libs parser tests (`filter_parser.ut.cpp`) | 571 expressions (376 accepted, each also padded, with line breaks, with tabs; 195 rejected; 4 exact messages; 7 printed ASTs) + the recursion-limit case | 100 % | `tests/libsinsp_parser.rs` |
| libs compiler tests (`filter_compiler.ut.cpp`) | 326 filters (153 refused, 15 warnings) | 100 % | `tests/libsinsp_compiler.rs` |
| **real Falco 0.45.2** (`falco --validate`, libs 0.26.1, the three default rules files loaded) | 364 cases: the 172 of `crates/testdata/oracles/falco/cases.yaml` (every row of this page) and the 192 default-rule conditions and broken twins; Falco loads 208, refuses 156 | 364 / 364: 361 identical, 3 documented differences (names a Sysdig tenant may define: an undefined macro, two tunings of a rule the defaults lack), 0 disagreements | `scripts/engine/oracles/falco/oracle.py`, `oracle.yml` → Falco |
| Falco default rules (`falcosecurity/rules`, plugin rules) | 241 conditions across six sources, unmodified | 241 / 241 clean (no finding), every broken twin a parse error | `crates/opentide-analysis/tests/external_falco.rs` |
| Public rules converted to opentide (`crates/testdata/workspaces/falco/`) | 9 rules (syscall, k8s_audit, Sysdig's awscloudtrail, a tuning) | clean end to end, every injected fault reported where it is written | `crates/opentide-analysis/tests/falco_rules.rs` |
| the tree (highlighting, `src/cst.rs`) | the 376 accepted libs inputs | 376 / 376 | `tests/tree_agreement.rs` |
| libsinsp's verdict and message from the tree (`src/cst.rs`'s `Refusal`, #1612) | libs' parser and compiler inputs, the corpus and the default rules, each with every prefix and every one-character deletion and insertion (a backspace, a vertical tab and a form feed among the characters inserted: 820,000 texts), tunings' fragments and blank texts included; nesting around libsinsp's depth limit | the tree records libsinsp's refusal exactly where `parser::parse` refuses, its message and cursor byte for byte; the tree has an error of its own there but for what it reads as trivia (a blank text, a fragment, a vertical tab or form feed) | `tests/tree_verdicts.rs` |
| libsinsp's AST read off the tree (`src/lower.rs`, #1612) | libs' parser and compiler inputs, the corpus and the default rules, each with every prefix and every one-character deletion and insertion | the parser's AST, spans and values included, or its message and cursor, for every text, read as a rule's condition (a tuning's fragment after the tuned rule's) and alone; every default rule read off the tree | `tests/lowering.rs` |
| Falco's list expansion read off the tree (`loader::expand_in_ast`, #1612) | the same texts, each under the default rules' lists and under block lists named after its own lists' items, with items of every kind (none, bare, with a space, quoted, escaped, unclosed, naming another list) | where the expansion only puts items in a list, the AST read off the text before it is the parse of the expanded text, spans mapped back; elsewhere the expanded text is parsed | `tests/list_expansion.rs` |
| an output token's field or transformer read off the tree (`lower::operand`, #1612) | every prefix of the field- and transformer-led starts of a sample of the same texts, and output tokens written for it | the AST and the bytes read are those of libsinsp's `parse_field_or_transformer` | `tests/output_operands.rs` |
| the tree against `src/falco.ungram` | every tree without an error of libs' inputs, the corpus and the default rules | conforms; every accessor returns what the grammar declares | `tests/ast_conformance.rs` |
| the lexer and the tree over every `.falco` file of `crates/testdata` | the corpus fixtures, the 241 default-rule conditions and their broken twins | the lexemes tile each one, the tree holds every byte, no toolkit guard fires, every condition no one broke parses without an error | `tests/lexer_corpus.rs`, `tests/parser_corpus.rs` |
| the tree's nesting limit (`MAX_DEPTH`, 512) | groups, negated groups, transformers, transformer lists, nested to the limit and past it, on a 1 MB stack | no error at the limit, one `TooDeep` past it, no overflow; a 20,000-check chain is flat | `tests/parser_depth.rs` |

Both harnesses were checked to fail when the engine is wrong (a reordered list-operator table, a numeric operator table that allows everything).

## Grammar productions (`parser.h`)

| Production | Status | Proven by |
|------------|--------|-----------|
| `Expr ::= OrExpr`; `OrExpr ::= AndExpr ('or' OrExprTail)*`; `OrExprTail ::= ' ' AndExpr \| '(' Expr ')'` (`or(`) | yes | parser.json `parse_smoke_test`, `expr_parenthesis` |
| `AndExpr`, `AndExprTail` (`and(`) | yes | parser.json |
| `NotExpr ::= ('not ')* NotExprTail`; `NotExprTail ::= 'not(' Expr ')' \| Check`; `not` + POSIX `[[:space:]]+`; double negation cancels | yes | `expr_multi_negation`; `lower.rs` `precedence_and_ast_strings` |
| `Check ::= Field Condition \| FieldTransformer Condition \| Identifier \| '(' Expr ')'` | yes | parser.json |
| `FieldTransformer`, `FieldTransformerTail` with a trailing `[FieldArg]` | yes | `parse_transformer_with_arg`, `transformer_arg_optional` |
| `FieldTransformerArg ::= FieldTransformer \| Field \| QuotedStr \| NumValue \| TransformerList` | yes | `parse_transformer_list_*` |
| `TransformerList ::= '(' (TransformerListArg (',' ...)*)? ')'` (empty allowed) | yes | `parse_transformer_list_empty`, `_invalid` |
| `FieldTransformerOrVal ::= FieldTransformer \| 'val(' Field ')'` (+ `[arg]`, refused at compile) | yes | `parse_transformers_right_hand`; compiler.json `val(...)[x]` |
| `Condition`: unary, numeric (number or transformer only), string (value or transformer), string + modifier + list, list (list, identifier, transformer) | yes | `parse_operators`, `parse_str_op_modifier_*` |
| `ListValue ::= '(' StrValue (',' StrValue)* ')' \| Identifier` | yes | `parse_lists` |
| `Field ::= FieldName ('[' FieldArg ']')?`, `FieldArg ::= QuotedStr \| FieldArgBareStr` | yes | `parse_shared_field_arg_*`, `filtercheck_arg_optional` |
| Partial parse (`parse_field_or_transformer`, output templates) | yes | `src/tests.rs` `output_fields_are_checked` |
| Recursion limit 100 (`exceeded max depth limit of 100`) | yes | `libsinsp_parser.rs` `the_recursion_limit_matches_libsinsp` |

## Tokens and lexing

| Rule | Status | Note |
|------|--------|------|
| `Identifier ::= [a-zA-Z]+[a-zA-Z0-9_]*` (a macro starts with a letter) | yes | |
| `FieldName ::= Identifier(\.Identifier)+` | yes | `evt.type.is.3` is `evt.type.is` then a parse error, as in libs |
| `FieldArgBareStr ::= [^][\"'[:space:]]+` | yes | |
| `HexNumber ::= 0[xX][0-9a-fA-F]+`; `Number ::= [+-]?[0-9]+\.?[0-9]*([eE][+-][0-9]+)?` | yes | an exponent needs a sign, as in libs |
| `QuotedStr`, both quote styles; a quote after a backslash never closes | yes | `parse_str` |
| Escapes `\b \f \n \r \t \\ \/ \" \' \xHH`, legacy `\ `; the wrong quote escape and unknown escapes refused | yes | `parse_str`; `expr.rs` `unescape_str` |
| `BareStr ::= [^()\"'[:space:]=,]+` (`evt.dir = <` compares with `<`) | yes | |
| Blanks: space, tab, `\b`, `\r`, `\n` | yes | |
| Keywords matched as prefixes (`and`, `or`), word operators need a blank after them, `in`/`intersects`/`pmatch`/`exists` do not | yes | `parse_operators`; `libs_quirks` |
| A list's first element that fails to lex leaves the list empty (libs' `catch`) | yes | `libs_quirks` |
| An operator modifier only when a list or a list name follows and no `and`/`or`/`not` (`= anyof` alone is a value) | yes | `parse_str_op_modifier_accept`/`_reject` |
| Error messages | libs' text, `(libsinsp)` appended in diagnostics | `test_reject_msg` cases |

## Operators and modifiers

| Operator | Types (`flt_is_comparable`) | Status |
|----------|-----------------------------|--------|
| `exists` | every type | yes |
| `=`, `==`, `!=` | numeric, bool, IP/network, string, buffer | yes |
| `<`, `<=`, `>`, `>=` | numeric, string (a number value) | yes |
| `contains` | string, buffer | yes |
| `icontains`, `startswith`, `endswith`, `glob`, `iglob`, `pmatch`, `regex` | string (`startswith`, `endswith` also buffer) | yes |
| `bcontains`, `bstartswith` | buffer; values are an even number of hex digits | yes |
| `in`, `intersects` | every non-list type; the only operators (with `exists`) for list fields; list fields only for `CHARBUF`, `UINT64`, `RELTIME`, `ABSTIME`, `BOOL`, `IPADDR`, `IPNET` | yes |
| modifiers `oneof`, `anyof`, `allof` | after string operators; on IP fields only with `=`, `!=` | yes; `falco_newer_syntax` (libs 0.25.0). In a Sysdig block, on every source, `falco_modifier_unsupported`: none of Sysdig's validators parses a modifier (EU3, 2026-12-11), so write `in (...)` or expand with `or`/`and` |

All proven by `compiler.json` (each operator against `CHARBUF`, `BYTEBUF`, `BOOL`, numeric, `IPADDR`, `IPNET`, list fields) and `compile.rs` `operators_values_and_transformers`.

## Fields

| Rule | Status | Proven by |
|------|--------|-----------|
| Catalogue from libsinsp's field tables: type, list-ness, `EPF_ARG_REQUIRED`/`ALLOWED`/`INDEX`/`KEY`, `EPF_NO_RHS`, `EPF_NO_TRANSFORMER`, `EPF_FILTER_ONLY`, `EPF_PRINT_ONLY`, `EPF_DEPRECATED` | yes | `scripts/engine/sync_falco_catalog.py --check` |
| Resolution class by class in libsinsp's order (`gen_event`, `event`, `thread`, `user`, `group`, `fd`, `fspath`, `utils`, `fdlist`, then plugins); the first class that knows a prefix decides, and only the whole name resolves | yes | `compile.rs` `fields_resolve_with_their_arguments` |
| `evt.arg[N]`, `evt.arg.NAME` (longest event argument), `evt.rawarg.NAME` (the argument's type), `evt.around[N]` (`=` only), `evt.abspath[.src\|.dst]`, `evt.type.is.NAME\|N` | yes | same; compiler.json |
| `proc.apid`, `proc.aname`, `proc.aexe`, `proc.aexepath`, `proc.acmdline`, `proc.aargs`, `proc.args` `[N]`; `proc.env`, `proc.aenv` `[KEY]`; `thread.cgroup.NAME`; `fd.types[N]` | yes | same |
| Plugin fields: `Index` (digits, no leading zero), `Key`, `Required`, argument on a field that takes none | yes | same (`ka.uri.param`) |
| `gen_event` fields on every source; other libsinsp classes on `syscall` only; plugin fields on their source (`container`, `k8smeta` on `syscall`; `json` on plugin sources) | yes | `fields_are_checked_for_the_source` |
| Unknown field of a catalogued source: error (`falco_unknown_field`), with a near miss, in conditions, `val()`, transformers, exception `fields`, and output templates. Falco refuses it (`filter_check called with nonexistent field`) | yes | real Falco oracle (`field-unknown`, `out-unknown-field`, `exc-unknown-field`, `rhs-val-unknown-field`) |
| Known field, bad argument: error (`falco_field_argument`) | yes | `operators_and_values_follow_the_field_type` |
| Deprecated fields (`evt.dir`, `evt.latency*`, `evt.wait_latency`): warning, Falco's text | yes | `falco_loader_warnings` |

## Values (`string_to_rawval`)

| Type | Rule | Status |
|------|------|--------|
| `INT*`, `UINT*`, `FLAGS*`, `ENUMFLAGS*`, `MODE`, `UID`, `GID`, `FD`, `PID`, `ERRNO`, `RELTIME`, `ABSTIME`, `DOUBLE`, `L4PROTO` | a decimal integer, as `sscanf("%d%c")` (so `0x10` parses as a number and is refused as a value) | yes |
| `PORT` | digits, or a service name | yes; a name outside the common services is a warning (the agent's host resolves it) |
| `BOOL` | `true` or `false` | yes |
| `IPADDR`, `IPV4ADDR`, `IPV6ADDR` | an address | yes |
| `IPNET`, `IPV4NET`, `IPV6NET` | `address/len`, IPv4 mask 0–32 | yes; IPv6 mask 0–128 |
| `CHARBUF`, `FSPATH`, `FSRELPATH`, `BYTEBUF` | anything without a NUL byte | yes |
| `regex` | the pattern compiles | yes, with an RE2-compatible engine (Rust `regex`) |
| `evt.type` values | a name of the event table or a syscall name (`unknown event type`) | yes, error; a warning in a Sysdig block, where the agent may know events libsinsp lacks |

## Transformers

| Transformer | Rule | Status |
|-------------|------|--------|
| `tolower`, `toupper`, `basename` | `CHARBUF`, `FSPATH`, `FSRELPATH`; type unchanged | yes |
| `b64` | `CHARBUF`, `BYTEBUF` | yes |
| `len` | `CHARBUF`, `BYTEBUF`, `FSPATH`, `FSRELPATH`, or any list; becomes `UINT64`, not a list | yes |
| `join(sep, list)` | exactly 2 arguments; the first a single value, the second a list | yes; `falco_newer_syntax` (0.24.0) |
| `concat(a, b, ...)` | 2 or more single strings | yes; `falco_newer_syntax` (0.24.0) |
| `getopt(args, "opts")[c]` | a list and a single value, both strings; `[c]` one character; a list without `[c]` | yes; `falco_newer_syntax` (0.25.0) |
| a single-argument call of `join`/`concat`/`getopt`, a multi-argument call of the others | refused | yes |
| a transformer on an `EPF_NO_TRANSFORMER` field (`proc.aname`) | refused | yes |
| `[arg]` on a transformer other than `getopt`, on `val` | refused | yes |
| multivalue arguments read their untransformed type (`get_field_info`) | yes | |

## Right-hand side fields

| Rule | Status |
|------|--------|
| `val(field)` or a transformer on the right; not with `pmatch` or `regex` | yes |
| not when the left side is a network | yes |
| not when either side is `EPF_NO_RHS` | yes |
| same type and list-ness on both sides, after transformers | yes |

## Compile warnings (libsinsp)

| Warning | Code | Status |
|---------|------|--------|
| a `regex` a plain operator could do | `falco_regex_simple` | yes, libs' heuristic and text |
| a value that is a field name | `falco_field_as_value` | yes |
| a value that looks like a transformer call | `falco_transformer_as_value` | yes |

Counts agree with all 15 warnings of `compiler.json`.

## Output templates (`eventformatter.cpp`)

| Rule | Status |
|------|--------|
| a leading `*` | yes |
| `%` then an optional length, then the longest text that parses as a field or transformer and compiles (`%proc.namex` is `proc.name` then `x`) | yes |
| a template ending with `%` or with a length | error, libs' text |
| a filter-only field | error |
| `%container.info` | warning, Falco's deprecation text |
| transformers in output (`%tolower(proc.name)`) | yes |

## Rule loading (Falco)

| Rule | Status | Proven by |
|------|--------|-----------|
| lists expand as text before the parse (`resolve_list`: between delimiters, items quoted when they hold a space, an empty list drops a comma), the block's lists over the default rules'; the empty items at the start of a list leave nothing; Falco limits none of this, opentide expands a condition to 8 MiB (256 MiB written over all its lists, 8 MiB of items in one list) and says so past that | yes | `lists_expand_as_falco_expands_them`, `a_condition_is_the_text_falco_compiles`, `long_expansions_falco_loads_are_read` |
| a list where its expansion breaks the condition (a macro, a single value, `in name` with several items) | error `falco_misplaced_list` | same |
| macros resolve by name: the block's, then the default rules'; an unknown name is a warning (Sysdig manages macros; Falco OSS refuses it, a documented difference) | yes | `macros_and_lists_resolve_through_the_block`; oracle `def-unknown-macro` |
| default macros, lists, and rules come from the first file that defines them: `falco_rules.yaml`, then `falco-incubating_rules.yaml`, then `falco-sandbox_rules.yaml` (what a deployment loads by default); a differing later definition is kept as `also` and shown on hover | yes | `default_definitions_follow_the_stable_rules_file`; `falco_hover_over_stdio` |
| an empty condition: error (`falco_parse_error`), as Falco's rules schema (`Value must be non-empty`); in Tide, `sysdig_rule_shape` | yes | `an_empty_condition_is_refused`; oracle `bool-empty` |
| a tuning of a default rule is judged on the rule's condition with the tuning appended, as Falco appends it: `or …` loses event-type scoping (`falco_no_evttype`) | yes | `a_tuning_is_judged_on_the_tuned_rule_with_it_appended`; oracle `app-or` |
| a tuning of a rule the defaults do not have: warning `falco_unknown_rule` (Sysdig may manage it; Falco OSS refuses it, a documented difference) | yes | oracle `app-unknown-rule` |
| the block's constraint codes (`sysdig_rule_shape`, `sysdig_tuning_keys`, `sysdig_priority`, `sysdig_exception_shape`, `sysdig_definition_name`, `sysdig_definition_duplicate`, `sysdig_definition_order`, `sysdig_list_in_value`): opentide's model, which `opentide validate` reports and the editor publishes (UC-2.6, #821); the engine keeps the warning `sysdig_list_self_reference`, on its item, for `opentide lint` | yes | `crates/opentide-schema/src/objects/platform/sysdig.rs` and `crates/opentide-analysis/src/tide/sysdig.rs` tests |
| lists, in Falco's load order (`compile_list_infos`, then `resolve_list` for every list over the condition): the default lists in their files' order, then the block's in block order. An item that names a list first defined before the naming list was last defined or appended to takes that list's items as written, one level deep, so a list three deep keeps the innermost name as text; a list naming a later list still expands (the later list resolves when its turn comes); a list defined once that names itself keeps the name as a literal item (`sysdig_list_self_reference`, a warning: on Sysdig it would resolve against a tenant list of that name). `sysdig_definition_order` is opentide's model, for macros only: a macro naming itself or a later block macro, which Falco refuses as undefined | yes | `lists_follow_falcos_load_order`; oracle `def-list-forward-evttype`, `def-list-reverse-evttype`, `def-list-forward-no-evttype`, `def-list-forward-undefined`, `def-list-cycle-evttype`, `def-list-self`, `def-list-self-evttype`, `def-macro-order-forward` |
| on Sysdig, a `k8s_audit` rule's `in`, `intersects` or `pmatch` followed by a bare word or list name (`ka.verb in create`, `ka.verb in my_list`), in the condition, a macro or a tuning, read before list expansion: Sysdig's `k8s_audit` validator refuses it at deploy, though libsinsp accepts it (live on EU3, #3494); other sources and Falco OSS keep libsinsp's reading | error `falco_bare_list_operand`, suggesting `(create)` | `a_k8s_audit_list_operator_takes_a_list_in_parentheses_on_sysdig`; `falco_rules.rs` |
| a tuning's condition is appended to the tuned rule's (`<rule> <condition>`), so it starts with `and` or `or` | yes | `tunings_append_with_and_or_or` |
| exceptions: tuple form (default `=`, equal lengths, operators or modifier operators, a row per value), single-field form (default `in`; `in`, `pmatch`, `intersects`, or a modifier operator), fields known, then the text Falco writes compiled | yes | `exceptions.rs` tests; `falco_rules.rs` |
| `<NA>` checks on `ka.` / `jevt.` fields | warning | `falco_loader_warnings` |
| event types (`ppm_event_codes`, with macros resolved): a syscall rule over more than 100 event types | warning `falco_no_evttype`, as Falco's `LOAD_NO_EVTTYPE` and Sysdig's backend | `falco_loader_warnings` |
| `priority` (`EMERGENCY` ... `DEBUG`, case-insensitive, `INFO` for `INFORMATIONAL`) | opentide's model (`sysdig_priority`), matching `falco_common::parse_priority` | opentide |
| `source` | every source a Sysdig custom rule may name has a field catalogue (`data/catalogs/sysdig/`); a source Sysdig does not run is the model's `sysdig_source_unknown`, so `falco_unknown_source` is reserved and no longer reported | `falco_rules.rs`, `sysdig_conformance.rs` |

## The translation to the detection MIR

`opentide explain query` reads a condition as a module of the detection MIR (`crates/opentide-lower/src/falco/`). What the module means is proved against `falco/meaning.rs` ([`proofs.md`](../internal/proofs.md)).

| Part of a rule | What the module holds |
|----------------|-----------------------|
| lists | the condition Falco compiles: each list's items stand in place of its name before the parse, quoted text included, in a macro and an exception as in the condition. A condition that its lists break, or take past the limits of list expansion above, is refused. A name that may be a list nobody gave (a bare word after `in`, or a name that a field of numbers or addresses cannot read) is a box unless the definitions are complete |
| macros | the macro in its place, the rule's own before the default rules'. A macro that nobody defines, or that calls itself, is a box |
| a tuning (`and …`, `or …`) | the tuned rule's condition and the fragment as one condition. An appended `and` is a box after a condition that has an `or` of its own, that is itself a fragment or that is not given |
| exceptions | for each, the condition Falco writes for it, negated |
| parts that Falco joins | Falco builds one text of the condition and the exceptions and expands the lists in that. A rule is one box where a list of its own has a name that is empty, holds a blank or a parenthesis, or is `and`, `or` or `not` (box `lists`), or where an exception leaves the parentheses around it, as the value `a))or((b` does (box `exceptions`) |

A box is a predicate that only the host answers. Its `why` says what it is: `closed` where Falco refuses the rule, `unresolved` where a definition is not given, `unsupported` where the module has no exact form. The host answers, among others, for DNS names and the events around one, `b64`, `getopt`, `evt.rawarg`, the bytes of another field, `in` and `intersects` after `tolower`, `toupper` or `basename` of a list, or with such a text on the right, `= anyof` and `!= allof` on `fd.cnet`, `fd.snet`, `fd.lnet` and `fd.rnet`, `join` with a separator that a transformer made, `pmatch` with two globs, and a glob that is not rewritten. Past 20 levels of predicates or 2,000 macro expansions, the rest is a box too.

The meaning gives a value to some conditions that Falco refuses to load; the head of `meaning.rs` lists them.

## Measured by replay

What the lowering to the MIR takes from Falco itself, where the source and the general docs differ or say too little. Falco 0.45.2 (libs 0.26.1; `falco-0.45.2-x86_64.tar.gz`, sha256 `b2e9961e51601095765c6c644329673e6af2f06c02357d0e77da0f680e4910da`) replayed the captures of `traces-positive.zip` from `download.falco.org/fixtures/trace-files`, one rule for each condition. For the byte cases a capture had `/etc/ld-musl` changed to `/etc/é-musl`.

| Condition | Alerts | So |
|-----------|--------|----|
| on a connection 172.17.0.2:43127 to 10.2.3.4:8192: `fd.net in (10.0.0.0/8, 1.0.0.0/8)` / `in (1.0.0.0/8, 10.0.0.0/8)` | 1 / 0 | `fd.net in` reads the first network only |
| `fd.net != ::1/128`, `fd.ip != ::1` | 1, 1 | the other family is not equal |
| `fd.ip = 10.2.3.4` / `fd.ip in (10.2.3.4)` | 1 / 0 | `fd.ip in` never holds, also in 0.41.3 and 0.44.1 |
| `fd.port in (1, 8192)` / `= anyof (1, 8192)` / `= anyof (8192, 1)` | 1 / 0 / 1 | a modifier reads the first value only |
| `proc.aname in (zz, systemd)` / `= anyof (zz, systemd)` / `= allof (systemd, zz)` | 5130 / 0 / 5130 | the same for ancestors |
| `proc.apid = 1` / `proc.apid in (1)` / `intersects (1)` | 5130 / 0 / 0 | `proc.apid in` never holds |
| `user.uid = -1`, `fd.port = 73728` | 1, 1 | a number wraps round to the bits of the field |
| `fd.types exists` / `fd.types in (zzz)` / `len(fd.types) = 0` | 473 / 22 / 22 | an empty list exists, and is in every set |
| `glob` with `?` / `??` / `[é]` / `[!a]` / `[!a][!a]` for the `é` | 0 / 6 / 0 / 0 / 6 | a wildcard is one byte |
| `len()` of the path with the `é` | 24, its bytes | `len` counts bytes |
| `regex` `sha1sum(x)+?`, `x{2}{0}`, `x**` at its end | 1 each | a quantifier after a quantifier is one more |
| `regex` `(?i)…`, `\w`, `[\w]`, `\z`, `\pL` | refused | RE2's POSIX mode |
| `proc.name in one_item` / `in two_items` / `in (two_items)` / `in unknown_name` | 1 / refused / 1 / 0 | a bare list has to have one item, and an unknown name is a text |
| `evt.buffer contains root` / `bcontains 726f6f74` | 16 / 16 | the digits are the bytes |
| `fd.types intersects (file, ipv4, unix)` / the same of `tolower(fd.types)` | 451 / 0 | a transformer keeps a NUL, which `in` and `intersects` do not strip from a list |
| `proc.name in val(proc.name)` / `in toupper(proc.name)` / `in basename(proc.name)` | 7741 / 0 / 0 | the same for a field on the right |
| `join(toupper("-"), ("a", proc.name)) = "a-systemd"` | 0 | `join` keeps the NUL of its separator |
| `fd.cnet = "172.17.0.0/16"` / `= anyof (…)` / `!= allof (…)` | 5 / 0 / 5 | `= anyof` and `!= allof` do not compare networks |
| `proc.exepath pmatch (/l*/nothing, /?ib/systemd)` / in the other order | 135 / 0 | two globs in `pmatch` find paths by the order of a hash table |
| `proc.aname = systemd` / `proc.aname[-1] = systemd` / `proc.aname[-2] = systemd` | 5130 / 5130 / 0 | the index -1 is no index |
| `proc.name glob systemd` / `glob s\ystemd` / `glob s\\ystemd` | 54 / 54 / 0 | `fnmatch` reads `\y` as `y` |

## Known differences

- Plugin READMEs do not list `EPF_NO_RHS` or `EPF_NO_TRANSFORMER`, so plugin fields accept both. The plugin's own field definitions would.
- `regex` patterns compile with Rust's `regex`, close to RE2 but not identical in every corner (RE2's POSIX mode and some Unicode classes).
- A port given as a service name is a warning: whether it resolves depends on the agent host's `/etc/services`.
- Not reported: unused macros and lists (`LOAD_UNUSED_*`), `skip-if-unknown-filter`, `warn_evttypes`: the block has no keys for them.
- Fields the Sysdig agent adds beyond libsinsp and the published plugins are unknown: an error, as on Falco OSS.
- **Documented differences from Falco OSS**, the only ones the oracle allows: an undefined macro or list, a tuning of a rule the default rules do not have, and an event type libsinsp's table lacks. Falco OSS refuses them; on a Sysdig tenant the first three may be ones Sysdig manages and the event one the Sysdig agent knows, so the engine warns (`falco_unknown_macro`, `falco_unknown_list`, `falco_unknown_rule`, `falco_unknown_event`). One goes the other way: an operator modifier (`oneof`, `anyof`, `allof`), which Falco OSS loads and Sysdig refuses (`falco_modifier_unsupported`, #3499), so the engine refuses it in a Sysdig block.
