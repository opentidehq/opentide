---
title: "S1QL"
description: "How the engine checks SentinelOne's S1QL 2.0 (`crates/opentide-s1ql`): the grammar, the rule and search profiles, where Tide YAML injects them, the diagnostics, the catalogues, and the conformance results against SentinelOne's published rule bodies, its linter and its live cases."
---

# S1QL

The S1QL engine (`crates/opentide-s1ql`) checks the query language of SentinelOne, in its two uses:

- a **rule body**: a STAR custom detection rule's single-event query and each sub-query of a
  correlation rule, which SentinelOne creates with `queryLang: "2.0"`, and raw `.s1ql` files. It is
  one filter expression.
- a **hunt**: a whole PowerQuery, which is that filter expression, then `| command` stages.

The language id is `s1ql`
(`LanguageId::S1ql`), the file suffix `.s1ql`, the code prefix `s1ql_`. Comments are `//` to the end
of the line.

It is S1QL 2.0, not the Deep Visibility language of 1.0 (`EventType = "Process Creation" AND
TgtProcName Contains "cmd.exe"`). opentide always deploys 2.0, and a 2.0 body that holds a 1.0
operator is accepted by the console and never matches, so the engine reports it.

The contract is `specs/languages/s1ql-1.0.md` in
[opentidehq/specifications](https://github.com/opentidehq/specifications), and RFC 0035 there says
why this is a language of its own. SentinelOne publishes no grammar: the contract rests on its
reference for PowerQuery and rule bodies, on `pq_lint.py`, its offline linter, whose rules are
behaviours measured on a live tenant, and on the queries it measured them with.

| Layer | Source of truth | Engine |
|-------|-----------------|--------|
| Syntax, precedence, the profiles, every code | the specification | `src/lexer.rs`, `src/parser.rs`, `src/s1ql.ungram`, `src/check.rs` |
| Fields, `event.type` and `event.category` values, functions, commands, shortcuts, text operators | SentinelOne's references, facts only, pinned in `data/catalogs/s1ql/SOURCES.md` | `data/catalogs/s1ql/` (`scripts/engine/sync_s1ql_catalog.py`), `src/catalog.rs` |
| Highlighting | the specification (existing HighlightSpec captures only) | `src/highlight.rs`, called by `src/check.rs`'s walk (the same walk as the checks) |
| Hover, completion, signature help | the catalogues | `src/assist.rs` |
| Conformance with SentinelOne's rule bodies | [Sentinel-One/detection-as-code](https://github.com/Sentinel-One/detection-as-code) (MIT) | `crates/testdata/conformance/external/s1ql/` |

## Where it runs

| Text | Platform | Checked as |
|------|----------|------------|
| `configurations.sentinel_one.condition.single_event.query` | `sentinel_one` | S1QL, `rule` profile |
| `configurations.sentinel_one.condition.correlation.sub_queries[].query` | `sentinel_one` | S1QL, `rule` profile, with the two sub-query checks |
| a `.s1ql` file, `opentide validate query --platform sentinel_one --file q.s1ql` | | S1QL, `rule` profile |
| `response.procedure.searches[].query` with `system: sentinel_one` | `sentinel_one` | S1QL, `search` profile |

`opentide validate` (its `queries` check), `opentide validate query` and the MCP `validate_query`
tool report the errors; `opentide lint` and the language server report the warnings too.
`opentide validate query --live` and `opentide query --platform sentinel_one` run PowerQuery on the
tenant: what they run is what the `search` profile reads.

## Profiles

| Profile | Used for | Reads |
|---------|----------|-------|
| `rule` (the default) | A block's bodies and a `.s1ql` file | One filter expression. A `\|` is the syntax error `s1ql_pipe_in_rule` |
| `search` | A hunt | An initial filter, which may be empty, then stages |

There is one lexer, one tree, one `.ungram` and one walk: the profile is an input of the parser and
of the checks. It comes from where the text sits, never from the platform
([ADR 0015](../internal/adr/0015-languages-and-dialects.md) §4): a `Setting` with `Profile::Search`
is `search`, any other is `rule`. What `search` adds does not change a rule body, whose tree and
findings are the ones it had before the profile existed.

The host that calls the crate directly passes a `Context`: `Context::SEARCH` for a hunt, and
`Context::SUB_QUERY` where Tide YAML injects a correlation sub-query. Two checks apply only there,
`s1ql_subquery_too_long` and `s1ql_subquery_leading_not`; a `.s1ql` file, a single-event body and a
hunt never get them.

**Precision over recall.** SentinelOne publishes no grammar of its commands. Where its references
show a form, or are silent about whether a form is valid, `search` accepts it. A form is an error
only when a reference, the linter or a live case shows SentinelOne refusing it, or running it with
silently wrong results.

## Grammar

### The filter expression

A rule body, and the initial filter of a hunt, is one boolean filter expression. Juxtaposition is AND, `and`/`&&` and
`or`/`||` are case-insensitive words or symbols, `!` and `not` bind tighter than a comparison, and
a ternary (`c ? a : b`) needs spaces around its colon, since a colon is part of a name
(`sca:ingestTime`). The tree is `src/s1ql.ungram`; `cargo xtask codegen` writes the typed AST from
it.

```text
or_expr     = and_expr ( ("or" | "||") and_expr )*
and_expr    = comparison ( ("and" | "&&")? comparison )*      // juxtaposition is AND
comparison  = additive ( cmp_op ( additive | list ) )?
cmp_op      = "=" | "==" | "!=" | "<" | "<=" | ">" | ">="
            | "contains" (":matchcase" | ":anycase")? | "matches" ":matchcase"?
            | "starts_with" ":matchcase"? | "ends_with" ":matchcase"? | "in" ":anycase"?
primary     = "(" expr ")" | any(...) | all(...) | call | "*" | "#shortcut" | $"regex" | field | literal
```

- A name is one run (`a.b-c.d`, `Source\ User`, `resources[*].name`), read by a callback and not by
  a repeated regular-expression class, so a long name never overflows the 1 MB stack.
- A word operator and its modifier is one token (`contains:anycase`). The 1.0 words
  (`ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains`, `In AnyCase`) are one
  token each, and are `s1ql_legacy_operator`.
- A string is `'…'`, `"…"` or `"""…"""`: `\\`, `\'` and `\"` are the character and any other
  backslash is dropped. A raw string (`r'…'`) has no escapes. `$"…"` is the regular-expression
  shorthand for `message matches "…"`: its backslashes are single-escaped, so the checks read
  the text as written, apply the 1,000-byte ceiling and the unescaped-dot warning to it, and
  never report a dropped backslash.
- A run of one operator is one flat node, so a chain of 20,000 terms is not 20,000 levels deep.
  Only a group, a prefix, a call, a method link and a ternary are levels of `MAX_DEPTH` (1,000),
  held on a 1 MB stack by `tests/parser_depth.rs`. The binary levels are one loop on an explicit
  stack, so a level costs the machine's stack the same wherever the group stands. A level that
  opens more than four tree nodes (`a or b c = d + e * lower(`: seven) stops earlier, at the
  toolkit's budget of 4,032 open nodes (ADR 0012), with the same one error.
- A query that does not parse gets its first syntax error only (`s1ql_parse_error`), and no other
  check runs on it. In a rule body a `|` is the one syntax error with a code of its own, `s1ql_pipe_in_rule`,
  and counts as a syntax error at its own offset: whichever of the pipe and another syntax error
  comes first in the text is the one reported. The tree holds the rest of the text after a pipe as
  an error node.
- After an operand, `*` is a multiplication, except before `contains` or `matches` (with a
  modifier or not): `dataSource.name = 'x' * contains 'evil.com'`, as SentinelOne documents it, is
  an all-fields search that follows another term.

### The pipeline

`search` only:

```text
query      = [ expr ] ( "|" stage )*                         // it may start with the pipe
stage      = ( "filter" | "where" ) expr
           | ( "columns" | "let" ) items
           | "group" ( items [ "by" items ] | "by" items )
           | "sort" ( [ "+" | "-" ] expr ),+
           | "limit" [ number ]  |  "nolimit"
           | "parse" string [ "from" value ]  |  "parse" "from" value string   // value = arithmetic: a string after it is the format
           | "lookup" ( [ column "=" ] column ),+ "from" table [ "by" key,+ ]      // key = column ( "=" [ ":anycase" | ":anyof" | ":wildcard" | ":cidr" ] ) expr
           | "dataset" string
           | "savelookup" string [ "," string ]
           | "datasource" name [ "from" name ]
           | [ "sql" ] [ "inner" | "left" | "outer" ] "join" branch,+ [ "on" key,+ ]
           | "union" "(" query ")",+
           | "transpose" expr [ "on" items ] [ "with_totals" ] [ "limit" number ]
           | "compare" items                                // see below for a list
           | "top" number items [ "by" items ]
           | any other word, its body skipped to the next pipe
items      = ( [ name "=" ] expr ),+                         // name = an identifier, or a string for a label
branch     = [ name "=" ] "(" query ")"
subquery   = field ( "in" | "in:anycase" ) "(" query ")"     // its parentheses hold a pipe; a list otherwise
lambda     = "func" "(" name,* ")" "->" expr                 // an argument of a call
```

- `compare`: SentinelOne's reference allows one `timeshift` a query; no refusal of a second is
  measured, so a list is read and not reported.
- A command word is the word right after a pipe, in any case. Neither it nor `by`, `from`, `on`,
  `where`, `limit`, `with_totals` and the kinds of a `join` is a token of the lexer: `limit`,
  `group` and `filter` stay field names in an expression, and a clause word is one only where its
  command has that clause and an operand could not stand.
- The last argument of a call may end in `where expr` (`avg(size where size > 0)`), a prefix may be
  `+` (`timeshift(+queryspan())`).
- A method follows any operand it touches, in a rule body too: `s.substr(12).len()`,
  `(a + b).len()`, `resources[*].name.len()`. A path goes on from a `)` or a `]` alone
  (`array_get(tags, 0).name`): `x != *.exe` is a comparison with `*`, which has a check.
- `any(a, b)` and `all(a, b)` are field sets in a filter and calls of the aggregate elsewhere.
- A run of stages is flat, as a run of `and` is. A branch, a subquery and a group are each a level
  of `MAX_DEPTH`.
- The format of a `parse` is a plain string: its `$name$` notation is not checked.
- An unknown command does not stop the parse, so the stages after it are still checked.

## Diagnostics

The codes, with their severities, are in [`docs/cli/diagnostics.md`](../cli/diagnostics.md), and
`opentide explain <code>` prints one. An unknown field, an unknown `event.type` value, a bare
field, a quoted number against a numeric field, the arity of a call and `field."key"` are not
diagnostics: third-party sources carry fields of their own, and the catalogues make a finding only
for the four the specification names (`s1ql_hyphen_field`, `s1ql_event_type_case`,
`s1ql_unknown_function` and the hint `s1ql_field_near_miss`). A field that is not catalogued and
is one edit (two from 16 characters) from a catalogued one gets that hint, with the catalogued
name as its suggestion; any other unknown field gets no finding. A name whose first segment
(`osSrc`, `src`) begins a catalogued field is compared only with the fields under it, so one
process role is never a near miss of another.

SentinelOne AI SIEM stores the OCSF attributes of a normalised event at the event root, with no
prefix, next to its own fields and the producer's `unmapped.*` (`actor.user.name`,
`severity_id == 5`, `src_endpoint.ip`). The root is shared, so its namespace is not closed and a
path OCSF does not know is never reported for that alone. The hint `s1ql_ocsf_field` (the
specification's 1.2) is for the near miss only: a path of two or more segments that is not under
a catalogued root (`src`, `event`, ...), that [`opentide-ocsf`](../../crates/opentide-ocsf/AGENTS.md)
(OCSF 1.10) does not resolve, and in which one segment is one edit (two from 16 characters) from an
attribute of its object, with the whole path resolving once corrected: `src_endpiont.ip` is
`src_endpoint.ip`, `actor.usr.name` is `actor.user.name`. It is not reported for a one-segment
name, a path below a scalar, an accessor, an escape, a hyphen join or a `:`, and a path OCSF
resolves is never a `s1ql_field_near_miss`. Hover on such an OCSF path gives its type, and `actor.`
completes the attributes of the object.

OCSF fixes the numbers of its id attributes too. The hint `s1ql_ocsf_value` (the specification's 1.3)
is for a literal compared by `=`, `==`, `!=`, `in` or `in:anycase` with a whole path that OCSF
resolves to an integer with an enum (`severity_id`, `class_uid`, `actor.user.type_id`), when no event
class gives the attribute that number: `severity_id = 7`, `class_uid in (3002, 9999)`. Each literal
of a list is judged on its own, and a quoted number is the number, since S1QL converts it. A caption
(`severity_id = 'High'`) has its number as the suggestion when only one number has it: `Create` is
1 or 6 of `activity_id`, by the event's class, so it has none. An ordering, a field with an accessor,
a path under a catalogued root and the uids of an extension the catalogue lacks (SentinelOne's
alerts are `class_uid` 99602001) are not checked, nor are the name attributes (`class_name`,
`severity`), which any source writes at the shared root. Hover on such a number gives its caption.

The last group is a hunt's alone. The others are both profiles', with the exceptions and the scopes
of [In a hunt](#in-a-hunt).

| Group | Codes |
|-------|-------|
| Refused by SentinelOne | `s1ql_pipe_in_rule`, `s1ql_bare_star`, `s1ql_not_star`, `s1ql_null_comparison`, `s1ql_shortcut_field`, `s1ql_any_quoted_field`, `s1ql_indexed_array`, `s1ql_bracket_key`, `s1ql_backtick`, `s1ql_unknown_function`, `s1ql_regex_too_long`, `s1ql_subquery_too_long` |
| Accepted and never matching | `s1ql_legacy_operator`, `s1ql_unparenthesised_negation`, `s1ql_anycase_eq`, `s1ql_contradiction`, `s1ql_regex_backslash` |
| Warnings (the reading depends on the data) | `s1ql_literal_backslash`, `s1ql_regex_dot`, `s1ql_hyphen_field`, `s1ql_all_field_search`, `s1ql_event_type_case`, `s1ql_subquery_leading_not` |
| Syntax | `s1ql_parse_error` |
| Hints (advice, never fails a run) | `s1ql_field_near_miss`, `s1ql_ocsf_field`, `s1ql_ocsf_value` |
| A hunt's stages (errors, `search` only) | `s1ql_unknown_command`, `s1ql_sort_direction`, `s1ql_columns_star`, `s1ql_command_position`, `s1ql_duplicate_let`, `s1ql_ambiguous_hyphen`, `s1ql_named_subquery`, `s1ql_first_last_without_sort`, `s1ql_nolimit_subquery`, `s1ql_dot_quote`, `s1ql_presence_in_expression`, `s1ql_subquery_position` |

`s1ql_legacy_operator` is a warning for `In (` (the 1.0 spelling of `in (`) and an error for the
operators, and `s1ql_regex_backslash` is a warning before a dot or other punctuation.

### In a hunt

`s1ql_pipe_in_rule`, `s1ql_all_field_search` and the two sub-query codes are never reported. These
have a scope, because a stage reads a form differently from a filter (the specification's "Scope under
`search`" has every one):

| Code | Reported |
|------|----------|
| `s1ql_bare_star`, `s1ql_contradiction` | In the initial filter of each pipeline, a branch's and a subquery's included |
| `s1ql_unparenthesised_negation` | `!x` in an initial filter and a `filter`; in a `let`, `group` or `columns` it negates the value, which is correct. The `not` forms (`x not in (...)`) in every stage |
| `s1ql_null_comparison` | In an initial filter, and in a `filter` before the first `limit`, `group` or `lookup`; not in a pipeline that starts with a `join`. Everywhere else a null test is valid |
| `s1ql_anycase_eq` | In an initial filter and a `filter`; `=:anycase` is an operator of `lookup` |
| `s1ql_shortcut_field` | After a pipe; the initial filter of a hunt takes a shortcut |
| `s1ql_unknown_function` | Against every kind of the functions catalogue, where a rule body has the `scalar` ones |
| `s1ql_event_type_case` and the three hints | On a field of the raw event only: before the first `columns`, `group`, `top`, `join`, `union`, `transpose`, `dataset` or `datasource` of the pipeline, and not on a name an earlier `let`, `parse` or `lookup` defined |

What the engine cannot decide from the text is not reported, though a tenant refuses it: a column an
earlier stage did not hand on, a lookup table or a dataset that does not exist. Neither are the
limits of a scheduled rule, nor the shape or the cost of a query.

## Catalogues

`data/catalogs/s1ql/` (ADR 0013), written by `scripts/engine/sync_s1ql_catalog.py` from the
references pinned in its `SOURCES.md` (facts only: no text of the references is copied):

| File | Holds | Makes a finding |
|------|-------|-----------------|
| `fields.toml` | Field paths with a type and a summary written here | `s1ql_field_near_miss` (and, for the paths it does not own, `s1ql_ocsf_field`, from the OCSF catalogue instead), for a name one edit (two from 16 characters) from a field it lists; and to clear `s1ql_hyphen_field` for a name it lists |
| `values.toml` | The documented `event.type` and `event.category` values | `s1ql_event_type_case` |
| `functions.toml` | The functions and methods with their arity and their `kind`: `scalar`, `aggregate`, `window` or `array`, one row for a name and a kind | `s1ql_unknown_function` |
| `commands.toml` | The commands of a pipeline | `s1ql_unknown_command` |
| `operators.toml` | The text operators and their modifiers | no |
| `shortcuts.toml` | The twelve `#name` shortcuts | no: every `#name` is `s1ql_shortcut_field`, where a shortcut is refused |

`build.rs` parses the TOML once; the crate does no I/O.

## Highlighting

The language adds no capture to the frozen HighlightSpec: a field is `property`, a regular
expression a `string`, a shortcut a `variable`, a word operator a `keyword`, a symbol operator an
`operator`. In a hunt a pipe is `operator.pipe`, a command and a clause word `keyword`, an output name
`property`, a table or a data source `type`, and a command the catalogue lacks `error`. `cargo run -p opentide-lsp -- generate-highlights` writes
`highlights/generated/s1ql.tmLanguage.json`; the Tide grammar embeds it in `single_event.query` and
`sub_queries[].query`.

## Conformance

- **The corpus gate** (`crates/testdata/corpus/s1ql/`): one `__valid` and one `__invalid` file per
  grammar node, held by `opentide-s1ql`'s `parser_corpus` and by `opentide-analysis`'s `corpus_gate`.
  The `__invalid` files that parse (`all_fields`, `literal`, `regex_shorthand`, `shortcut_field`)
  are `S1QL_UNLOCATED` there: their findings are the checks', not a syntax error's place.
- **SentinelOne's rule bodies** (`crates/testdata/conformance/external/s1ql/`): the 12 bodies of
  Sentinel-One/detection-as-code at the commit its `SOURCES.md` pins, unmodified (MIT, licence
  beside), each with a `.broken.s1ql` twin that carries one injected fault. `external_s1ql` checks
  that every body is clean (the sub-queries under `Context::SUB_QUERY`) and that every twin reports
  the code `FAULTS.toml` names. `scripts/engine/sync_s1ql_corpus.py` writes all of it.
- **The vendor differential** (`scripts/engine/oracles/s1ql/oracle.py`, the `s1ql` job of
  `oracle.yml`) has two references, both fetched at one pinned commit, checked by SHA-256 and never
  vendored:
  - `pq_lint.py`, SentinelOne's linter: each of its errors is an error of the engine, and the
    reverse. It runs with `--type` over the rule bodies, and without over the hunts of the corpus and
    the probes of `crates/testdata/oracles/s1ql/search/`, one refused form or more for each of its
    rules and the valid forms beside them.
  - `pq_live_cases.json`, the queries SentinelOne ran on a tenant and what it answered: one the
    tenant refused is an error of the engine, one it ran has none, unless the linter reports it as
    silently wrong.

  A difference is an `[[s1ql]]` entry in `crates/testdata/oracles/exceptions.toml` with its reason.
  No SentinelOne tenant exists for opentide, so this differential is the proof
  ([how it runs](../../scripts/engine/oracles/README.md#s1ql)).
- **Depth and throughput**: `deep_queries` (chain and nesting floors), and the row in
  [`THROUGHPUT.md`](THROUGHPUT.md) with its budgets in `tests/bench/instructions.toml`.
- **Fuzzing**: the `s1ql` target of `crates/opentide-fuzz`, with seeds in `seeds/s1ql/`.
