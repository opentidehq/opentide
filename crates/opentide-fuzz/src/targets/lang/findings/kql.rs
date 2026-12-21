//! KQL: the tree and the schema the analysis reads, held to Kusto where the text
//! decides it (#3604). Each check holds of every input; most read a query of one
//! plain shape that parses, where what Kusto does is not in doubt:
//!
//! - `conformance`: a tree with no syntax error has the shape `kql.ungram` gives
//!   (`inspect::conformance`), and every node's range is the same found from its
//!   ends or by walking its tokens (`inspect::ranges_disagree`): what the crate's
//!   corpus tests hold of the corpus, held of every input.
//! - `typo`: in `T | where X <comparison> ...`, a name one edit from a column of
//!   `T` (an Azure Monitor table or an ASIM parser, as the catalogue has them,
//!   every one), longer than two characters (Kusto reports a near miss of a
//!   documented table within less than half the name), and not one itself is an
//!   unknown column; and when `X` is such a column, `X` less a letter is.
//! - `datatable`: after `datatable(a: t, ...)[...]`, a name it does not declare
//!   is an unknown column, and one it declares is not.
//! - `distinct`: after `distinct A`, another plain name is an unknown column.
//! - `summarized`: after `summarize X = f(...) by K`, `f` an aggregate of one
//!   column (`count`, `max`, ...; not `arg_max`, `take_any` or `percentiles`,
//!   which make one for each argument), a name neither `X` nor `K` is an unknown
//!   column.
//! - `made`: a `where` that reads a column the operator right before it makes
//!   (`extend`, `project`, `summarize`, `distinct` `X = ...`, and `summarize ...
//!   by tostring(X)`) is not told to come first: it cannot (#109).
//! - `narrowed`: a `join` on a `let` whose query ends in `summarize` is not told
//!   to project first: the summarize narrowed it.
//! - `arg_max`: `summarize arg_max(A, *) by K` of a documented table copies no
//!   `K1` (#3445): `K1` after it is an unknown column, unless the table has a
//!   column of that name (`NetworkMonitoring`'s `SubnetId1`), which `*` copies.
//! - `term`: a string operator after a `:` search term (`a : "x" has "y"`, the
//!   string with no `\`) is a syntax error, as in Kusto.
//! - `union`: `union A B`, two tables with no comma, is a syntax error.
//! - `quoted`: `project N` and `project ['N']` name the same column: the same
//!   findings.

use std::collections::BTreeSet;

use opentide_analysis::HighlightToken;
use opentide_core::{Diagnostic, codes};

use crate::known;

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    let _ = tokens;
    // The schema checks read a query that parses: what one with an error recovers to is
    // the engine's own.
    let parses = !syntax_error(diagnostics);
    let held = |fault: fn(&str, &[Diagnostic]) -> Option<String>| {
        parses.then(|| fault(text, diagnostics)).flatten()
    };
    let faults = [
        ("kql_conformance", conformance_fault(text)),
        ("kql_typo", held(typo_fault)),
        ("kql_datatable", held(datatable_fault)),
        ("kql_distinct", held(distinct_fault)),
        ("kql_summarized", held(summarized_fault)),
        ("kql_made", held(made_fault)),
        ("kql_narrowed", held(narrowed_fault)),
        ("kql_arg_max", held(arg_max_fault)),
        ("kql_term", term_fault(text, diagnostics)),
        ("kql_union", union_fault(text, diagnostics)),
        ("kql_quoted", parses.then(|| quoted_fault(text)).flatten()),
    ];
    for (code, fault) in faults {
        if let Some(fault) = fault {
            known::fail(code, &format!("{code}: {fault}: `{}`", text.escape_debug()));
            return;
        }
    }
}

/// `conformance`: the module header's first check.
fn conformance_fault(text: &str) -> Option<String> {
    let (_, differ) = opentide_kql::inspect::ranges_disagree(text);
    if let Some((kind, inward, walked)) = differ.first() {
        return Some(format!(
            "`{kind}` spans {inward:?} from its ends and {walked:?} walked"
        ));
    }
    if opentide_kql::inspect::parse_error_count(text) > 0 {
        return None;
    }
    opentide_kql::inspect::conformance(text)
        .into_iter()
        .next()
        .map(|problem| format!("a tree with no syntax error does not conform: {problem}"))
}

/// Whether `word` is a plain KQL name.
fn is_name(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && word.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The stages of `text` split at `|`, trimmed, when it has no quote, comment or bracket to
/// read past.
fn stages(text: &str) -> Option<Vec<&str>> {
    if text.contains(['"', '\'', '/', '[', '{', ';', '\n']) {
        return None;
    }
    Some(text.split('|').map(str::trim).collect())
}

/// The first word of `stage` and the rest.
fn operator(stage: &str) -> (&str, &str) {
    stage
        .split_once(' ')
        .map_or((stage, ""), |(w, rest)| (w, rest.trim()))
}

/// The comparisons a `where X <comparison> ...` reads its column `X` with.
const COMPARISONS: [&str; 8] = ["==", "!=", "<", ">", "<=", ">=", "=~", "!~"];

/// The column a `where` stage compares first: `where X == ...`, `X` a name and not a
/// literal (`true`, `false`, `null`).
fn where_name(stage: &str) -> Option<&str> {
    let (op, rest) = operator(stage);
    let mut words = rest.split_whitespace();
    let name = words.next()?;
    let compared = words.next().is_some_and(|w| COMPARISONS.contains(&w));
    let literal = ["true", "false", "null"]
        .iter()
        .any(|l| name.eq_ignore_ascii_case(l));
    (op == "where" && is_name(name) && compared && !literal).then_some(name)
}

/// Whether a finding of an unknown column names `name`.
fn unknown(diagnostics: &[Diagnostic], name: &str) -> bool {
    diagnostics
        .iter()
        .any(|d| d.code == codes::KQL_UNKNOWN_COLUMN && d.message.starts_with(&format!("'{name}'")))
}

/// The columns of the Azure Monitor table `table`, every one, from the catalogue (hover
/// lists only the first 24, and the schema is what the checks hold).
fn table_columns(table: &str) -> BTreeSet<String> {
    opentide_kql::catalog::azure_monitor()
        .get(table)
        .and_then(|t| t.columns.as_ref())
        .map(|columns| columns.iter().map(|c| c.name.to_string()).collect())
        .unwrap_or_default()
}

/// The columns of the ASIM schema the parser `parser` returns, from the catalogue.
///
/// A parser the catalogue lists names a schema it lists (`asim_parsers_name_their_schema`'s
/// rule, held here for every parser a text names): an answer of none for one is the
/// catalogue's fault, not a table without columns.
fn asim_columns(parser: &str) -> BTreeSet<String> {
    let asim = opentide_kql::catalog::asim();
    if asim.parser(parser).is_some() && asim.schema_of(parser).is_none() {
        known::fail(
            "kql_asim_schema",
            &format!("kql_asim_schema: the ASIM parser `{parser}` names no schema"),
        );
    }
    asim.schema_of(parser)
        .map(|(_, schema)| schema.columns.iter().map(|c| c.name.clone()).collect())
        .unwrap_or_default()
}

/// Whether a name `distance` edits from a column is a near miss Kusto's documented tables
/// report: less than half the name (`opentide_kql`'s `schema::unknown_column`,
/// `d * 2 < name.len()`). A documented table is not complete, so a name it has no near
/// miss of may be a column it does not document: `I`, one edit from `Id`, is not a typo.
fn near_miss(distance: usize, name: &str) -> bool {
    distance * 2 < name.len()
}

/// `typo`: in `T | where X ...`, `X` one edit from a column of `T` (an Azure Monitor table
/// or an ASIM parser, as the catalogue has them), longer than two characters ([`near_miss`])
/// and not one is an unknown column; and when
/// `X` is such a column, `X` less its last letter but one (not a column) is.
fn typo_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let parts = stages(text)?;
    let [table, filter] = parts.as_slice() else {
        return None;
    };
    let name = where_name(filter)?;
    if !is_name(table) {
        return None;
    }
    let mut columns = table_columns(table);
    columns.extend(asim_columns(table));
    let near = opentide_core::suggest::closest_within(name, columns.iter().map(String::as_str), 1)
        .filter(|_| !columns.contains(name) && near_miss(1, name));
    if let Some(near) = near {
        // A name that folds to a column (another case) is not a typo of it here.
        if opentide_core::suggest::fold(near) == opentide_core::suggest::fold(name) {
            return None;
        }
        return (!unknown(diagnostics, name)).then(|| {
            format!("`{name}` is one edit from `{table}`'s `{near}`, and no unknown column")
        });
    }
    if name.len() < 4 || !columns.contains(name) {
        return None;
    }
    let cut = name.len() - 2;
    let typo = format!("{}{}", name.get(..cut)?, name.get(cut + 1..)?);
    let folded = opentide_core::suggest::fold(&typo);
    if columns
        .iter()
        .any(|c| opentide_core::suggest::fold(c) == folded)
    {
        return None;
    }
    let derived = text.replacen(&format!(" {name} "), &format!(" {typo} "), 1);
    let found = opentide_kql::analyze(&derived, opentide_kql::Dialect::Sentinel).diagnostics;
    (!syntax_error(&found) && !unknown(&found, &typo))
        .then(|| format!("`{typo}`, one edit from the column `{name}`, is no unknown column"))
}

/// `datatable`: `datatable(a: t, ...)[...] | where X ...`, `X` not declared.
fn datatable_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let rest = text.trim().strip_prefix("datatable(")?;
    let (columns, rest) = rest.split_once(')')?;
    let (_, filter) = rest.split_once('|')?;
    if filter.contains('|') {
        return None;
    }
    let declared: Vec<&str> = columns
        .split(',')
        .map(|c| c.split_once(':').map_or(c, |(n, _)| n).trim())
        .collect();
    if !declared.iter().all(|n| is_name(n)) {
        return None;
    }
    let name = where_name(filter.trim())?;
    match (declared.contains(&name), unknown(diagnostics, name)) {
        (false, false) => Some(format!(
            "`{name}` is no column of the datatable, and is not said to be"
        )),
        (true, true) => Some(format!(
            "`{name}`, a column the datatable declares, is said to be none"
        )),
        _ => None,
    }
}

/// Kusto's aggregation functions that output one column, the one they are assigned to.
/// `arg_max`, `arg_min` (and `argmax`, `argmin`), `take_any` (and `any`), `percentiles` and
/// `percentilesw` output a column for each of their arguments (or each column, for `*`), so
/// a name after them may be one of theirs.
const ONE_COLUMN: [&str; 23] = [
    "avg",
    "avgif",
    "count",
    "countif",
    "dcount",
    "dcountif",
    "make_bag",
    "make_bag_if",
    "make_list",
    "make_list_if",
    "make_set",
    "make_set_if",
    "max",
    "maxif",
    "min",
    "minif",
    "percentile",
    "stdev",
    "stdevif",
    "sum",
    "sumif",
    "variance",
    "varianceif",
];

/// Whether the aggregate `value` (what follows `X =`) is one call of a function of
/// [`ONE_COLUMN`], no `*` among its arguments: it makes the one column `X`.
fn one_column(value: &str) -> bool {
    let value = value.trim();
    value.split_once('(').is_some_and(|(function, args)| {
        ONE_COLUMN.contains(&function)
            && args
                .strip_suffix(')')
                .is_some_and(|args| !args.contains(['(', ')', '*']))
    })
}

/// `summarized`: `T | summarize X = f(...), ... by K, ... | where B ...`, `T` a table the
/// catalogue has, each `f` of [`ONE_COLUMN`], `B` none of the names, is an unknown
/// column: summarize keeps only what it names.
fn summarized_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let parts = stages(text)?;
    let [table, middle, filter] = parts.as_slice() else {
        return None;
    };
    let (aggregates, by) = middle.strip_prefix("summarize ")?.split_once(" by ")?;
    let made = assigned(aggregates);
    let keys = top_items(by);
    let single = top_items(aggregates).iter().all(|item| {
        item.split_once('=')
            .is_some_and(|(_, value)| one_column(value))
    });
    let plain = made.len() == top_items(aggregates).len()
        && single
        && keys.iter().all(|k| is_name(k.trim()));
    let name = where_name(filter)?;
    let named = made.contains(&name) || keys.iter().any(|k| k.trim() == name);
    // Of a table the catalogue has: after one it does not, the engine says no more.
    let documented = is_name(table) && !table_columns(table).is_empty();
    (documented && plain && !named && !unknown(diagnostics, name))
        .then(|| format!("`{name}` after `{middle}` is not said to be no column"))
}

/// `distinct`: `T | distinct A | where B ...`, `T` a table the catalogue has, `B` another
/// plain name.
fn distinct_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let parts = stages(text)?;
    let [table, middle, filter] = parts.as_slice() else {
        return None;
    };
    let (op, kept) = operator(middle);
    let name = where_name(filter)?;
    // Of a table the catalogue has: after one it does not, the engine says no more.
    (is_name(table)
        && !table_columns(table).is_empty()
        && op == "distinct"
        && is_name(kept)
        && kept != name
        && !unknown(diagnostics, name))
    .then(|| format!("`{name}` after `distinct {kept}` is not said to be no column"))
}

/// The items of a comma list at its top level: commas inside brackets left.
fn top_items(items: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    for (at, c) in items.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(items.get(start..at).unwrap_or_default());
                start = at + 1;
            }
            _ => {}
        }
    }
    out.push(items.get(start..).unwrap_or_default());
    out
}

/// The names `items` assigns at its top level (`X = ...`).
fn assigned(items: &str) -> Vec<&str> {
    top_items(items)
        .into_iter()
        .filter_map(|item| {
            let (name, value) = item.split_once('=')?;
            (is_name(name.trim()) && !value.starts_with('=')).then(|| name.trim())
        })
        .collect()
}

/// `made`: `T | OP X = ... | where X ...` is not told to filter first.
fn made_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let parts = stages(text)?;
    let [table, middle, filter] = parts.as_slice() else {
        return None;
    };
    let (op, items) = operator(middle);
    let name = where_name(filter)?;
    let items = items.replace(" by ", ", ");
    // `summarize ... by tostring(X)` makes a column `X` of its own (Kusto names the key
    // after the column it converts).
    let converted = op == "summarize"
        && middle.split_once(" by ").is_some_and(|(_, by)| {
            top_items(by)
                .iter()
                .any(|k| k.trim() == format!("tostring({name})"))
        });
    let made = matches!(op, "extend" | "project" | "summarize" | "distinct")
        && (assigned(&items).contains(&name) || converted);
    let told = diagnostics
        .iter()
        .any(|d| d.code == codes::KQL_WHERE_NOT_FIRST);
    (is_name(table) && made && told)
        .then(|| format!("`where {name}` reads what `{op}` makes, and is told to come first"))
}

/// `narrowed`: `let N = (T | summarize ...); N | join ...` is not told to project first.
fn narrowed_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let rest = text.trim().strip_prefix("let ")?;
    let (name, rest) = rest.split_once(" = (")?;
    let (body, rest) = rest.split_once(");")?;
    let body_stages: Vec<&str> = body.split('|').map(str::trim).collect();
    let [table, last] = body_stages.as_slice() else {
        return None;
    };
    let ends_in_summarize = is_name(table) && operator(last).0 == "summarize";
    let joins = rest
        .trim()
        .strip_prefix(name)
        .is_some_and(|r| r.trim_start().starts_with("| join"));
    let told = diagnostics
        .iter()
        .any(|d| d.code == codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT);
    (is_name(name) && ends_in_summarize && joins && told)
        .then(|| format!("`{name}` ends in `summarize`, and its join is told to project first"))
}

/// `arg_max`: `T | summarize arg_max(A, *) by K | where K1 ...`, `T` documented.
fn arg_max_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let parts = stages(text)?;
    let [table, middle, filter] = parts.as_slice() else {
        return None;
    };
    let rest = middle.strip_prefix("summarize arg_max(")?;
    let (args, by) = rest.split_once(')')?;
    let key = by.trim().strip_prefix("by ")?.trim();
    let (first, star) = args.split_once(',')?;
    let name = where_name(filter)?;
    let columns = table_columns(table);
    // A column `K1` of the table's own is one `*` copies.
    let documented = !columns.is_empty() && is_name(table) && !columns.contains(name);
    let shape = star.trim() == "*" && is_name(first.trim()) && is_name(key);
    (documented && shape && name == format!("{key}1") && !unknown(diagnostics, name))
        .then(|| format!("`{name}` after `arg_max(*) by {key}` is not said to be no column"))
}

/// Whether a syntax error is among `diagnostics`.
fn syntax_error(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.code == codes::KQL_PARSE_ERROR)
}

/// `term`: `T | where a : "x" <string operator> "y"` is a syntax error.
fn term_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let (table, filter) = text.split_once(" | where ")?;
    let (name, rest) = filter.split_once(" : \"")?;
    let (string, rest) = rest.split_once("\" ")?;
    // `\"` is a quote inside the string: where it ends is the lexer's to say.
    if string.contains('\\') {
        return None;
    }
    let op = rest.split_whitespace().next()?;
    let string_op = matches!(
        op,
        "has" | "contains" | "startswith" | "endswith" | "matches"
    );
    (is_name(table) && is_name(name) && string_op && !syntax_error(diagnostics))
        .then(|| format!("`{name} : \"...\" {op}` is no syntax error"))
}

/// `union`: `union A B` is a syntax error.
fn union_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let words: Vec<&str> = text.split_whitespace().collect();
    let ["union", a, b] = words.as_slice() else {
        return None;
    };
    (is_name(a) && is_name(b) && !syntax_error(diagnostics))
        .then(|| format!("`union {a} {b}` is no syntax error"))
}

/// The codes of `diagnostics`, sorted.
fn sorted_codes(diagnostics: &[Diagnostic]) -> Vec<&str> {
    let mut out: Vec<&str> = diagnostics.iter().map(|d| d.code.as_str()).collect();
    out.sort_unstable();
    out
}

/// `quoted`: `T | project N` has the findings of `T | project ['N']`.
fn quoted_fault(text: &str) -> Option<String> {
    let parts = stages(text)?;
    let [table, middle] = parts.as_slice() else {
        return None;
    };
    let (op, name) = operator(middle);
    if !(is_name(table) && op == "project" && is_name(name)) {
        return None;
    }
    let quoted = format!("{table} | project ['{name}']");
    let again = opentide_kql::analyze(&quoted, opentide_kql::Dialect::Sentinel).diagnostics;
    let diagnostics = &opentide_kql::analyze(text, opentide_kql::Dialect::Sentinel).diagnostics;
    (sorted_codes(diagnostics) != sorted_codes(&again)).then(|| {
        format!(
            "`{quoted}` says {:?}, and the name unquoted {:?}",
            sorted_codes(&again),
            sorted_codes(diagnostics)
        )
    })
}

#[cfg(test)]
mod tests {
    use opentide_core::{ByteSpan, LineIndex};

    use super::*;

    fn analysis(text: &str) -> Vec<Diagnostic> {
        opentide_kql::analyze(text, opentide_kql::Dialect::Sentinel).diagnostics
    }

    fn finding(code: &str, message: &str) -> Diagnostic {
        Diagnostic::error(
            code,
            message,
            LineIndex::new("x").range(ByteSpan::new(0, 1)),
        )
    }

    /// The texts of the seeds this module adds to `seeds/kql`.
    pub(super) const SEEDS: [&str; 15] = [
        "SecurityEvent | where Acount == 1",
        "_Im_NetworkSession | where SrcIpAddr == 1",
        "datatable(a:string)[\"x\"] | where b == \"y\"",
        "SecurityEvent | distinct Account | where Computer == 1",
        "Foo_CL | extend c = 1 | where c > 1",
        "Foo_CL | project c = a | where c > 1",
        "Foo_CL | summarize c = count() by a | where c > 1",
        "Foo_CL | distinct c = a | where c > 1",
        "SecurityEvent | summarize count() by tostring(Account) | where Account != 1",
        "let s = (SecurityEvent | summarize count() by Account); s | join (Syslog) on Account | project Account",
        "SecurityEvent | summarize arg_max(TimeGenerated, *) by Account | where Account1 == 1",
        "SecurityEvent | where Account : \"x\" matches regex \"y\"",
        "SecurityEvent | project Account",
        "datatable(a:string)[\"x\"] | where a == \"y\"",
        "SecurityEvent | summarize c = count() by Account | where b > 1",
    ];

    #[test]
    fn the_seeds_pass() {
        for text in SEEDS.iter().chain(&["union SecurityEvent Syslog"]) {
            let found = opentide_kql::analyze(text, opentide_kql::Dialect::Sentinel);
            exercise(text, &found.diagnostics, &found.tokens);
        }
    }

    /// The texts the review found failing a correct engine: each passes every check.
    #[test]
    fn valid_texts_fail_no_check() {
        for text in [
            "Alert | where Custom4 == 1",
            "LinuxAuditLog | where euid == 1",
            "W3CIISLog | where sIP == 1",
            "NetworkMonitoring | summarize arg_max(TimeGenerated, *) by SubnetId | where SubnetId1 == 1",
            "datatable(a:string)[\"x\"] | where true",
            "SecurityEvent | distinct Account | where true",
            "Foo_CL | distinct a | where false",
            "Foo_CL | distinct a | where b > 1",
            "Foo_CL | summarize c = count() by a | where b > 1",
            "SecurityEvent | where Account : \"x\\\" has y\"",
            // A name of one or two characters is no near miss Kusto reports.
            "AADAgentRiskEvents | where I == 1",
            "AADAgentRiskEvents | where Ix == 1",
            "W3CIISLog | where sI == 1",
            // Aggregates that make more than the column they are assigned to.
            "SecurityEvent | summarize c = arg_max(TimeGenerated, EventID) by Account | where EventID > 1",
            "SecurityEvent | summarize c = arg_max(TimeGenerated, *) by Account | where EventID > 1",
            "SecurityEvent | summarize c = arg_min(TimeGenerated, *) by Account | where EventID > 1",
            "SecurityEvent | summarize c = take_any(*) by Account | where EventID > 1",
            "SecurityEvent | summarize c = percentiles(EventID, 50, 90) by Account | where percentile_EventID_50 > 1",
        ] {
            let found = opentide_kql::analyze(text, opentide_kql::Dialect::Sentinel);
            exercise(text, &found.diagnostics, &found.tokens);
        }
    }

    /// Every column of the catalogue one edit from another of its table is no typo.
    #[test]
    fn no_column_of_a_table_is_a_typo_of_another() {
        let mut held = 0;
        for table in opentide_kql::catalog::azure_monitor().keys() {
            let columns = table_columns(table);
            for name in &columns {
                let near = columns.iter().any(|other| {
                    other != name
                        && opentide_core::suggest::closest_within(name, [other.as_str()], 1)
                            .is_some()
                });
                if !near || !is_name(name) {
                    continue;
                }
                let text = format!("{table} | where {name} == 1");
                assert_eq!(typo_fault(&text, &analysis(&text)), None, "{text}");
                held += 1;
            }
        }
        assert!(held >= 20, "{held} columns one edit from another");
    }

    #[test]
    fn a_tree_with_no_error_conforms() {
        assert_eq!(conformance_fault("T | where a == 1"), None);
        assert_eq!(
            conformance_fault("T | where (a"),
            None,
            "an error is not held"
        );
    }

    #[test]
    fn the_shapes_are_read_as_written() {
        assert_eq!(stages("T | where a"), Some(vec!["T", "where a"]));
        assert_eq!(stages("T | where a == \"x\""), None);
        assert_eq!(where_name("where a == 1"), Some("a"));
        assert_eq!(where_name("where a >= 1"), Some("a"));
        assert_eq!(where_name("extend a = 1"), None);
        assert_eq!(where_name("where a"), None, "no comparison");
        assert_eq!(where_name("where a has 1"), None, "no comparison");
        for literal in ["true", "False", "null"] {
            assert_eq!(
                where_name(&format!("where {literal} == a")),
                None,
                "{literal}"
            );
        }
        assert_eq!(assigned("c = count(), d = max(a, b)"), ["c", "d"]);
        assert_eq!(assigned("c == 1, a"), Vec::<&str>::new());
        assert!(table_columns("SecurityEvent").contains("Account"));
        assert!(table_columns("Foo_CL").is_empty());
        // Past the 24 hover lists.
        let alert = table_columns("Alert");
        assert!(alert.len() > 24 && alert.contains("Custom4"), "{alert:?}");
        assert!(table_columns("NetworkMonitoring").contains("SubnetId1"));
    }

    /// `typo` holds the engine's near-miss bound: a name of one or two characters is no typo.
    #[test]
    fn typo_holds_a_name_longer_than_two() {
        let none: [Diagnostic; 0] = [];
        // The engine's bound: one edit is a near miss of a name of three characters, not of
        // two or one.
        assert!(near_miss(1, "abc") && !near_miss(1, "ab") && !near_miss(1, "a"));
        assert!(near_miss(2, "abcde") && !near_miss(2, "abcd"));
        assert!(table_columns("W3CIISLog").contains("sIP"));
        assert!(
            typo_fault("W3CIISLog | where sIx == 1", &none).is_some(),
            "three"
        );
        let text = "W3CIISLog | where sIx == 1";
        assert_eq!(typo_fault(text, &analysis(text)), None);
        for short in [
            "W3CIISLog | where sI == 1",
            "AADAgentRiskEvents | where Ix == 1",
            "AADAgentRiskEvents | where I == 1",
        ] {
            assert_eq!(typo_fault(short, &none), None, "{short}");
        }
    }

    /// `summarized` holds an aggregate of one column, and no other.
    #[test]
    fn summarized_holds_aggregates_of_one_column() {
        let none: [Diagnostic; 0] = [];
        let text = SEEDS[14];
        assert_eq!(summarized_fault(text, &analysis(text)), None);
        assert!(summarized_fault(text, &none).is_some());
        for named in [
            "SecurityEvent | summarize c = count() by Account | where c > 1",
            "SecurityEvent | summarize c = count() by Account | where Account > 1",
            "SecurityEvent | summarize count() by Account | where b > 1",
            "SecurityEvent | summarize c = count() by tostring(Account) | where b > 1",
            "SecurityEvent | summarize c = count() | where b > 1",
            "Foo_CL | summarize c = count() by a | where b > 1",
            "SecurityEvent | summarize c = arg_max(TimeGenerated, EventID) by Account | where b > 1",
            "SecurityEvent | summarize c = arg_max(TimeGenerated, *) by Account | where b > 1",
            "SecurityEvent | summarize c = argmin(TimeGenerated, EventID) by Account | where b > 1",
            "SecurityEvent | summarize c = take_any(*) by Account | where b > 1",
            "SecurityEvent | summarize c = any(EventID, Computer) by Account | where b > 1",
            "SecurityEvent | summarize c = percentiles(EventID, 50) by Account | where b > 1",
            "SecurityEvent | summarize c = percentilesw(EventID, a, 50) by Account | where b > 1",
            "SecurityEvent | summarize c = count(), d = arg_max(a, *) by Account | where b > 1",
            "SecurityEvent | summarize c = max(*) by Account | where b > 1",
            "SecurityEvent | summarize c = count() + 1 by Account | where b > 1",
            "SecurityEvent | summarize c = max(tolong(a)) by Account | where b > 1",
        ] {
            assert_eq!(summarized_fault(named, &none), None, "{named}");
        }
        // Every aggregate of one column is held, one beside another too.
        for function in ONE_COLUMN {
            let text = format!(
                "SecurityEvent | summarize c = {function}(EventID) by Account | where b > 1"
            );
            assert!(summarized_fault(&text, &none).is_some(), "{text}");
            assert_eq!(summarized_fault(&text, &analysis(&text)), None, "{text}");
        }
        let two =
            "SecurityEvent | summarize c = count(), d = dcount(a, 2) by Account | where b > 1";
        assert!(summarized_fault(two, &none).is_some());
        assert_eq!(summarized_fault(two, &analysis(two)), None);
    }

    #[test]
    fn each_check_fails_on_an_answer_that_breaks_it() {
        let none: [Diagnostic; 0] = [];
        let text = SEEDS[0];
        assert_eq!(typo_fault(text, &analysis(text)), None);
        assert!(typo_fault(text, &none).is_some());
        assert_eq!(
            typo_fault("SecurityEvent | where Account == 1", &none),
            None
        );
        // A real column: its typo, derived, is an unknown column.
        let text = SEEDS[1];
        assert!(asim_columns("_Im_NetworkSession").contains("SrcIpAddr"));
        assert!(asim_columns("SecurityEvent").is_empty());
        assert_eq!(typo_fault(text, &analysis(text)), None);
        assert_eq!(
            typo_fault("Foo_CL | where Account == 1", &none),
            None,
            "no table"
        );
        let text = SEEDS[2];
        assert_eq!(datatable_fault(text, &analysis(text)), None);
        assert!(datatable_fault(text, &none).is_some());
        assert_eq!(
            datatable_fault("datatable(a:string)[\"x\"] | where a == 1", &none),
            None
        );
        let text = SEEDS[13];
        assert_eq!(datatable_fault(text, &analysis(text)), None);
        let said = [finding(codes::KQL_UNKNOWN_COLUMN, "'a' is not a column")];
        assert!(
            datatable_fault(text, &said).is_some(),
            "a declared column told none"
        );
        let text = SEEDS[3];
        assert_eq!(distinct_fault(text, &analysis(text)), None);
        assert!(distinct_fault(text, &none).is_some());
        let unknown_table = "Foo_CL | distinct a | where b > 1";
        assert_eq!(
            distinct_fault(unknown_table, &none),
            None,
            "a table not in the catalogue"
        );
        let told = [finding(
            codes::KQL_WHERE_NOT_FIRST,
            "`where` is not the first operator",
        )];
        for text in &SEEDS[4..9] {
            assert_eq!(made_fault(text, &analysis(text)), None, "{text}");
            assert!(made_fault(text, &told).is_some(), "{text}");
        }
        assert_eq!(
            made_fault("Foo_CL | distinct a | where a > 1", &told),
            None,
            "not made"
        );
        let text = SEEDS[9];
        assert_eq!(narrowed_fault(text, &analysis(text)), None);
        let join = [finding(
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT,
            "project first",
        )];
        assert!(narrowed_fault(text, &join).is_some());
        let text = SEEDS[10];
        assert_eq!(arg_max_fault(text, &analysis(text)), None);
        assert!(arg_max_fault(text, &none).is_some());
        let own = "NetworkMonitoring | summarize arg_max(TimeGenerated, *) by SubnetId | where SubnetId1 == 1";
        assert_eq!(
            arg_max_fault(own, &none),
            None,
            "a column of the table's own"
        );
        let text = SEEDS[11];
        assert_eq!(term_fault(text, &analysis(text)), None);
        assert!(term_fault(text, &none).is_some());
        let escaped = "SecurityEvent | where Account : \"x\\\" has y\"";
        assert_eq!(term_fault(escaped, &none), None, "an escaped quote");
        let text = "union SecurityEvent Syslog";
        assert_eq!(union_fault(text, &analysis(text)), None);
        assert!(union_fault(text, &none).is_some());
        let text = SEEDS[12];
        assert_eq!(quoted_fault(text), None);
        assert_eq!(
            sorted_codes(&[finding("b", "x"), finding("a", "y")]),
            ["a", "b"]
        );
    }
}
