//! The options of the tabular operators, held to the catalog's
//! (`data/catalogs/kql/core/operator-options.toml`) as Kusto holds them
//! (#3439): an option name an operator does not have, a value its option does
//! not take, `render`'s chart type and its `with` properties, and a join
//! condition's `$left` and `$right`. Names and most values are exact; a
//! `hint.*` value and a boolean are not, as in Kusto.

use super::in_other_case;
use crate::parser::reserved::names_column;
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode};
use crate::{Catalog, OperatorOption};
use opentide_core::{Diagnostic, LineIndex, Range, codes, suggest};
use rowan::{GreenNodeData, NodeOrToken, TextRange, TextSize};

/// The operators whose grammar takes an option of any name, so that every
/// name they have is in the catalog: any other is an error. `union`'s own
/// `__` names (`__isFuzzy`) Kusto takes too.
const NAMED: &[&str] = &["join", "lookup", "union", "parse", "parse-where", "scan"];

/// The options Kusto's parser takes after `externaldata`, beside the hints:
/// any other is an error. None is documented, and `with (...)` holds the
/// operator's properties.
const EXTERNALDATA: &[&str] = &[
    "__crossCluster",
    "__crossDB",
    "__id",
    "__isFuzzy",
    "__noWithSource",
    "__packedColumn",
    "__sourceColumnIndex",
    "bagexpansion",
    "bin_legacy",
    "cycles",
    "decodeblocks",
    "expandoutput",
    "force_remote",
    "isfuzzy",
    "kind",
    "with_itemindex",
    "with_match_id",
    "with_source",
    "with_step_name",
    "withsource",
];

/// The operator an option's node belongs to, as the catalog names it.
fn operator_name(kind: K) -> Option<&'static str> {
    Some(match kind {
        K::JOIN_OPERATOR => "join",
        K::LOOKUP_OPERATOR => "lookup",
        K::UNION_OPERATOR => "union",
        K::PARSE_OPERATOR => "parse",
        K::PARSE_WHERE_OPERATOR => "parse-where",
        K::SUMMARIZE_OPERATOR => "summarize",
        K::DISTINCT_OPERATOR => "distinct",
        K::SORT_OPERATOR => "sort",
        K::EVALUATE_OPERATOR => "evaluate",
        K::MV_EXPAND_OPERATOR => "mv-expand",
        K::MAKE_SERIES_OPERATOR => "make-series",
        K::REDUCE_OPERATOR => "reduce",
        K::SCAN_OPERATOR => "scan",
        K::RENDER_OPERATOR => "render",
        // `search`'s `kind` the parser checks; the other operators' options
        // Kusto does not check either (`partition`, `top`, `getschema`).
        _ => return None,
    })
}

/// The rows of `op`'s options, `op` being the catalog's own name.
fn rows<'c>(catalog: &'c Catalog, op: &'c str) -> impl Iterator<Item = &'c OperatorOption> + Clone {
    catalog.options.iter().filter(move |r| r.operator == op)
}

/// What the pass reads beside the nodes: the query, its lines, the catalog.
struct Query<'q> {
    source: &'q str,
    lines: &'q LineIndex<'q>,
    catalog: &'q Catalog,
}

impl Query<'_> {
    /// The text at `range`.
    fn text(&self, range: TextRange) -> &str {
        self.source
            .get(usize::from(range.start())..usize::from(range.end()))
            .unwrap_or_default()
    }

    fn range(&self, range: TextRange) -> Range {
        super::range_of(self.lines, range)
    }
}

/// The first token of `green`, which starts at `at`: its kind, text and
/// range. A node never starts with trivia (the parser leaves it between
/// nodes), so this is a name's or a value's first word. Read from the green
/// tree, which makes nothing: rowan makes a node or token at each read of the
/// syntax tree, and options are in many queries.
fn first_token(green: &GreenNodeData, at: TextSize) -> Option<(K, &str, TextRange)> {
    match green.children().next()? {
        NodeOrToken::Token(t) => Some((
            <Lang as rowan::Language>::kind_from_raw(t.kind()),
            t.text(),
            TextRange::at(at, t.text_len()),
        )),
        NodeOrToken::Node(n) => first_token(n, at),
    }
}

/// The range of the last child node of `green` (which starts at `at`) that
/// `pick` takes by its kind, and the node.
fn child_node(
    green: &GreenNodeData,
    mut at: TextSize,
    pick: impl Fn(K) -> bool,
) -> Option<(&GreenNodeData, TextRange)> {
    let mut found = None;
    for child in green.children() {
        if let NodeOrToken::Node(n) = child
            && pick(<Lang as rowan::Language>::kind_from_raw(n.kind()))
        {
            found = Some((n, TextRange::at(at, n.text_len())));
        }
        at += child.text_len();
    }
    found
}

/// Every finding on the operators' options in `nodes`, the nodes of
/// `source`.
// unproved(library): it walks rowan's nodes, which Verus cannot read, and asks
// a function below of each
pub(super) fn check(
    nodes: &[SyntaxNode],
    source: &str,
    lines: &LineIndex,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    let query = Query {
        source,
        lines,
        catalog,
    };
    for node in nodes {
        let kind = node.kind();
        let property = kind == K::NAMED_ARGUMENT;
        if !matches!(
            kind,
            K::OPERATOR_OPTION | K::HINT_OPTION | K::MV_OPTION | K::NAMED_ARGUMENT
        ) {
            match kind {
                K::RENDER_OPERATOR => chart(node, &query, out),
                K::NAME_REF => join_side(node, &query, out),
                _ => {}
            }
            continue;
        }
        let Some(parent) = node.parent() else {
            continue;
        };
        if property && parent.kind() != K::RENDER_WITH {
            continue;
        }
        let green = node.green();
        let start = node.text_range().start();
        let Some(name) = first_token(green, start) else {
            continue;
        };
        if !matches!(parent.kind(), K::TOP_OPERATOR | K::EXTERNALDATA_EXPRESSION)
            && name.1 != "hint.shufflekey"
        {
            given_twice(node, &parent, name, &query, out);
        }
        if property {
            render_property(green, start, name, &query, out);
        } else if let Some(op) = operator_name(parent.kind()) {
            option(green, start, name, op, &query, out);
        } else if !unchecked(node, &parent, name.1) && !of_externaldata(&parent, name, &query, out)
        {
            word_in_brackets(green, start, name.1, &query, out);
        }
    }
}

/// Whether `name`, the option `node` of `parent`, needs no check of its value:
/// Kusto takes any for `partition`'s and those of `externaldata`'s `with` list,
/// and the parser reports a wrong `kind` of `search`.
// unproved(vendor): which options are left unchecked is Kusto's to say; the
// cases of tests/operator_options.rs have its verdicts
fn unchecked(node: &SyntaxNode, parent: &SyntaxNode, name: &str) -> bool {
    parent.kind() == K::PARTITION_OPERATOR
        || parent.kind() == K::SEARCH_OPERATOR && name == "kind"
        || parent.kind() == K::EXTERNALDATA_EXPRESSION
            && (parent.green().children().take(node.index()))
                .any(|c| <Lang as rowan::Language>::kind_from_raw(c.kind()) == K::WITH_KW)
}

/// An error for the option `name`, before the columns of an `externaldata`,
/// that Kusto does not know, and whether there is one. A wrong hint the parser
/// reports.
// unproved(vendor): which options it takes is Kusto's to say; the cases of
// tests/operator_options.rs have its verdicts
fn of_externaldata(
    parent: &SyntaxNode,
    (kind, text, range): (K, &str, TextRange),
    query: &Query<'_>,
    out: &mut Vec<Diagnostic>,
) -> bool {
    let wrong = parent.kind() == K::EXTERNALDATA_EXPRESSION
        && kind != K::HINT_NAME
        && !EXTERNALDATA.contains(&text);
    if wrong {
        out.push(Diagnostic::error(
            codes::KQL_PARSE_ERROR,
            format!("`{text}` is not an option of `externaldata`: write a property in `with (...)`, after the source"),
            query.range(range),
        ));
    }
    wrong
}

/// An error when the options just before `node`, in the same list of
/// `parent`, name its option (`name`) already: Kusto takes each once
/// (KS180), but `hint.shufflekey`, which may name several columns, and
/// `render`'s properties too. A comma between two is no break (`reduce by x
/// with threshold=0.1, threshold=0.2`). `top` and `externaldata` Kusto does
/// not hold to it, nor two lists of one operator (`reduce kind=source by x
/// with kind=source`).
fn given_twice(
    node: &SyntaxNode,
    parent: &SyntaxNode,
    name: (K, &str, TextRange),
    query: &Query<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let property = node.kind() == K::NAMED_ARGUMENT;
    let mut given = false;
    for sibling in parent.green().children().take(node.index()) {
        match sibling {
            NodeOrToken::Token(t) => {
                let kind = <Lang as rowan::Language>::kind_from_raw(t.kind());
                if !matches!(kind, K::WHITESPACE | K::COMMENT | K::COMMA) {
                    given = false;
                }
            }
            NodeOrToken::Node(n) => {
                let kind = <Lang as rowan::Language>::kind_from_raw(n.kind());
                let same_list = if property {
                    kind == K::NAMED_ARGUMENT
                } else {
                    matches!(kind, K::OPERATOR_OPTION | K::HINT_OPTION | K::MV_OPTION)
                };
                if !same_list {
                    given = false;
                } else if first_token(n, TextSize::default()).is_some_and(|w| w.1 == name.1) {
                    given = true;
                }
            }
        }
    }
    if given {
        out.push(Diagnostic::error(
            codes::KQL_PARSE_ERROR,
            format!("`{}` is given twice: an option is given once", name.1),
            query.range(name.2),
        ));
    }
}

/// `name=value` after an operator: the name, then the value. `green` is the
/// option's node, which starts at `start`.
// unproved(vendor): which options an operator has is Kusto's to say; the cases
// of tests/operator_options.rs have its verdicts
fn option(
    green: &GreenNodeData,
    start: TextSize,
    (kind, text, range): (K, &str, TextRange),
    op: &str,
    query: &Query<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let row = rows(query.catalog, op).find(|r| r.name == text);
    if row.is_none()
        && kind != K::HINT_NAME
        && NAMED.contains(&op)
        && !(op == "union" && text.starts_with("__"))
    {
        let what = format!("`{text}` is not an option of `{op}`");
        let names = rows(query.catalog, op)
            .filter(|r| r.place.as_deref() != Some("with"))
            .map(|r| r.name.as_str());
        out.push(named(what, text, names, query.range(range)));
        return;
    }
    if word_in_brackets(green, start, text, query, out) {
        return;
    }
    if let (Some(row), Some(value)) = (row, child_node(green, start, |k| k == K::OPTION_VALUE)) {
        check_value(row, op, value, query, out);
    }
}

/// An error for a value in brackets where the option `name` does not name a
/// column (`getschema kind=['csl']`), and whether there is one. Kusto reads a
/// column there, and refuses the query when the table has none of that name
/// (KS142). Where it has one, the option still means nothing by it.
// unproved(vendor): which options name a column is Kusto's to say; each has a
// case in tests/operator_options.rs
fn word_in_brackets(
    green: &GreenNodeData,
    start: TextSize,
    name: &str,
    query: &Query<'_>,
    out: &mut Vec<Diagnostic>,
) -> bool {
    let Some((value, range)) = child_node(green, start, |k| k == K::OPTION_VALUE) else {
        return false;
    };
    let bracketed = first_token(value, range.start())
        .is_some_and(|(kind, ..)| matches!(kind, K::QUOTED_IDENT | K::L_BRACKET));
    let wrong = bracketed && !names_column(name);
    if wrong {
        out.push(Diagnostic::error(
            codes::KQL_PARSE_ERROR,
            format!(
                "`{}` is a column, and `{name}` takes none: write the value without brackets",
                query.text(range)
            ),
            query.range(range),
        ));
    }
    wrong
}

/// An error that `text` is not one of `candidates`: a case error when one
/// differs only in case, else with the closest as its suggestion.
fn named<'a>(
    what: String,
    text: &str,
    candidates: impl Iterator<Item = &'a str> + Clone,
    range: Range,
) -> Diagnostic {
    if let Some(meant) = candidates.clone().find(|c| c.eq_ignore_ascii_case(text)) {
        return in_other_case(codes::KQL_PARSE_ERROR, what, meant, range);
    }
    let d = Diagnostic::error(codes::KQL_PARSE_ERROR, what, range);
    match suggest::closest(text, candidates) {
        Some(s) => d.with_suggestion(s.to_string()),
        None => d,
    }
}

/// The value `value` (a node whose text is the value, and its range) of
/// `row`'s option of `op`, held to the row's kind.
fn check_value(
    row: &OperatorOption,
    op: &str,
    (value, range): (&GreenNodeData, TextRange),
    query: &Query<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let Some((first, _, _)) = first_token(value, range.start()) else {
        // No value: the parser says so.
        return;
    };
    let text = query.text(range);
    let name = &row.name;
    // A keyword (`kind=where`) the parser has refused already, in general terms:
    // what the option takes says more, in the same place of the list, whose
    // first is the syntax error.
    let mut wrong = |d: Diagnostic| {
        let refused = |o: &&mut Diagnostic| o.code == codes::KQL_PARSE_ERROR && o.range == d.range;
        match out.iter_mut().find(refused) {
            Some(o) => *o = d,
            None => out.push(d),
        }
    };
    let what = match row.kind.as_deref() {
        Some("enum") => {
            if row.numbers && number(text)
                || row
                    .values
                    .iter()
                    .any(|v| v == text || (row.ignore_case && v.eq_ignore_ascii_case(text)))
            {
                return;
            }
            let what = format!(
                "`{text}` is not a value of `{op} {name}`: it takes {}",
                expected(&row.values)
            );
            let values = row.values.iter().map(String::as_str);
            wrong(named(what, text, values, query.range(range)));
            return;
        }
        Some("boolean") if first != K::BOOLEAN => {
            format!("`{op} {name}` takes `true` or `false`, not `{text}`")
        }
        Some("integer") if !integer(text) => {
            format!("`{op} {name}` takes a whole number, not `{text}`")
        }
        _ => return,
    };
    wrong(Diagnostic::error(
        codes::KQL_PARSE_ERROR,
        what,
        query.range(range),
    ));
}

/// Whether `text` is an integer literal as Kusto takes one for an option: a
/// sign against it (`-1`, `+2`), decimal or hexadecimal (`0x10`); not `- 3`,
/// `1.5` or `3s`.
fn integer(text: &str) -> bool {
    let digits = text.strip_prefix(['-', '+']).unwrap_or(text);
    match digits
        .strip_prefix("0x")
        .or_else(|| digits.strip_prefix("0X"))
    {
        Some(hex) => !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit()),
        None => !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()),
    }
}

/// Whether `text` is a number literal as Kusto takes one for an option: a
/// sign against it, then an integer (`-1`, `0x10`) or a real (`1.5`, `1.`,
/// `1e3`); not `.5`, `1e` or `- 1`.
fn number(text: &str) -> bool {
    let digits = text.strip_prefix(['-', '+']).unwrap_or(text);
    digits.starts_with(|c: char| c.is_ascii_digit())
        && (integer(digits) || digits.parse::<f64>().is_ok())
}

/// `a`, `a or b`, or `one of a, b, c`, each in backticks.
fn expected(values: &[String]) -> String {
    let quoted: Vec<String> = values.iter().map(|v| format!("`{v}`")).collect();
    match quoted.as_slice() {
        [one] => one.clone(),
        [a, b] => format!("{a} or {b}"),
        _ => format!("one of {}", quoted.join(", ")),
    }
}

/// `render`'s chart type: the words after `render`, as written
/// (`3Dchart` is one name).
fn chart(node: &SyntaxNode, query: &Query<'_>, out: &mut Vec<Diagnostic>) {
    let mut at = node.text_range().start();
    let mut range: Option<TextRange> = None;
    let mut children = node.green().children();
    // The node starts with `render` (`render_operator`).
    if let Some(render) = children.next() {
        at += render.text_len();
    }
    for child in children {
        let len = child.text_len();
        let kind = <Lang as rowan::Language>::kind_from_raw(child.kind());
        if kind == K::IDENT {
            let here = TextRange::at(at, len);
            range = Some(range.map_or(here, |r| r.cover(here)));
        } else if kind != K::WHITESPACE {
            break;
        }
        at += len;
    }
    let Some(range) = range else {
        // No chart type: the parser says so.
        return;
    };
    let Some(charts) = rows(query.catalog, "render").find(|r| r.place.as_deref() == Some("value"))
    else {
        return;
    };
    let text = query.text(range);
    if charts.values.iter().any(|v| v == text) {
        return;
    }
    let what = format!(
        "`{text}` is not a chart type of `render`: it takes {}",
        expected(&charts.values)
    );
    let values = charts.values.iter().map(String::as_str);
    out.push(named(what, text, values, query.range(range)));
}

/// A `render … with (name=value)` property, `green`, which starts at
/// `start`: its name, then its value.
fn render_property(
    green: &GreenNodeData,
    start: TextSize,
    (_, text, range): (K, &str, TextRange),
    query: &Query<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let properties = rows(query.catalog, "render").filter(|r| r.place.as_deref() == Some("with"));
    let Some(row) = properties.clone().find(|r| r.name == text) else {
        let what = format!("`{text}` is not a property of `render`");
        let names = properties.map(|r| r.name.as_str());
        out.push(named(what, text, names, query.range(range)));
        return;
    };
    if let Some(value) = child_node(green, start, |_| true) {
        check_value(row, "render", value, query, out);
    }
}

/// `$left` and `$right` are the only sides of a join condition, spelt so:
/// any other `$` name in a `join` or `lookup` is an error. `node` is a name,
/// read from the green tree so that the other names cost no allocation.
fn join_side(node: &SyntaxNode, query: &Query<'_>, out: &mut Vec<Diagnostic>) {
    let Some((_, text, range)) = first_token(node.green(), node.text_range().start()) else {
        return;
    };
    if !text.starts_with('$') || matches!(text, "$left" | "$right") {
        return;
    }
    if !node
        .ancestors()
        .any(|a| matches!(a.kind(), K::JOIN_OPERATOR | K::LOOKUP_OPERATOR))
    {
        return;
    }
    let what = format!("`{text}` is not a side of a join: write `$left` or `$right`");
    let sides = ["$left", "$right"].into_iter();
    out.push(named(what, text, sides, query.range(range)));
}
