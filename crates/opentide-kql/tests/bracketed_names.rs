//! `['f']` is the name `f` wherever a query names something (#4879): each query of the corpus
//! means what it did when its names are bracketed. So is `[ 'f' ]`, with any blanks, comments
//! and kind of string (#4938).

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_kql::inspect::tree;
use opentide_kql::{Dialect, SyntaxKind as K, SyntaxToken, analyze, shape::shape};

/// The nodes a name is a token of, and which Kusto reads with a bracketed one.
const NAMED: &[K] = &[
    K::AS_OPERATOR,
    K::DATATABLE_COLUMN,
    K::FACET_OPERATOR,
    K::FORK_BRANCH,
    K::FUNCTION_CALL,
    K::LET_STATEMENT,
    K::NAMED_ARGUMENT,
    K::NAME_REF,
    K::PARAMETER,
    K::PARSE_COLUMN,
    K::PARTITION_OPERATOR,
    K::RANGE_OPERATOR,
    K::SCAN_STEP,
    K::TABLE_COLUMN,
    K::TABLE_REF,
];

/// Whether `token` is a name a query may bracket. A word Kusto keeps for itself is no name
/// until it is (`typeof(long)`, `$left`), and a property of `render` is an option's own.
fn is_name(token: &SyntaxToken) -> bool {
    let word = token.text();
    let inside = |kind: K| {
        token
            .parent_ancestors()
            .skip(1)
            .any(|node| node.kind() == kind)
    };
    let in_typeof = || {
        token
            .parent_ancestors()
            .skip(1)
            .find(|node| node.kind() == K::FUNCTION_CALL)
            .and_then(|call| call.first_token())
            .is_some_and(|name| name.text() == "typeof")
    };
    token.kind() == K::IDENT
        && token
            .parent()
            .is_some_and(|node| NAMED.contains(&node.kind()))
        && !word.starts_with('$')
        && !matches!(
            word,
            "typeof" | "time" | "datetime" | "long" | "int" | "real" | "bool"
        )
        && !inside(K::RENDER_OPERATOR)
        && !in_typeof()
        && !in_range(token)
}

/// The `range` of `make-series … in range(…)`, a word of the operator and no name.
fn in_range(token: &SyntaxToken) -> bool {
    token
        .parent_ancestors()
        .find(|node| node.kind() == K::FUNCTION_CALL)
        .filter(|call| call.first_token().as_ref() == Some(token))
        .and_then(|call| call.parent())
        .is_some_and(|node| node.kind() == K::MAKE_SERIES_OPERATOR)
}

/// How a query may write a bracketed name: what stands before it and after it.
const FORMS: [(&str, &str); 6] = [
    ("['", "']"),
    ("[ \"", "\" ]"),
    ("[@'", "']"),
    ("[h@\"", "\"]"),
    ("[```", "```]"),
    ("[ // 'it'\n'", "' // ]\n]"),
];

/// `text` with every name bracketed as `form` does, and how many are.
fn bracketed(text: &str, form: (&str, &str)) -> (String, usize) {
    let mut out = String::with_capacity(text.len() * 2);
    let mut names = 0;
    for token in tree(text)
        .descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
    {
        if is_name(&token) {
            names += 1;
            out.push_str(form.0);
            out.push_str(token.text());
            out.push_str(form.1);
        } else {
            out.push_str(token.text());
        }
    }
    (out, names)
}

/// What the engine says of `text`, without where: the findings, the tables, the columns made.
fn said(text: &str) -> (Vec<(String, String)>, Vec<String>, Vec<String>) {
    let findings = analyze(text, Dialect::Sentinel)
        .diagnostics
        .into_iter()
        .map(|d| (d.code, d.message))
        .collect();
    let shape = shape(text).unwrap_or_default();
    let names = |names: Vec<(String, _)>| names.into_iter().map(|(name, _)| name).collect();
    (findings, names(shape.tables), names(shape.defined))
}

#[test]
fn a_query_means_the_same_with_its_names_bracketed() {
    let mut names = 0;
    let mut queries = 0;
    let mut wrong = Vec::new();
    for path in corpus_files::corpus("kql", 300) {
        let text = std::fs::read_to_string(&path).unwrap();
        if analyze(&text, Dialect::Sentinel)
            .diagnostics
            .iter()
            .any(|d| {
                // What stands after an operator nobody knows is no name to be sure of.
                matches!(d.code.as_str(), "kql_parse_error" | "kql_unknown_operator")
            })
        {
            continue;
        }
        queries += 1;
        let plain = said(&text);
        for form in FORMS {
            let (other, count) = bracketed(&text, form);
            names += count;
            let same = said(&other);
            if plain != same {
                wrong.push(format!(
                    "{}\n{other}\n  {plain:?}\n  {same:?}",
                    path.display()
                ));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {queries}:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
    assert!(
        names > 12_000 && queries > 200,
        "{names} names in {queries} queries"
    );
}
