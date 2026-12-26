//! `['x']` reads the same wherever the lexer cut it (#5430): after a keyword used as a column,
//! and after an option's value, where it is cut as `[`, a string and `]`. A query may hold any
//! number of such places, and the parser reads them in two passes at most.

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_kql::inspect::{
    parse_count, parse_error_count, parse_error_kinds, pass_count, pass_verdicts, tree,
};
use opentide_kql::{Dialect, SyntaxKind as K, SyntaxNode, analyze};

/// The kinds and texts of `node`, without where it stands.
fn outline(node: &SyntaxNode) -> String {
    node.descendants_with_tokens()
        .map(|element| match element {
            rowan::NodeOrToken::Node(node) => format!("({:?}", node.kind()),
            rowan::NodeOrToken::Token(token) if token.kind() == K::WHITESPACE => String::new(),
            rowan::NodeOrToken::Token(token) => format!(" {:?} {}", token.kind(), token.text()),
        })
        .collect()
}

/// The outlines of the smallest nodes of `source` that hold a bracket, sorted.
fn bracketed_nodes(source: &str) -> Vec<String> {
    let holds = |node: &SyntaxNode| node.text().to_string().contains("['");
    let mut found: Vec<String> = tree(source)
        .descendants()
        .filter(|node| holds(node) && !node.children().any(|child| holds(&child)))
        .map(|node| outline(&node))
        .collect();
    found.sort();
    found
}

/// A query of `n` places of one kind.
type Places = fn(usize) -> String;

const PLACES: [(&str, Places); 5] = [
    ("a keyword column", |n| {
        format!(
            "SecurityEvent | where {}",
            vec!["step ['a'] == 1"; n].join(" and ")
        )
    }),
    ("the column `on`", |n| {
        format!(
            "SecurityEvent | where {}",
            vec!["on ['a'] == 1"; n].join(" and ")
        )
    }),
    ("after an option's value", |n| {
        format!("SecurityEvent{}", " | mv-expand kind=array ['x']".repeat(n))
    }),
    ("a joined table", |n| {
        format!(
            "SecurityEvent{}",
            " | join kind=inner ['SecurityEvent'] on a".repeat(n)
        )
    }),
    ("a parsed column", |n| {
        format!("SecurityEvent | parse a with{}", " \"x\" ['b']".repeat(n))
    }),
];

#[test]
fn any_number_of_places_reads_as_one_does() {
    for (name, build) in PLACES {
        let one = bracketed_nodes(&build(1));
        assert!(!one.is_empty(), "{name}");
        for n in [1, 5, 50] {
            let source = build(n);
            let findings = analyze(&source, Dialect::Sentinel).diagnostics;
            assert!(findings.is_empty(), "{name}, {n}: {findings:?}");
            let mut expected: Vec<String> = (0..n).flat_map(|_| one.clone()).collect();
            expected.sort();
            assert_eq!(bracketed_nodes(&source), expected, "{name}, {n}");
        }
    }
}

#[test]
fn twenty_thousand_places_are_parsed_in_two_passes() {
    for (name, build) in &PLACES[2..] {
        let source = build(20_000);
        let (parsed, before) = (parse_count(), pass_count());
        assert_eq!(parse_error_count(&source), 0, "{name}");
        assert_eq!(parse_count() - parsed, 1, "{name}");
        assert!(pass_count() - before <= 2, "{name}");
    }
}

/// The second pass gives the usual tree shape. Where the first hit a limit, the second says
/// nothing for sure, and the first is returned with its brackets as they were cut.
#[test]
fn a_parse_that_hits_a_limit_keeps_its_first_pass() {
    let place = "T | mv-expand kind=array ['x']";
    let brackets = |source: &str| {
        tree(source)
            .descendants_with_tokens()
            .filter(|element| element.kind() == K::L_BRACKET)
            .count()
    };
    assert_eq!(brackets(place), 0);
    let deep = format!(
        "{place} | extend y = {}1{}",
        "(".repeat(2_000),
        ")".repeat(2_000)
    );
    assert!(!parse_error_kinds(&deep).is_empty());
    let passes = pass_count();
    assert_eq!(brackets(&deep), 1);
    assert_eq!(pass_count() - passes, 2);
}

/// A query that does not read has its usual shape too: the second pass is returned when both
/// passes refuse the text.
#[test]
fn a_broken_query_has_its_usual_shape() {
    let query = |name: &str| format!("T | mv-expand kind=array {name} | where a ==");
    let broken = query("['x']");
    assert_eq!(parse_error_count(&broken), 1);
    let kinds = |source: &str| -> Vec<K> {
        tree(source)
            .descendants_with_tokens()
            .map(|element| element.kind())
            .collect()
    };
    assert!(kinds(&broken).contains(&K::QUOTED_IDENT));
    assert!(!kinds(&broken).contains(&K::L_BRACKET));
}

/// One query for each construct that takes a name, with its names bracketed.
const CONSTRUCTS: [&str; 18] = [
    "['T']",
    "T | as ['n']",
    "datatable(['c']:int)[1]",
    "T | facet by ['a'], ['b']",
    "T | fork ['b'] = (take 1) (count)",
    "T | fork (take 1) ['b'] = (count)",
    "T | extend x = ['f'](['a'])",
    "let ['v'] = 1; print ['v']",
    "T | evaluate ['p'](['n'] = 1)",
    "declare query_parameters(['p']:int = 1); T",
    "T | parse ['a'] with \"x\" ['c']:int",
    "T | partition by ['a'] (take 1)",
    "range ['x'] from 1 to 2 step 1",
    "T | scan with (step ['s']: true;)",
    "T | project ['a'] = ['b']",
    "database('d').['T']",
    "T | join kind=inner ['database']('d').['T'] on ['a']",
    "union ['cluster']('c').['database']('d').['T'], ['U']",
];

/// What may stand before a construct, to make the first pass note a place.
const BEFORE: [&str; 3] = [
    "",
    "let z = T | mv-expand kind=array ['x']; ",
    "let z = T | where step ['a'] == 1; ",
];

fn agree(source: &str) {
    let (first, second) = pass_verdicts(source);
    assert!(
        second.is_none_or(|second| second == first),
        "{source}: {first}, {second:?}"
    );
}

#[test]
fn both_passes_say_the_same() {
    for construct in CONSTRUCTS {
        for before in BEFORE {
            let source = format!("{before}{construct}");
            assert_eq!(parse_error_count(&source), 0, "{source}");
            agree(&source);
            // Cut short at each character, for the queries that do not read.
            for (end, _) in source.char_indices() {
                agree(source.split_at(end).0);
            }
        }
    }
    for path in corpus_files::corpus("kql", 300) {
        let text = std::fs::read_to_string(&path).unwrap();
        agree(&text);
        for before in &BEFORE[1..] {
            agree(&format!("{before}{text}"));
        }
        agree(&format!("{text}\n| mv-expand kind=array ['x']"));
        agree(&format!("{text}\n| where step ['a'] == 1"));
    }
}

#[test]
fn a_bracketed_name_reads_where_a_keyword_or_a_value_stands_before_it() {
    for source in [
        "T | where step ['a']",
        "T | where step ['a'] == 1",
        "T | mv-expand kind=array ['x']",
        "T | parse a with \"x\" ['b']",
        "T | join kind=inner ['database']('d').T on a",
        "T | join kind=inner ['database']('d').['T'] on a",
        "T | join kind=inner ['cluster']('c').['database']('d').['T'] on a",
        "T | union kind=inner ['f'](), U",
        "let v = database('d').[x]; T",
    ] {
        assert_eq!(parse_error_count(source), 0, "{source}");
    }
}

#[test]
fn a_bracketed_name_is_still_refused_where_it_was() {
    for source in [
        // An index is not called, as `a['f'](1)` is not.
        "T | where step ['a'](1) == 1",
        "T | where a.['x\ny'](1) == 1",
        // Kusto closes a string at a line break, so neither is a name.
        "T | project ['a\nb']",
        "T | project [ 'a\nb' ]",
        "T | project [ // c\n 'a\nb' ]",
        "T | mv-expand kind=array [ 'a\nb' ]",
        // A value after a value, and no index.
        "declare query_parameters(a:int = 1 ['x']); T",
    ] {
        assert_ne!(parse_error_count(source), 0, "{source}");
    }
}

#[test]
fn the_brackets_of_a_dynamic_literal_are_a_list() {
    let root = tree("print dynamic(['x'])");
    assert_eq!(parse_error_count("print dynamic(['x'])"), 0);
    assert!(
        root.descendants_with_tokens()
            .all(|element| !matches!(element.kind(), K::QUOTED_IDENT | K::INDEX_EXPR))
    );
}
