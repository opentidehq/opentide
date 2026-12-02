//! Falco expands a rule's lists as text before it parses the condition
//! (`resolve_list`). The analysis reads the expansion off the AST of the
//! condition it already has, where the lists' items only stand in for their
//! names among a list's items (#1612): held here to the parse of the
//! expanded text, its spans mapped back, over libs' inputs, the corpus and
//! the public rules, each with its neighbours (every third text), each under
//! the default rules' lists and under block lists named after the items of
//! its own lists, with items of every kind (none, bare, with a space,
//! quoted, escaped, unclosed, naming another list).

mod common;

use common::all_texts;
use opentide_falco::{debug_expansion, debug_lower, parser::Expr};

/// The bare items of the lists of `e`: the names a block list can take.
fn list_items(e: &Expr, out: &mut Vec<String>) {
    match e {
        Expr::And(c, _) | Expr::Or(c, _) => c.iter().for_each(|c| list_items(c, out)),
        Expr::Not(c, _) => list_items(c, out),
        Expr::Binary { right, .. } => list_items(right, out),
        Expr::List(values, _) => out.extend(values.iter().map(|(v, _)| v.clone())),
        _ => {}
    }
}

/// The items a block list gets, by its number.
fn items(n: usize, other: &str) -> Vec<String> {
    let kinds: [&[&str]; 15] = [
        &["'x y'", "z"],
        &[r#""a\x41""#],
        &[r#""a\" b""#],
        &[r#""a" b"#],
        &["'q"],
        &[],
        &["x"],
        &["a b"],
        &["x", "y z", "w"],
        &["\"q\""],
        &["a\\b"],
        &["(x"],
        &[other],
        &["x\ty"],
        &[""],
    ];
    kinds[n % kinds.len()]
        .iter()
        .map(|s| (*s).to_owned())
        .collect()
}

/// `(read off the AST, parsed again, disagreements)` over `texts`.
fn compare(texts: &[String]) -> (usize, usize, Vec<String>) {
    let (mut in_place, mut parsed, mut wrong) = (0, 0, Vec::new());
    for (n, text) in texts.iter().enumerate() {
        let Ok(ast) = debug_lower(text, true) else {
            continue;
        };
        let mut names = Vec::new();
        list_items(&ast, &mut names);
        names.retain(|name| name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'));
        let mut cases = vec![Vec::new()];
        if let Some(first) = names.first() {
            let other = names.last().cloned().unwrap_or_default();
            let lists: Vec<(String, Vec<String>)> = names
                .iter()
                .enumerate()
                .map(|(i, name)| (name.clone(), items(n + i, &other)))
                .collect();
            cases.push(vec![(first.clone(), items(n, &other))]);
            cases.push(lists);
        }
        for lists in cases {
            let Some((from_ast, from_parse)) = debug_expansion(text, &lists) else {
                continue;
            };
            match from_ast {
                Some(ast) => {
                    in_place += 1;
                    if Ok(&ast) != from_parse.as_ref() {
                        wrong.push(format!(
                            "{text:?} {lists:?}\n  ast:   {ast:?}\n  parse: {from_parse:?}"
                        ));
                    }
                }
                None => parsed += 1,
            }
        }
    }
    (in_place, parsed, wrong)
}

#[test]
fn the_expansion_read_off_the_ast_is_the_parse_of_the_expanded_text() {
    // Every third text: the neighbours of one text are much alike, and
    // each text is expanded under three sets of lists.
    let texts: Vec<String> = all_texts().into_iter().step_by(3).collect();
    let chunk = texts.len().div_ceil(4);
    let results: Vec<(usize, usize, Vec<String>)> = std::thread::scope(|s| {
        let runs: Vec<_> = texts
            .chunks(chunk)
            .map(|c| s.spawn(|| compare(c)))
            .collect();
        runs.into_iter().map(|r| r.join().unwrap()).collect()
    });
    let in_place: usize = results.iter().map(|r| r.0).sum();
    let parsed: usize = results.iter().map(|r| r.1).sum();
    let wrong: Vec<&String> = results.iter().flat_map(|r| &r.2).collect();
    assert!(
        wrong.is_empty(),
        "{} of {in_place}:\n{}",
        wrong.len(),
        wrong
            .iter()
            .take(10)
            .map(|w| w.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(in_place > 10_000 && parsed > 3_000, "{in_place} {parsed}");
}
