//! What the conditions of a document refer to (sigma-1.0, "Condition grammar"): the search
//! identifiers they name and the patterns they select, the identifiers no condition reaches, the
//! Sigma 1 aggregation, and `all of them`.
//!
//! The walk kept the references of the conditions (a name or a selector each), outside any
//! aggregation: this reads those and the identifiers of the section, never the conditions' trees.
//!
//! Proved: [`glob`], the pattern match, is the workspace's one glob (`opentide_core::datasets`):
//! the leftmost-segment match equals the reference glob `wild`, in work linear in the two lengths.
//! The rest of the walk mirrors the condition grammar of sigma-1.0, held by the unit tests.
//!
//! Verus: proved in #4147

use crate::Dialect;
use crate::ast;
use crate::attributes::{Ctx, Top};
use crate::catalog::Document;
use crate::check::Sink;
use crate::model::{self, Doc, Shape, Type};
use crate::search::{Id, identifiers, section_of};
use crate::syntax::SyntaxKind as K;
use foldhash::HashMap;
use opentide_core::datasets::glob_matches;
#[cfg(verus_keep_ghost)]
use opentide_core::datasets::{glob_tokens, wild};
use opentide_core::suggest::Candidates;
use opentide_core::{ByteSpan, Severity, codes};
use opentide_parse::ast::AstNode as _;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The steps a document's pattern matching may take before it gives up: past it a pattern is
/// taken to match something, so that no finding rests on work the check did not do. Bounds a
/// document of many identifiers and many patterns with a wildcard inside.
pub(crate) const MATCH_BUDGET: usize = 4_000_000;

/// The candidate visits a document's suggestions for unknown identifiers may make (ADR 0014 §3:
/// one suggestion visits every identifier): past it a reference is reported without one, so a
/// condition of thousands of unknown names over thousands of identifiers is not quadratic.
pub(crate) const SUGGEST_BUDGET: usize = 200_000;

thread_local! {
    /// The identifiers a pattern with a wildcard inside was scanned against: [`scanned`].
    static SCANNED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The suggestions computed for an unknown identifier: [`suggested`].
    static SUGGESTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one identifier scanned against a pattern, in tests (ADR 0014 §7).
#[inline]
fn count_scan() {
    #[cfg(test)]
    SCANNED.set(SCANNED.get() + 1);
}

/// Counts one suggestion computed for an unknown identifier, in tests.
#[inline]
fn count_suggestion() {
    #[cfg(test)]
    SUGGESTED.set(SUGGESTED.get() + 1);
}

/// How many suggestions this thread computed for an unknown identifier.
#[cfg(test)]
pub(crate) fn suggested() -> usize {
    SUGGESTED.get()
}

/// How many identifiers this thread scanned against a pattern.
#[cfg(test)]
pub(crate) fn scanned() -> usize {
    SCANNED.get()
}

/// Whether an aggregation is a `count`: the word, read as YAML reads it (`\x63ount` is
/// `count`), and its parenthesis.
fn is_count(aggregation: &ast::Aggregation) -> bool {
    aggregation.l_paren_token().is_some()
        && aggregation
            .function()
            .is_some_and(|function| model::word(function.text()) == "count")
}

/// The condition checks of a detection rule or a filter.
pub(crate) fn check(ctx: &Ctx, kind: Document, top: &[Top], doc: &Doc, sink: &mut Sink) {
    // Sigma 1's aggregation: parsed so the tree is whole, and nothing after the pipe is read.
    for aggregation in &doc.aggregations {
        let span = model::span(aggregation.syntax().text_range());
        let (severity, why) = match ctx.dialect {
            Dialect::Standard => (
                Severity::Error,
                "Sigma 2 removed it: use a correlation rule",
            ),
            // A HarfangLab tenant refuses `count()` (#4196); the other aggregations are not
            // documented either way.
            Dialect::HarfangLab if is_count(aggregation) => (
                Severity::Error,
                "Sigma 2 removed it, and HarfangLab refuses `count()`",
            ),
            Dialect::HarfangLab => (
                Severity::Warning,
                "Sigma 2 removed it, and HarfangLab does not publish its support",
            ),
        };
        sink.add(
            codes::SIGMA_AGGREGATION,
            severity,
            span,
            format!("an aggregation after a condition is Sigma 1 syntax: {why}"),
        );
    }
    let Some((_, map)) = section_of(kind, top) else {
        return;
    };
    // The condition's own type: a string, or a list of strings; a filter's is one string.
    if let Some(entry) = model::get(&map, "condition") {
        let expected = if kind == Document::Filter {
            "a string in a filter"
        } else {
            "a string, or a list of strings"
        };
        match Shape::of(entry.value()) {
            Shape::Condition(_) | Shape::Alias(_) => {}
            Shape::Seq(seq) if kind == Document::Filter => sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                model::span(seq.text_range()),
                format!("`condition` is {expected}, not a list"),
            ),
            Shape::Seq(seq) => {
                let items =
                    model::items_at(&seq, |item, node| (item, model::span(node.text_range())));
                if items.is_empty() {
                    sink.error(
                        codes::SIGMA_ATTRIBUTE_TYPE,
                        model::span(seq.text_range()),
                        format!("`condition` is {expected}, not an empty list"),
                    );
                }
                for (item, whole) in items {
                    if !matches!(item, Shape::Condition(_) | Shape::Alias(_)) {
                        sink.error(
                            codes::SIGMA_ATTRIBUTE_TYPE,
                            // An item of nothing (`-`) has no text of its own: its dash has.
                            item.span().unwrap_or(whole),
                            "a condition is a string".to_owned(),
                        );
                    }
                }
            }
            // Nothing, or an anchor or a tag alone: PyYAML's null (or an empty string).
            Shape::Missing => sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                model::key_of(&entry)
                    .map_or_else(|| model::span(entry.syntax().text_range()), |k| k.1),
                format!("`condition` has no value: it is {expected}"),
            ),
            Shape::Scalar(s) if s.ty == Type::Null => sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                s.span,
                format!("`condition` is {expected}, not null"),
            ),
            other => sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                other.span().unwrap_or_else(|| ByteSpan::new(0, 0)),
                format!("`condition` is {expected}"),
            ),
        }
    }
    if doc.conditions.is_empty() {
        return;
    }
    let ids = identifiers(kind, &map);
    references(&ids, doc, sink);
}

/// The identifiers the conditions name and select.
#[expect(
    clippy::too_many_lines,
    reason = "one pass over the references, each report beside its test"
)]
fn references(ids: &[Id], doc: &Doc, sink: &mut Sink) {
    let mut by_name: HashMap<&str, usize> = HashMap::default();
    for (i, id) in ids.iter().enumerate() {
        // The last of a repeated key, as PyYAML keeps it.
        by_name.insert(id.name.as_str(), i);
    }
    // The identifiers in order of name, for the prefix of a pattern (`selection_*`).
    let mut sorted: Vec<usize> = (0..ids.len()).collect();
    sorted.sort_by(|&a, &b| ids[a].name.cmp(&ids[b].name));
    let names: Vec<&str> = sorted.iter().map(|&i| ids[i].name.as_str()).collect();
    let plain = sorted
        .iter()
        .filter(|&&i| !ids[i].name.starts_with('_'))
        .count();
    // Marks over `sorted`: a difference array, so a prefix pattern costs two searches.
    let mut marks: Vec<i64> = vec![0; sorted.len() + 1];
    let mut used = vec![false; ids.len()];
    let mut patterns: HashMap<String, bool> = HashMap::default();
    let mut budget = MATCH_BUDGET;
    let mut gave_up = false;
    let mut suggestions: Option<Candidates> = None;
    // What each unknown name was suggested, once however often the conditions write it, within a
    // budget of candidate visits.
    let mut near: HashMap<String, Option<usize>> = HashMap::default();
    let mut suggest_budget = SUGGEST_BUDGET;
    for reference in &doc.refs {
        match reference {
            ast::CondExpr::NameRef(r) => {
                let Some(token) = r.name_token() else {
                    continue;
                };
                let name = &*model::word(token.text());
                match by_name.get(name) {
                    Some(&i) => {
                        if let Some(u) = used.get_mut(i) {
                            *u = true;
                        }
                    }
                    None => {
                        let nearest = match near.get(name) {
                            Some(&known) => known,
                            None => {
                                // A suggestion visits every identifier and reads the name.
                                let cost = ids.len() + name.len();
                                let found = if suggest_budget < cost {
                                    None
                                } else {
                                    suggest_budget -= cost;
                                    count_suggestion();
                                    suggestions
                                        .get_or_insert_with(|| {
                                            Candidates::new(ids.iter().map(|id| id.name.as_str()))
                                        })
                                        .closest(name)
                                };
                                near.insert(name.to_owned(), found);
                                found
                            }
                        };
                        let near = nearest.and_then(|i| ids.get(i)).map(|id| id.name.as_str());
                        sink.suggest(
                            codes::SIGMA_UNKNOWN_IDENTIFIER,
                            Severity::Error,
                            model::span(token.text_range()),
                            format!(
                                "the condition names `{name}`, which `detection` does not define"
                            ),
                            near,
                        );
                    }
                }
            }
            ast::CondExpr::OfExpr(of) => {
                let Some(target) = of.target() else {
                    continue;
                };
                let target_span = model::span(target.text_range());
                let them = target.kind() == K::THEM_KW;
                if them && of.quantifier().is_some_and(|q| q.kind() == K::ALL_KW) {
                    sink.hint(
                        codes::SIGMA_ALL_OF_THEM,
                        model::span(of.syntax().text_range()),
                        "`all of them` stops anyone adding a filter downstream: name a pattern, `all of selection*`"
                            .to_owned(),
                    );
                }
                let pattern = if them {
                    ""
                } else {
                    &*model::word(target.text())
                };
                let key = if them {
                    "them".to_owned()
                } else {
                    pattern.to_owned()
                };
                let matched = match patterns.get(&key) {
                    Some(&known) => known,
                    None => {
                        let found = if them {
                            // Every identifier from the first on: the decrement at the end
                            // of the run would fall past the last one, which no read reaches.
                            // The `_` names it marks too are never reported unused anyway.
                            marks[0] += 1;
                            plain > 0
                        } else {
                            select(
                                pattern,
                                ids,
                                &sorted,
                                &names,
                                plain,
                                &mut marks,
                                &mut used,
                                &mut budget,
                                &mut gave_up,
                            )
                        };
                        patterns.insert(key, found);
                        found
                    }
                };
                if !matched {
                    let shown = if them { "them" } else { pattern };
                    sink.error(
                        codes::SIGMA_PATTERN_MATCHES_NONE,
                        target_span,
                        format!("`{shown}` matches no search identifier of the detection"),
                    );
                }
            }
            _ => {}
        }
    }
    // The marks of the prefix patterns, in sorted order.
    let mut running = 0;
    for (pos, &i) in sorted.iter().enumerate() {
        running += marks.get(pos).copied().unwrap_or(0);
        if running > 0
            && let Some(u) = used.get_mut(i)
        {
            *u = true;
        }
    }
    if gave_up {
        return;
    }
    for (i, id) in ids.iter().enumerate() {
        // Only the last of a repeated key is the detection's (the repeat is reported).
        if by_name.get(id.name.as_str()) == Some(&i)
            && !id.name.starts_with('_')
            && !used.get(i).copied().unwrap_or(true)
        {
            sink.warning(
                codes::SIGMA_UNUSED_IDENTIFIER,
                id.span,
                format!("no condition uses the search identifier `{}`", id.name),
            );
        }
    }
}

/// Whether `pattern` matches an identifier, and marks the ones it matches. A pattern with its one
/// `*` last is a range of the sorted names; any other is a scan, within the budget.
#[expect(
    clippy::too_many_arguments,
    reason = "the state of one document's matching, passed down rather than kept in a type of its own"
)]
fn select(
    pattern: &str,
    ids: &[Id],
    sorted: &[usize],
    names: &[&str],
    plain: usize,
    marks: &mut [i64],
    used: &mut [bool],
    budget: &mut usize,
    gave_up: &mut bool,
) -> bool {
    let stars = pattern.matches('*').count();
    if stars == 0 {
        return match ids.iter().rposition(|id| id.name == pattern) {
            Some(i) => {
                if let Some(u) = used.get_mut(i) {
                    *u = true;
                }
                true
            }
            None => false,
        };
    }
    if stars == 1
        && let Some(prefix) = pattern.strip_suffix('*')
    {
        let first = names.partition_point(|&n| n < prefix);
        // The names that start with the prefix are adjacent in order: find where they stop.
        let (mut lo, mut hi) = (first, sorted.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if names.get(mid).is_some_and(|n| n.starts_with(prefix)) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let end = lo;
        if end <= first {
            return false;
        }
        // `_` names are matched only by a pattern that starts with `_`: a bare `*` leaves them.
        if prefix.is_empty() && plain == 0 {
            return false;
        }
        if let Some(m) = marks.get_mut(first) {
            *m += 1;
        }
        if let Some(m) = marks.get_mut(end) {
            *m -= 1;
        }
        return true;
    }
    // A wildcard inside: scan the names.
    let mut any = false;
    for (i, id) in ids.iter().enumerate() {
        if *budget < pattern.len() + id.name.len() {
            *gave_up = true;
            return true;
        }
        *budget -= pattern.len() + id.name.len();
        count_scan();
        if id.name.starts_with('_') && !pattern.starts_with('_') {
            continue;
        }
        if glob(pattern, &id.name) {
            any = true;
            if let Some(u) = used.get_mut(i) {
                *u = true;
            }
        }
    }
    any
}

/// Whether `name` matches `pattern`, `*` standing for any run of characters.
///
/// The workspace's one glob, `opentide_core::datasets::glob_matches` (#2635): the pattern is its
/// literal texts between the stars, the first must start the name, the last must end it, and each
/// text between is found at its leftmost occurrence after the one before. The leftmost occurrence
/// leaves the most room for the texts after it, so greedy is complete, and no star is ever
/// backtracked to (a glob that does is quadratic: `a*aaa…ab` against `aaa…`).
///
/// Proved (#4147): the answer is the reference glob `wild` of the pattern's bytes, a star matching
/// any run of bytes and every other byte itself, which over UTF-8 is the match by characters (a
/// literal's bytes are found only where its characters are). The work, counted in the kernel's
/// `glob_scan`, is at most `6 × (pattern + name + 1)`, linear in the two lengths together, so
/// `scan`'s budget, which charges each call `pattern + name`, bounds the work it lets through up
/// to that constant.
#[verus_spec(r =>
    ensures
        r == wild(glob_tokens(pattern.spec_bytes()), name.spec_bytes()),
)]
pub(crate) fn glob(pattern: &str, name: &str) -> bool {
    glob_matches(pattern, name)
}

#[cfg(test)]
mod tests {
    use crate::{Dialect, findings};
    use opentide_core::codes;

    /// The condition findings of a detection of `searches` (each `name: {a: 1}`) under `condition`.
    fn found(searches: &[&str], condition: &str) -> Vec<(&'static str, String)> {
        let mut source = String::from("title: t\nlogsource:\n  product: linux\ndetection:\n");
        for s in searches {
            source.push_str(&format!("  {s}:\n    a: 1\n"));
        }
        source.push_str(&format!("  condition: {condition}\n"));
        findings(&source, Dialect::Standard)
            .into_iter()
            .filter(|f| {
                [
                    codes::SIGMA_UNUSED_IDENTIFIER,
                    codes::SIGMA_PATTERN_MATCHES_NONE,
                    codes::SIGMA_UNKNOWN_IDENTIFIER,
                ]
                .contains(&f.code)
            })
            .map(|f| (f.code, f.message))
            .collect()
    }

    fn none(pattern: &str) -> (&'static str, String) {
        (
            codes::SIGMA_PATTERN_MATCHES_NONE,
            format!("`{pattern}` matches no search identifier of the detection"),
        )
    }

    fn unused(name: &str) -> (&'static str, String) {
        (
            codes::SIGMA_UNUSED_IDENTIFIER,
            format!("no condition uses the search identifier `{name}`"),
        )
    }

    #[test]
    fn them_and_a_bare_star_leave_the_underscore_identifiers() {
        assert_eq!(found(&["_s"], "1 of them"), [none("them")]);
        assert_eq!(found(&["s"], "1 of them"), []);
        assert_eq!(found(&["_s"], "1 of *"), [none("*")]);
        assert_eq!(found(&["sel"], "1 of *"), []);
        // A pattern that starts with `_` takes them.
        assert_eq!(found(&["_s"], "1 of _s*"), []);
        // A pattern whose `*` is not last follows the same rule.
        assert_eq!(found(&["_sel"], "1 of *el"), [none("*el")]);
        assert_eq!(found(&["sel"], "1 of *el"), []);
        assert_eq!(found(&["_sel"], "1 of _*l"), []);
    }

    #[test]
    fn a_prefix_pattern_uses_only_the_names_it_starts() {
        assert_eq!(
            found(&["sel1", "sel2", "zzz"], "1 of sel*"),
            [unused("zzz")]
        );
        assert_eq!(
            found(&["aa", "sel1", "zzz"], "1 of sel*"),
            [unused("aa"), unused("zzz")]
        );
    }

    #[test]
    fn a_long_pattern_over_a_long_name_is_within_the_budget() {
        // The scan costs the two lengths added: 4,101 here, far below the budget (their product
        // would be past it).
        let name = "s".repeat(2000);
        let pattern = format!("{}*{}", "a".repeat(1000), "b".repeat(1100));
        assert_eq!(
            found(&[&name], &format!("1 of {pattern}")),
            [none(&pattern), unused(&name)]
        );
    }

    /// The type findings of the condition of a detection of one `selection`.
    fn condition_type(condition: &str) -> Vec<(String, String)> {
        let source = format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  selection:\n    a: 1\n  condition:{condition}\n"
        );
        findings(&source, Dialect::Standard)
            .into_iter()
            .filter(|f| f.code == codes::SIGMA_ATTRIBUTE_TYPE)
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.message, at.to_owned())
            })
            .collect()
    }

    #[test]
    fn a_condition_is_a_string_or_a_list_of_strings() {
        // Properties alone are no value: a null condition, as `condition:` is, which pySigma
        // refuses. It has no text of its own, so the finding is at the key.
        for empty in [" &a", " !!null", ""] {
            assert_eq!(
                condition_type(empty),
                [(
                    "`condition` has no value: it is a string, or a list of strings".to_owned(),
                    "condition".to_owned()
                )],
                "{empty:?}"
            );
        }
        assert_eq!(
            condition_type(" []"),
            [(
                "`condition` is a string, or a list of strings, not an empty list".to_owned(),
                "[]".to_owned()
            )]
        );
        // A key spelt with an escape is the condition, to the parser as to the checks
        // (opentide#4312): its `~` is a null, and its `5` a condition naming `5`.
        let rule = |key: &str, value: &str| {
            let source = format!(
                "title: t\nlogsource:\n  product: linux\ndetection:\n  selection:\n    a: 1\n  {key}: {value}\n"
            );
            findings(&source, Dialect::Standard)
                .into_iter()
                .map(|f| (f.code, f.message))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            rule("\"\\x63ondition\"", "~"),
            [(
                codes::SIGMA_ATTRIBUTE_TYPE,
                "`condition` is a string, or a list of strings, not null".to_owned()
            )]
        );
        assert_eq!(
            rule("\"\\x63ondition\"", "5"),
            [
                (
                    codes::SIGMA_UNKNOWN_IDENTIFIER,
                    "the condition names `5`, which `detection` does not define".to_owned()
                ),
                (
                    codes::SIGMA_UNUSED_IDENTIFIER,
                    "no condition uses the search identifier `selection`".to_owned()
                ),
            ]
        );
        assert_eq!(rule("\"\\x63ondition\"", "5"), rule("condition", "5"));
        assert_eq!(condition_type("\n    - selection\n    - selection"), []);
        assert_eq!(
            condition_type("\n    - selection\n    - [a]"),
            [("a condition is a string".to_owned(), "[a]".to_owned())]
        );
        assert_eq!(
            condition_type("\n    a: b"),
            [(
                "`condition` is a string, or a list of strings".to_owned(),
                "a: b".to_owned()
            )]
        );
    }

    #[test]
    fn them_marks_every_plain_identifier_used() {
        assert_eq!(found(&["a", "b", "c"], "1 of them"), []);
        assert_eq!(found(&["a", "b", "c"], "1 of them and 1 of b*"), []);
        assert_eq!(found(&["_a", "b"], "1 of them"), []);
    }

    #[test]
    fn the_suggestion_budget_is_spent_by_identifiers_and_name_added() {
        // 996 identifiers and names of 4 characters: each suggestion costs 1,000, so the budget
        // pays for exactly 200, the last with nothing left over.
        let mut source = String::from("title: t\nlogsource:\n  product: linux\ndetection:\n");
        for i in 0..996 {
            source.push_str(&format!("  s{i}:\n    - a\n"));
        }
        let names = (0..210)
            .map(|i| format!("u{i:03}"))
            .collect::<Vec<_>>()
            .join(" or ");
        source.push_str(&format!("  condition: 1 of s* or {names}\n"));
        let before = super::suggested();
        let unknown = findings(&source, Dialect::Standard)
            .into_iter()
            .filter(|f| f.code == codes::SIGMA_UNKNOWN_IDENTIFIER)
            .count();
        assert_eq!(super::suggested() - before, 200);
        assert_eq!(unknown, 210);
    }

    #[test]
    fn a_scan_that_the_budget_pays_exactly_still_runs() {
        use opentide_parse::ast::AstNode as _;
        let root = crate::parse("ab: 1\n").root;
        let entry = root
            .descendants()
            .find_map(crate::ast::MappingEntry::cast)
            .expect("an entry");
        let ids = [super::Id {
            name: "ab".to_owned(),
            span: opentide_core::ByteSpan::new(0, 2),
            entry,
        }];
        let (mut marks, mut used) = (vec![0; 2], vec![false]);
        // `a*b` over `ab` costs 3 + 2.
        let (mut budget, mut gave_up) = (5, false);
        let matched = super::select(
            "a*b",
            &ids,
            &[0],
            &["ab"],
            1,
            &mut marks,
            &mut used,
            &mut budget,
            &mut gave_up,
        );
        assert!(matched);
        assert!(!gave_up);
        assert_eq!(budget, 0);
        assert_eq!(used, [true]);
        // One short, and the scan gives up.
        let (mut budget, mut gave_up) = (4, false);
        let mut used = vec![false];
        assert!(super::select(
            "a*b",
            &ids,
            &[0],
            &["ab"],
            1,
            &mut marks,
            &mut used,
            &mut budget,
            &mut gave_up,
        ));
        assert!(gave_up);
        assert_eq!(used, [false]);
    }
}
