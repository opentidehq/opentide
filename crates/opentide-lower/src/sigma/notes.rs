//! What the session is told of a rule beside its module: the connectives and stages that its text
//! has, which `seal` looks for in the module, and what the module leaves out and why.
//!
//! What is proved: telling it leaves the session's plans as they were, and each place told of is
//! the one its part of the text has.

use opentide_core::ByteSpan;
use opentide_sigma::rule::{Condition, Correlation, Document, Expr, Of, Search, What, Word};
use vstd::prelude::*;

use super::detection::{Added, for_rule, is_for, too_many};
use super::search::{DEEP, first, reached};
use crate::seal::Connective;
use crate::session::Session;

/// Tells the session what the file's text has: each condition and correlation is a stage, and each
/// operator a connective.
#[verus_spec(
    ensures
        final(session).named() == old(session).named(),
        final(session).alone() == old(session).alone(),
        final(session).cuts() == old(session).cuts(),
)]
pub(super) fn tell_document(session: &mut Session<'_>, document: &Document) {
    if document.action.is_some() {
        // It is one box.
        session.stage(document.at);
        return;
    }
    let (searches, conditions) = match &document.what {
        What::Detection(of) => (&of.searches, &of.conditions),
        What::Filter(of) => (&of.searches, &of.conditions),
        What::Correlation(of) => {
            session.stage(of.at);
            return;
        }
    };
    proof_decl! { let ghost start = *session; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= searches@.len(),
            session.keeps(start),
        decreases searches@.len() - i,
    ))]
    while i < searches.len() {
        tell_search(session, &searches[i].of);
        i += 1;
    }
    // A filter of several conditions is one question, about no one of them: `condition` as a
    // whole is its stage.
    match conditions.at {
        Some(at) if conditions.of.len() > 1 && matches!(document.what, What::Filter(_)) => {
            session.stage(at);
        }
        _ => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= conditions.of@.len(),
                    session.keeps(start),
                decreases conditions.of@.len() - i,
            ))]
            while i < conditions.of.len() {
                session.stage(conditions.of[i].at);
                tell(session, &conditions.of[i].expr);
                i += 1;
            }
        }
    }
}

/// Tells the session every connective of an expression.
#[verus_spec(
    ensures
        final(session).keeps(*old(session)),
    decreases *expr,
)]
fn tell(session: &mut Session<'_>, expr: &Expr) {
    match expr {
        Expr::Or(_, of) => tell_chain(session, expr, Connective::Any, of.as_slice()),
        Expr::And(_, of) => tell_chain(session, expr, Connective::All, of.as_slice()),
        Expr::Not(_, of) => {
            let places = vec![expr_at(of)];
            session.connective(expr_at(expr), Connective::Not, places.as_slice());
            tell(session, of);
        }
        Expr::Selector { .. } | Expr::Name(_) | Expr::Unread(_) => {}
    }
}

/// Tells it those of a chain of one operator.
#[verus_spec(
    requires
        (*expr matches Expr::Or(_, of) && of@ == parts@) || (*expr matches Expr::And(_, of) && of@ == parts@),
    ensures
        final(session).keeps(*old(session)),
    decreases *expr, 0nat,
)]
fn tell_chain(session: &mut Session<'_>, expr: &Expr, what: Connective, parts: &[Expr]) {
    let mut places: Vec<ByteSpan> = Vec::with_capacity(parts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        places.push(expr_at(&parts[i]));
        i += 1;
    }
    session.connective(expr_at(expr), what, places.as_slice());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            session.keeps(*old(session)),
            (*expr matches Expr::Or(_, of) && of@ == parts@) || (*expr matches Expr::And(_, of) && of@ == parts@),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        tell(session, &parts[i]);
        i += 1;
    }
}

/// Tells it those of a search: a map is an AND, a list of maps an OR, and `|all` an AND of the
/// values.
#[verus_spec(
    ensures
        final(session).keeps(*old(session)),
    decreases *what,
)]
fn tell_search(session: &mut Session<'_>, what: &Of) {
    match what {
        Of::Every(at, fields) => {
            if fields.len() > 1 {
                let mut places: Vec<ByteSpan> = Vec::with_capacity(fields.len());
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= fields@.len(),
                    decreases fields@.len() - i,
                ))]
                while i < fields.len() {
                    places.push(fields[i].at);
                    i += 1;
                }
                session.connective(*at, Connective::All, places.as_slice());
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= fields@.len(),
                    session.keeps(*old(session)),
                decreases fields@.len() - i,
            ))]
            while i < fields.len() {
                let field = &fields[i];
                if field.values.len() > 1 && has_all(&field.modifiers) {
                    let mut places: Vec<ByteSpan> = Vec::with_capacity(field.values.len());
                    let mut k = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            k <= field.values@.len(),
                        decreases field.values@.len() - k,
                    ))]
                    while k < field.values.len() {
                        places.push(field.values[k].at);
                        k += 1;
                    }
                    session.connective(field.at, Connective::All, places.as_slice());
                }
                i += 1;
            }
        }
        Of::Either(at, items) => {
            if items.len() > 1 {
                let mut places: Vec<ByteSpan> = Vec::with_capacity(items.len());
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= items@.len(),
                    decreases items@.len() - i,
                ))]
                while i < items.len() {
                    places.push(place(&items[i]));
                    i += 1;
                }
                session.connective(*at, Connective::Any, places.as_slice());
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= items@.len(),
                    session.keeps(*old(session)),
                    *what matches Of::Either(_, of) && of@ == items@,
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                tell_search(session, &items[i]);
                i += 1;
            }
        }
        Of::Keywords(..) | Of::Unread(_) => {}
    }
}

/// Whether the modifiers of an entry have `all`.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < modifiers@.len() && (#[trigger] modifiers@[i]).text@ == "all"@,
)]
fn has_all(modifiers: &[Word]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= modifiers@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] modifiers@[k]).text@ != "all"@,
        decreases modifiers@.len() - i,
    ))]
    while i < modifiers.len() {
        if modifiers[i].text.as_str() == "all" {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Where an expression is: `Expr::at`, which is not verified.
spec fn expr_place(of: Expr) -> ByteSpan {
    match of {
        Expr::Or(at, _) | Expr::And(at, _) | Expr::Not(at, _) | Expr::Unread(at) => at,
        Expr::Selector { at, .. } => at,
        Expr::Name(word) => word.at,
    }
}

/// Where a part of a search is: `Of::at`, which is not verified.
spec fn of_place(of: Of) -> ByteSpan {
    match of {
        Of::Every(at, _) | Of::Either(at, _) | Of::Keywords(at, _) | Of::Unread(at) => at,
    }
}

/// Where the predicate of a search says it is: a map or a list of one is that one.
spec fn told_place(of: Of) -> ByteSpan
    decreases of,
{
    match of {
        Of::Every(_, fields) if fields@.len() == 1 => fields@[0].at,
        Of::Either(_, items) if items@.len() == 1 => told_place(items@[0]),
        other => of_place(other),
    }
}

} // verus!

/// Where an expression is.
#[verus_spec(r =>
    ensures
        r == expr_place(*of),
)]
fn expr_at(of: &Expr) -> ByteSpan {
    match of {
        Expr::Or(at, _) | Expr::And(at, _) | Expr::Not(at, _) | Expr::Unread(at) => *at,
        Expr::Selector { at, .. } => *at,
        Expr::Name(word) => word.at,
    }
}

/// Where a part of a search is.
#[verus_spec(r =>
    ensures
        r == of_place(*of),
)]
fn of_at(of: &Of) -> ByteSpan {
    match of {
        Of::Every(at, _) | Of::Either(at, _) | Of::Keywords(at, _) | Of::Unread(at) => *at,
    }
}

/// Where the predicate of a search says it is ([`told_place`]).
#[verus_spec(r =>
    ensures
        r == told_place(*of),
    decreases *of,
)]
fn place(of: &Of) -> ByteSpan {
    match of {
        Of::Every(_, fields) if fields.len() == 1 => fields[0].at,
        Of::Either(_, items) if items.len() == 1 => place(&items[0]),
        other => of_at(other),
    }
}

/// Something that the session is told of a rule beside its module.
#[verus_verify]
pub(super) enum Note {
    /// A part of the text that the module does not have, and why.
    Left(ByteSpan, &'static str),
    /// A part of the context that was read, by its name.
    Read(String),
}

/// Tells the session, which has the plans that it had.
#[verus_spec(
    ensures
        final(session).named() == old(session).named(),
)]
pub(super) fn tell_all(session: &mut Session<'_>, notes: Vec<Note>) {
    proof_decl! { let ghost named = session.named(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            session.named() == named,
    ))]
    for note in notes {
        match note {
            Note::Left(at, why) => session.leave_out(at, why),
            Note::Read(name) => session.used(name),
        }
    }
}

/// What the module of some rules leaves out and why, and which filters of the context it reads.
/// `own` is the file's documents; a rule of another file is told in its own.
// unproved(pending #5454)
#[verus_verify(external_body)]
pub(super) fn left_out(own: &[Document], rules: &[&Document], filters: &[Added<'_>]) -> Vec<Note> {
    let mut notes = Vec::new();
    // Each rule that is lowered, and whether it is too large to be lowered with its filters.
    let sized: Vec<_> = rules
        .iter()
        .filter_map(|rule| match &rule.what {
            What::Detection(of) if rule.action.is_none() => {
                let theirs = for_rule(filters, rule, &of.logsource);
                Some((*rule, of, too_many(of, &theirs)))
            }
            _ => None,
        })
        .collect();
    for document in own {
        let Some(&(_, of, many)) = sized
            .iter()
            .find(|(rule, ..)| std::ptr::eq(*rule, document))
        else {
            continue;
        };
        if let Some(at) = of.logsource.definition {
            let why = "what must be configured for the log to exist, in words";
            notes.push(Note::Left(at, why));
        }
        if let Some(at) = of.timeframe {
            notes.push(Note::Left(
                at,
                "only the aggregations of Sigma 1 read a time frame",
            ));
        }
        unused_searches(&mut notes, &of.searches, &of.conditions.of, many, false);
    }
    for added in filters {
        // Whether each rule that the filter is for is too large: no plan of one has the filter.
        let readers: Vec<bool> = sized
            .iter()
            .filter(|(rule, of, _)| is_for(added.of, rule, &of.logsource))
            .map(|(.., many)| *many)
            .collect();
        let read = !readers.is_empty();
        if added.file.is_some() {
            if read {
                notes.push(Note::Read(added.name.clone()));
            }
        } else if read {
            let boxed = readers.iter().all(|many| *many);
            if let Some(at) = added.of.conditions.at.filter(|_| boxed) {
                notes.push(Note::Left(
                    at,
                    "the rule and its filters are too large to be lowered",
                ));
            }
            let of = &added.of.conditions.of;
            unused_searches(
                &mut notes,
                &added.of.searches,
                of,
                boxed || of.len() != 1,
                true,
            );
        } else {
            notes.push(Note::Left(added.at, "a filter for none of these rules"));
        }
    }
    notes
}

/// What the plan of a correlation does not read of its condition, and why. `more` says that it asks
/// for more than the condition does.
// unproved(pending #5454)
pub(super) fn unread_of(of: &Correlation, more: bool) -> Vec<Note> {
    let (Some(kind), Some(condition)) = (&of.kind, &of.condition) else {
        return Vec::new();
    };
    let mut notes = Vec::new();
    if more {
        let why = "`temporal_ordered` asks for all of its rules, in their order";
        notes.push(Note::Left(condition.at, why));
    } else if matches!(
        kind.text.as_str(),
        "event_count" | "temporal" | "temporal_ordered"
    ) {
        let why = "a type that counts events or rules reads no field";
        notes.extend(
            condition
                .fields
                .iter()
                .map(|field| Note::Left(field.at, why)),
        );
    }
    notes
}

/// Whether the module has a search, by its place.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Has {
    /// No condition names it.
    No,
    /// Only a part that is a box does.
    Boxed,
    Yes,
}

/// Says of each search that is not in the module why. `all_boxed` says that no condition is
/// lowered. An aggregation in a filter is a box in place of its condition; `filter` says whose
/// they are.
// unproved(pending #5454)
fn unused_searches(
    notes: &mut Vec<Note>,
    searches: &[Search],
    conditions: &[Condition],
    all_boxed: bool,
    filter: bool,
) {
    let mut has = vec![Has::No; searches.len()];
    for condition in conditions {
        let boxed = all_boxed || filter && condition.aggregation.is_some();
        note(searches, &condition.expr, 0, boxed, &mut has);
    }
    for (search, has) in searches.iter().zip(has) {
        let why = match has {
            Has::No => "no condition names this search",
            Has::Boxed => "only a part that is a box names this search",
            Has::Yes => continue,
        };
        let at = ByteSpan::new(search.name.at.start, search.of.at().end);
        notes.push(Note::Left(at, why));
    }
}

/// Notes the searches that an expression names.
// unproved(pending #5454)
fn note(searches: &[Search], expr: &Expr, deep: usize, boxed: bool, has: &mut [Has]) {
    let mut found = |all: Vec<usize>| {
        let now = if boxed { Has::Boxed } else { Has::Yes };
        for n in all {
            if let Some(one) = has.get_mut(n) {
                *one = now.max(*one);
            }
        }
    };
    let boxed = boxed || deep >= DEEP;
    match expr {
        Expr::Or(_, of) | Expr::And(_, of) => {
            for one in of {
                note(searches, one, deep + 1, boxed, has);
            }
        }
        Expr::Not(_, of) => note(searches, of, deep + 1, boxed, has),
        Expr::Name(name) => found(first(searches, &name.text).into_iter().collect()),
        Expr::Selector { pattern, .. } => found(reached(searches, pattern.as_deref())),
        Expr::Unread(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use opentide_sigma::Dialect;
    use opentide_sigma::rule;

    use super::*;
    use crate::sigma::profile;

    /// What the session is told of the file: its stages and connectives, each as the text it is at.
    fn told(source: &str) -> (Vec<String>, Vec<String>) {
        let file = rule::read(source, Dialect::Standard).expect("a file that reads");
        let mut session = Session::new(profile(), source);
        for document in &file.documents {
            tell_document(&mut session, document);
        }
        let text = |(from, to): (usize, usize)| {
            source.get(from..to).unwrap_or_default().replace('\n', "/")
        };
        let outline = session.outline();
        let stages = outline.stages.iter().map(|&at| text(at)).collect();
        let shapes = outline
            .shapes
            .iter()
            .map(|shape| {
                let parts: Vec<String> = shape.of.iter().map(|&at| text(at)).collect();
                format!(
                    "{:?} {} of {}",
                    shape.what,
                    text(shape.at),
                    parts.join(" | ")
                )
            })
            .collect();
        (stages, shapes)
    }

    fn rule_of(search: &str, condition: &str) -> String {
        format!(
            "title: r\nlogsource:\n  product: t\ndetection:\n  s:\n{search}  condition:{condition}\n"
        )
    }

    #[test]
    fn a_map_is_an_and_of_its_entries_where_it_has_several() {
        let (_, shapes) = told(&rule_of("    f: a\n    g: b\n", " s"));
        assert_eq!(shapes, ["All f: a/    g: b of f: a | g: b"]);
        let (_, shapes) = told(&rule_of("    f: a\n", " s"));
        assert_eq!(shapes, Vec::<String>::new());
    }

    #[test]
    fn the_values_of_an_all_entry_are_an_and_and_those_of_another_are_not() {
        let (_, shapes) = told(&rule_of("    f|all:\n      - a\n      - b\n", " s"));
        assert_eq!(shapes, ["All f|all:/      - a/      - b of a | b"]);
        let (_, shapes) = told(&rule_of("    f|all: a\n", " s"));
        assert_eq!(shapes, Vec::<String>::new());
        let (_, shapes) = told(&rule_of("    f|contains:\n      - a\n      - b\n", " s"));
        assert_eq!(shapes, Vec::<String>::new());
        // Beside others that are none.
        let (_, shapes) = told(&rule_of(
            "    f|contains|all:\n      - a\n      - b\n",
            " s",
        ));
        assert_eq!(shapes, ["All f|contains|all:/      - a/      - b of a | b"]);
    }

    #[test]
    fn a_list_of_maps_is_an_or_where_it_has_several_and_each_item_is_told() {
        let (_, shapes) = told(&rule_of("    - f: a\n    - g: b\n      h: c\n", " s"));
        assert_eq!(
            shapes,
            [
                "Any - f: a/    - g: b/      h: c of f: a | g: b/      h: c",
                "All g: b/      h: c of g: b | h: c",
            ]
        );
        // A list of one map has no connective of its own; its map has.
        let (_, shapes) = told(&rule_of("    - g: b\n      h: c\n", " s"));
        assert_eq!(shapes, ["All g: b/      h: c of g: b | h: c"]);
    }

    #[test]
    fn a_list_of_one_item_is_where_its_item_is() {
        // A list of one map is where the map's one entry is; one of several items is itself.
        let (_, shapes) = told(&rule_of("    - - f: a\n    - g: b\n", " s"));
        assert_eq!(
            shapes.first().map(String::as_str),
            Some("Any - - f: a/    - g: b of f: a | g: b")
        );
        let (_, shapes) = told(&rule_of("    - - f: a\n      - g: b\n    - h: c\n", " s"));
        assert_eq!(
            shapes.first().map(String::as_str),
            Some("Any - - f: a/      - g: b/    - h: c of - f: a/      - g: b | h: c")
        );
    }

    #[test]
    fn a_map_of_one_entry_is_where_its_entry_is_and_not_where_its_braces_are() {
        let (_, shapes) = told(&rule_of("    - {f: a}\n    - {g: b, h: c}\n", " s"));
        assert_eq!(
            shapes.first().map(String::as_str),
            Some("Any - {f: a}/    - {g: b, h: c} of f: a | {g: b, h: c}")
        );
    }

    #[test]
    fn each_condition_of_a_rule_is_a_stage_with_its_connectives() {
        let (stages, shapes) = told(&rule_of("    f: a\n", "\n    - s and not s\n    - s or s"));
        assert_eq!(stages, ["s and not s", "s or s"]);
        assert_eq!(
            shapes,
            [
                "All s and not s of s | not s",
                "Not not s of s",
                "Any s or s of s | s",
            ]
        );
    }

    fn filter(condition: &str) -> String {
        format!(
            "title: f\nlogsource:\n  product: t\nfilter:\n  rules: any\n  a:\n    f: 1\n  condition:{condition}\n"
        )
    }

    #[test]
    fn a_filter_of_one_condition_is_a_stage_of_it_and_one_of_several_is_one_stage() {
        let (stages, shapes) = told(&filter(" a and a"));
        assert_eq!(stages, ["a and a"]);
        assert_eq!(shapes, ["All a and a of a | a"]);
        let (stages, shapes) = told(&filter("\n    - a\n    - a or a"));
        assert_eq!(stages, ["- a/    - a or a"]);
        assert_eq!(shapes, Vec::<String>::new());
        // A rule of several conditions is a stage for each.
        let (stages, _) = told(&rule_of("    f: a\n", "\n    - s\n    - s"));
        assert_eq!(stages, ["s", "s"]);
    }

    #[test]
    fn a_part_of_a_collection_and_a_correlation_are_one_stage_each() {
        let part = format!("action: global\n{}", rule_of("    f: a\n    g: b\n", " s"));
        let (stages, shapes) = told(&part);
        assert_eq!(stages.len(), 1);
        assert!(
            stages[0].starts_with("action: global/title: r"),
            "{stages:?}"
        );
        assert_eq!(shapes, Vec::<String>::new());
        let correlation = "title: c\ncorrelation:\n  type: event_count\n  rules: [r]\n  group-by: u\n  timespan: 1m\n  condition:\n    gte: 2\n";
        let (stages, shapes) = told(correlation);
        assert_eq!(stages.len(), 1);
        assert!(
            stages[0].starts_with("correlation:/  type: event_count"),
            "{stages:?}"
        );
        assert_eq!(shapes, Vec::<String>::new());
    }

    /// A map of several fields is an AND and a list of several maps an OR: of one, neither.
    #[test]
    fn a_search_of_one_part_is_no_connective() {
        let shapes = |search: &str| told(&rule_of(search, " s")).1;
        assert_eq!(shapes("    f: a\n"), Vec::<String>::new());
        assert_eq!(shapes("    f|all: a\n"), Vec::<String>::new());
        assert_eq!(shapes("    - f: a\n"), Vec::<String>::new());
        assert_eq!(shapes("    f: a\n    g: b\n").len(), 1);
        assert_eq!(shapes("    f|all:\n      - a\n      - b\n").len(), 1);
        assert_eq!(
            shapes("    f:\n      - a\n      - b\n"),
            Vec::<String>::new()
        );
        assert_eq!(shapes("    - f: a\n    - g: b\n").len(), 1);
    }
}
