//! What the columns of a result are called, and whether a statement has a meaning.
//!
//! What is proved: each is what `results` says, for every statement.
use opentide_core::ByteSpan;
use opentide_exabeam::statements::{Function, Selected, Shows, Statement};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::names_of;
use super::column::{Column, Holds, Shown, last_named};
#[cfg(verus_keep_ghost)]
use super::given::{known_by, knows};
#[cfg(verus_keep_ghost)]
use super::glyphs::text_in;
use super::glyphs::{lower, same, starts};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Named};
#[cfg(verus_keep_ghost)]
use super::names_told::{
    asked_of, clashes, early, either, holds_shown, lemma_asked, lemma_early_shown,
    lemma_early_step, lemma_extracted_step, lemma_named_somewhere, lemma_nameless_step,
    lemma_plainly, lemma_shown_step, plain,
};
use super::patterns::{captures, takes};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, asked_names};
use crate::eql::value::decimal;

/// The heading of the only column that has no name: "count columns default to a heading
/// of `f0_`".
#[verus_verify]
const HEADING: &str = "f0_";

/// A column of a `SELECT` once more.
#[verus_spec(r => ensures r == *of)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::manual_map,
        reason = "a proof reads a match, and `map` takes a closure with no contract"
    )
)]
fn again(of: &Selected) -> Selected {
    let shows = match &of.shows {
        Shows::Star => Shows::Star,
        Shows::Field(name) => Shows::Field(name.clone()),
        Shows::Aggregate(function, Some(name)) => Shows::Aggregate(*function, Some(name.clone())),
        Shows::Aggregate(function, None) => Shows::Aggregate(*function, None),
        Shows::Extract(Some(name), pattern) => Shows::Extract(Some(name.clone()), pattern.clone()),
        Shows::Extract(None, pattern) => Shows::Extract(None, pattern.clone()),
    };
    let alias = match &of.alias {
        Some(name) => Some(name.clone()),
        None => None,
    };
    Selected { shows, alias }
}

/// The columns that a statement shows, and where it says so: those of its `SELECT`, or
/// the fields that it groups by.
#[verus_spec(r =>
    ensures
        match r {
            Some((columns, _)) => results::listed_columns(*of) == Some(columns@),
            None => results::listed_columns(*of) is None,
        },
)]
pub fn listed(of: &Statement) -> Option<(Vec<Selected>, ByteSpan)> {
    let mut columns = Vec::new();
    let mut i = 0;
    match (&of.select, &of.group) {
        (Some(select), _) => {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= select.columns@.len(),
                    columns@ == select.columns@.take(i as int),
                decreases select.columns@.len() - i,
            ))]
            while i < select.columns.len() {
                columns.push(again(&select.columns[i]));
                i += 1;
                proof! { assert(columns@ =~= select.columns@.take(i as int)); }
            }
            proof! { assert(select.columns@.take(i as int) =~= select.columns@); }
            Some((columns, select.at))
        }
        (None, Some((keys, at))) => {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= keys@.len(),
                    columns@ == keys@.take(i as int).map_values(
                        |key: String| Selected { shows: Shows::Field(key), alias: None },
                    ),
                decreases keys@.len() - i,
            ))]
            while i < keys.len() {
                columns.push(Selected {
                    shows: Shows::Field(keys[i].clone()),
                    alias: None,
                });
                i += 1;
                proof! {
                    assert(columns@ =~= keys@.take(i as int).map_values(
                        |key: String| Selected { shows: Shows::Field(key), alias: None },
                    ));
                }
            }
            proof! { assert(keys@.take(i as int) =~= keys@); }
            Some((columns, *at))
        }
        (None, None) => None,
    }
}

/// Whether a statement groups its rows.
#[verus_spec(r => ensures r == results::groups(*of))]
pub fn groups(of: &Statement) -> bool {
    if of.group.is_some() {
        return true;
    }
    if let Some(select) = &of.select {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                of.group is None,
                of.select == Some(*select),
                i <= select.columns@.len(),
                forall|a: int| 0 <= a < i ==> !((#[trigger] select.columns@[a]).shows is Aggregate),
            decreases select.columns@.len() - i,
        ))]
        while i < select.columns.len() {
            if matches!(select.columns[i].shows, Shows::Aggregate(..)) {
                return true;
            }
            i += 1;
        }
    }
    false
}

/// Whether a statement says `DISTINCT`.
#[verus_spec(r => ensures r == (of.select matches Some(select) && select.distinct))]
pub fn distinct(of: &Statement) -> bool {
    match &of.select {
        Some(select) => select.distinct,
        None => false,
    }
}

/// Whether some column is `*`.
#[verus_spec(r => ensures r == results::shows_all(columns@))]
pub fn shows_all(columns: &[Selected]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|a: int| 0 <= a < i ==> !((#[trigger] columns@[a]).shows is Star),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if matches!(columns[i].shows, Shows::Star) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some column is an extraction with no `AS`, which nothing names.
#[verus_spec(r => ensures r == results::takes_nameless(columns@))]
fn takes_nameless(columns: &[Selected]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|a: int| 0 <= a < i ==> !((#[trigger] columns@[a]).shows is Extract && columns@[a].alias is None),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if matches!(columns[i].shows, Shows::Extract(..)) && columns[i].alias.is_none() {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a column is a function of rows or an extraction, which has no name of its
/// own.
#[verus_spec(r => ensures r == results::is_made(*of))]
fn is_made(of: &Selected) -> bool {
    matches!(of.shows, Shows::Aggregate(..) | Shows::Extract(..))
}

/// Whether one column alone has no name.
#[verus_spec(r => ensures r == (results::nameless(columns@) == 1))]
fn one_nameless(columns: &[Selected]) -> bool {
    let mut count: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            count <= i,
            count == results::nameless(columns@.take(i as int)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof! { lemma_nameless_step(columns@, i as int); }
        if is_made(&columns[i]) && columns[i].alias.is_none() {
            count += 1;
        }
        i += 1;
    }
    proof! { assert(columns@.take(i as int) =~= columns@); }
    count == 1
}

/// What a column of the result is called, where a page says. `shown` has the names of
/// the extractions.
#[verus_spec(r =>
    requires
        i < columns@.len(),
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> match r {
            Some(name) => results::name_of(asked_names(k), columns@, i as int) == Some(name@),
            None => results::name_of(asked_names(k), columns@, i as int) is None,
        },
)]
pub fn name_of(shown: &Shown, columns: &[Selected], i: usize) -> Option<String> {
    match (&columns[i].alias, &columns[i].shows) {
        (Some(alias), _) => Some(alias.clone()),
        (None, Shows::Field(written)) => {
            let of = shown.column(written);
            if starts(&of.name, "$") {
                Some(written.clone())
            } else {
                Some(of.name)
            }
        }
        (None, Shows::Aggregate(..)) if one_nameless(columns) => Some(HEADING.to_owned()),
        _ => None,
    }
}

/// Some names that a statement gave, once more.
#[verus_spec(r => ensures names_of(r@) == names_of(of@))]
pub fn named_again(of: &[(String, Column)]) -> Vec<(String, Column)> {
    let mut names = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            names_of(names@) == names_of(of@).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost before = names@; }
        names.push((of[i].0.clone(), of[i].1.again()));
        i += 1;
        proof! {
            assert(names_of(names@) =~= names_of(before).push(names_of(of@)[i - 1]));
            assert(names_of(names@) =~= names_of(of@).take(i as int));
        }
    }
    proof! { assert(names_of(of@).take(i as int) =~= names_of(of@)); }
    names
}

/// The names that a statement gave, once more.
#[verus_spec(r =>
    ensures
        names_of(r.names@) == names_of(of.names@),
        r.closed == of.closed,
        super::column::before_of(r.before) == super::column::before_of(of.before),
)]
pub fn copied(of: &Shown) -> Shown {
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::manual_map, reason = "Verus reads a match, not a closure")
    )]
    let before = match &of.before {
        Some(names) => Some(named_again(names)),
        None => None,
    };
    Shown {
        names: named_again(&of.names),
        closed: of.closed,
        before,
    }
}

/// The names at hand, and those of the extractions: a filter and the clauses after it
/// read them.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> knows(r, results::with_names(k, columns@)),
)]
pub fn with_extractions(shown: &Shown, columns: &[Selected]) -> Shown {
    let mut out = copied(shown);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            out.closed == shown.closed,
            super::column::before_of(out.before) == super::column::before_of(shown.before),
            names_of(out.names@) == names_of(shown.names@) + results::extracted_names(
                columns@.take(i as int),
            ),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost before = out.names@; }
        proof! { lemma_extracted_step(columns@, i as int); }
        if let (Shows::Extract(..), Some(alias)) = (&columns[i].shows, &columns[i].alias) {
            out.names
                .push((lower(alias), Column::new(alias.clone(), Holds::Text)));
            proof! {
                assert(names_of(out.names@) =~= names_of(before).push((
                    meaning::lower(alias@),
                    Named { name: alias@, holds: Holds::Text, unsaid: None, other: None },
                )));
            }
        }
        i += 1;
        proof! {
            assert(names_of(out.names@) =~= names_of(shown.names@) + results::extracted_names(
                columns@.take(i as int),
            ));
        }
    }
    proof! { assert(columns@.take(i as int) =~= columns@); }
    out
}

/// What a filter reads by a name that `AS` gives to a column: the field, or what the
/// rows have under the name. No page says which.
#[verus_spec(r =>
    requires
        of.alias matches Some(name) && name@ == alias@,
    ensures
        r.means() == results::early_name(known_by(*shown, None, None), *of),
)]
fn named_early(shown: &Shown, of: &Selected, alias: &str) -> Column {
    proof! { lemma_asked(*shown); }
    if let Shows::Field(written) = &of.shows {
        let from = shown.column(written);
        proof! { assert(from.means() == meaning::field_of(asked_of(*shown), written@)); }
        if from.unsaid.is_none() && from.other.is_none() {
            return from.or("alias_in_where", alias);
        }
    }
    Column::unsaid(alias, "alias_in_where")
}

/// The names that a filter may read: those at hand, and the ones that `AS` gives in its
/// own statement, of which no page says whether it knows them.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> knows(
            r,
            Known { shown: k.shown + results::early_names(k, columns@), ..k },
        ),
)]
pub fn with_early(shown: &Shown, columns: &[Selected]) -> Shown {
    let mut out = copied(shown);
    let mut i = 0;
    proof_decl! { let ghost known = known_by(*shown, None, None); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            out.closed == shown.closed,
            super::column::before_of(out.before) == super::column::before_of(shown.before),
            known == known_by(*shown, None, None),
            names_of(out.names@) == names_of(shown.names@) + results::early_names(
                known,
                columns@.take(i as int),
            ),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost before = out.names@; }
        proof! { lemma_early_step(known, columns@, i as int); }
        if let (false, Some(alias)) = (
            matches!(columns[i].shows, Shows::Extract(..)),
            &columns[i].alias,
        ) {
            proof! { lemma_named_somewhere(names_of(shown.names@), meaning::lower(alias@)); }
            if !shown.has(alias) && matches!(Column::of_event(alias).holds, Holds::Unknown) {
                let of = named_early(shown, &columns[i], alias);
                out.names.push((lower(alias), of));
                proof! {
                    assert(names_of(out.names@) =~= names_of(before).push(
                        early(known, columns@[i as int]),
                    ));
                }
            }
        }
        i += 1;
        proof! {
            assert(names_of(out.names@) =~= names_of(shown.names@) + results::early_names(
                known,
                columns@.take(i as int),
            ));
        }
    }
    proof! {
        assert(columns@.take(i as int) =~= columns@);
        assert forall|k: Known| #[trigger] knows(*shown, k) implies knows(
            out,
            Known { shown: k.shown + results::early_names(k, columns@), ..k },
        ) by {
            lemma_early_shown(k, known, columns@);
        }
    }
    out
}

/// Whether the rows at hand have a column of a name.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> r == results::is_there(asked_names(k), name@),
)]
pub fn is_there(shown: &Shown, name: &str) -> bool {
    let of = shown.column(name);
    proof! {
        lemma_asked(*shown);
        lemma_named_somewhere(names_of(shown.names@), meaning::lower(name@));
        assert(of.means() == meaning::field_of(asked_of(*shown), name@));
    }
    !matches!(of.holds, Holds::Unknown) || shown.has(name)
}

/// What a column of the result holds.
#[verus_spec(r => ensures r == holds_shown(asked_of(*shown), *of))]
fn holds_of(shown: &Shown, of: &Selected) -> Holds {
    proof! { lemma_asked(*shown); }
    match &of.shows {
        Shows::Field(written) => shown.column(written).holds,
        Shows::Aggregate(Function::Min | Function::Max, Some(field)) => shown.column(field).holds,
        Shows::Aggregate(..) => Holds::Number,
        _ => Holds::Text,
    }
}

/// What a statement after this one can read: the columns of the result, or, with `*`,
/// what there was too. A name that stands twice, in any case, is the first one. `carried`
/// says that the rows have those that they are made of.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> knows(r, results::selected(k, columns@, carried)),
)]
pub fn selected(shown: &Shown, columns: &[Selected], carried: bool) -> Shown {
    let mut out = if shows_all(columns) {
        copied(shown)
    } else {
        let before = if carried {
            Some(named_again(&shown.names))
        } else {
            None
        };
        Shown {
            names: Vec::new(),
            closed: true,
            before,
        }
    };
    let mut listed: Vec<(String, Column)> = Vec::new();
    let mut i = 0;
    proof! { assert(names_of(listed@) =~= results::shown_names(asked_of(*shown), columns@, 0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            names_of(listed@) == results::shown_names(asked_of(*shown), columns@, i as int),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost before = listed@; }
        proof! {
            lemma_asked(*shown);
            lemma_shown_step(asked_of(*shown), columns@, i as int);
        }
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(clippy::collapsible_if, reason = "Verus takes no let-chains")
        )]
        if let Some(name) = name_of(shown, columns, i) {
            if last_named(&listed, &name).is_none() {
                let holds = holds_of(shown, &columns[i]);
                proof_decl! { let ghost called = name@; }
                listed.push((lower(&name), Column::new(name, holds)));
                proof! {
                    assert(names_of(listed@) =~= names_of(before).push(
                        (meaning::lower(called), Named { name: called, holds, unsaid: None, other: None }),
                    ));
                }
            }
        }
        i += 1;
        proof! {
            assert(names_of(listed@) =~= results::shown_names(asked_of(*shown), columns@, i as int));
        }
    }
    proof_decl! { let ghost (base, all) = (out.names@, listed@); }
    out.names.append(&mut listed);
    proof! {
        assert(names_of(out.names@) =~= names_of(base) + names_of(all));
        lemma_asked(*shown);
        assert forall|k: Known| #[trigger] knows(*shown, k) implies knows(
            out,
            results::selected(k, columns@, carried),
        ) by {
            assert(asked_names(k) == asked_of(*shown));
            if !results::shows_all(columns@) {
                assert(names_of(out.names@) =~= results::shown_names(
                    asked_of(*shown),
                    columns@,
                    columns@.len() as int,
                ));
            }
        }
    }
    out
}

/// The field that a column is, in lower case, where it is one.
#[verus_spec(r => ensures text_in(r) == results::field_at(asked_of(*shown), *of))]
fn field_at(shown: &Shown, of: &Selected) -> Option<String> {
    proof! { lemma_asked(*shown); }
    match &of.shows {
        Shows::Field(written) => Some(lower(&shown.column(written).name)),
        _ => None,
    }
}

/// Whether two columns that are not one field have one name, which no row can hold.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> r == results::clash(asked_names(k), columns@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "Verus takes no let-chains")
)]
fn clash(shown: &Shown, columns: &[Selected]) -> bool {
    let mut j = 0;
    proof! { lemma_asked(*shown); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= columns@.len(),
            forall|a: int, b: int|
                0 <= a < b < j ==> !#[trigger] clashes(asked_of(*shown), columns@, a, b),
        decreases columns@.len() - j,
    ))]
    while j < columns.len() {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j,
                j < columns@.len(),
                forall|a: int| 0 <= a < i ==> !#[trigger] clashes(asked_of(*shown), columns@, a, j as int),
            decreases j - i,
        ))]
        while i < j {
            proof! { lemma_asked(*shown); }
            if let (Some(a), Some(b)) = (name_of(shown, columns, i), name_of(shown, columns, j)) {
                if same(&lower(&a), &lower(&b)) {
                    match (field_at(shown, &columns[i]), field_at(shown, &columns[j])) {
                        (Some(a), Some(b)) if same(&a, &b) => {}
                        _ => {
                            proof! {
                                assert(results::name_twice(asked_of(*shown), columns@, i as int, j as int));
                            }
                            return true;
                        }
                    }
                }
            }
            i += 1;
        }
        j += 1;
    }
    proof! {
        lemma_asked(*shown);
        assert forall|a: int, b: int|
            0 <= a < b < columns@.len() && #[trigger] results::name_twice(
                asked_of(*shown),
                columns@,
                a,
                b,
            ) implies results::field_at(asked_of(*shown), columns@[a]) is Some && results::field_at(
            asked_of(*shown),
            columns@[a],
        ) == results::field_at(asked_of(*shown), columns@[b]) by {
            assert(!clashes(asked_of(*shown), columns@, a, b));
        }
    }
    false
}

/// Whether a column has a name as those that a module keeps for its own.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> r == results::has_own_name(asked_names(k), columns@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "Verus takes no let-chains")
)]
fn has_own_name(shown: &Shown, columns: &[Selected]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|a: int|
                0 <= a < i ==> !(#[trigger] results::name_of(asked_of(*shown), columns@, a) matches Some(
                    name,
                ) && meaning::starts(name, "$"@)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof! { lemma_asked(*shown); }
        if let Some(name) = name_of(shown, columns, i) {
            if starts(&name, "$") {
                proof! {
                    assert(results::name_of(asked_of(*shown), columns@, i as int) == Some(name@));
                }
                return true;
            }
        }
        i += 1;
    }
    proof! { lemma_asked(*shown); }
    false
}

/// Whether a column reads a field that an extraction beside it has the name of.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> r == results::reads_either(asked_names(k), columns@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "Verus takes no let-chains")
)]
fn reads_either(shown: &Shown, columns: &[Selected]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= columns@.len(),
            forall|a: int, b: int|
                0 <= a < columns@.len() && 0 <= b < j ==> !#[trigger] either(
                    asked_of(*shown),
                    columns@,
                    a,
                    b,
                ),
        decreases columns@.len() - j,
    ))]
    while j < columns.len() {
        proof! { lemma_asked(*shown); }
        if let (Shows::Extract(..), Some(alias)) = (&columns[j].shows, &columns[j].alias) {
            if is_there(shown, alias) {
                let small = lower(alias);
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= columns@.len(),
                        j < columns@.len(),
                        columns@[j as int].shows is Extract,
                        columns@[j as int].alias == Some(*alias),
                        small@ == meaning::lower(alias@),
                        results::is_there(asked_of(*shown), alias@),
                        forall|a: int|
                            0 <= a < i ==> !#[trigger] either(asked_of(*shown), columns@, a, j as int),
                    decreases columns@.len() - i,
                ))]
                while i < columns.len() {
                    let read = match &columns[i].shows {
                        Shows::Field(name) | Shows::Aggregate(_, Some(name)) => {
                            same(&lower(name), &small)
                        }
                        _ => false,
                    };
                    if read {
                        proof! {
                            lemma_asked(*shown);
                            assert(either(asked_of(*shown), columns@, i as int, j as int));
                        }
                        return true;
                    }
                    i += 1;
                }
            }
        }
        j += 1;
    }
    proof! {
        lemma_asked(*shown);
        if results::reads_either(asked_of(*shown), columns@) {
            let (a, b) = choose|a: int, b: int|
                #![trigger columns@[a], columns@[b]]
                0 <= a < columns@.len() && 0 <= b < columns@.len() && columns@[b].shows is Extract
                    && (columns@[b].alias matches Some(alias) && results::is_there(
                    asked_of(*shown),
                    alias@,
                ) && (results::field_read(columns@[a]) matches Some(name) && meaning::lower(name)
                    == meaning::lower(alias@)));
            assert(either(asked_of(*shown), columns@, a, b));
        }
    }
    false
}

/// Whether a statement groups by a field, in any case.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> r == results::is_key(asked_names(k), fields@, of.means()),
)]
fn is_key(shown: &Shown, fields: &[String], of: &Column) -> bool {
    let small = lower(&of.name);
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= fields@.len(),
            small@ == meaning::lower(of.name@),
            forall|b: int|
                0 <= b < j ==> meaning::lower(
                    (#[trigger] meaning::field_of(asked_of(*shown), fields@[b]@)).name,
                ) != meaning::lower(of.name@),
        decreases fields@.len() - j,
    ))]
    while j < fields.len() {
        proof! { lemma_asked(*shown); }
        if same(&lower(&shown.column(&fields[j]).name), &small) {
            proof! {
                assert(meaning::lower(meaning::field_of(asked_of(*shown), fields@[j as int]@).name)
                    == meaning::lower(of.name@));
            }
            return true;
        }
        j += 1;
    }
    proof! { lemma_asked(*shown); }
    false
}

/// Whether some column shows a field that the statement groups by.
#[verus_spec(r => ensures r == results::shows_key(asked_of(*shown), columns@, key.means()))]
fn shows_key(shown: &Shown, columns: &[Selected], key: &Column) -> bool {
    let small = lower(&key.name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            small@ == meaning::lower(key.name@),
            forall|a: int|
                0 <= a < i ==> !match (#[trigger] columns@[a]).shows {
                    Shows::Field(written) => meaning::lower(
                        meaning::field_of(asked_of(*shown), written@).name,
                    ) == meaning::lower(key.name@),
                    Shows::Extract(..) => columns@[a].alias matches Some(alias) && meaning::lower(
                        alias@,
                    ) == meaning::lower(key.name@),
                    _ => false,
                },
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof! { lemma_asked(*shown); }
        let is_it = match (&columns[i].shows, &columns[i].alias) {
            (Shows::Field(written), _) => same(&lower(&shown.column(written).name), &small),
            (Shows::Extract(..), Some(alias)) => same(&lower(alias), &small),
            _ => false,
        };
        if is_it {
            return true;
        }
        i += 1;
    }
    false
}

/// The fields that a statement groups by.
#[verus_spec(r => ensures r@ == results::group_fields(*of))]
pub fn group_fields(of: &Statement) -> &[String] {
    match &of.group {
        Some((keys, _)) => keys.as_slice(),
        None => &[],
    }
}

/// Whether a grouping statement is one that has a meaning.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> r == results::groups_plainly(asked_names(k), *of, columns@),
)]
fn groups_plainly(shown: &Shown, of: &Statement, columns: &[Selected]) -> bool {
    let fields = group_fields(of);
    let mut i = 0;
    proof! { lemma_asked(*shown); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            fields@ == results::group_fields(*of),
            forall|a: int| 0 <= a < i ==> #[trigger] plain(asked_of(*shown), fields@, columns@, a),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof! { lemma_asked(*shown); }
        let is_plain = match (&columns[i].shows, &columns[i].alias) {
            (Shows::Star, _) | (Shows::Extract(..), None) => false,
            (Shows::Field(written), _) => is_key(shown, fields, &shown.column(written)),
            (Shows::Extract(..), Some(alias)) => is_key(shown, fields, &shown.column(alias)),
            (Shows::Aggregate(..), _) => match name_of(shown, columns, i) {
                Some(name) => !is_key(shown, fields, &Column::new(name, Holds::Number)),
                None => true,
            },
        };
        proof! { assert(is_plain == plain(asked_of(*shown), fields@, columns@, i as int)); }
        if !is_plain {
            proof! {
                lemma_asked(*shown);
                lemma_plainly(asked_of(*shown), *of, columns@);
            }
            return false;
        }
        i += 1;
    }
    if distinct(of) {
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= fields@.len(),
                fields@ == results::group_fields(*of),
                of.select matches Some(select) && select.distinct,
                forall|b: int|
                    0 <= b < j ==> results::shows_key(
                        asked_of(*shown),
                        columns@,
                        #[trigger] meaning::field_of(asked_of(*shown), fields@[b]@),
                    ),
            decreases fields@.len() - j,
        ))]
        while j < fields.len() {
            proof! { lemma_asked(*shown); }
            let key = shown.column(&fields[j]);
            proof! {
                assert(key.means() == meaning::field_of(asked_of(*shown), fields@[j as int]@));
            }
            if !shows_key(shown, columns, &key) {
                proof! {
                    lemma_asked(*shown);
                    lemma_plainly(asked_of(*shown), *of, columns@);
                }
                return false;
            }
            j += 1;
        }
    }
    proof! {
        lemma_asked(*shown);
        lemma_plainly(asked_of(*shown), *of, columns@);
    }
    true
}

/// Whether RE2 takes the pattern of every extraction, with one group at most.
#[verus_spec(r =>
    ensures
        r == forall|i: int|
            0 <= i < columns@.len() ==> ((#[trigger] columns@[i]).shows matches Shows::Extract(_, written)
                ==> results::extracts(written@)),
)]
fn extracts(columns: &[Selected]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|a: int|
                0 <= a < i ==> ((#[trigger] columns@[a]).shows matches Shows::Extract(_, written)
                    ==> results::extracts(written@)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if let Shows::Extract(_, written) = &columns[i].shows {
            let (first, second) = takes(written);
            let one = match &first {
                Some(pattern) => captures(pattern) <= 1,
                None => second.is_some(),
            };
            let other = match &second {
                Some(pattern) => captures(pattern) <= 1,
                None => true,
            };
            if !one || !other {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// The clause of a statement that has no meaning, where one has none. `shown` has the
/// names of the rows that it reads, `named` those of the extractions too.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) && knows(*named, results::with_names(k, columns@))
            && results::listed_columns(*of) == Some(columns@) ==> (r is Some == results::unread(k, *of)),
)]
pub fn unread(
    shown: &Shown,
    named: &Shown,
    of: &Statement,
    columns: &[Selected],
) -> Option<&'static str> {
    if !extracts(columns) {
        return Some("statement");
    }
    if clash(named, columns) || reads_either(shown, columns) || has_own_name(named, columns) {
        return Some("SELECT");
    }
    if groups(of) && !groups_plainly(named, of, columns) {
        return Some("GROUP-BY");
    }
    if !groups(of) && distinct(of) && !shows_all(columns) && takes_nameless(columns) {
        return Some("DISTINCT");
    }
    None
}

/// A name of the module's own, which no query can say: `kind` is `f` for a column that no
/// page names and `s` for one that only a sort reads, `place` which of them it is.
#[verus_spec(r => ensures r@ == seq!['$', kind] + opentide_semantics::text::decimal(place as nat))]
pub fn own_name(kind: char, place: usize) -> String {
    let mut name = "$".to_owned();
    name.push(kind);
    decimal(place as u64, &mut name);
    proof! {
        reveal_strlit("$");
        assert(name@ =~= seq!['$', kind] + opentide_semantics::text::decimal(place as nat));
    }
    name
}

#[cfg(test)]
mod tests {
    use opentide_exabeam::statements::Select;

    use super::*;

    fn column(shows: Shows, alias: Option<&str>) -> Selected {
        Selected {
            shows,
            alias: alias.map(str::to_owned),
        }
    }

    fn field(name: &str) -> Selected {
        column(Shows::Field(name.to_owned()), None)
    }

    fn named(field: &str, alias: &str) -> Selected {
        column(Shows::Field(field.to_owned()), Some(alias))
    }

    fn count(alias: Option<&str>) -> Selected {
        column(Shows::Aggregate(Function::Count, None), alias)
    }

    fn extraction(of: &str, pattern: &str, alias: Option<&str>) -> Selected {
        let shows = Shows::Extract(Some(of.to_owned()), format!("\"{pattern}\""));
        column(shows, alias)
    }

    fn statement(columns: Vec<Selected>, group: &[&str]) -> Statement {
        let at = ByteSpan::new(0, 0);
        let keys: Vec<String> = group.iter().map(|key| (*key).to_owned()).collect();
        Statement {
            select: Some(Select {
                columns,
                distinct: false,
                at,
            }),
            group: (!keys.is_empty()).then_some((keys, at)),
            ..Statement::default()
        }
    }

    /// The clause that `unread` names for a statement over events.
    fn said(columns: Vec<Selected>, group: &[&str]) -> Option<&'static str> {
        let of = statement(columns.clone(), group);
        let shown = Shown::of_events();
        let with = with_extractions(&shown, &columns);
        unread(&shown, &with, &of, &columns)
    }

    #[test]
    fn a_statement_that_only_groups_lists_its_keys() {
        let mut of = statement(vec![field("host")], &["user", "User"]);
        let listed_of = |of: &Statement| listed(of).map(|(columns, _)| columns);
        assert_eq!(listed_of(&of), Some(vec![field("host")]));
        of.select = None;
        assert_eq!(listed_of(&of), Some(vec![field("user"), field("User")]));
        of.group = None;
        assert_eq!(listed_of(&of), None);
    }

    #[test]
    fn a_column_is_called_by_its_alias_its_field_or_the_heading() {
        let shown = Shown::of_events();
        let name = |columns: &[Selected], i| name_of(&shown, columns, i);
        let columns = [
            field("User"),
            named("user", "who"),
            field("approxLogTime"),
            count(None),
        ];
        assert_eq!(name(&columns, 0).as_deref(), Some("user"));
        assert_eq!(name(&columns, 1).as_deref(), Some("who"));
        // `$time` is what it is read by, which no query can say.
        assert_eq!(name(&columns, 2).as_deref(), Some("approxLogTime"));
        assert_eq!(name(&columns, 3).as_deref(), Some("f0_"));
        // Of two columns without a name neither is `f0_`, and no page names what
        // an extraction gives.
        let columns = [count(None), extraction("user", "a", None)];
        assert_eq!(name(&columns, 0), None);
        assert_eq!(name(&columns, 1), None);
        assert_eq!(name(&[extraction("user", "a", None)], 0), None);
        assert_eq!(own_name('f', 0), "$f0");
        assert_eq!(own_name('s', 12), "$s12");
    }

    #[test]
    fn a_statement_without_a_meaning_is_named_by_its_clause() {
        assert_eq!(said(vec![field("user"), count(Some("n"))], &["user"]), None);
        assert_eq!(said(vec![field("user"), field("User")], &[]), None);
        assert_eq!(
            said(vec![extraction("user", "(a)(b)", Some("x"))], &[]),
            Some("statement")
        );
        for columns in [
            // Two columns of one name, the heading of the only nameless one too.
            vec![named("user", "x"), named("host", "X")],
            vec![named("user", "f0_"), count(None)],
            // A field, or a count of one, beside an extraction of its name.
            vec![named("user", "who"), extraction("host", "a", Some("USER"))],
            vec![
                column(
                    Shows::Aggregate(Function::Count, Some("user".to_owned())),
                    Some("n"),
                ),
                extraction("host", "a", Some("user")),
            ],
            // A name as those of the module, which the parser gives no `AS`.
            vec![named("user", "$f0")],
        ] {
            assert_eq!(said(columns.clone(), &[]), Some("SELECT"), "{columns:?}");
        }
        // An extraction reads the field, and no column beside it.
        let two = vec![
            extraction("user", "a", Some("host")),
            extraction("host", "a", Some("x")),
        ];
        assert_eq!(said(two, &[]), None);
        assert_eq!(said(vec![count(Some("user"))], &["User"]), Some("GROUP-BY"));
        assert_eq!(said(vec![field("host")], &["user"]), Some("GROUP-BY"));
    }

    #[test]
    fn a_where_reads_a_fields_alias_as_the_field_or_the_column_of_the_name() {
        let columns = [
            named("user", "who"),
            count(Some("n")),
            named("user", "host"),
        ];
        let early = with_early(&Shown::of_events(), &columns);
        let who = early.column("who");
        let other = who
            .other
            .as_ref()
            .map(|(why, name)| (why.id.as_str(), name.as_str()));
        assert_eq!(who.name, "user");
        assert_eq!(other, Some(("exabeam:alias_in_where", "who")));
        assert!(who.unsaid.is_none());
        let n = early.column("n").unsaid.map(|why| why.id);
        assert_eq!(n.as_deref(), Some("exabeam:alias_in_where:n"));
        // A name that is a field of the rows is that field.
        let host = early.column("host");
        assert!(host.name == "host" && host.other.is_none() && host.unsaid.is_none());
    }

    #[test]
    fn what_a_select_lists_is_all_that_the_next_statement_knows() {
        let shown = selected(
            &Shown::of_events(),
            &[named("user", "Who"), count(None)],
            false,
        );
        assert!(shown.closed && shown.has("who") && shown.has("F0_"));
        assert!(!shown.has("user"));
        // A name that stands twice, in any case, is the first column.
        let twice = [named("user", "Who"), named("user", "who")];
        let shown = selected(&Shown::of_events(), &twice, false);
        assert_eq!(shown.column("who").name, "Who");
        assert_eq!(shown.column("WHO").name, "Who");
        // With `*` it has what there was too.
        let columns = [column(Shows::Star, None), named("user", "who")];
        let shown = selected(
            &selected(&Shown::of_events(), &[field("host")], false),
            &columns,
            false,
        );
        assert!(shown.closed && shown.has("host") && shown.has("who"));
        assert!(!selected(&Shown::of_events(), &columns, false).closed);
    }

    #[test]
    fn a_field_that_was_left_out_of_carried_rows_is_read_from_the_row_before() {
        let shown = selected(&Shown::of_events(), &[field("user")], true);
        let host = shown.column("host");
        assert_eq!(host.name, "$before.host");
        let other = host
            .other
            .as_ref()
            .map(|(why, name)| (why.id.as_str(), name.as_str()));
        assert_eq!(other, Some(("exabeam:not_selected", "host")));
        assert!(host.unsaid.is_none());
        assert_eq!(shown.column("time").name, "$before.time");
        assert_eq!(shown.column("ApproxLogTime").name, "$before$time");
        // What the SELECT lists is read where it is.
        assert!(shown.column("user").other.is_none());
        // Where nothing is carried, no page says what such a read gives.
        let shown = selected(&Shown::of_events(), &[field("user")], false);
        assert!(shown.column("host").unsaid.is_some());
    }
}
