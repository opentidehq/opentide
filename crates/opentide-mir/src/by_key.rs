//! The keys of rows and the rows of a table by key, in every world and scope
//! that these are (specs/mir.md, "Keys, order and frames").

#[cfg(verus_keep_ghost)]
use crate::held::all_held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{key_opens, open_if, open_in, some_terms};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self as formal, Groups, KeyedBy, RowKey, grouped_by, read_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, keyed, missing_key, reads};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_term;
use opentide_semantics::words::{ListKey, MissingKey};

#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, is_taken, lacking, lemma_open_both};
use crate::grouping::{Grouping, add_row, no_groups};
#[cfg(verus_keep_ghost)]
use crate::grouping::{findable, grouping_of, within};
use crate::keyed::keys_of;
#[cfg(verus_keep_ghost)]
use crate::keyed::row_keys_of;
use crate::module::{Choice, Keyed, Term};
use crate::option::word;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
use crate::size::{find_groups, hold_ways};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::terms;
#[cfg(verus_keep_ghost)]
use crate::terms::{of_terms, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, keyed_of, terms_of};

verus! {

/// The key options that every world takes.
pub open(crate) spec fn is_how(w: Here, by: means::Keyed, how: (MissingKey, ListKey)) -> bool {
    forall|f: World| #[trigger]
        suits(w, f) ==> missing_key(f, by.missing) == how.0 && taken(f.env, by.list) == how.1
}

/// What a missing key does, where that is said.
pub open(crate) spec fn missing_if(c: Option<Choice<MissingKey>>) -> Option<
    means::Choice<MissingKey>,
> {
    match c {
        Some(c) => Some(chosen(c)),
        None => None,
    }
}

/// Every world takes what was taken.
#[verifier::spinoff_prover]
proof fn lemma_missing(w: Here, c: Choice<MissingKey>, r: Result<MissingKey, Ended>)
    requires
        is_taken(*w.env, chosen(c), r),
    ensures
        r matches Ok(v) ==> forall|f: World| #[trigger]
            suits(w, f) ==> missing_key(f, missing_if(Some(c))) == v,
{
    hide(taken);
    reveal(missing_key);
    if let Ok(v) = r {
        assert forall|f: World| #[trigger] suits(w, f) implies missing_key(f, missing_if(Some(c)))
            == v by {
            assert(extends(f.env, given_by(*w.env)));
        }
    }
}

/// The keys of a row, to the definition.
pub open(crate) spec fn to_keys(r: Result<Vec<Option<Vec<Value>>>, Ended>) -> Result<
    Seq<RowKey>,
    Ended,
> {
    match r {
        Ok(keys) => Ok(row_keys_of(keys@)),
        Err(why) => Err(why),
    }
}

/// The rows by key, to the definition.
pub open(crate) spec fn to_groups(r: Result<Grouping, Ended>) -> Result<Groups, Ended> {
    match r {
        Ok(of) => Ok(grouping_of(of)),
        Err(why) => Err(why),
    }
}

/// Keys by some terms, with these options.
pub open(crate) spec fn by_terms(
    f: World,
    of: Seq<means::Term>,
    how: (MissingKey, ListKey),
) -> KeyedBy {
    KeyedBy { terms: reads(f, of), missing: how.0, list: how.1 }
}

/// That is what keys are.
proof fn lemma_by_terms(f: World, by: means::Keyed, how: (MissingKey, ListKey))
    requires
        missing_key(f, by.missing) == how.0,
        taken(f.env, by.list) == how.1,
    ensures
        keyed(f, by) == by_terms(f, by.terms, how),
{
    reveal(keyed);
    reveal(reads);
    let (one, other) = (keyed(f, by), by_terms(f, by.terms, how));
    assert(one.terms =~= other.terms);
}

/// The values of some terms as a definition reads them.
#[verifier::spinoff_prover]
proof fn lemma_read_terms(f: World, of: Seq<means::Term>, s: Sees)
    ensures
        read_all(reads(f, of), s) == each(of.len(), nth_term(f, of, s)),
{
    reveal(reads);
    broadcast use each_same;

}

/// The values of the key terms of a row.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_key_values(f: World, by: means::Keyed, s: Sees)
    ensures
        read_all(keyed(f, by).terms, s) == each(by.terms.len(), nth_term(f, by.terms, s)),
        keyed(f, by).missing == missing_key(f, by.missing),
        keyed(f, by).list == taken(f.env, by.list),
        keyed(f, by).terms.len() == by.terms.len(),
{
    reveal(keyed);
    reveal(reads);
    broadcast use each_same;

}

/// Where the first rows stop, all of them do.
proof fn lemma_groups_stop(by: KeyedBy, rows: Table, s: Sees, k: nat, n: nat)
    requires
        k <= n,
        grouped_by(by, rows, s, k) is Err,
    ensures
        grouped_by(by, rows, s, n) == grouped_by(by, rows, s, k),
    decreases n,
{
    if k < n {
        lemma_groups_stop(by, rows, s, k, (n - 1) as nat);
    }
}

} // verus!

/// What a missing key does, as written.
#[verus_spec(r =>
    requires
        are_open(*w.env, open_in(chosen(*c))),
    ensures
        is_taken(*w.env, chosen(*c), r),
)]
fn missing_word(w: &Here<'_>, c: &Choice<MissingKey>) -> Result<MissingKey, Ended> {
    word(w.env, c)
}

/// What a missing key does.
#[verus_spec(r =>
    requires
        are_open(*w.env, open_if(missing_if(*c))),
    ensures
        match r {
            Ok(v) => forall|f: World| #[trigger] suits(*w, f) ==> missing_key(f, missing_if(*c)) == v,
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
pub(crate) fn how_missing(
    w: &Here<'_>,
    c: &Option<Choice<MissingKey>>,
) -> Result<MissingKey, Ended> {
    match c {
        Some(c) => {
            let r = missing_word(w, c);
            proof! { lemma_missing(*w, *c, r); }
            r
        }
        None => {
            proof! { reveal(missing_key); }
            Ok(MissingKey::Same)
        }
    }
}

/// What a key of several values does.
#[verus_spec(r =>
    requires
        are_open(*w.env, key_opens(keyed_of(*by))),
    ensures
        match r {
            Ok(v) => forall|f: World| #[trigger] suits(*w, f) ==> taken(
                f.env,
                keyed_of(*by).list,
            ) == v,
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn how_listed(w: &Here<'_>, by: &Keyed) -> Result<ListKey, Ended> {
    proof! { broadcast use lemma_open_both; }
    word(w.env, &by.list)
}

/// The key options of a node.
#[verus_spec(r =>
    requires
        are_open(*w.env, key_opens(keyed_of(*by))),
    ensures
        match r {
            Ok(how) => is_how(*w, keyed_of(*by), how),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
pub(crate) fn how_keyed(w: &Here<'_>, by: &Keyed) -> Result<(MissingKey, ListKey), Ended> {
    proof! { broadcast use lemma_open_both; }
    match (how_missing(w, &by.missing), how_listed(w, by)) {
        (Ok(missing), Ok(list)) => Ok((missing, list)),
        (Err(why), _) | (_, Err(why)) => Err(why),
    }
}

/// The keys of a row, by some terms.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(*of))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_keys(r),
            #[trigger] formal::row_keys(by_terms(f, terms_of(*of), how), s),
        ),
    decreases w.left, *of, 1nat,
)]
fn keys_on(
    w: &Here<'_>,
    of: &Vec<Term>,
    how: (MissingKey, ListKey),
    at: Scope<'_>,
) -> Result<Vec<Option<Vec<Value>>>, Ended> {
    let found = terms(w, of, at);
    proof_decl! { let ghost given = to_values(found); }
    let r = match found {
        Ok(values) => match hold_ways(w.budget, &values, how.1) {
            Ok(()) => Ok(keys_of(&values, how.0, how.1)),
            Err(why) => Err(why),
        },
        Err(why) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_keys(r),
            #[trigger] formal::row_keys(by_terms(f, terms_of(*of), how), s),
        ) by {
            lemma_read_terms(f, terms_of(*of), s);
            assert(agrees(*w, given, each(of@.len(), of_terms(terms_of(*of))(f, s))));
        }
    }
    r
}

/// The rows of a table by key.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(keyed_of(*by).terms)),
        is_how(*w, keyed_of(*by), how),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_groups(r),
            #[trigger] grouped_by(keyed(f, keyed_of(*by)), lines_of(rows@), s, rows@.len()),
        ),
        r matches Ok(r) ==> within(r, rows@.len() as int),
    decreases w.left, *by, 1nat,
)]
pub(crate) fn grouped(
    w: &Here<'_>,
    by: &Keyed,
    how: (MissingKey, ListKey),
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Grouping, Ended> {
    let r = grouped_on(w, &by.terms, how, rows, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_groups(r),
            #[trigger] grouped_by(keyed(f, keyed_of(*by)), lines_of(rows@), s, rows@.len()),
        ) by {
            lemma_by_terms(f, keyed_of(*by), how);
        }
    }
    r
}

/// The rows of a table by the key of some terms.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(*of))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_groups(r),
            #[trigger] grouped_by(by_terms(f, terms_of(*of), how), lines_of(rows@), s, rows@.len()),
        ),
        r matches Ok(r) ==> within(r, rows@.len() as int),
    decreases w.left, *of, 2nat,
)]
pub(crate) fn grouped_on(
    w: &Here<'_>,
    of: &Vec<Term>,
    how: (MissingKey, ListKey),
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Grouping, Ended> {
    let mut out = no_groups();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, some_terms(terms_of(*of))),
            i <= rows@.len(),
            within(out, i as int),
            findable(out),
            forall|f: World, s: Sees| is_here(*w, at, f, s) ==> #[trigger] grouped_by(
                by_terms(f, terms_of(*of), how),
                lines_of(rows@),
                s,
                i as nat,
            ) == Ok::<Groups, Stop>(grouping_of(out)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let on = Scope {
            row: &rows[i].row,
            ..at
        };
        let keys = keys_on(w, of, how, on);
        proof_decl! {
            let ghost before = out;
            let ghost given = to_keys(keys);
        }
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                given,
                formal::row_keys(
                    #[trigger] by_terms(f, terms_of(*of), how),
                    #[trigger] s.on(i as nat, lines_of(rows@)[i as int].row),
                ),
            ) by {
                assert(lines_of(rows@)[i as int] == line_of(rows@[i as int]));
                assert(is_here(*w, on, f, s.on(i as nat, record_of(*rows@[i as int].row))));
            }
        }
        match keys {
            Ok(keys) => {
                find_groups(w.budget, &keys, out.groups.len())?;
                add_row(&mut out, &keys, i);
                proof! { assert(within(before, i + 1)); }
            }
            Err(Ended::Row) => {}
            Err(why) => {
                proof! {
                    assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                        *w,
                        Err::<Groups, Ended>(why),
                        #[trigger] grouped_by(
                            by_terms(f, terms_of(*of), how),
                            lines_of(rows@),
                            s,
                            rows@.len(),
                        ),
                    ) by {
                        let k = by_terms(f, terms_of(*of), how);
                        assert(grouped_by(k, lines_of(rows@), s, i as nat) is Ok);
                        let own = s.on(i as nat, lines_of(rows@)[i as int].row);
                        assert(agrees(*w, given, formal::row_keys(k, own)));
                        if !(why is Lacks) {
                            assert(grouped_by(k, lines_of(rows@), s, i as nat + 1) is Err);
                            lemma_groups_stop(k, lines_of(rows@), s, i as nat + 1, rows@.len());
                        }
                    }
                }
                return Err(why);
            }
        }
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] grouped_by(
                by_terms(f, terms_of(*of), how),
                lines_of(rows@),
                s,
                (i + 1) as nat,
            ) == Ok::<Groups, Stop>(grouping_of(out)) by {
                let k = by_terms(f, terms_of(*of), how);
                assert(grouped_by(k, lines_of(rows@), s, i as nat) == Ok::<Groups, Stop>(
                    grouping_of(before),
                ));
                let own = s.on(i as nat, lines_of(rows@)[i as int].row);
                assert(agrees(*w, given, formal::row_keys(k, own)));
            }
        }
        i += 1;
    }
    Ok(out)
}
