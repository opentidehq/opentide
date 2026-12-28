//! What an alert is known by: what `dedup`, `suppression` and `consumes` read
//! of its first row (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, is_home, lemma_alert, lemma_each_term, lemma_rule_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{
    alert_key, alert_scope, all_stay, first_row, has_keys, stays, suppressed_by, undropped,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, RunId, Scope as Sees, Site, Stop, Table, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{KeyedBy, RowKey, as_keys, keys_of as formal_keys_of, read_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, keyed, reads};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{key_opens, some_terms};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value as Means};

use crate::by_key::how_keyed;
#[cfg(verus_keep_ghost)]
use crate::by_key::{lemma_key_values, to_keys};
#[cfg(verus_keep_ghost)]
use crate::by_order::to_place;
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, lemma_next, lemma_none, lemma_stops,
};
use crate::given::{Ended, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, ends, lacking, lemma_open_both};
use crate::keyed::keys_of;
#[cfg(verus_keep_ghost)]
use crate::keyed::row_keys_of;
use crate::module::{Alert, Dedup, Keyed, Term};
use crate::scope::{Bound, Here, Scope, Sides};
#[cfg(verus_keep_ghost)]
use crate::scope::{bound_of, scope_is, sides_of, suits};
use crate::size::hold_ways;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::{to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{alert_of, keyed_of, module_of, term_of, terms_of};

/// What an alert is known by. `None` where the rule asks for none, or where
/// nobody can compute it.
#[verus_verify]
pub(crate) struct Keys {
    /// To `dedup`.
    pub(crate) dedup: Option<Vec<Value>>,
    /// To `suppression`.
    pub(crate) suppression: Option<Vec<Option<Vec<Value>>>>,
    /// To `consumes`.
    pub(crate) consumes: Option<Vec<Value>>,
}

verus! {

/// The values of an alert's own terms, "one that a `drop` stops" being
/// `missing`.
pub open(crate) spec fn of_staying(xs: Seq<means::Term>) -> Family<Means> {
    |f: World, s: Sees| nth_staying(f, xs, s)
}

/// That of the term with this number.
pub open(crate) spec fn nth_staying(f: World, xs: Seq<means::Term>, s: Sees) -> spec_fn(
    int,
) -> Fate<Means> {
    |i: int| undropped(nth_term(f, xs, s)(i))
}

/// They are what the definition reads.
#[verifier::spinoff_prover]
proof fn lemma_staying(f: World, xs: Seq<means::Term>, s: Sees)
    ensures
        read_all(all_stay(reads(f, xs)), s) == each(xs.len(), of_staying(xs)(f, s)),
{
    reveal(reads);
    let read = all_stay(reads(f, xs));
    let one = |i: int| (read[i])(s.part(i as nat));
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] one(i) == of_staying(xs)(f, s)(
        i,
    ) by {
        assert(read[i] == stays(reads(f, xs)[i]));
    }
    each_same(xs.len(), one, of_staying(xs)(f, s));
}

/// What is known of something, and what the definition gives for it.
pub open(crate) spec fn known<X>(k: Option<X>, f: Fate<X>) -> bool {
    match (k, f) {
        (Some(v), Ok(x)) => v == x,
        (None, Err(_)) => true,
        _ => false,
    }
}

/// Some values as a key, to the definition.
pub open(crate) spec fn key_if(k: Option<Vec<Value>>) -> Option<Seq<Key>> {
    match k {
        Some(k) => Some(as_keys(values_of(k))),
        None => None,
    }
}

/// Some keys, likewise.
pub open(crate) spec fn keys_if(k: Option<Vec<Option<Vec<Value>>>>) -> Option<Seq<RowKey>> {
    match k {
        Some(k) => Some(row_keys_of(k@)),
        None => None,
    }
}

/// The terms by which an alert is not raised again.
pub open(crate) spec fn alike_by(rule: means::Alert) -> Option<Seq<means::Term>> {
    match rule.dedup {
        Some(means::Dedup::SameValues(of, _)) | Some(means::Dedup::Joins(_, _, of)) => Some(of),
        _ => None,
    }
}

/// Whether these are the keys of an alert in a world.
pub open(crate) spec fn keys_are(k: Keys, f: World, rule: means::Alert, rows: Table) -> bool {
    &&& alike_by(rule) matches Some(of) ==> known(key_if(k.dedup), alert_key(f, of, rows))
    &&& rule.suppression matches Some((_, by, false)) ==> known(
        keys_if(k.suppression),
        suppressed_by(f, keyed(f, by), rows),
    )
    &&& rule.consumes matches Some(per) ==> known(key_if(k.consumes), alert_key(f, per, rows))
}

/// Whether what stops something is what the definition says, or nothing does.
pub open(crate) spec fn stopped(w: Here, why: Option<Ended>, f: Fate<()>) -> bool {
    match (why, f) {
        (None, Ok(_)) => true,
        (Some(why), Err(stop)) => !(why is Lacks) && ends(*w.env, why, stop),
        _ => false,
    }
}

} // verus!

/// A scope that reads one row and nothing else.
#[verus_spec(r =>
    ensures
        forall|run: RunId, n: nat| scope_is(r, #[trigger] alert_scope(run, n, record_of(*row))),
        record_of(*row) == Seq::<(Text, Means)>::empty() ==> forall|site: Site| scope_is(
            r,
            #[trigger] Sees::empty(site),
        ),
)]
pub(crate) fn alone(row: &Row) -> Scope<'_> {
    Scope {
        row,
        of: &Sides::Nothing,
        params: &Bound::Nothing,
        elements: &Bound::Nothing,
        deep: 0,
    }
}

/// The values of an alert's own terms.
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(*xs))),
    ensures
        all_give(*w, at, of_staying(terms_of(*xs)), xs@.len(), to_values(r)),
        r matches Ok(r) ==> r@.len() == xs@.len(),
)]
pub(crate) fn staying(w: &Here<'_>, xs: &Vec<Term>, at: Scope<'_>) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(xs.len());
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_staying(terms_of(*xs)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, some_terms(terms_of(*xs))),
            i <= xs@.len(),
            out@.len() == i,
            each_one == of_staying(terms_of(*xs)),
            all_give(*w, at, each_one, i as nat, Ok(values_of(out))),
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        proof! { lemma_each_term(module_of(*w.module), *xs, i as int); }
        let found = term(w, &xs[i], at);
        proof_decl! { let ghost given = to_value(found); }
        let made = match found {
            Err(Ended::Row) => Ok(Value::Missing),
            found => found,
        };
        proof! {
            assert(terms_of(*xs)[i as int] == term_of(xs@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(scope_is(at, s.part(i as nat)));
                assert(agrees(*w, given, nth_term(f, terms_of(*xs), s)(i as int)));
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, Ok(values_of(out)), Ok(value_of(v))); }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, xs@.len(), Ok(values_of(out)), why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    Ok(out)
}

/// What an alert's rows give for some terms.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(*of))),
    ensures
        forall|f: World| #![trigger alert_key(f, terms_of(*of), lines_of(rows@))] suits(*w, f)
            ==> agrees(*w, to_place(r), alert_key(f, terms_of(*of), lines_of(rows@))),
)]
pub(crate) fn key_of(w: &Here<'_>, of: &Vec<Term>, rows: &Vec<Line>) -> Result<Vec<Value>, Ended> {
    let none: Row = Vec::new();
    let row = if rows.is_empty() { &none } else { &rows[0].row };
    let at = alone(row);
    let r = staying(w, of, at);
    proof! {
        let terms = terms_of(*of);
        let table = lines_of(rows@);
        assert(record_of(none) =~= Seq::empty());
        assert(first_row(table) == record_of(*row)) by {
            assert(table.len() == rows@.len());
            if rows@.len() > 0 {
                assert(table[0] == line_of(rows@[0]));
            }
        }
        assert forall|f: World| #![trigger alert_key(f, terms, table)] suits(*w, f) implies agrees(
            *w, to_place(r), alert_key(f, terms, table)) by {
            let s = alert_scope(f.run.id, 0, first_row(table));
            assert(is_here(*w, at, f, s));
            lemma_staying(f, terms, s);
            assert(terms.len() == of@.len());
            assert(agrees(*w, to_values(r), each(of@.len(), of_staying(terms)(f, s))));
        }
    }
    r
}

/// The keys a suppression knows an alert by.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(by.terms))),
        are_open(*w.env, key_opens(keyed_of(*by))),
    ensures
        forall|f: World| #![trigger keyed(f, keyed_of(*by))] suits(*w, f) ==> agrees(
            *w,
            to_keys(r),
            suppressed_by(f, keyed(f, keyed_of(*by)), lines_of(rows@)),
        ),
)]
pub(crate) fn suppression_of(
    w: &Here<'_>,
    by: &Keyed,
    rows: &Vec<Line>,
) -> Result<Vec<Option<Vec<Value>>>, Ended> {
    let how = how_keyed(w, by)?;
    let none: Row = Vec::new();
    let row = if rows.is_empty() { &none } else { &rows[0].row };
    let at = alone(row);
    let found = staying(w, &by.terms, at);
    proof_decl! { let ghost given = to_values(found); }
    let r = match found {
        Ok(values) => match hold_ways(w.budget, &values, how.1) {
            Ok(()) => Ok(keys_of(&values, how.0, how.1)),
            Err(why) => Err(why),
        },
        Err(why) => Err(why),
    };
    proof! {
        let terms = terms_of(by.terms);
        let table = lines_of(rows@);
        assert(record_of(none) =~= Seq::empty());
        assert(first_row(table) == record_of(*row)) by {
            assert(table.len() == rows@.len());
            if rows@.len() > 0 {
                assert(table[0] == line_of(rows@[0]));
            }
        }
        assert forall|f: World| #![trigger keyed(f, keyed_of(*by))] suits(*w, f) implies agrees(
            *w, to_keys(r), suppressed_by(f, keyed(f, keyed_of(*by)), table)) by {
            let s = alert_scope(f.run.id, 2, first_row(table));
            let whole = keyed(f, keyed_of(*by));
            assert(is_here(*w, at, f, s));
            lemma_staying(f, terms, s);
            lemma_key_values(f, keyed_of(*by), s);
            assert(whole.terms == reads(f, terms)) by {
                reveal(keyed);
            }
            assert(terms.len() == by.terms@.len());
            assert(agrees(*w, given, each(by.terms@.len(), of_staying(terms)(f, s))));
            let stay = KeyedBy { terms: all_stay(whole.terms), ..whole };
            if given is Ok && r is Ok {
                assert(to_keys(r)->Ok_0 == formal_keys_of(stay, given->Ok_0));
            }
        }
    }
    r
}

/// Tells what is known from why the rest is not.
#[verus_spec(r =>
    ensures
        match r {
            Ok((Some(v), None)) => of == Ok::<T, Ended>(v),
            Ok((None, Some(why))) => of == Err::<T, Ended>(why) && !(why is Lacks),
            Err(why) => of == Err::<T, Ended>(why) && why is Lacks,
            _ => false,
        },
)]
fn told<T>(of: Result<T, Ended>) -> Result<(Option<T>, Option<Ended>), Ended> {
    match of {
        Ok(v) => Ok((Some(v), None)),
        Err(Ended::Lacks(what)) => Err(Ended::Lacks(what)),
        Err(why) => Ok((None, Some(why))),
    }
}

verus! {

/// Whether what is known of something, or else what stops it, is what the
/// definition gives.
pub open(crate) spec fn is_told<X>(w: Here, k: Option<X>, why: Option<Ended>, f: Fate<X>) -> bool {
    match (k, why, f) {
        (Some(v), None, Ok(x)) => v == x,
        (None, Some(why), Err(stop)) => !(why is Lacks) && ends(*w.env, why, stop),
        _ => false,
    }
}

/// Whether nobody can say without more, in any world.
pub open(crate) spec fn lacks_here(w: Here, why: Ended) -> bool {
    why matches Ended::Lacks(what) && forall|f: World| #[trigger]
        suits(w, f) ==> lacking(*w.env, what)
}

/// Whether these are the keys of an alert in every world, and what stops one
/// of them.
pub open(crate) spec fn all_known(
    w: Here,
    rule: means::Alert,
    rows: Table,
    k: Keys,
    why: Option<Ended>,
) -> bool {
    forall|f: World| #[trigger]
        suits(w, f) ==> keys_are(k, f, rule, rows) && stopped(w, why, has_keys(f, rule, rows))
}

} // verus!

/// What `dedup` knows an alert by.
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        match r {
            Ok((k, why)) => forall|f: World| #[trigger] suits(*w, f) ==> match alike_by(alert_of(*rule)) {
                Some(of) => is_told(*w, key_if(k), why, alert_key(f, of, lines_of(rows@))),
                None => why is None,
            },
            Err(why) => lacks_here(*w, why),
        },
)]
fn by_dedup(
    w: &Here<'_>,
    rule: &Alert,
    rows: &Vec<Line>,
) -> Result<(Option<Vec<Value>>, Option<Ended>), Ended> {
    proof! { lemma_alert(module_of(*w.module), *rule); }
    match &rule.dedup {
        Some(Dedup::SameValues(of, _) | Dedup::Joins(_, _, of)) => {
            let found = key_of(w, of, rows);
            proof_decl! { let ghost given = found; }
            proof! {
                assert(alike_by(alert_of(*rule)) == Some(terms_of(*of)));
                assert forall|f: World| #[trigger] suits(*w, f) implies agrees(
                    *w, to_place(given), alert_key(f, terms_of(*of), lines_of(rows@))) by {}
            }
            told(found)
        }
        _ => Ok((None, None)),
    }
}

/// What `suppression` does.
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        match r {
            Ok((k, why)) => forall|f: World| #[trigger] suits(*w, f) ==> match alert_of(*rule).suppression {
                Some((_, by, false)) => is_told(
                    *w, keys_if(k), why, suppressed_by(f, keyed(f, by), lines_of(rows@))),
                _ => why is None,
            },
            Err(why) => lacks_here(*w, why),
        },
)]
#[expect(
    clippy::type_complexity,
    reason = "a key for each alert, and why there are no more"
)]
fn by_suppression(
    w: &Here<'_>,
    rule: &Alert,
    rows: &Vec<Line>,
) -> Result<(Option<Vec<Option<Vec<Value>>>>, Option<Ended>), Ended> {
    proof! {
        lemma_alert(module_of(*w.module), *rule);
        lemma_rule_opens(*w.env, *rule);
        broadcast use lemma_open_both;
    }
    match &rule.suppression {
        Some((_, by, false)) => {
            let found = suppression_of(w, by, rows);
            proof_decl! { let ghost given = found; }
            proof! {
                assert forall|f: World| #[trigger] suits(*w, f) implies agrees(*w, to_keys(given),
                    suppressed_by(f, keyed(f, keyed_of(*by)), lines_of(rows@))) by {}
            }
            told(found)
        }
        _ => Ok((None, None)),
    }
}

/// What `consumes` does.
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        match r {
            Ok((k, why)) => forall|f: World| #[trigger] suits(*w, f) ==> match alert_of(*rule).consumes {
                Some(per) => is_told(*w, key_if(k), why, alert_key(f, per, lines_of(rows@))),
                None => why is None,
            },
            Err(why) => lacks_here(*w, why),
        },
)]
fn by_consumes(
    w: &Here<'_>,
    rule: &Alert,
    rows: &Vec<Line>,
) -> Result<(Option<Vec<Value>>, Option<Ended>), Ended> {
    proof! { lemma_alert(module_of(*w.module), *rule); }
    match &rule.consumes {
        Some(per) => {
            let found = key_of(w, per, rows);
            proof_decl! { let ghost given = found; }
            proof! {
                assert forall|f: World| #[trigger] suits(*w, f) implies agrees(
                    *w, to_place(given), alert_key(f, terms_of(*per), lines_of(rows@))) by {}
            }
            told(found)
        }
        None => Ok((None, None)),
    }
}

/// What an alert is known by, and what stops the first that nobody can
/// compute.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        match r {
            Ok((k, why)) => all_known(*w, alert_of(*rule), lines_of(rows@), k, why),
            Err(why) => lacks_here(*w, why),
        },
)]
pub(crate) fn known_by(
    w: &Here<'_>,
    rule: &Alert,
    rows: &Vec<Line>,
) -> Result<(Keys, Option<Ended>), Ended> {
    let (dedup, first) = by_dedup(w, rule, rows)?;
    let (suppression, second) = by_suppression(w, rule, rows)?;
    let (consumes, third) = by_consumes(w, rule, rows)?;
    proof_decl! { let ghost all = (first, second, third); }
    let k = Keys {
        dedup,
        suppression,
        consumes,
    };
    let why = match (first, second, third) {
        (Some(why), _, _) | (None, Some(why), _) => Some(why),
        (None, None, why) => why,
    };
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies keys_are(
            k, f, alert_of(*rule), lines_of(rows@)) && stopped(
            *w, why, has_keys(f, alert_of(*rule), lines_of(rows@))) by {}
    }
    Ok((k, why))
}
