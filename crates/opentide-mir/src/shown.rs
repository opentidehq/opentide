//! What an alert shows: `payload` (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_each_column};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{alert_scope, carried, carried_of, each_carried};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{one_term, set_terms};

use crate::alike::alone;
#[cfg(verus_keep_ghost)]
use crate::alike::lacks_here;
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::given::{Ended, Row};
use crate::keyed::{one, with_ints};
use crate::lists::{list_distinct, present};
use crate::module::Term;
#[cfg(verus_keep_ghost)]
use crate::past::payload_in;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::to_value;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{columns_of, module_of, term_of};

/// What a term gives for a row of an alert.
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        match r {
            Ok(r) => forall|f: World, i: nat| #![trigger carried_of(f, term_of(*x), i, record_of(*row))]
                suits(*w, f) ==> carried_of(f, term_of(*x), i, record_of(*row)) == value_of(r),
            Err(why) => lacks_here(*w, why),
        },
)]
fn of_row(w: &Here<'_>, x: &Term, row: &Row) -> Result<Value, Ended> {
    let none: Row = Vec::new();
    let at = Scope {
        row,
        ..alone(&none)
    };
    let found = term(w, x, at);
    proof_decl! { let ghost given = to_value(found); }
    proof! {
        assert(record_of(none) =~= Seq::empty());
        assert forall|f: World, i: nat| suits(*w, f) implies #[trigger] is_here(
            *w, at, f, alert_scope(f.run.id, 4, Seq::empty()).on(i, record_of(*row))) by {}
        if let Err(Ended::Lacks(ref what)) = found {
            assert forall|f: World| #[trigger] suits(*w, f) implies crate::given::lacking(*w.env, *what) by {
                let s = alert_scope(f.run.id, 4, Seq::empty()).on(0, record_of(*row));
                assert(is_here(*w, at, f, s));
                assert(agrees(*w, given, opentide_semantics::meaning::term(f, term_of(*x), s)));
            }
        }
    }
    match found {
        Ok(v) => Ok(v),
        Err(Ended::Lacks(what)) => Err(Ended::Lacks(what)),
        // "A term that fails there is `missing`."
        Err(_) => Ok(Value::Missing),
    }
}

/// What a term gives for each row of an alert.
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> each_carried(
                f, term_of(*x), lines_of(rows@)) == values_of(r),
            Err(why) => lacks_here(*w, why),
        },
)]
fn of_rows(w: &Here<'_>, x: &Term, rows: &Vec<Line>) -> Result<Vec<Value>, Ended> {
    proof! { assert(lines_of(rows@).len() == rows@.len()); }
    if rows.is_empty() {
        let none: Row = Vec::new();
        let v = of_row(w, x, &none)?;
        proof! { assert(record_of(none) =~= Seq::empty()); }
        let r = crate::keyed::alone(v);
        proof! {
            assert forall|f: World| #[trigger] suits(*w, f) implies each_carried(
                f, term_of(*x), lines_of(rows@)) == values_of(r) by {
                assert(carried_of(f, term_of(*x), 0, record_of(none)) == value_of(v));
            }
        }
        return Ok(r);
    }
    let mut out: Vec<Value> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, one_term(term_of(*x))),
            i <= rows@.len(),
            out@.len() == i,
            forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i ==> value_of(#[trigger] out@[k])
                == carried_of(f, term_of(*x), k as nat, line_of(rows@[k]).row),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let v = of_row(w, x, &rows[i].row)?;
        proof! {
            assert forall|f: World| #[trigger] suits(*w, f) implies value_of(v) == carried_of(
                f, term_of(*x), i as nat, line_of(rows@[i as int]).row) by {}
        }
        out.push(v);
        i += 1;
    }
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies each_carried(
            f, term_of(*x), lines_of(rows@)) == values_of(out) by {
            assert(each_carried(f, term_of(*x), lines_of(rows@)) =~= values_of(out));
        }
    }
    Ok(out)
}

/// "Terms over an alert's rows, each giving their different values."
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> carried(
                f, term_of(*x), lines_of(rows@)) == value_of(r),
            Err(why) => lacks_here(*w, why),
        },
)]
fn of_alert(w: &Here<'_>, x: &Term, rows: &Vec<Line>) -> Result<Value, Ended> {
    let all = of_rows(w, x, rows)?;
    let kept = list_distinct(&present(&all));
    proof! { assert(values_of(kept).len() == kept@.len()); }
    if kept.is_empty() {
        return Ok(Value::Missing);
    }
    Ok(with_ints(one(&Value::List(kept))))
}

/// What an alert shows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        all_held(*w, set_terms(columns_of(*of))),
        rule.payload == columns_of(*of),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> record_of(r) == payload_in(
                f, rule, lines_of(rows@)),
            Err(why) => lacks_here(*w, why),
        },
)]
pub(crate) fn payload(
    w: &Here<'_>,
    of: &Vec<(String, Term)>,
    rows: &Vec<Line>,
) -> Result<Row, Ended> {
    let mut out: Row = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, set_terms(columns_of(*of))),
            i <= of@.len(),
            out@.len() == i,
            rule.payload == columns_of(*of),
            forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i ==> record_of(out)[k]
                == #[trigger] payload_in(f, rule, lines_of(rows@))[k],
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_each_column(module_of(*w.module), *of, i as int); }
        let v = of_alert(w, &of[i].1, rows)?;
        proof_decl! { let ghost was = record_of(out); }
        let name = of[i].0.clone();
        out.push((name, v));
        proof! {
            assert(record_of(out) =~= was.push((of@[i as int].0@, value_of(v))));
            assert forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i + 1 implies record_of(out)[k]
                == #[trigger] payload_in(f, rule, lines_of(rows@))[k] by {
                if k == i {
                    assert(rule.payload[k] == (of@[k].0@, term_of(of@[k].1)));
                } else {
                    assert(record_of(out)[k] == was[k]);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies record_of(out) == payload_in(
            f, rule, lines_of(rows@)) by {
            assert(record_of(out) =~= payload_in(f, rule, lines_of(rows@)));
        }
    }
    Ok(out)
}
