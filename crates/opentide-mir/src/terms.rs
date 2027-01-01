//! The value of a term and of a predicate (specs/mir.md, "Terms" and
//! "Predicates").

#[cfg(verus_keep_ghost)]
use crate::held::{
    all_held, lemma_both, lemma_box_asked, lemma_each_argument, lemma_each_case,
    lemma_each_predicate, lemma_each_term, lemma_opens, lemma_predicate, lemma_term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::predicate_well;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{
    Part, call_parts, each_argument, each_case, function_opens, function_parts, one_predicate,
    one_term, some_predicates, some_terms, test_opens,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Ask, Crumb, Fate, Reply, Scope as Sees, Stop, Table, both as formal_both, each, picked,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal_function;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::Says;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{self as formal, World};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::*;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means, column, listed, over};

use crate::budget::deeper;
use crate::called::{Ready, call_within, ready, takes};
#[cfg(verus_keep_ghost)]
use crate::called::{fits_arity, is_ready, left_of};
use crate::columns::{column_of_row, columns, each_value, field_value, held_value, leaves};
use crate::family::both;
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, joined, lemma_joined, lemma_next, lemma_none,
    lemma_stops,
};
use crate::given::{Ended, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{
    are_open, asks_box, asks_open, ends, given_by, is_fate, lacking, lemma_open_one,
};
use crate::keyed::{again, one};
use crate::lists::present;
use crate::members::elements;
use crate::module::{Argument, Function, Opaque, Open, Predicate, Term, Test};
use crate::option::word;
use crate::picks::order;
#[cfg(verus_keep_ghost)]
use crate::plans::of_sets;
use crate::plans::{names_set, set_values, table};
use crate::read::characters;
use crate::scope::{Bound, Here, Scope, named};
#[cfg(verus_keep_ghost)]
use crate::scope::{bound_of, scope_is, sides_of, suits};
#[cfg(verus_keep_ghost)]
use crate::simple::{heads, lemma_scalar};
use crate::size::{hold_call, hold_test, keep};
use crate::table::lay;
#[cfg(verus_keep_ghost)]
use crate::table::{lines_of, paired};
use crate::taken::{every, some, testing};
#[cfg(verus_keep_ghost)]
use crate::taken::{lemma_list_filter, lemma_list_map, of_item};
use crate::tested::test_within;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{
    argument_of, arguments_of, cases_of, columns_of, function_of, module_of, opaque_of,
    open_predicate_of, open_term_of, plan_of, predicate_of, predicates_of, term_of, terms_of,
    test_of,
};
use crate::work::find_column;

verus! {

/// What was found, to the definition.
pub open(crate) spec fn to_value(r: Result<Value, Ended>) -> Result<Means, Ended> {
    match r {
        Ok(v) => Ok(value_of(v)),
        Err(why) => Err(why),
    }
}

/// The same for some values.
pub open(crate) spec fn to_values(r: Result<Vec<Value>, Ended>) -> Result<Seq<Means>, Ended> {
    match r {
        Ok(v) => Ok(values_of(v)),
        Err(why) => Err(why),
    }
}

/// And for some truth values.
pub open(crate) spec fn to_truths(r: Result<Vec<Truth>, Ended>) -> Result<Seq<Truth>, Ended> {
    match r {
        Ok(v) => Ok(v@),
        Err(why) => Err(why),
    }
}

/// Some terms.
pub open(crate) spec fn of_terms(xs: Seq<means::Term>) -> Family<Means> {
    |f: World, s: Sees| nth_term(f, xs, s)
}

/// Some predicates.
pub open(crate) spec fn of_preds(ps: Seq<means::Predicate>) -> Family<Truth> {
    |f: World, s: Sees| nth_pred(f, ps, s)
}

/// Some arguments.
pub open(crate) spec fn of_arguments(args: Seq<means::Argument>) -> Family<Means> {
    |f: World, s: Sees| nth_argument(f, args, s)
}

/// What a function's own part, the one after `n` arguments, gives for some
/// items.
pub open(crate) spec fn of_items(own: means::Function, n: nat, items: Seq<Means>) -> Family<Means> {
    |f: World, s: Sees| of_item(inner_of(f, own, s.part(n)), items)
}

/// What a predicate says of some items.
pub open(crate) spec fn of_said(p: means::Predicate, name: Text, items: Seq<Means>) -> Family<
    Truth,
> {
    |f: World, s: Sees| of_element(saying(f, p), name, items, s)
}

/// What is said of the element with this number.
pub open(crate) spec fn of_element(p: Says, name: Text, items: Seq<Means>, s: Sees) -> spec_fn(
    int,
) -> Fate<Truth> {
    |i: int| p(s.part(1).element(i as nat, name, items[i]))
}

/// What a predicate says of a list's elements.
proof fn lemma_over(v: Fate<Means>, name: Text, p: Says, s: Sees)
    ensures
        formal::over_elements(v, name, p, s) == match v {
            Err(stop) => Err(stop),
            Ok(Means::Missing) => Ok(None),
            Ok(v) => match each(listed(v).len(), of_element(p, name, listed(v), s)) {
                Err(stop) => Err(stop),
                Ok(said) => Ok(Some(said)),
            },
        },
{
    reveal(formal::over_elements);
    broadcast use each_same;

}

} // verus!

/// The value of a term.
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, term_of(*x), s),
        ),
    decreases w.left, *x, 1nat, 1nat,
)]
pub(crate) fn term(w: &Here<'_>, x: &Term, at: Scope<'_>) -> Result<Value, Ended> {
    let before = w.budget.held();
    let made = term_here(w, x, deeper(w, at)?)?;
    keep(w.budget, before, &made)?;
    Ok(made)
}

/// The same, where it is counted.
#[verus_verify(spinoff_prover, rlimit(30))]
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, term_of(*x), s),
        ),
    decreases w.left, *x, 1nat, 0nat,
)]
fn term_here(w: &Here<'_>, x: &Term, at: Scope<'_>) -> Result<Value, Ended> {
    proof! {
        lemma_term(module_of(*w.module), *x);
        lemma_opens(*w, Part::Term(term_of(*x)), Seq::empty());
        lemma_box_asked(*w, Part::Term(term_of(*x)), Seq::empty());
        if let Term::Open(open) = x {
            lemma_open_one(*w.env, open_term_of(*open));
        }
        broadcast use {lemma_field, lemma_held, lemma_const, lemma_choose, lemma_bool, lemma_param, lemma_element, lemma_run};
    }
    match x {
        Term::Field(name, of) => field(w, at, name.as_str(), of.as_ref()),
        Term::Held(name, of) => held(w, at, name.as_str(), of.as_ref()),
        Term::Const(v) => Ok(again(v)),
        Term::Call(..) => call_of(w, x, at),
        Term::Choose(cases, otherwise) => match first_case(w, cases, at)? {
            Some(v) => Ok(v),
            None => match otherwise {
                Some(x) => term(w, x, at),
                None => Ok(Value::Missing),
            },
        },
        Term::Bool(p) => Ok(match pred(w, p, at)? {
            Truth::True => Value::Bool(true),
            Truth::False => Value::Bool(false),
            Truth::Unknown => Value::Missing,
        }),
        Term::Scalar(..) => scalar(w, x, at),
        Term::Now => Ok(Value::Time(w.times.now)),
        Term::Start => Ok(time(w.times.start)),
        Term::End => Ok(time(w.times.end)),
        Term::Param(name) => Ok(named(at.params, name.as_str())),
        Term::Element(name) => Ok(named(at.elements, name.as_str())),
        Term::Row => Ok(Value::List(leaves(&Value::Map(columns(at.row, false))))),
        Term::Columns => Ok(Value::List(each_value(&columns(at.row, true)))),
        Term::Opaque(ask) => answer(w, ask, at),
        Term::Open(open) => open_term(w, open, at),
    }
}

/// "c of the plan's row", which the engine picks where there are several.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        x is Scalar ==> forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, term_of(*x), s),
        ),
    decreases w.left, *x, 0nat,
)]
fn scalar(w: &Here<'_>, x: &Term, at: Scope<'_>) -> Result<Value, Ended> {
    let Term::Scalar(plan, name, params) = x else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_term(module_of(*w.module), *x); }
    proof_decl! {
        let ghost of = columns_of(*params);
        let ghost given = |values: Seq<Means>| over(Seq::empty(), paired(heads(of), values));
        let ghost inside = |s: Sees, values: Seq<Means>|
            Sees { row: Seq::empty(), ..s.part(1).given(given(values)) };
        let ghost row_of = |f: World, s: Sees, rows: Table| {
            if rows.len() == 0 {
                Means::Missing
            } else {
                let nth = picked(f.env, s.site.at(Crumb::Part(2)), rows.len())[0];
                opentide_semantics::value::one(column(Means::Map(rows[nth].row), name@))
            }
        };
    }
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::term(
            f,
            term_of(*x),
            s,
        ) == match each(params@.len(), of_sets(of)(f, s.part(0))) {
            Err(stop) => Err(stop),
            Ok(values) => match formal::table(f, plan_of(**plan), inside(s, values)) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(row_of(f, s, rows)),
            },
        } && is_here(*w, at, f, s.part(0)) by {
            lemma_scalar(f, plan_of(**plan), name@, of, s);
        }
    }
    let values = set_values(w, params, at)?;
    let names = names_set(params);
    let nothing: Row = Vec::new();
    let mut more: Row = Vec::new();
    proof! {
        assert(record_of(nothing) =~= Seq::empty());
        assert(record_of(more) =~= Seq::empty());
    }
    lay(&mut more, &names, &values);
    let given_too = Bound::All(at.params, &more);
    let within = Scope {
        row: &nothing,
        params: &given_too,
        ..at
    };
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies is_here(
            *w,
            within,
            f,
            inside(s, values_of(values)),
        ) by {}
    }
    let rows = table(w, plan, within)?;
    if rows.is_empty() {
        return Ok(Value::Missing);
    }
    let first = order(w.env, rows.len())?[0];
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] picked(
            f.env,
            s.site.at(Crumb::Part(2)),
            rows@.len(),
        )[0] == first by {}
        assert(lines_of(rows@)[first as int].row == record_of(*rows@[first as int].row));
    }
    Ok(again(one(&column_of_row(
        &rows[first].row,
        characters(name.as_str()).as_slice(),
    ))))
}

/// A time that may not be there.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::time_or_missing(crate::scope::time_of(at)),
)]
pub(crate) fn time(at: Option<i64>) -> Value {
    match at {
        Some(at) => Value::Time(at),
        None => Value::Missing,
    }
}

/// "The row's value", of another side where `of` names one.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
        r matches Ok(r) ==> value_of(r) == opentide_semantics::value::one(
            opentide_semantics::value::column(
                Means::Map(
                    match of {
                        None => record_of(*at.row),
                        Some(side) => if sides_of(*at.of).contains_key(side@) {
                            sides_of(*at.of)[side@]
                        } else {
                            Seq::empty()
                        },
                    },
                ),
                name@,
            ),
        ),
)]
fn field(w: &Here<'_>, at: Scope<'_>, name: &str, of: Option<&String>) -> Result<Value, Ended> {
    let nothing: Vec<(String, Value)> = Vec::new();
    proof! { assert(record_of(nothing) =~= Seq::empty()); }
    let row = match of {
        None => at.row,
        Some(side) => match at.of.get(characters(side.as_str()).as_slice()) {
            Some(row) => row,
            None => &nothing,
        },
    };
    find_column(w.budget, row, name)?;
    Ok(field_value(row, name))
}

/// "The value of the same column as the row has it."
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
        r matches Ok(r) ==> value_of(r) == opentide_semantics::value::column(
            Means::Map(
                match of {
                    None => record_of(*at.row),
                    Some(side) => if sides_of(*at.of).contains_key(side@) {
                        sides_of(*at.of)[side@]
                    } else {
                        Seq::empty()
                    },
                },
            ),
            name@,
        ),
)]
fn held(w: &Here<'_>, at: Scope<'_>, name: &str, of: Option<&String>) -> Result<Value, Ended> {
    let nothing: Vec<(String, Value)> = Vec::new();
    proof! { assert(record_of(nothing) =~= Seq::empty()); }
    let row = match of {
        None => at.row,
        Some(side) => match at.of.get(characters(side.as_str()).as_slice()) {
            Some(row) => row,
            None => &nothing,
        },
    };
    find_column(w.budget, row, name)?;
    Ok(held_value(row, name))
}

/// The value of an open one.
#[verus_spec(r =>
    requires
        open.candidates matches Some(of) ==> all_held(*w, some_terms(terms_of(of))),
        asks_open(*w.env, open.id@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, means::Term::Open(open_term_of(*open)), s),
        ),
    decreases w.left, *open,
)]
fn open_term(w: &Here<'_>, open: &Open<Term>, at: Scope<'_>) -> Result<Value, Ended> {
    proof! { broadcast use {lemma_open_term, lemma_each_term}; }
    match &open.candidates {
        None => w.env.valued(&open.id),
        Some(of) => {
            let nth = w.env.nth(&open.id, of.len())?;
            term(w, &of[nth], at)
        }
    }
}

/// What a box answers, or does when it fails.
#[verus_spec(r =>
    requires
        all_held(*w, call_parts(opaque_of(*ask))),
        asks_box(*w.env, ask.name@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, means::Term::Opaque(opaque_of(*ask)), s),
        ),
    decreases w.left, *ask,
)]
fn answer(w: &Here<'_>, ask: &Opaque, at: Scope<'_>) -> Result<Value, Ended> {
    proof! {
        lemma_both(
            module_of(*w.module),
            each_argument(arguments_of(ask.args)).flatten(),
            match opaque_of(*ask).holds { Some(p) => one_predicate(*p), None => Seq::empty() },
        );
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies match each(
            ask.args@.len(),
            of_arguments(arguments_of(ask.args))(f, s),
        ) {
            Err(stop) => #[trigger] formal::term(f, means::Term::Opaque(opaque_of(*ask)), s) == Err::<
                Means,
                Stop,
            >(stop),
            Ok(args) => (f.env.boxes)(
                Ask { call: opaque_of(*ask), args, inputs: Seq::empty(), site: s.site },
            ) matches Reply::Gives(v) ==> formal::term(f, means::Term::Opaque(opaque_of(*ask)), s)
                == Ok::<Means, Stop>(v),
        } by {
            lemma_box(f, opaque_of(*ask), s);
        }
    }
    let args = arguments(w, &ask.args, at)?;
    let r = w.env.says(&ask.name, &args);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, means::Term::Opaque(opaque_of(*ask)), s),
        ) by {
            let given = each(ask.args@.len(), of_arguments(arguments_of(ask.args))(f, s));
            let asked = Ask {
                call: opaque_of(*ask),
                args: values_of(args),
                inputs: Seq::empty(),
                site: s.site,
            };
            assert(given == Ok::<Seq<Means>, Stop>(values_of(args)));
            if r is Ok {
                assert((given_by(*w.env).boxes)(asked.call.name, asked.args) == Some(value_of(r->Ok_0)));
                assert((f.env.boxes)(asked) == Reply::Gives(value_of(r->Ok_0)));
            }
        }
    }
    r
}

/// The value of one of some terms. A constant is only copied: only a long one
/// takes steps here, and the others some for all of them together.
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, term_of(*x), s),
        ),
    decreases w.left, *x, 1nat, 2nat,
)]
fn one_of_some(w: &Here<'_>, x: &Term, at: Scope<'_>) -> Result<Value, Ended> {
    if matches!(x, Term::Const(_)) {
        let before = w.budget.held();
        let made = term_here(w, x, at)?;
        keep(w.budget, before, &made)?;
        // A text is one block to copy, a list or a map one for each of its parts.
        let block = if matches!(made, Value::List(_) | Value::Map(_)) {
            256
        } else {
            4096
        };
        w.budget
            .spend(w.budget.held().saturating_sub(before) / block)?;
        return Ok(made);
    }
    term(w, x, at)
}

/// The values of some terms.
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(*xs))),
    ensures
        all_give(*w, at, of_terms(terms_of(*xs)), xs@.len(), to_values(r)),
        r matches Ok(r) ==> r@.len() == xs@.len(),
    decreases w.left, *xs, 0nat,
)]
pub(crate) fn terms(w: &Here<'_>, xs: &Vec<Term>, at: Scope<'_>) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(xs.len());
    let mut constants: usize = 0;
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_terms(terms_of(*xs)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, some_terms(terms_of(*xs))),
            i <= xs@.len(),
            !gone ==> out@.len() == i,
            each_one == of_terms(terms_of(*xs)),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }),
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        proof! { broadcast use lemma_each_term; }
        if matches!(xs[i], Term::Const(_)) && constants < xs.len() {
            constants += 1;
        }
        let made = one_of_some(w, &xs[i], at);
        proof! {
            assert(terms_of(*xs)[i as int] == term_of(xs@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(scope_is(at, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Ok(value_of(v)));
                }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, xs@.len(), if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    // Eight constants take what another term does.
    w.budget.spend((constants as u64).saturating_add(7) / 8)?;
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// What some predicates say.
#[verus_spec(r =>
    requires
        all_held(*w, some_predicates(predicates_of(*xs))),
    ensures
        all_give(*w, at, of_preds(predicates_of(*xs)), xs@.len(), to_truths(r)),
        r matches Ok(r) ==> r@.len() == xs@.len(),
    decreases w.left, *xs,
)]
fn preds(w: &Here<'_>, xs: &Vec<Predicate>, at: Scope<'_>) -> Result<Vec<Truth>, Ended> {
    let mut out: Vec<Truth> = Vec::with_capacity(xs.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_preds(predicates_of(*xs)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(out@ =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, some_predicates(predicates_of(*xs))),
            i <= xs@.len(),
            !gone ==> out@.len() == i,
            each_one == of_preds(predicates_of(*xs)),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(out@) }),
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        proof! { broadcast use lemma_each_predicate; }
        let made = pred(w, &xs[i], at);
        proof! {
            assert(predicates_of(*xs)[i as int] == predicate_of(xs@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                made,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(scope_is(at, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, made));
        }
        match made {
            Ok(v) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(out@) }, Ok(v));
                }
                proof_decl! { let ghost before = out@; }
                out.push(v);
                proof! { assert(out@ =~= before.push(v)); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(out@) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, xs@.len(), if gone { Err(Ended::Row) } else { Ok(out@) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// The values of a box's arguments.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        all_held(*w, each_argument(arguments_of(*xs)).flatten()),
    ensures
        all_give(*w, at, of_arguments(arguments_of(*xs)), xs@.len(), to_values(r)),
        r matches Ok(r) ==> r@.len() == xs@.len(),
    decreases w.left, *xs,
)]
pub(crate) fn arguments(
    w: &Here<'_>,
    xs: &Vec<Argument>,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(xs.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_arguments(arguments_of(*xs)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, each_argument(arguments_of(*xs)).flatten()),
            i <= xs@.len(),
            !gone ==> out@.len() == i,
            each_one == of_arguments(arguments_of(*xs)),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }),
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        proof! { broadcast use lemma_each_argument; }
        let made = match &xs[i] {
            Argument::Row => Ok(Value::Map(columns(at.row, true))),
            Argument::Term(_, x) => term(w, x, at),
        };
        proof! {
            assert(arguments_of(*xs)[i as int] == argument_of(xs@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(scope_is(at, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Ok(value_of(v)));
                }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, xs@.len(), if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// The value of a call.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*x))),
    ensures
        x is Call ==> forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal::term(f, term_of(*x), s),
        ),
    decreases w.left, *x, 0nat,
)]
fn call_of(w: &Here<'_>, x: &Term, at: Scope<'_>) -> Result<Value, Ended> {
    let Term::Call(of, args, each_element) = x else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let each_element = *each_element;
    proof! {
        lemma_term(module_of(*w.module), *x);
        lemma_opens(*w, Part::Term(term_of(*x)), Seq::empty());
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::term(
            f,
            term_of(*x),
            s,
        ) == match each(args@.len(), of_terms(terms_of(*args))(f, s)) {
            Ok(values) => formal_function::call(
                f.env,
                function_of(*of),
                values,
                each_element,
                inner_of(f, function_of(*of), s.part(args@.len())),
            ),
            Err(Stop::Row) => match function_of(*of) {
                means::Function::Bin { origin: Some(origin), .. } => match formal::term(
                    f,
                    *origin,
                    s.part(args@.len()),
                ) {
                    Err(stop) => Err(stop),
                    Ok(_) => Err(Stop::Row),
                },
                _ => Err(Stop::Row),
            },
            Err(stop) => Err(stop),
        } by {
            lemma_call(f, function_of(*of), terms_of(*args), each_element, s);
        }
    }
    let values = match terms(w, args, at) {
        Ok(values) => values,
        // The point a `bin` counts from stands beside its value.
        Err(Ended::Row) => {
            if let Function::Bin {
                origin: Some(origin),
                ..
            } = of
            {
                proof! {
                    assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies is_here(
                        *w,
                        at,
                        f,
                        s.part(args@.len()),
                    ) by {
                        assert(scope_is(at, s.part(args@.len())));
                    }
                }
                term(w, origin, at)?;
            }
            return Err(Ended::Row);
        }
        Err(why) => return Err(why),
    };
    hold_call(w.budget, of, &values, each_element)?;
    match of {
        Function::ListMap { .. } | Function::ListFilter { .. } => {
            on_items(w, of, &values, each_element, at)
        }
        Function::Bin {
            origin: Some(origin),
            ..
        } => {
            let start = term(w, origin, at);
            call_within(w.env, of, &values, each_element, Some(&start), w.budget)
        }
        _ => call_within(w.env, of, &values, each_element, None, w.budget),
    }
}

/// `list_map` and `list_filter`, whose own part is computed for each element.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        all_held(*w, function_parts(function_of(*of))),
        are_open(*w.env, function_opens(function_of(*of))),
        of is ListMap || of is ListFilter,
        fits_arity(*of, values@.len()),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> is_fate(
            *w.env,
            r,
            #[trigger] formal_function::call(
                f.env,
                function_of(*of),
                values_of(*values),
                each_element,
                inner_of(f, function_of(*of), s.part(values@.len())),
            ),
        ),
    decreases w.left, *of, 2nat,
)]
fn on_items(
    w: &Here<'_>,
    of: &Function,
    values: &Vec<Value>,
    each_element: bool,
    at: Scope<'_>,
) -> Result<Value, Ended> {
    if !takes(of, values.len()) {
        return Err(Ended::Lacks(Lacks::Module));
    }
    let left = ready(w.env, of, values, each_element)?;
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal_function::call(
            f.env,
            function_of(*of),
            values_of(*values),
            each_element,
            inner_of(f, function_of(*of), s.part(values@.len())),
        ) == left_of(left, f.env, function_of(*of), inner_of(f, function_of(*of), s.part(values@.len()))) by {
            assert(is_ready(
                f.env,
                function_of(*of),
                values_of(*values),
                each_element,
                inner_of(f, function_of(*of), s.part(values@.len())),
                left,
            ));
        }
    }
    let args = match left {
        Ready::Done(v) => return Ok(v),
        Ready::Whole(args) => args,
        // Neither takes its list element by element: it reads the list.
        Ready::Each(_) => return Err(Ended::Lacks(Lacks::Module)),
    };
    let items = elements(&args[0]);
    proof! {
        assert(values_of(args)[0] == value_of(args@[0]));
        assert(values_of(items).len() == items@.len());
        let n = values@.len();
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal_function::function(
            f.env,
            function_of(*of),
            values_of(args),
            inner_of(f, function_of(*of), s.part(n)),
        ) == match each(items@.len(), of_items(function_of(*of), n, values_of(items))(f, s)) {
            Ok(made) => Ok::<Means, Stop>(
                Means::List(
                    if of is ListMap {
                        formal_function::present(made)
                    } else {
                        formal_function::chosen(values_of(items), made)
                    },
                ),
            ),
            Err(stop) => Err(stop),
        } by {
            let inner = inner_of(f, function_of(*of), s.part(n));
            if of is ListMap {
                lemma_list_map(f.env, function_of(*of), values_of(args), inner);
            } else {
                lemma_list_filter(f.env, function_of(*of), values_of(args), inner);
            }
        }
    }
    let made = of_each(w, of, &items, values.len(), at)?;
    Ok(Value::List(match of {
        Function::ListMap { .. } => present(&made),
        _ => kept(&items, &made),
    }))
}

/// What a function's own part gives for each element.
#[verus_spec(r =>
    requires
        all_held(*w, function_parts(function_of(*of))),
        of is ListMap || of is ListFilter,
    ensures
        all_give(*w, at, of_items(function_of(*of), _n as nat, values_of(*items)), items@.len(), to_values(r)),
        r matches Ok(r) ==> r@.len() == items@.len(),
    decreases w.left, *of, 1nat,
)]
fn of_each(
    w: &Here<'_>,
    of: &Function,
    items: &Vec<Value>,
    _n: usize,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(items.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_items(function_of(*of), _n as nat, values_of(*items)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, function_parts(function_of(*of))),
            of is ListMap || of is ListFilter,
            i <= items@.len(),
            !gone ==> out@.len() == i,
            each_one == of_items(function_of(*of), _n as nat, values_of(*items)),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let made = own_part(w, of, &items[i], at);
        proof! {
            assert(values_of(*items)[i as int] == value_of(items@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                match of {
                    Function::ListMap { name, .. } | Function::ListFilter { name, .. } => {
                        let own = s.part(_n as nat).element(i as nat, name@, value_of(items@[i as int]));
                        assert(own.elements =~= s.elements.insert(name@, value_of(items@[i as int])));
                    }
                    _ => {}
                }
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Ok(value_of(v)));
                }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, items@.len(), if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// A function's own part for one element.
#[verus_spec(r =>
    requires
        all_held(*w, function_parts(function_of(*of))),
        of is ListMap || of is ListFilter,
    ensures
        forall|f: World, s: Sees, i: int|
            is_here(*w, at, f, s) ==> is_fate(
                *w.env,
                r,
                #[trigger] inner_of(f, function_of(*of), s)(i, value_of(*v)),
            ),
    decreases w.left, *of, 0nat,
)]
fn own_part(w: &Here<'_>, of: &Function, v: &Value, at: Scope<'_>) -> Result<Value, Ended> {
    match of {
        Function::ListMap { name, make } => {
            let elements = Bound::One(at.elements, name.as_str(), v);
            term(
                w,
                make,
                Scope {
                    elements: &elements,
                    ..at
                },
            )
        }
        Function::ListFilter { name, condition } => {
            let elements = Bound::One(at.elements, name.as_str(), v);
            let said = pred(
                w,
                condition,
                Scope {
                    elements: &elements,
                    ..at
                },
            )?;
            Ok(Value::Bool(matches!(said, Truth::True)))
        }
        _ => Ok(Value::Missing),
    }
}

/// The items of which a predicate is true.
#[verus_spec(r =>
    requires
        items@.len() == said@.len(),
    ensures
        values_of(r) == formal_function::chosen(values_of(*items), values_of(*said)),
)]
fn kept(items: &Vec<Value>, said: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = values_of(*items);
        let ghost of = values_of(*said);
    }
    proof! { assert(values_of(out) =~= formal_function::chosen(all.take(0), of.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            items@.len() == said@.len(),
            all == values_of(*items),
            of == values_of(*said),
            all.len() == items@.len(),
            of.len() == items@.len(),
            values_of(out) == formal_function::chosen(all.take(i as int), of.take(i as int)),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(of.take(i + 1).drop_last() =~= of.take(i as int));
            assert(all[i as int] == value_of(items@[i as int]));
            assert(of[i as int] == value_of(said@[i as int]));
        }
        if let Value::Bool(true) = &said[i] {
            proof_decl! { let ghost before = values_of(out); }
            out.push(again(&items[i]));
            proof! { assert(values_of(out) =~= before.push(all[i as int])); }
        }
        i += 1;
    }
    proof! {
        assert(all.take(i as int) =~= all);
        assert(of.take(i as int) =~= of);
    }
    out
}

/// "The first t whose p is true."
#[verus_spec(r =>
    requires
        all_held(*w, each_case(cases_of(*cases)).flatten()),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value_if(r),
            #[trigger] formal::first_case(f, cases_of(*cases), s, 0),
        ),
    decreases w.left, *cases,
)]
fn first_case(
    w: &Here<'_>,
    cases: &Vec<(Predicate, Term)>,
    at: Scope<'_>,
) -> Result<Option<Value>, Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, each_case(cases_of(*cases)).flatten()),
            i <= cases@.len(),
            forall|f: World, s: Sees| is_here(*w, at, f, s) ==> #[trigger] formal::first_case(
                f,
                cases_of(*cases),
                s,
                0,
            ) == formal::first_case(f, cases_of(*cases), s, i as nat),
        decreases cases@.len() - i,
    ))]
    while i < cases.len() {
        proof! {
            broadcast use lemma_each_case;
            assert(cases_of(*cases)[i as int] == (
                predicate_of(cases@[i as int].0),
                term_of(cases@[i as int].1),
            ));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::first_case(
                f,
                cases_of(*cases),
                s,
                0,
            ) == match formal::pred(f, predicate_of(cases@[i as int].0), s.part(i as nat)) {
                Err(stop) => Err(stop),
                Ok(Truth::True) => match formal::term(
                    f,
                    term_of(cases@[i as int].1),
                    s.part(i as nat),
                ) {
                    Err(stop) => Err(stop),
                    Ok(v) => Ok(Some(v)),
                },
                Ok(_) => formal::first_case(f, cases_of(*cases), s, (i + 1) as nat),
            } && is_here(*w, at, f, s.part(i as nat)) by {
                lemma_case(f, cases_of(*cases), s, i as nat);
            }
        }
        if let Truth::True = pred(w, &cases[i].0, at)? {
            return Ok(Some(term(w, &cases[i].1, at)?));
        }
        i += 1;
    }
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::first_case(
            f,
            cases_of(*cases),
            s,
            0,
        ) == Ok::<Option<Means>, Stop>(None) by {
            lemma_case(f, cases_of(*cases), s, i as nat);
        }
    }
    Ok(None)
}

/// What a predicate says.
#[verus_spec(r =>
    requires
        all_held(*w, one_predicate(predicate_of(*p))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal::pred(f, predicate_of(*p), s),
        ),
    decreases w.left, *p, 3nat,
)]
pub(crate) fn pred(w: &Here<'_>, p: &Predicate, at: Scope<'_>) -> Result<Truth, Ended> {
    let before = w.budget.held();
    let said = pred_here(w, p, deeper(w, at)?)?;
    w.budget.leave(before)?;
    Ok(said)
}

/// The same, where it is counted.
#[verus_verify(spinoff_prover, rlimit(30))]
#[verus_spec(r =>
    requires
        all_held(*w, one_predicate(predicate_of(*p))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal::pred(f, predicate_of(*p), s),
        ),
    decreases w.left, *p, 2nat,
)]
fn pred_here(w: &Here<'_>, p: &Predicate, at: Scope<'_>) -> Result<Truth, Ended> {
    proof! {
        lemma_predicate(module_of(*w.module), *p);
        lemma_opens(*w, Part::Predicate(predicate_of(*p)), Seq::empty());
        if let Predicate::Open(open) = p {
            lemma_open_one(*w.env, open_predicate_of(*open));
        }
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::pred(
            f,
            predicate_of(*p),
            s,
        ) == spelled_pred(f, predicate_of(*p), s) && is_here(*w, at, f, s.part(0)) && match *p {
            Predicate::All(of) | Predicate::Any(of) => of_preds(predicates_of(of))(f, s)
                == nth_pred(f, predicates_of(of), s),
            _ => true,
        } by {
            lemma_pred(f, predicate_of(*p), s);
        }
    }
    match p {
        Predicate::All(of) => Ok(every(&preds(w, of, at)?)),
        Predicate::Any(of) => Ok(some(&preds(w, of, at)?)),
        Predicate::Not(p) => Ok(match pred(w, p, at)? {
            Truth::True => Truth::False,
            Truth::False => Truth::True,
            Truth::Unknown => Truth::Unknown,
        }),
        Predicate::Settle(p) => Ok(match pred(w, p, at)? {
            Truth::Unknown => Truth::False,
            said => said,
        }),
        Predicate::Lit(t) => Ok(*t),
        Predicate::Present(x, empty_list) => {
            let gone = match term(w, x, at)? {
                Value::Missing => true,
                Value::List(all) => {
                    let none = all.is_empty();
                    proof! {
                        assert(none ==> values_of(all) =~= Seq::empty());
                        assert(values_of(all).len() == all@.len());
                    }
                    none && !word(w.env, empty_list)?
                }
                _ => false,
            };
            Ok(if gone { Truth::False } else { Truth::True })
        }
        Predicate::Truth(x) => Ok(match one(&term(w, x, at)?) {
            Value::Bool(true) => Truth::True,
            Value::Bool(false) => Truth::False,
            _ => Truth::Unknown,
        }),
        Predicate::Some(x, name, p) => Ok(match said_of_each(w, &term(w, x, at)?, name, p, at)? {
            Some(said) => some(&said),
            None => Truth::Unknown,
        }),
        Predicate::Every(x, name, p) => Ok(match said_of_each(w, &term(w, x, at)?, name, p, at)? {
            Some(said) => every(&said),
            None => Truth::Unknown,
        }),
        Predicate::Test(p) => tested(w, p, at),
        Predicate::Open(open) => open_pred(w, open, at),
    }
}

/// What a test says.
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(p.test))),
        all_held(*w, some_terms(terms_of(p.values))),
        predicate_well(module_of(*w.module), means::Predicate::Test(test_of(*p))),
        are_open(*w.env, test_opens(test_of(*p))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal::pred(f, means::Predicate::Test(test_of(*p)), s),
        ),
    decreases w.left, *p,
)]
fn tested(w: &Here<'_>, p: &Test, at: Scope<'_>) -> Result<Truth, Ended> {
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::pred(
            f,
            means::Predicate::Test(test_of(*p)),
            s,
        ) == spelled_pred(f, means::Predicate::Test(test_of(*p)), s) && is_here(*w, at, f, s.part(1))
            && is_here(*w, at, f, s.part(0)) && of_terms(terms_of(p.values))(f, s.part(1)) == nth_term(
            f,
            terms_of(p.values),
            s.part(1),
        ) by {
            lemma_pred(f, means::Predicate::Test(test_of(*p)), s);
        }
    }
    let v = term(w, &p.test, at);
    let values = terms(w, &p.values, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            joined(to_value(v), to_values(values)),
            #[trigger] formal_both(
                formal::term(f, term_of(p.test), s.part(0)),
                each(p.values@.len(), of_terms(terms_of(p.values))(f, s.part(1))),
            ),
        ) by {
            assert(is_here(*w, at, f, s.part(0)) && is_here(*w, at, f, s.part(1)));
            lemma_joined(
                *w,
                to_value(v),
                to_values(values),
                formal::term(f, term_of(p.test), s.part(0)),
                each(p.values@.len(), of_terms(terms_of(p.values))(f, s.part(1))),
            );
        }
    }
    let (v, values) = both(v, values)?;
    let of = testing(w.env, &w.module.tokenizers, p)?;
    hold_test(w.budget, of.by, &v, &values)?;
    test_within(of, &v, &values, w.budget)
}

/// What an open one says.
#[verus_spec(r =>
    requires
        open.candidates matches Some(of) ==> all_held(*w, some_predicates(predicates_of(of))),
        asks_open(*w.env, open.id@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal::pred(f, means::Predicate::Open(open_predicate_of(*open)), s),
        ),
    decreases w.left, *open,
)]
fn open_pred(w: &Here<'_>, open: &Open<Predicate>, at: Scope<'_>) -> Result<Truth, Ended> {
    proof! { broadcast use {lemma_open_pred, lemma_each_predicate}; }
    match &open.candidates {
        None => Err(w.env.no_predicate(&open.id)),
        Some(of) => {
            let nth = w.env.nth(&open.id, of.len())?;
            pred(w, &of[nth], at)
        }
    }
}

verus! {

/// What a predicate says of each element of a term's list.
pub open(crate) spec fn said_of(
    f: World,
    x: means::Term,
    name: Text,
    p: means::Predicate,
    s: Sees,
) -> Fate<Option<Seq<Truth>>> {
    formal::over_elements(formal::term(f, x, s.part(0)), name, saying(f, p), s)
}

/// A value that may not be there, to the definition.
pub open(crate) spec fn to_value_if(r: Result<Option<Value>, Ended>) -> Result<
    Option<Means>,
    Ended,
> {
    match r {
        Ok(Some(v)) => Ok(Some(value_of(v))),
        Ok(None) => Ok(None),
        Err(why) => Err(why),
    }
}

/// Truth values that may not be there, likewise.
pub open(crate) spec fn to_truths_if(r: Result<Option<Vec<Truth>>, Ended>) -> Result<
    Option<Seq<Truth>>,
    Ended,
> {
    match r {
        Ok(Some(v)) => Ok(Some(v@)),
        Ok(None) => Ok(None),
        Err(why) => Err(why),
    }
}

} // verus!

/// What a predicate says of each element of a list; `None` when there is none.
#[verus_spec(r =>
    requires
        all_held(*w, one_predicate(predicate_of(*p))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_truths_if(r),
            #[trigger] formal::over_elements(
                Ok(value_of(*v)),
                name@,
                saying(f, predicate_of(*p)),
                s,
            ),
        ),
    decreases w.left, *p, 6nat,
)]
fn said_of_each(
    w: &Here<'_>,
    v: &Value,
    name: &str,
    p: &Predicate,
    at: Scope<'_>,
) -> Result<Option<Vec<Truth>>, Ended> {
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::over_elements(
            Ok(value_of(*v)),
            name@,
            saying(f, predicate_of(*p)),
            s,
        ) == match value_of(*v) {
            Means::Missing => Ok(None),
            v => match each(
                listed(v).len(),
                of_said(predicate_of(*p), name@, listed(v))(f, s),
            ) {
                Err(stop) => Err(stop),
                Ok(said) => Ok(Some(said)),
            },
        } by {
            lemma_over(Ok(value_of(*v)), name@, saying(f, predicate_of(*p)), s);
        }
    }
    if let Value::Missing = v {
        return Ok(None);
    }
    let items = elements(v);
    proof! { assert(values_of(items).len() == items@.len()); }
    Ok(Some(said_of_items(w, name, p, &items, at)?))
}

/// What a predicate says of each of some items.
#[verus_spec(r =>
    requires
        all_held(*w, one_predicate(predicate_of(*p))),
    ensures
        all_give(*w, at, of_said(predicate_of(*p), name@, values_of(*items)), items@.len(), to_truths(r)),
    decreases w.left, *p, 5nat,
)]
fn said_of_items(
    w: &Here<'_>,
    name: &str,
    p: &Predicate,
    items: &Vec<Value>,
    at: Scope<'_>,
) -> Result<Vec<Truth>, Ended> {
    let mut out: Vec<Truth> = Vec::with_capacity(items.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_said(predicate_of(*p), name@, values_of(*items)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(out@ =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, one_predicate(predicate_of(*p))),
            i <= items@.len(),
            !gone ==> out@.len() == i,
            each_one == of_said(predicate_of(*p), name@, values_of(*items)),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(out@) }),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let made = of_one(w, name, p, &items[i], at);
        proof! {
            assert(values_of(*items)[i as int] == value_of(items@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                made,
                #[trigger] each_one(f, s)(i as int),
            ) by {
            }
            assert(gives(*w, at, each_one, i as int, made));
        }
        match made {
            Ok(v) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(out@) }, Ok(v));
                }
                proof_decl! { let ghost before = out@; }
                out.push(v);
                proof! { assert(out@ =~= before.push(v)); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(out@) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, items@.len(), if gone { Err(Ended::Row) } else { Ok(out@) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// What a predicate says of an element.
#[verus_spec(r =>
    requires
        all_held(*w, one_predicate(predicate_of(*p))),
    ensures
        forall|f: World, s: Sees, i: nat|
            #![trigger formal::pred(f, predicate_of(*p), s.part(1).element(i, name@, value_of(*v)))]
            is_here(*w, at, f, s) ==> agrees(
                *w,
                r,
                formal::pred(f, predicate_of(*p), s.part(1).element(i, name@, value_of(*v))),
            ),
    decreases w.left, *p, 4nat,
)]
fn of_one(
    w: &Here<'_>,
    name: &str,
    p: &Predicate,
    v: &Value,
    at: Scope<'_>,
) -> Result<Truth, Ended> {
    let elements = Bound::One(at.elements, name, v);
    pred(
        w,
        p,
        Scope {
            elements: &elements,
            ..at
        },
    )
}
