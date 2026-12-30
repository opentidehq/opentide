//! `default()`: a value for each field that has none.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

#[cfg(verus_keep_ghost)]
use crate::form::Constant;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says_term};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, value_in, worth};

#[cfg(verus_keep_ghost)]
use super::super::Kept;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::{
    can_set, lemma_columns_apart, lemma_field_settled, set_in, settled,
};
#[cfg(verus_keep_ghost)]
use super::super::flow::drops::{lemma_stays, lemma_weaker};
#[cfg(verus_keep_ghost)]
use super::super::flow::fields::{alone, fields_of, may_put, nth, put_says};
#[cfg(verus_keep_ghost)]
use super::super::flow::fills::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::{array_of, columns_of, lemma_last, sets_in, with_all};
#[cfg(verus_keep_ghost)]
use super::super::flow::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_worth;
#[cfg(verus_keep_ghost)]
use super::super::flow::{
    self, Shape, alike, asked, changes, each_by, event_of, fit, holds_field, sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{self, Asked, Layout, args_of, argument, column_of, field, is_number};
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, rows};
use super::super::{DEPTH, Flow, Lowerer};
use super::Field;
#[cfg(verus_keep_ghost)]
use super::chain::between;
#[cfg(verus_keep_ghost)]
use super::drops::lemma_columns_of_list;
use super::written::{each_once, given, names_written, switched};

/// What is known of a value before it is lowered.
#[verus_verify]
#[derive(Clone, Copy)]
enum Written {
    /// It is the empty text.
    Nothing,
    /// It is never the empty text.
    Something,
    /// Only the run tells.
    Open,
}

verus! {

/// Whether a value of this kind is as the kind says.
spec fn is_so(kind: Written, value: Value) -> bool {
    &&& !(value is Missing)
    &&& kind is Nothing ==> value == Value::Str(Seq::empty())
    &&& kind is Something ==> value != Value::Str(Seq::empty())
}

} // verus!
/// The kind of the value an argument writes; none where it writes none, or one too
/// deep to be read.
#[verus_spec(r =>
    ensures
        r matches Some(kind) ==> writes_value(*arg) && forall|q: Asked|
            is_so(kind, #[trigger] value_written(q, *arg)),
        r is Some && !(arg.is matches Given::Expr(x) && (x.is is Text || x.is is Name))
            ==> depth < meaning::DEPTH,
)]
fn kind_of(arg: &Arg, depth: usize) -> Option<Written> {
    let Given::Expr(expr) = &arg.is else {
        return None;
    };
    match &expr.is {
        Kind::Text(of) | Kind::Name(of) => {
            if of.is_empty() {
                proof! { assert(of@ =~= Seq::empty()); }
                Some(Written::Nothing)
            } else {
                Some(Written::Something)
            }
        }
        _ if depth >= DEPTH => None,
        Kind::Number(of) | Kind::Signed(of) => {
            if of.is_empty() {
                Some(Written::Open)
            } else {
                proof! { lemma_no_empty_number(of@); }
                Some(Written::Something)
            }
        }
        Kind::Bool(..) => Some(Written::Something),
        Kind::Parameter(_) => Some(Written::Open),
        _ => None,
    }
}

verus! {

/// A number that is written is no empty text.
proof fn lemma_no_empty_number(of: Text)
    requires
        of.len() > 0,
    ensures
        super::super::meaning::written_number(of) != Value::Str(Seq::empty()),
{
    reveal_with_fuel(opentide_semantics::text::read_number, 1);
}

/// Whether a term is read as `coalesce` of these, without an option.
spec fn first_of(term: Term, args: Seq<Term>) -> bool {
    &&& term.formal() == call_json("coalesce"@, each(args))
    &&& forall|x: opentide_semantics::module::Term| #[trigger]
        says_term(term.formal(), x) ==> (x matches opentide_semantics::module::Term::Call(
            f,
            xs,
            false,
        ) && crate::made::terms_say(each(args), xs) && crate::made::says_function(
            call_json("coalesce"@, each(args)),
            f,
        ))
}

/// The same with `empty` set.
spec fn first_filled_of(term: Term, args: Seq<Term>) -> bool {
    put_in(call_json("coalesce"@, each(args)), "empty"@, formal::Json::Bool(true), term.formal())
}

/// `coalesce` of a field and its default is the field filled in, without an option
/// where the empty text stays or is what is given.
proof fn lemma_filled_plain(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    old: Term,
    value: Term,
    name: Text,
    was: flow::Says,
    says: flow::Says,
    kind: Written,
    empty: bool,
)
    requires
        name.len() > 0,
        was == (|q: Asked| field(q, name)),
        worth_there(names, query, cols, old, was),
        worth_there(names, query, cols, value, says),
        forall|q: Asked| is_so(kind, #[trigger] says(q)),
        !empty || kind is Nothing,
        first_of(term, seq![old, value]),
    ensures
        worth_there(names, query, cols, term, |q: Asked| filled(field(q, name), says(q), empty)),
{
    let is = |q: Asked| filled(field(q, name), says(q), empty);
    assert forall|w: World, here: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, term, here, is(asked(ground(w), query, cols, here.row))) by {
        let q = asked(ground(w), query, cols, here.row);
        let (held, v) = (was(q), says(q));
        assert(is_so(kind, v));
        assert(worth(w, old, here, was(q)));
        assert(worth(w, value, here, says(q)));
        lemma_first_there(w, term, old, value, here, held, v);
    }
}

/// With `empty` set where the value is never the empty text.
proof fn lemma_filled_option(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    old: Term,
    value: Term,
    name: Text,
    was: flow::Says,
    says: flow::Says,
)
    requires
        name.len() > 0,
        was == (|q: Asked| field(q, name)),
        worth_there(names, query, cols, old, was),
        worth_there(names, query, cols, value, says),
        holds_field(names, query, cols, says, false),
        forall|q: Asked| is_so(Written::Something, #[trigger] says(q)),
        first_filled_of(term, seq![old, value]),
    ensures
        worth_there(names, query, cols, term, |q: Asked| filled(field(q, name), says(q), true)),
{
    let is = |q: Asked| filled(field(q, name), says(q), true);
    assert forall|w: World, here: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, term, here, is(asked(ground(w), query, cols, here.row))) by {
        let q = asked(ground(w), query, cols, here.row);
        let (held, v) = (was(q), says(q));
        assert(is_so(Written::Something, v));
        assert(settled(v));
        lemma_field_settled(ground(w), query, cols, here.row, name);
        assert(worth(w, old, here, was(q)));
        assert(worth(w, value, here, says(q)));
        let (args, values) = (seq![old, value], seq![held, v]);
        assert(worth(w, args[0], here, values[0]));
        assert(worth(w, args[1], here, values[1]));
        lemma_first_filled(w, term, args, values, here);
    }
}

/// With `empty` set where the value may be the empty text: the field alone is asked
/// what it holds, then the value stands in.
proof fn lemma_filled_nested(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    inner: Term,
    old: Term,
    value: Term,
    name: Text,
    was: flow::Says,
    says: flow::Says,
)
    requires
        name.len() > 0,
        was == (|q: Asked| field(q, name)),
        worth_there(names, query, cols, old, was),
        worth_there(names, query, cols, value, says),
        forall|q: Asked| is_so(Written::Open, #[trigger] says(q)),
        first_filled_of(inner, seq![old]),
        first_of(term, seq![inner, value]),
    ensures
        worth_there(names, query, cols, term, |q: Asked| filled(field(q, name), says(q), true)),
{
    let is = |q: Asked| filled(field(q, name), says(q), true);
    assert forall|w: World, here: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, term, here, is(asked(ground(w), query, cols, here.row))) by {
        let q = asked(ground(w), query, cols, here.row);
        let (held, v) = (was(q), says(q));
        assert(is_so(Written::Open, v));
        lemma_field_settled(ground(w), query, cols, here.row, name);
        assert(worth(w, old, here, was(q)));
        assert(worth(w, value, here, says(q)));
        let (args, values) = (seq![old], seq![held]);
        assert(worth(w, args[0], here, values[0]));
        lemma_first_filled(w, inner, args, values, here);
        lemma_first_there(w, term, inner, value, here, first_filled(values), v);
    }
}

/// The field filled in is a number where the field and the default both are.
proof fn lemma_filled_holds(
    names: Names,
    query: Text,
    cols: Layout,
    name: Text,
    says: flow::Says,
    numeric: bool,
    number: bool,
    empty: bool,
)
    requires
        name.len() > 0,
        forall|q: Asked| q.cols == cols && numeric ==> #[trigger] is_number(q, name),
        holds_field(names, query, cols, says, number),
    ensures
        holds_field(
            names,
            query,
            cols,
            |q: Asked| filled(field(q, name), says(q), empty),
            numeric && number,
        ),
{
    let is = |q: Asked| filled(field(q, name), says(q), empty);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = is(asked(ground(w), query, cols, row));
        settled(v) && one_string(v) && (numeric && number ==> numeral(v) || v is Missing)
    } by {
        let q = asked(ground(w), query, cols, row);
        lemma_field_settled(ground(w), query, cols, row, name);
        assert(settled(says(q)) && (number ==> numeral(says(q)) || says(q) is Missing));
        assert(one_string(says(q)));

        if numeric {
            assert(is_number(q, name));
        }
    }
}

/// An event with one field filled in.
spec fn one_filled(g: Ground, x: Event, name: Text, value: Value, empty: bool) -> Event {
    rows::default_value(rows_asked(g), x, seq![name], value, empty)
}

/// Setting a field to itself filled in is `default()` of that field.
proof fn lemma_filled_put(
    names: Names,
    s: Shape,
    kept: Kept,
    field_of: Field,
    says: flow::Says,
    value: spec_fn(Ground) -> Value,
    empty: bool,
    does: flow::Does,
)
    requires
        can_set(s.cols, field_of.name@),
        worth_there(
            names,
            s.query,
            s.cols,
            field_of.value,
            |q: Asked| filled(field(q, field_of.name@), says(q), empty),
        ),
        holds_field(
            names,
            s.query,
            s.cols,
            |q: Asked| filled(field(q, field_of.name@), says(q), empty),
            field_of.number,
        ),
        forall|g: Ground, q: Asked| q.env == g.env ==> #[trigger] says(q) == #[trigger] value(g),
        does == made_by(|g: Ground, x: Event| one_filled(g, x, field_of.name@, value(g), empty)),
    ensures
        may_put(s, kept, seq![field_of], Seq::empty()),
        put_says(
            names,
            s,
            seq![field_of],
            Seq::empty(),
            alone(|q: Asked| filled(field(q, field_of.name@), says(q), empty)),
            does,
        ),
{
    let name = field_of.name@;
    let is = |q: Asked| filled(field(q, name), says(q), empty);
    let values = alone(is);
    let to = fields_of(seq![field_of]);
    assert forall|k: int| k == 0 implies is == #[trigger] nth(values, k) by {
        assert(nth(values, 0) =~= is);
    }
    assert(columns_of(to) =~= seq![column_of(name)]);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(
            ground(w),
            does,
            was,
            with_all(was, to, values(asked(ground(w), s.query, s.cols, row))),
        )
    } by {
        let g = ground(w);
        let q = asked(g, s.query, s.cols, row);
        let was = event_of(g, s.query, s.cols, row);
        let new = with_all(was, to, values(q));
        let made = one_filled(g, was, name, value(g), empty);
        assert(says(q) == value(g));
        assert(does(g, was, made));
        assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == #[trigger] new(n) by {
            lemma_last(columns_of(to), column_of(n));
            lemma_columns_apart(n, name);
            assert(seq![name].contains(name)) by {
                assert(seq![name][0] == name);
            }
            if n == name {
                assert(columns_of(to)[0] == column_of(n));
                assert(columns_of(to).contains(column_of(n)));
                assert(was(n) == field(q, n));
            }
        }
        assert(alike(made, new));
    }
}

/// One field more filled in is `default()` of the fields so far and that one.
proof fn lemma_one_more(
    names: Seq<Text>,
    k: int,
    value: spec_fn(Ground) -> Value,
    empty: bool,
    so_far: spec_fn(Ground, Event) -> Event,
    step: spec_fn(Ground, Event) -> Event,
    further: spec_fn(Ground, Event) -> Event,
)
    requires
        0 <= k < names.len(),
        names[k].len() > 0,
        forall|g: Ground| !(#[trigger] value(g) is Missing),
        so_far == (|g: Ground, x: Event|
            rows::default_value(rows_asked(g), x, names.take(k), value(g), empty)),
        step == (|g: Ground, x: Event| one_filled(g, x, names[k], value(g), empty)),
        further == (|g: Ground, x: Event|
            rows::default_value(rows_asked(g), x, names.take(k + 1), value(g), empty)),
    ensures
        forall|g: Ground, was: Event, x: Event|
            #![trigger so_far(g, was), step(g, x)]
            alike(so_far(g, was), x) ==> alike(further(g, was), step(g, x)),
{
    let name = names[k];
    let (less, more) = (names.take(k), names.take(k + 1));
    assert(more =~= less.push(name));
    assert forall|g: Ground, was: Event, x: Event|
        #![trigger so_far(g, was), step(g, x)]
        alike(so_far(g, was), x) implies alike(further(g, was), step(g, x)) by {
        assert forall|n: Text| n.len() > 0 implies #[trigger] further(g, was)(n) == #[trigger] step(
            g,
            x,
        )(n) by {
            assert(so_far(g, was)(n) == x(n));
            assert(!(value(g) is Missing));
            assert(seq![name].contains(n) <==> n == name) by {
                assert(seq![name][0] == name);
            }
            assert(more.contains(n) <==> less.contains(n) || n == name) by {
                if more.contains(n) {
                    let i = more.index_of(n);
                    if i < k {
                        assert(less[i] == n);
                    }
                }
                if less.contains(n) {
                    let i = less.index_of(n);
                    assert(more[i] == n);
                }
                assert(more[k] == name);
            }
        }
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// `default()`. `false` where the call is not lowered, and the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).plans() == old(self).plans(),
            final(self).depth == old(self).depth,
            !r ==> *final(flow) == *old(flow),
            between(*old(flow), *final(flow)),
            r ==> default_stage(*call) is Some
                && final(flow).told(final(self).query@, final(self).plans())
                && final(flow).may() == flow::behind(old(flow).may(), default_stage(*call)->0),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(in crate::cql) fn defaulting(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        proof! {
            reveal_strlit("field");
            reveal_strlit("value");
            reveal_strlit("replaceEmpty");
        }
        let parameters = ["field", "value", "replaceEmpty"];
        let (Some(names), Some(empty), Some(arg), true) = (
            names_written(call, "field"),
            switched(call, "replaceEmpty", false),
            given(call, "value"),
            each_once(call, &parameters),
        ) else {
            return false;
        };
        let Some(kind) = kind_of(arg, self.depth) else {
            return false;
        };
        if names.is_empty() {
            return false;
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                *flow == *old(flow),
                forall|i: int| 0 <= i < next ==> can_set(flow.cols.layout(), #[trigger] names@[i]@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let name = &names[next];
            proof! { lemma_columns_of_list(flow.cols, name@); }
            // An array that is one column cannot take a field beside its elements.
            if name.is_empty() || flow.cols.lists.contains(name) || flow.cols.within(name) {
                return false;
            }
            next += 1;
        }
        proof_decl! {
            let ghost all = texts_of(names@);
            let ghost (start, lists) = (flow.may(), flow.cols.layout().lists);
            let ghost layout = flow.cols.layout();
            let ghost value: spec_fn(Ground) -> Value = |g: Ground| value_written(in_the_run(g), *arg);
            let ghost says: flow::Says = |q: Asked| value_written(q, *arg);
            let ghost filled_in = |k: int|
                |g: Ground, x: Event|
                    rows::default_value(rows_asked(g), x, all.take(k), value(g), empty);
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "value"@, "replaceEmpty"@]);
            assert forall|g: Ground, q: Asked| q.env == g.env implies #[trigger] says(q) == #[trigger] value(g) by {}
            assert forall|g: Ground| !(#[trigger] value(g) is Missing) by {}
            lemma_stays(start);
            let none = filled_in(0);
            assert forall|g: Ground, x: Event| #[trigger] none(g, x) == x by {
                assert(all.take(0) =~= Seq::empty());
                assert(none(g, x) =~= x);
            }
            assert(made_by(none) =~= flow::drops::to_each(|e: Event| e));
            lemma_weaker(flow.plan.formal(), self.plans(), flow.shape(self.query@), start,
                flow::behind(start, each_by(made_by(none))));
            flow.said@ = flow::behind(start, each_by(made_by(none)));
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                next <= names@.len(),
                all == texts_of(names@),
                writes_value(*arg),
                forall|q: Asked| is_so(kind, #[trigger] value_written(q, *arg)),
                !(arg.is matches Given::Expr(x) && (x.is is Text || x.is is Name)) ==> self.depth < meaning::DEPTH,
                says == (|q: Asked| value_written(q, *arg)),
                value == (|g: Ground| value_written(in_the_run(g), *arg)),
                forall|g: Ground, q: Asked| q.env == g.env ==> #[trigger] says(q) == #[trigger] value(g),
                forall|g: Ground| !(#[trigger] value(g) is Missing),
                filled_in == (|k: int|
                    |g: Ground, x: Event|
                        rows::default_value(rows_asked(g), x, all.take(k), value(g), empty)),
                self.query == old(self).query,
                self.plans() == old(self).plans(),
                self.depth == old(self).depth,
                flow.told(self.query@, self.plans()),
                flow.may() == flow::behind(start, each_by(made_by(filled_in(next as int)))),
                flow.cols.layout().lists == layout.lists,
                between(*old(flow), *flow),
                forall|i: int| 0 <= i < names@.len() ==> can_set(layout, #[trigger] names@[i]@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let name = &names[next];
            proof_decl! {
                let ghost k = next as int;
                let ghost cols = flow.cols.layout();
                let ghost is: flow::Says = |q: Asked| filled(field(q, name@), says(q), empty);
                let ghost step = |g: Ground, x: Event| one_filled(g, x, name@, value(g), empty);
                let ghost before = flow.may();
            }
            proof! {
                assert(all[k] == name@);
                assert(can_set(layout, names@[k]@));
                assert(can_set(cols, name@));
            }
            let (given_value, number) = match &arg.is {
                Given::Expr(expr) if matches!(expr.is, Kind::Text(_) | Kind::Name(_)) => {
                    let (Kind::Text(of) | Kind::Name(of)) = &expr.is else {
                        return false;
                    };
                    let written = Term::text(of);
                    proof_decl! { let ghost text_term = written; }
                    let term = placed::term(&self.s, written, expr.at);
                    proof! {
                        let v = Value::Str(of@);
                        assert forall|x: opentide_semantics::module::Term| #[trigger] says_term(term.formal(), x)
                            implies says_term(text_term.formal(), x) by {}
                        assert forall|w: World, here: opentide_semantics::env::Scope|
                            has_plans(w, self.plans()) && #[trigger] sound(ground(w), self.query@, cols, here.row)
                            implies #[trigger] worth(w, term, here, says(asked(ground(w), self.query@, cols, here.row))) by {
                            lemma_constant_worth(w, Constant::Text(*of), text_term, here);
                            assert(worth(w, text_term, here, v));
                        }
                        assert(settled(v)) by {
                            reveal_with_fuel(one, 1);
                        }
                        assert(holds_field(self.plans(), self.query@, cols, says, false));
                    }
                    (term, false)
                }
                _ => {
                    let (term, number) = self.argued(arg, &flow.cols);
                    proof! {
                        let depth = self.depth as nat;
                        let told: flow::Says = |q: Asked| meaning::arg_value(q, *arg, depth);
                        assert forall|q: Asked| #[trigger] told(q) == says(q) by {
                            reveal_with_fuel(meaning::value, 2);
                            reveal_with_fuel(meaning::arg_value, 2);
                        }
                        assert(told =~= says);
                    }
                    (term, number)
                }
            };
            let (old, numeric) = self.field(name, &flow.cols, at);
            proof_decl! { let ghost was: flow::Says = |q: Asked| field(q, name@); }
            let term = match (empty, kind) {
                (false, _) | (true, Written::Nothing) => {
                    let term = Term::call("coalesce", vec![old, given_value]);
                    proof! {
                        lemma_filled_plain(self.plans(), self.query@, cols, term, old, given_value, name@, was, says, kind, empty);
                    }
                    term
                }
                (true, Written::Something) => {
                    let term = Term::call("coalesce", vec![old, given_value]).with("empty", true);
                    proof! {
                        lemma_filled_option(self.plans(), self.query@, cols, term, old, given_value, name@, was, says);
                    }
                    term
                }
                (true, Written::Open) => {
                    // The value may be the empty text, which is a value to give.
                    let held = vec![old];
                    proof! { assert(held@ =~= seq![old]); }
                    let kept = Term::call("coalesce", held).with("empty", true);
                    let term = Term::call("coalesce", vec![kept, given_value]);
                    proof! {
                        lemma_filled_nested(self.plans(), self.query@, cols, term, kept, old, given_value, name@, was, says);
                    }
                    term
                }
            };
            proof! {
                lemma_filled_holds(self.plans(), self.query@, cols, name@, says, numeric, number, empty);
            }
            let one = Field {
                name: name.clone(),
                value: placed::term(&self.s, term, at),
                number: numeric && number,
            };
            proof! {
                lemma_as_worth(self.plans(), self.query@, cols, one.value, term, is);
                lemma_filled_put(self.plans(), flow.shape(self.query@), flow.cols.kept(), one, says, value,
                    empty, made_by(step));
            }
            proof_decl! { let ghost set_field = one; }
            let fields = vec![one];
            let own = Vec::new();
            proof! {
                assert(fields@ =~= seq![set_field]);
                assert(own@ =~= Seq::empty());
            }
            proof_with! { Ghost(alone(is)), Ghost(made_by(step)) }
            self.put(flow, at, fields, own);
            proof! {
                assert(fields_of(seq![set_field]) =~= seq![(name@, set_field.number)]);
                reveal_with_fuel(sets_in, 2);
                assert(flow.cols.layout() == set_in(cols, name@, set_field.number));
                assert(flow.cols.layout().lists =~= cols.lists);
                lemma_one_more(all, k, value, empty, filled_in(k), step, filled_in(k + 1));
                lemma_chain(start, filled_in(k), step, filled_in(k + 1));
                lemma_weaker(flow.plan.formal(), self.plans(), flow.shape(self.query@), flow.may(),
                    flow::behind(start, each_by(made_by(filled_in(k + 1)))));
                flow.said@ = flow::behind(start, each_by(made_by(filled_in(k + 1))));
            }
            next += 1;
        }
        proof! {
            assert(all.take(next as int) =~= all);
            let reading = default_stage(*call)->0;
            let does = |g: Ground, x: Event, y: Event|
                y == rows::default_value(rows_asked(g), x, all, value_written(in_the_run(g), *arg), empty);
            assert(made_by(filled_in(next as int)) =~= does);
            assert(default_stage(*call) == Some(each_by(does)));
        }
        true
    }
}
