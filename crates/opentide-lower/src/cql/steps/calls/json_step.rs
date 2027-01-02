//! `parseJson()` where no later stage reads a column under the prefix: a `map` that puts
//! the object in a column of the module's own, a filter that the profile leaves open, and
//! a `map` that takes the column away.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_nodes::lemma_cell;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{closed, lemma_behind_closed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_columns_apart, lemma_field_settled};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::lemma_filtered_fit;
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_stage::{
    Held, an_object, lemma_json_nodes, lemma_object_gone, lemma_object_put, marked, object,
    of_the_query, unchanged,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_drops, lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{by_keys, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{self, asked, behind, each_by, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, field, open_name};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{lists_read, read_behind};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::{
    each_zero_or_one, json_args, json_gives, json_means, read_or_outside, under,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::filters::passing;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{text_of, there};
use super::super::super::{Columns, Flow, Lowerer, names::bare, wide};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::written::{each_once, given, switched, text_written};
#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::parsed::one_field;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::read::columns::{of_parameters, once_each, switch};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::rows::Nulls;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, call_json, each, put_in, says as says_predicate, says_plan, says_term};
use crate::placed::{self, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_literal_tells, lemma_open_tells, lemma_present_tells, lemma_tests_tell,
    lemma_text_worth, one_meets, second, tests, true_when, worth,
};
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{json_text, parses, shown, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, own, value_at};

verus! {

#[cfg(verus_keep_ghost)]
/// The names that a stage answers for.
type Named = spec_fn(Text) -> bool;

/// What `parse_json` gives of a field's value, `missing` where it does not read.
spec fn parsed_value(v: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        match read_json(text_of(v)) {
            Some(j) => if parses(j) {
                value_of(j)
            } else {
                Value::Missing
            },
            None => Value::Missing,
        }
    }
}

/// What `to_json` gives of it.
spec fn written_value(p: Value) -> Value {
    if p is Missing {
        Value::Missing
    } else {
        Value::Str(json_text(shown(p)))
    }
}

/// Whether the text of what was read starts with `[`.
spec fn opens(v: Value) -> bool {
    !(parsed_value(v) is Missing) && json_text(shown(parsed_value(v))).len() > 0 && json_text(
        shown(parsed_value(v)),
    )[0] == '['
}

/// What the module's column holds of an event: a text stands for an array.
spec fn object_value(v: Value) -> Value {
    if opens(v) {
        Value::Str("array"@)
    } else {
        parsed_value(v)
    }
}

/// What the test of a text for its bracket says.
proof fn lemma_bracket(e: Env, own: Map<Text, Text>, t: Text)
    ensures
        opentide_semantics::test::compare(
            e,
            own,
            crate::told::plain(means::Op::Prefix, opentide_semantics::words::Case::Exact),
            Value::Str(t),
            Value::Str("["@),
        ) is True <==> t.len() > 0 && t[0] == '[',
{
    reveal_strlit("[");
    reveal(opentide_semantics::test::on_texts);
    let (u, bracket) = (Value::Str(t), Value::Str("["@));
    assert(one(u) == u && one(bracket) == bracket) by {
        reveal_with_fuel(one, 2);
    }
    if t.len() > 0 && t[0] == '[' {
        assert(t.take(1) =~= "["@);
    }
    if t.len() >= 1 && t.take(1) == "["@ {
        assert(t.take(1)[0] == t[0]);
    }
    assert(opentide_semantics::text::starts(t, "["@) <==> t.len() > 0 && t[0] == '[');
    let p = crate::told::plain(means::Op::Prefix, opentide_semantics::words::Case::Exact);
    assert(taken(e, p.case) == opentide_semantics::words::Case::Exact);
    assert(opentide_semantics::test::conversion(
        p.op,
        opentide_semantics::env::taken_if(e, p.convert),
    ) is None);
    assert(opentide_semantics::test::converted(None, u, bracket) == Some((u, bracket)));
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Exact, t) == t);
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Exact, "["@) == "["@);
    assert(opentide_semantics::test::on_texts(
        e,
        own,
        means::Op::Prefix,
        opentide_semantics::words::Case::Exact,
        t,
        "["@,
    ) == opentide_semantics::test::said(opentide_semantics::text::starts(t, "["@)));
    assert(opentide_semantics::test::compare(e, own, p, u, bracket)
        == opentide_semantics::test::on_texts(
        e,
        own,
        means::Op::Prefix,
        opentide_semantics::words::Case::Exact,
        t,
        "["@,
    ));
}

/// The test of the text of what was read is [`opens`].
proof fn lemma_opens(e: Env, own: Map<Text, Text>, v: Value)
    ensures
        one_meets(
            e,
            own,
            means::Op::Prefix,
            opentide_semantics::words::Case::Exact,
            written_value(parsed_value(v)),
            seq![Value::Str("["@)],
        ) == opens(v),
{
    let u = written_value(parsed_value(v));
    let values = seq![Value::Str("["@)];
    let p = crate::told::plain(means::Op::Prefix, opentide_semantics::words::Case::Exact);
    assert(values[0] == Value::Str("["@));
    assert(one(u) == u) by {
        reveal_with_fuel(one, 2);
    }
    assert(opentide_semantics::value::listed(u) =~= seq![u]);
    assert(opentide_semantics::value::listed(one(u))[0] == u);
    if parsed_value(v) is Missing {
        assert(!(opentide_semantics::test::compare(e, own, p, u, values[0]) is True));
    } else {
        lemma_bracket(e, own, json_text(shown(parsed_value(v))));
    }
}

/// The text of an array opens with its bracket.
proof fn lemma_opens_list(v: Value)
    requires
        parsed_value(v) is List,
    ensures
        opens(v),
{
    let pv = parsed_value(v);
    assert(shown(pv) is List) by {
        reveal_with_fuel(shown, 1);
    }
    let t = json_text(shown(pv));
    assert(t.len() > 0 && t[0] == '[') by {
        reveal_with_fuel(json_text, 1);
    }
}

/// An object or an array is in the column, and read from it.
proof fn lemma_object_there(v: Value)
    requires
        an_object(v),
    ensures
        there_is(one(object_value(v))),
{
    if parsed_value(v) is List {
        lemma_opens_list(v);
    }
    reveal_with_fuel(one, 2);
    reveal_with_fuel(value_of, 2);
}

/// `parse_json` with `on_fail` missing is worth what it gives of the value.
proof fn lemma_parsed_worth(
    w: World,
    first: Term,
    made: Term,
    on_fail: formal::Json,
    of: Term,
    at: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("parse_json"@, each(seq![of])),
        on_fail == formal::Json::Str("missing"@),
        put_in(first.formal(), "on_fail"@, on_fail, made.formal()),
        one_string(v),
        worth(w, of, at, v),
    ensures
        worth(w, made, at, parsed_value(v)),
{
    let args = seq![of];
    let u = parsed_value(v);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        reveal_strlit("parse_json");
        reveal_strlit("on_fail");
        reveal_strlit("missing");
        reveal_strlit("error");
        reveal_strlit("call");
        reveal_strlit("args");
        reveal_strlit("lists");
        reveal_strlit("field");
        reveal_strlit("const");
        lemma_calls("parse_json"@, each(args));
        lemma_option(first.formal(), "parse_json"@, each(args), "on_fail"@, on_fail, made.formal());
        let deep = lemma_called(made.formal(), "parse_json"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        reveal(form::function_form);
        reveal(form::parse_json_form);
        assert(f == means::Function::ParseJson {
            on_fail: means::Choice::Set(opentide_semantics::words::OnFail::Missing),
        });
        lemma_arguments_give(w, args, xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies call(
            w.env,
            f,
            seq![v],
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(u) by {
            lemma_parse_call(w.env, v, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![v], u);
    }
}

proof fn lemma_parse_call(
    e: Env,
    v: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        one_string(v),
    ensures
        call(
            e,
            means::Function::ParseJson {
                on_fail: means::Choice::Set(opentide_semantics::words::OnFail::Missing),
            },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(parsed_value(v)),
{
    reveal(call);
    reveal(function);
    assert(seq![v].map_values(|x: Value| one(x)) =~= seq![v]);
    assert(seq![v][0] == v);
}

/// `to_json` is worth the text of what it is given.
proof fn lemma_written_worth(w: World, r: Term, of: Term, at: Scope, p: Value)
    requires
        r.formal() == call_json("to_json"@, each(seq![of])),
        worth(w, of, at, p),
    ensures
        worth(w, r, at, written_value(p)),
{
    let args = seq![of];
    let u = written_value(p);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        reveal_strlit("to_json");
        reveal_strlit("parse_json");
        reveal_strlit("cast");
        reveal_strlit("call");
        reveal_strlit("args");
        reveal_strlit("lists");
        reveal_strlit("field");
        reveal_strlit("const");
        lemma_calls("to_json"@, each(args));
        let deep = lemma_called(r.formal(), "to_json"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        reveal(form::function_form);
        assert(f == means::Function::ToJson);
        lemma_arguments_give(w, args, xs, at, seq![p]);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies call(
            w.env,
            f,
            seq![p],
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(u) by {
            lemma_to_json_call(w.env, p, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![p], u);
    }
}

proof fn lemma_to_json_call(
    e: Env,
    p: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    ensures
        call(e, means::Function::ToJson, seq![p], false, inner) == Ok::<Value, Stop>(
            written_value(p),
        ),
{
    reveal(call);
    reveal(function);
    assert(seq![p][0] == p);
}

/// The test for the bracket holds where the text of what was read opens with it.
proof fn lemma_bracket_test(
    w: World,
    written: Term,
    placed: Term,
    opening: Term,
    r: Predicate,
    op: Op,
    shown: Term,
    at: Scope,
    v: Value,
)
    requires
        written.formal() == call_json("to_json"@, each(seq![shown])),
        forall|y: means::Term| #[trigger]
            says_term(placed.formal(), y) ==> says_term(written.formal(), y),
        forall|y: means::Term| #[trigger]
            says_term(opening.formal(), y) ==> y == means::Term::Const(Value::Str("["@)),
        op matches Op::Prefix(case) && case.formal() == Case::Exact.formal(),
        forall|p: means::Predicate| #[trigger]
            says_predicate(r.formal(), p) ==> tests(p, placed, op, seq![opening]),
        worth(w, shown, at, parsed_value(v)),
    ensures
        true_when(w, r, at, opens(v)),
{
    let pv = parsed_value(v);
    lemma_written_worth(w, written, shown, at, pv);
    let u = written_value(pv);
    assert(worth(w, placed, at, u)) by {
        assert forall|y: means::Term| #[trigger] says_term(placed.formal(), y) implies gives(
            w,
            y,
            at,
            u,
        ) by {
            assert(says_term(written.formal(), y));
        }
    }
    let bracket = Value::Str("["@);
    lemma_text_worth(w, opening, at, "["@);
    lemma_opens(w.env, w.module.tokenizers, v);
    Reads::lemma_reads(Case::Exact);
    assert forall|p: means::Predicate| #[trigger]
        says_predicate(r.formal(), p) implies crate::told::tells(w, p, at, opens(v)) by {
        assert(tests(p, placed, op, seq![opening]));
        lemma_tests_tell(w, p, placed, op, seq![opening], at, u, seq![bracket]);
    }
}

/// The first term whose predicate is true: the text for an array, and else what was read.
proof fn lemma_chosen(
    w: World,
    r: Term,
    choice: Term,
    tested: Predicate,
    instead: Term,
    parsed: Term,
    at: Scope,
    v: Value,
)
    requires
        forall|y: means::Term| #[trigger]
            says_term(r.formal(), y) ==> says_term(choice.formal(), y),
        forall|y: means::Term| #[trigger]
            says_term(choice.formal(), y) ==> (y matches means::Term::Choose(ps, other) && ps.len()
                == 1 && says_predicate(tested.formal(), ps[0].0) && says_term(
                instead.formal(),
                ps[0].1,
            ) && (other matches Some(x) && says_term(parsed.formal(), *x))),
        true_when(w, tested, at, opens(v)),
        worth(w, instead, at, Value::Str("array"@)),
        worth(w, parsed, at, parsed_value(v)),
    ensures
        worth(w, r, at, object_value(v)),
{
    let holds = opens(v);
    let value = object_value(v);
    assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(
        w,
        y,
        at,
        value,
    ) by {
        assert(says_term(choice.formal(), y));
        if let means::Term::Choose(ps, other) = y {
            crate::told::algebra::lemma_choose_gives(
                w,
                ps,
                other,
                at,
                if holds {
                    0int
                } else {
                    1int
                },
                seq![holds],
                value,
            );
        }
    }
}

/// What `parseJson()` is asked with.
pub(in crate::cql) closed spec fn asked_as(
    call: Call,
    from: Text,
    prefix: Text,
    nulls: Nulls,
    exclude: bool,
) -> bool {
    json_args(call) == Some((from, prefix, nulls, exclude))
}

/// Whether `parseJson()` is asked with this field and prefix, and some `handleNull` and
/// `excludeEmpty`.
pub(in crate::cql) closed spec fn asked_some(call: Call, from: Text, prefix: Text) -> bool {
    exists|nulls: Nulls, exclude: bool| #[trigger] asked_as(call, from, prefix, nulls, exclude)
}

/// The stage of the names that a later stage reads, and those outside the prefix, is what `parseJson()` means.
proof fn lemma_meant(query: Text, call: Call, from: Text, prefix: Text, nulls: Nulls, exclude: bool)
    requires
        json_args(call) == Some((from, prefix, nulls, exclude)),
    ensures
        json_means(
            query,
            call,
            crate::cql::stages::named::on_named(
                each_zero_or_one(json_gives(from, prefix, nulls, exclude, false)),
                read_or_outside(query, call.at, prefix),
            ),
        ),
{
    let meant = crate::cql::stages::named::on_named(
        each_zero_or_one(json_gives(from, prefix, nulls, exclude, false)),
        read_or_outside(query, call.at, prefix),
    );
    assert(exists|replaces: bool|
        meant == crate::cql::stages::named::on_named(
            #[trigger] each_zero_or_one(json_gives(from, prefix, nulls, exclude, replaces)),
            read_or_outside(query, call.at, prefix),
        ));
    assert(json_args(call)->0 == (from, prefix, nulls, exclude));
    assert((json_args(call)->0).0 == from && (json_args(call)->0).1 == prefix);
    assert((json_args(call)->0).2 == nulls && (json_args(call)->0).3 == exclude);
}

/// The column of the object is worth [`object_value`] of the field.
pub(in crate::cql) closed spec fn puts_object(
    names: crate::told::plans::Names,
    query: Text,
    cols: crate::cql::meaning::Layout,
    from: Text,
    term: Term,
) -> bool {
    worth_there(names, query, cols, term, |q: Asked| object_value(field(q, from)))
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `parseJson()` where no later stage reads a column under the prefix. Whether it is
    /// one; if not, the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    #[trigger] json_means(old(self).query@, *call, s) && final(flow).may() == behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn json_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((from, prefix)) = json_asked(call) else {
            return false;
        };
        if !flow.cols.no_order() {
            return false;
        }
        let Some((stage, columns)) = self.later_columns(call, at) else {
            return false;
        };
        if !none_under(&columns, prefix.as_str()) {
            return false;
        }
        proof_decl! {
            let ghost (query, later) = (self.query@, call.at);
            let ghost named = read_or_outside(query, later, prefix@);
        }
        proof! {
            assert forall|name: Text| name.len() > 0 && #[trigger] named(name) implies !under(prefix@, name) by {
                if under(prefix@, name) {
                    let all = crate::cql::names::texts_of(columns@);
                    assert(read_behind(query, later)(name));
                    assert(all.contains(name));
                    let k = choose|k: int| 0 <= k < all.len() && all[k] == name;
                    assert(!under(prefix@, columns@[k]@));
                }
            }
        }
        proof! { assert(asked_some(*call, from@, prefix@)); }
        proof_decl! {
            let ghost (nulls, exclude): (Nulls, bool) = choose|nulls: Nulls, exclude: bool|
                #[trigger] asked_as(*call, from@, prefix@, nulls, exclude);
        }
        proof_with! { Ghost(named), Ghost(prefix@), Ghost(nulls), Ghost(exclude) }
        self.json_lower(flow, from.as_str(), stage, at);
        proof! {
            let meant = crate::cql::stages::named::on_named(
                each_zero_or_one(json_gives(from@, prefix@, nulls, exclude, false)),
                named,
            );
            assert(json_args(*call) == Some((from@, prefix@, nulls, exclude)));
            assert(later == call.at);
            assert(named == read_or_outside(query, call.at, prefix@));
            lemma_meant(query, *call, from@, prefix@, nulls, exclude);
            assert(json_means(query, *call, meant));
        }
        true
    }

    /// The three nodes of [`Lowerer::json_step`].
    #[verus_spec(
        with
            Ghost(named): Ghost<Named>,
            Ghost(prefix): Ghost<Text>,
            Ghost(nulls): Ghost<Nulls>,
            Ghost(exclude): Ghost<bool>,
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            old(flow).cols.kept().1.len() == 0,
            from@.len() > 0,
            forall|name: Text| name.len() > 0 && #[trigger] named(name) ==> !under(prefix, name),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == behind(
                old(flow).may(),
                crate::cql::stages::named::on_named(
                    each_zero_or_one(json_gives(from@, prefix, nulls, exclude, false)),
                    named,
                ),
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn json_lower(&self, flow: &mut Flow, from: &str, stage: usize, at: ByteSpan) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols = was.cols.layout();
            let ghost s = was.shape(query);
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under_plan = input.formal(); }
        let put = self.object_put(input, from, &flow.cols, at);
        proof_decl! { let ghost put_formal = put.formal(); }
        let passed = self.object_pass(put, at);
        proof_decl! { let ghost passed_formal = passed.formal(); }
        flow.plan = self.object_gone(passed, at);
        wide::open(&mut flow.cols.open, stage, crate::cql::names::Names::new());
        proof! {
            let t = flow.shape(query);
            assert(t == s);
            assert(was.cols.kept().1 =~= Seq::empty());
            assert(s.by == by_keys(Seq::empty(), false));
            lemma_query_alone(was.cols.kept().0, s);
            let may = was.may();
            let of = choose|of: Seq<(String, Term)>|
                #![trigger of.len()]
                of.len() == 1 && of[0].0@ == object()
                    && (forall|p: means::Plan| #[trigger] says_plan(put_formal, p) ==> says_map(p, under_plan, of, None, Seq::empty()))
                    && puts_object(names, query, cols, from@, of[0].1);
            let test = choose|test: Predicate| #[trigger] passes_object(names, passed_formal, put_formal, test);
            lemma_lowered(under_plan, put_formal, passed_formal, flow.plan.formal(), of, test, names, s, may, from@, prefix, nulls, exclude, named);
            let meant = crate::cql::stages::named::on_named(
                each_zero_or_one(json_gives(from@, prefix, nulls, exclude, false)),
                named,
            );
            lemma_behind_closed(may, meant);
            flow.said@ = behind(may, meant);
        }
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The `map` that puts the object in the module's column: what `parse_json` reads of
    /// the field, and a text for an array, whose fields are `[0].b` and so on.
    #[verus_spec(r =>
        requires
            from@.len() > 0,
        ensures
            exists|of: Seq<(String, Term)>|
                #![trigger of.len()]
                of.len() == 1 && of[0].0@ == object()
                    && (forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> says_map(p, input.formal(), of, None, Seq::empty()))
                    && puts_object(self.plans(), self.query@, cols.layout(), from@, of[0].1),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn object_put(
        &self,
        input: Plan,
        from: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! { let ghost under_plan = input.formal(); }
        let read = self.read(from, cols, at).0;
        proof_decl! { let ghost field_term = read; }
        let parsed = self.parsed_term(read, at);
        proof_decl! { let ghost parsed_said = parsed; }
        let object_term = self.chosen_term(parsed, at);
        let name = "$json".to_owned();
        proof_decl! { let ghost of = seq![(name, object_term)]; }
        let set = vec![(name, object_term)];
        proof! { assert(set@ =~= of); }
        let node = input.map(set);
        let r = placed::plan(&self.s, node, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies says_map(p, under_plan, of, None, Seq::empty()) by {
                lemma_sets(node.formal(), under_plan, of, p);
            }
            let query = self.query@;
            let layout = cols.layout();
            let from_text = from@;
            let says = |q: Asked| object_value(field(q, from_text));
            assert forall|w: World, here: Scope|
                has_plans(w, self.plans()) && #[trigger] sound(ground(w), query, layout, here.row)
                    implies #[trigger] worth(w, of[0].1, here, says(asked(ground(w), query, layout, here.row))) by {
                let q = asked(ground(w), query, layout, here.row);
                let v = field(q, from_text);
                assert(q.env == w.env);
                assert((Place { query, cols: layout }).sees(q, w, here));
                assert(worth(w, field_term, here, v));
                lemma_field_settled(ground(w), query, layout, here.row, from_text);
                assert(worth(w, parsed_said, here, parsed_value(v)));
                assert(worth(w, of[0].1, here, object_value(v)));
            }
        }
        r
    }

    /// What `parse_json` reads of a field's value, `missing` where it does not read.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, of, here, v), worth(w, r, here, parsed_value(v))]
                one_string(v) && worth(w, of, here, v) ==> worth(w, r, here, parsed_value(v)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn parsed_term(&self, of: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost field_term = of; }
        let first = plain_call_of_one("parse_json", of);
        proof_decl! { let ghost called = first; }
        let on_fail = crate::form::text("missing");
        proof_decl! { let ghost missing = on_fail.formal(); }
        let made = first.with("on_fail", on_fail);
        proof_decl! { let ghost made_parsed = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, field_term, here, v), worth(w, r, here, parsed_value(v))]
                one_string(v) && worth(w, field_term, here, v) implies worth(w, r, here, parsed_value(v)) by {
                lemma_parsed_worth(w, called, made_parsed, missing, field_term, here, v);
                assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(w, y, here, parsed_value(v)) by {
                    assert(says_term(made_parsed.formal(), y));
                }
            }
        }
        r
    }

    /// Whether the text of what was read opens with `[`.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, parsed, here, parsed_value(v)), true_when(w, r, here, opens(v))]
                worth(w, parsed, here, parsed_value(v)) ==> true_when(w, r, here, opens(v)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn bracket_test(&self, parsed: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost shown_term = parsed; }
        let written = plain_call_of_one("to_json", parsed);
        proof_decl! { let ghost written_call = written; }
        let written = term(&self.s, written, at);
        proof_decl! { let ghost written_placed = written; }
        let opening = term(&self.s, Term::text("["), at);
        proof_decl! { let ghost opening_term = opening; }
        let op = Op::Prefix(Choice::of(Case::Exact));
        proof_decl! { let ghost asked_op = op; }
        let r = self.holds(written, op, opening, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, shown_term, here, parsed_value(v)), true_when(w, r, here, opens(v))]
                worth(w, shown_term, here, parsed_value(v)) implies true_when(w, r, here, opens(v)) by {
                lemma_bracket_test(w, written_call, written_placed, opening_term, r, asked_op, shown_term, here, v);
            }
        }
        r
    }

    /// A text for an array, and else what was read.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, parsed, here, parsed_value(v)), worth(w, r, here, object_value(v))]
                worth(w, parsed, here, parsed_value(v)) ==> worth(w, r, here, object_value(v)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn chosen_term(&self, parsed: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost parsed_said = parsed; }
        let shown = parsed.again();
        proof_decl! { let ghost shown_term = shown; }
        let test = self.bracket_test(shown, at);
        proof_decl! { let ghost tested = test; }
        let instead = term(&self.s, Term::text("array"), at);
        proof_decl! { let ghost instead_term = instead; }
        let cases = vec![(test, instead)];
        proof_decl! { let ghost case_list = cases@; }
        let chosen = Term::choose(cases, Some(parsed));
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            assert(case_list =~= seq![(tested, instead_term)]);
            assert forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, parsed_said, here, parsed_value(v)), worth(w, r, here, object_value(v))]
                worth(w, parsed_said, here, parsed_value(v)) implies worth(w, r, here, object_value(v)) by {
                lemma_text_worth(w, instead_term, here, "array"@);
                assert(worth(w, shown_term, here, parsed_value(v)));
                assert(true_when(w, tested, here, opens(v)));
                assert forall|y: means::Term| #[trigger]
                    says_term(choice.formal(), y) implies (y matches means::Term::Choose(ps, other) && ps.len()
                    == 1 && says_predicate(tested.formal(), ps[0].0) && says_term(
                    instead_term.formal(),
                    ps[0].1,
                ) && (other matches Some(x) && says_term(parsed_said.formal(), *x))) by {
                    if let means::Term::Choose(ps, other) = y {
                        assert(case_list.len() == ps.len());
                        assert(case_list[0] == (tested, instead_term));
                    }
                }
                lemma_chosen(w, r, choice, tested, instead_term, parsed_said, here, v);
            }
        }
        r
    }

    /// The filter: what is not JSON may drop the event (the profile's `json_invalid`).
    #[verus_spec(r =>
        ensures
            exists|test: Predicate| #[trigger] passes_object(self.plans(), r.formal(), input.formal(), test),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn object_pass(&self, input: Plan, at: ByteSpan) -> Plan {
        proof_decl! { let ghost under_plan = input.formal(); }
        let read = self.column_of_row("$json", at);
        proof_decl! { let ghost asked_for = read; }
        let there = put(&self.s, Predicate::present(read), at);
        let any = put(&self.s, Predicate::literal(Truth::True), at);
        let why = self.unknown("json_invalid");
        proof_decl! { let ghost (a, b) = (any.formal(), there.formal()); }
        let open = Predicate::open(&why, any, there);
        proof_decl! { let ghost made = open; }
        let passes = put(&self.s, open, at);
        proof_decl! { let ghost test = passes; }
        let node = input.filter(passes);
        let r = placed::plan(&self.s, node, at);
        proof! {
            assert forall|w: World, here: Scope| has_plans(w, self.plans()) implies #[trigger] true_when(
                w,
                test,
                here,
                kept_object(w.env, here.row),
            ) by {
                let value = reads_object(here.row);
                let q = asked(ground(w), Seq::empty(), arbitrary(), here.row);
                assert(q.row == here.row);
                lemma_cell_of_object(here.row);
                assert(crate::cql::meaning::read(q, "$json"@) == value);
                assert(worth(w, asked_for, here, value));
                let says = kept_object(w.env, here.row);
                assert forall|p: means::Predicate| #[trigger]
                    says_predicate(test.formal(), p) implies crate::told::tells(w, p, here, says) by {
                    assert(says_predicate(made.formal(), p));
                    let chosen = p->Open_0;
                    let (x, y) = (chosen.candidates->0[0], chosen.candidates->0[1]);
                    assert(x == means::Predicate::Lit(Truth::True));
                    lemma_literal_tells(w, Truth::True, here);
                    assert(says_predicate(a, x) && says_predicate(b, y));
                    assert(y is Present);
                    assert(y->Present_1 == means::Choice::Set(false));
                    let (inner, empty) = (y->Present_0, y->Present_1);
                    assert(says_term(asked_for.formal(), inner));
                    assert(gives(w, inner, here, value));
                    lemma_present_tells(w, inner, here, value);
                    assert(crate::told::tells(w, y, here, there_is(value)));
                    lemma_open_tells(w, chosen, here, true, there_is(value));
                }
            }
            assert(passes_object(self.plans(), r.formal(), under_plan, test));
        }
        r
    }

    /// The `map` that takes the module's column away.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> says_map(
                p,
                input.formal(),
                Seq::<(String, Term)>::empty(),
                None,
                seq![object()],
            ),
    )]
    pub(in crate::cql) fn object_gone(&self, input: Plan, at: ByteSpan) -> Plan {
        proof_decl! { let ghost under_plan = input.formal(); }
        let gone: Vec<String> = vec!["$json".to_owned()];
        proof_decl! { let ghost dropped = gone@; }
        let node = input.without(gone);
        let r = placed::plan(&self.s, node, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies says_map(
                p,
                under_plan,
                Seq::<(String, Term)>::empty(),
                None,
                seq![object()],
            ) by {
                assert(says_plan(node.formal(), p));
                lemma_drops(node.formal(), under_plan, dropped, p);
                assert(dropped.map_values(|n: String| n@) =~= seq![object()]);
            }
        }
        r
    }
}

/// One term in a list.
#[verus_spec(r =>
    ensures
        r@ == seq![of],
)]
fn one_term(of: Term) -> Vec<Term> {
    let r = vec![of];
    proof! { assert(r@ =~= seq![of]); }
    r
}

/// A call of one argument that takes options.
#[verus_spec(r =>
    ensures
        r.formal() == call_json(name@, each(seq![of])),
)]
fn plain_call_of_one(name: &str, of: Term) -> Term {
    Term::call(name, one_term(of))
}

/// Whether no column is under the prefix, and none is one of the module's own.
#[verus_spec(r =>
    ensures
        r ==> forall|k: int| 0 <= k < columns@.len() ==> !under(prefix@, (#[trigger] columns@[k])@),
)]
fn none_under(columns: &[String], prefix: &str) -> bool {
    let n = prefix.unicode_len();
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == prefix@.len(),
            next <= columns@.len(),
            forall|k: int| 0 <= k < next ==> !under(prefix@, (#[trigger] columns@[k])@),
        decreases columns@.len() - next,
    ))]
    while next < columns.len() {
        let column = columns[next].as_str();
        let m = column.unicode_len();
        // A column of an array's objects is the module's own, and the old code's.
        if m > 0 && column.get_char(0) == '$' {
            return false;
        }
        if n <= m {
            let mut same = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == prefix@.len(),
                    m == column@.len(),
                    n <= m,
                    same <= n,
                    forall|i: int| 0 <= i < same ==> column@[i] == prefix@[i],
                ensures
                    same <= n,
                    same == n ==> forall|i: int| 0 <= i < n ==> column@[i] == prefix@[i],
                    same < n ==> column@[same as int] != prefix@[same as int],
                decreases n - same,
            ))]
            while same < n {
                if column.get_char(same) != prefix.get_char(same) {
                    break;
                }
                same += 1;
            }
            if same == n {
                proof! { assert(column@.take(n as int) =~= prefix@); }
                return false;
            }
            proof! { assert(column@.take(n as int)[same as int] == column@[same as int]); }
        }
        next += 1;
    }
    true
}

/// The field and the prefix of a `parseJson()` without `exclude`, `include` and
/// `removePrefixes`.
#[verus_spec(r =>
    ensures
        r matches Some(asked) ==> asked.0@.len() > 0 && asked_some(*call, asked.0@, asked.1@),
)]
fn json_asked(call: &Call) -> Option<(String, String)> {
    let parameters = ["excludeEmpty", "field", "handleNull", "prefix"];
    proof! {
        reveal_strlit("keep");
        reveal_strlit("discard");
        reveal_strlit("empty");
        reveal_strlit("prefix");
        reveal_strlit("field");
        reveal_strlit("handleNull");
        reveal_strlit("excludeEmpty");
        reveal_strlit("@rawstring");
    }
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    let exclude = switched(call, "excludeEmpty", false)?;
    // The code behind reads the flag so.
    match call.flag("excludeEmpty", false) {
        Some(on) if on == exclude => {}
        _ => return None,
    }
    proof_decl! { let ghost mut nulls = Nulls::Keep; }
    if let Some(arg) = given(call, "handleNull") {
        let word = text_written(arg)?.as_str();
        let read = call.literal("handleNull")?;
        if read.as_str() != word {
            return None;
        }
        if word == "discard" {
            proof! { nulls = Nulls::Discard; }
        } else if word == "empty" {
            proof! { nulls = Nulls::Empty; }
        } else if word != "keep" {
            return None;
        }
        proof! {
            reveal_strlit("keep");
            reveal_strlit("discard");
            reveal_strlit("empty");
        }
    }
    let prefix = match given(call, "prefix") {
        Some(arg) => {
            let written = text_written(arg)?;
            let read = call.literal("prefix")?;
            if read.as_str() != written.as_str() {
                return None;
            }
            read
        }
        None => String::new(),
    };
    let from = match given(call, "field") {
        Some(arg) => {
            let written = text_written(arg)?;
            let name = bare(written.as_str());
            let read = call.literal("field")?;
            // A name in backticks is the old code's.
            if read.as_str() != name.as_str() || name.as_str().unicode_len() == 0 {
                return None;
            }
            name
        }
        None => "@rawstring".to_owned(),
    };
    proof! {
        reveal_strlit("@rawstring");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["excludeEmpty"@, "field"@, "handleNull"@, "prefix"@]);
        let args = crate::cql::meaning::args_of(*call);
        assert(one_field(args, "field"@, "@rawstring"@) == Some(from@));
        assert(switch(args, "excludeEmpty"@, false) == Some(exclude));
        assert(of_parameters(args, seq!["excludeEmpty"@, "field"@, "handleNull"@, "prefix"@]));
        assert(once_each(args));
        assert(from@.len() > 0);
        assert(!call.stray);
        assert(json_args(*call) == Some((from@, prefix@, nulls, exclude)));
        assert(asked_as(*call, from@, prefix@, nulls, exclude));
        assert(asked_some(*call, from@, prefix@));
    }
    Some((from, prefix))
}

verus! {

/// Whether the filter keeps a row.
spec fn kept_object(e: Env, row: Record) -> bool {
    second(e, open_name("json_invalid"@)) ==> there_is(reads_object(row))
}

/// Whether `present` holds of a value: not of an empty list.
spec fn there_is(v: Value) -> bool {
    !(v is Missing) && v != Value::List(Seq::empty())
}

/// What a read of the module's column gives of a row.
spec fn reads_object(row: Record) -> Value {
    one(value_at(row, "$json"@))
}

/// The column is read as it stands.
proof fn lemma_cell_of_object(row: Record)
    ensures
        column(Value::Map(row), "$json"@) == value_at(row, "$json"@),
{
    reveal_strlit("$json");
    lemma_columns_apart("$json"@, "$json"@);
    assert(own("$json"@));
    assert forall|i: int| 0 <= i < "$json"@.len() implies "$json"@[i] != '.' by {}
    lemma_cell(row, "$json"@);
}

/// Whether a plan is the filter over the input whose condition holds where the module's
/// column is there, or where what is no JSON does not drop.
pub(in crate::cql) closed spec fn passes_object(
    names: crate::told::plans::Names,
    j: formal::Json,
    input: formal::Json,
    test: Predicate,
) -> bool {
    &&& forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
            input,
            *q,
        ) && says_predicate(test.formal(), condition))
    &&& forall|w: World, here: Scope|
        has_plans(w, names) ==> #[trigger] true_when(w, test, here, kept_object(w.env, here.row))
}

/// The three nodes, over a flow in no order, are a flow behind the stage.
proof fn lemma_lowered(
    input: formal::Json,
    put: formal::Json,
    passed: formal::Json,
    gone: formal::Json,
    of: Seq<(String, Term)>,
    test: Predicate,
    names: crate::told::plans::Names,
    s: flow::Shape,
    may: flow::May,
    from: Text,
    prefix: Text,
    nulls: Nulls,
    exclude: bool,
    named: spec_fn(Text) -> bool,
)
    requires
        from.len() > 0,
        flow::flows(input, names, s, may),
        closed(may),
        s.by == by_keys(Seq::empty(), false),
        of_the_query(s),
        forall|name: Text| name.len() > 0 && #[trigger] named(name) ==> !under(prefix, name),
        of.len() == 1,
        of[0].0@ == object(),
        forall|p: means::Plan| #[trigger]
            says_plan(put, p) ==> says_map(p, input, of, None, Seq::empty()),
        puts_object(names, s.query, s.cols, from, of[0].1),
        passes_object(names, passed, put, test),
        forall|p: means::Plan| #[trigger]
            says_plan(gone, p) ==> says_map(
                p,
                passed,
                Seq::<(String, Term)>::empty(),
                None,
                seq![object()],
            ),
    ensures
        flow::flows(
            gone,
            names,
            s,
            behind(
                may,
                crate::cql::stages::named::on_named(
                    each_zero_or_one(json_gives(from, prefix, nulls, exclude, false)),
                    named,
                ),
            ),
        ),
{
    let vee: Held = |e: Env, v: Value| object_value(v);
    let said: spec_fn(Asked) -> bool = |q: Asked|
        second(q.env, open_name("json_invalid"@)) ==> there_is(one(object_value(field(q, from))));
    lemma_by_keys(Seq::empty(), false);
    let first = behind(may, each_by(unchanged()));
    assert((|q: Asked| vee(q.env, field(q, from))) =~= (|q: Asked| object_value(field(q, from))));
    lemma_object_put(put, input, of, names, s, may, from, vee);
    let m = marked(s, from, vee);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] flow::fit(ground(w), m, here.row) implies true_when(
        w,
        test,
        here,
        said(asked(ground(w), m.query, m.cols, here.row)),
    ) by {
        let q = asked(ground(w), m.query, m.cols, here.row);
        assert(q.env == w.env);
        assert(value_at(here.row, object()) == object_value(field(q, from)));
        assert(true_when(w, test, here, kept_object(w.env, here.row)));
    }
    lemma_filtered_fit(passed, put, names, m, first, test, said);
    let kept = behind(first, passing(m.query, m.cols, said));
    lemma_object_gone(gone, passed, names, s, kept, from, vee);
    assert forall|q: Asked| #[trigger] an_object(field(q, from)) implies said(q) by {
        lemma_object_there(field(q, from));
    }
    lemma_json_nodes(gone, names, s, may, from, prefix, nulls, exclude, named, said);
}

/// The fields that every row has are columns of the query, so what is said of them does
/// not speak of the module's own.
proof fn lemma_query_alone(all: Set<Text>, s: flow::Shape)
    requires
        forall|g: Ground, row: Record| #[trigger]
            (s.also)(g, row) == (forall|name: Text| #[trigger]
                all.contains(name) ==> !(value_at(
                    row,
                    crate::cql::meaning::column_of(name),
                ) is Missing)),
    ensures
        of_the_query(s),
{
    assert forall|g: Ground, row: Record, new: Record|
        #![trigger (s.also)(g, row), (s.also)(g, new)]
        (s.also)(g, row) && (forall|c: Text|
            #![trigger own(c)]
            !own(c) ==> value_at(new, c) == value_at(row, c)) implies (s.also)(g, new) by {
        assert forall|name: Text| #[trigger] all.contains(name) implies !(value_at(
            new,
            crate::cql::meaning::column_of(name),
        ) is Missing) by {
            lemma_columns_apart(name, name);
        }
    }
}

} // verus!
