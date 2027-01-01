//! `parseJson()` with `handleNull=discard`, where every column that the query reads later
//! under the prefix is a name that a member of the object can have itself: the object is
//! put in the module's column, and each of those columns is read from it with `get`.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{can_set, lemma_field_settled, set_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::lemma_sets_elements;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_plain::{
    column_says, has_name, kept_by, lemma_plain_nodes, lemma_read_flat, plain_under, read_value,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_stage::object;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_terms::{
    bracketed, chosen_of, first_of, lemma_bracket_test, lemma_choose_term, lemma_coalesce_term,
    lemma_get_term, lemma_kind_test, lemma_made_worth, lemma_type_term, lemma_unsaid_worth,
    lemma_written_worth, written_value,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_top::marked as has_mark;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::lemma_by_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{self, behind, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, column_of, field, open_name, read};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{lists_read, read_behind};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::{
    each_zero_or_one, json_args, json_gives, json_means, read_or_outside, under,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::Nulls;
use super::super::super::{Columns, Flow, Lowerer, names::Names, wide};
use super::super::boxes::settable;
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::json_step::{
    asked_as, asked_some, lemma_meant, lemma_query_alone, object_value, passes_object, puts_object,
};
use super::json_step::{json_asked, plain_call_of_one};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads, call_json, cases_say, each, says as says_predicate, says_plan, says_term,
};
use crate::placed::{self, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{child, lemma_any_tells, lemma_text_worth, true_when, type_said, worth};
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::type_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};

verus! {

#[cfg(verus_keep_ghost)]
/// The names that a stage answers for.
type Named = spec_fn(Text) -> bool;

/// What the module's column holds, as a term of the row reads it.
pub(super) open spec fn held(q: Asked) -> Value {
    read(q, object())
}

/// What a kind test holds of a value.
pub(super) open spec fn of_kind(u: Value, kinds: Seq<Text>) -> bool {
    !(u is Missing) && kinds.contains(type_name(u))
}

/// The first case that holds reads the value of the object.
proof fn lemma_cases_read(w: World, u: Value)
    requires
        one_string((w.env.opened)(open_name("json_text"@)).value),
    ensures
        chosen_of(
            seq![
                bracketed(u),
                of_kind(u, seq!["string"@, "int"@]),
                of_kind(u, seq!["real"@]),
                of_kind(u, seq!["bool"@]),
                of_kind(u, seq!["map"@, "list"@]),
            ],
            seq![
                Value::Missing,
                cast(u, Kind::Str, None, Fraction::Cut),
                written_value(u),
                (w.env.opened)(open_name("json_text"@)).value,
                Value::Missing,
            ],
        ) == read_value(w.env, u),
{
    reveal_strlit("string");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("bool");
    reveal_strlit("map");
    reveal_strlit("list");
    reveal_strlit("missing");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    assert("real"@[0] != "bool"@[0]);
    assert("string"@.len() == 6 && "int"@.len() == 3 && "real"@.len() == 4 && "bool"@.len() == 4);
    let holds = seq![
        bracketed(u),
        of_kind(u, seq!["string"@, "int"@]),
        of_kind(u, seq!["real"@]),
        of_kind(u, seq!["bool"@]),
        of_kind(u, seq!["map"@, "list"@]),
    ];
    let values = seq![
        Value::Missing,
        cast(u, Kind::Str, None, Fraction::Cut),
        written_value(u),
        (w.env.opened)(open_name("json_text"@)).value,
        Value::Missing,
    ];
    let (h1, v1) = (holds.drop_first(), values.drop_first());
    let (h2, v2) = (h1.drop_first(), v1.drop_first());
    let (h3, v3) = (h2.drop_first(), v2.drop_first());
    let (h4, v4) = (h3.drop_first(), v3.drop_first());
    let (h5, v5) = (h4.drop_first(), v4.drop_first());
    assert(h1[0] == holds[1] && v1[0] == values[1]);
    assert(h2[0] == holds[2] && v2[0] == values[2]);
    assert(h3[0] == holds[3] && v3[0] == values[3]);
    assert(h4[0] == holds[4] && v4[0] == values[4]);
    assert(h5.len() == 0);
    assert(chosen_of(h5, v5) == Value::Missing);
    assert(chosen_of(h4, v4) == Value::Missing) by {
        assert(chosen_of(h4, v4) == if h4[0] {
            v4[0]
        } else {
            chosen_of(h5, v5)
        });
    }
    assert(chosen_of(h3, v3) == if h3[0] {
        v3[0]
    } else {
        chosen_of(h4, v4)
    });
    assert(chosen_of(h2, v2) == if h2[0] {
        v2[0]
    } else {
        chosen_of(h3, v3)
    });
    assert(chosen_of(h1, v1) == if h1[0] {
        v1[0]
    } else {
        chosen_of(h2, v2)
    });
    assert(chosen_of(holds, values) == if holds[0] {
        values[0]
    } else {
        chosen_of(h1, v1)
    });
    if !(u is Missing) {
        lemma_kinds(u);
    }
}

/// Which of the kind tests holds, by the kind of the value.
proof fn lemma_kinds(u: Value)
    requires
        !(u is Missing),
    ensures
        of_kind(u, seq!["string"@, "int"@]) == (u is Str || u is Int),
        of_kind(u, seq!["real"@]) == (u is Real),
        of_kind(u, seq!["bool"@]) == (u is Bool),
{
    reveal_strlit("string");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("bool");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    let t = type_name(u);
    assert("string"@.len() == 6 && "int"@.len() == 3 && "real"@.len() == 4 && "bool"@.len() == 4);
    assert("real"@[0] != "bool"@[0] && "real"@[0] != "time"@[0] && "real"@[0] != "list"@[0]);
    assert("bool"@[0] != "time"@[0] && "bool"@[0] != "list"@[0]);
    assert("int"@[0] != "map"@[0]);
    let two = seq!["string"@, "int"@];
    assert(two[0] == "string"@ && two[1] == "int"@);
    assert(two.contains(t) == (t == "string"@ || t == "int"@));
    let only = seq!["real"@];
    assert(only[0] == "real"@);
    assert(only.contains(t) == (t == "real"@));
    let boolean = seq!["bool"@];
    assert(boolean[0] == "bool"@);
    assert(boolean.contains(t) == (t == "bool"@));
}

/// Where a case of a member holds and what it then gives, of every row.
#[verifier::opaque]
spec fn is_case(
    of: (Predicate, Term),
    rest: Text,
    holds: spec_fn(Value) -> bool,
    value: spec_fn(Env, Value) -> Value,
) -> bool {
    forall|w: World, s: Scope, q: Asked|
        #![trigger true_when(w, of.0, s, holds(child(held(q), rest)))]
        q.row == s.row ==> true_when(w, of.0, s, holds(child(held(q), rest))) && worth(
            w,
            of.1,
            s,
            value(w.env, child(held(q), rest)),
        )
}

proof fn lemma_case(
    w: World,
    s: Scope,
    q: Asked,
    of: (Predicate, Term),
    rest: Text,
    holds: spec_fn(Value) -> bool,
    value: spec_fn(Env, Value) -> Value,
)
    requires
        is_case(of, rest, holds, value),
        q.row == s.row,
    ensures
        true_when(w, of.0, s, holds(child(held(q), rest))),
        worth(w, of.1, s, value(w.env, child(held(q), rest))),
{
    reveal(is_case);
    assert(true_when(w, of.0, s, holds(child(held(q), rest))));
}

/// The five cases of a member are worth what is read of it.
proof fn lemma_member_value(
    w: World,
    s: Scope,
    q: Asked,
    rest: Text,
    r: Term,
    choice: Term,
    all: Seq<(Predicate, Term)>,
)
    requires
        one_string((w.env.opened)(open_name("json_text"@)).value),
        q.row == s.row,
        all.len() == 5,
        is_case(all[0], rest, |u: Value| bracketed(u), |e: Env, u: Value| Value::Missing),
        is_case(
            all[1],
            rest,
            |u: Value| of_kind(u, seq!["string"@, "int"@]),
            |e: Env, u: Value| cast(u, Kind::Str, None, Fraction::Cut),
        ),
        is_case(
            all[2],
            rest,
            |u: Value| of_kind(u, seq!["real"@]),
            |e: Env, u: Value| written_value(u),
        ),
        is_case(
            all[3],
            rest,
            |u: Value| of_kind(u, seq!["bool"@]),
            |e: Env, u: Value| (e.opened)(open_name("json_text"@)).value,
        ),
        is_case(
            all[4],
            rest,
            |u: Value| of_kind(u, seq!["map"@, "list"@]),
            |e: Env, u: Value| Value::Missing,
        ),
        forall|x: means::Term| #[trigger]
            says_term(choice.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && cases_say(all, ps) && other is None),
        forall|y: means::Term| #[trigger]
            says_term(r.formal(), y) ==> says_term(choice.formal(), y),
    ensures
        worth(w, r, s, read_value(w.env, child(held(q), rest))),
{
    hide(read_value);
    let u = child(held(q), rest);
    let holds = seq![
        bracketed(u),
        of_kind(u, seq!["string"@, "int"@]),
        of_kind(u, seq!["real"@]),
        of_kind(u, seq!["bool"@]),
        of_kind(u, seq!["map"@, "list"@]),
    ];
    let values = seq![
        Value::Missing,
        cast(u, Kind::Str, None, Fraction::Cut),
        written_value(u),
        (w.env.opened)(open_name("json_text"@)).value,
        Value::Missing,
    ];
    lemma_case(w, s, q, all[0], rest, |u: Value| bracketed(u), |e: Env, u: Value| Value::Missing);
    lemma_case(
        w,
        s,
        q,
        all[1],
        rest,
        |u: Value| of_kind(u, seq!["string"@, "int"@]),
        |e: Env, u: Value| cast(u, Kind::Str, None, Fraction::Cut),
    );
    lemma_case(
        w,
        s,
        q,
        all[2],
        rest,
        |u: Value| of_kind(u, seq!["real"@]),
        |e: Env, u: Value| written_value(u),
    );
    lemma_case(
        w,
        s,
        q,
        all[3],
        rest,
        |u: Value| of_kind(u, seq!["bool"@]),
        |e: Env, u: Value| (e.opened)(open_name("json_text"@)).value,
    );
    lemma_case(
        w,
        s,
        q,
        all[4],
        rest,
        |u: Value| of_kind(u, seq!["map"@, "list"@]),
        |e: Env, u: Value| Value::Missing,
    );
    assert forall|i: int| 0 <= i < all.len() implies true_when(w, #[trigger] all[i].0, s, holds[i]) by {}
    assert forall|i: int| 0 <= i < all.len() implies worth(w, (#[trigger] all[i]).1, s, values[i]) by {}
    lemma_choose_term(w, choice, all, s, holds, values);
    lemma_cases_read(w, u);
    lemma_made_worth(w, r, choice, s, read_value(w.env, u));
}

/// The first of what is read of the member and what the event had.
proof fn lemma_member_field(
    w: World,
    here: Scope,
    q: Asked,
    prefix: Text,
    name: Text,
    r: Term,
    made: Term,
    value: Term,
    old: Term,
    args: Seq<Term>,
)
    requires
        args == seq![value, old],
        made.formal() == call_json("coalesce"@, each(args)),
        forall|y: means::Term| #[trigger] says_term(r.formal(), y) ==> says_term(made.formal(), y),
        worth(w, value, here, read_value(w.env, child(held(q), name.skip(prefix.len() as int)))),
        worth(w, old, here, field(q, name)),
        one_string(field(q, name)),
        q.env == w.env,
    ensures
        worth(w, r, here, column_says(Seq::empty(), prefix, name)(q)),
{
    hide(read_value);
    let u = child(held(q), name.skip(prefix.len() as int));
    let read_of = read_value(w.env, u);
    let had = field(q, name);
    lemma_read_flat(w.env, u);
    let texts = seq![read_of, had];
    assert forall|i: int| 0 <= i < args.len() implies worth(w, #[trigger] args[i], here, texts[i]) by {}
    assert forall|i: int| 0 <= i < texts.len() implies !((#[trigger] texts[i]) is List) by {}
    lemma_coalesce_term(w, made, args, here, texts);
    lemma_made_worth(w, r, made, here, first_of(texts));
    assert(column_says(Seq::empty(), prefix, name)(q) == first_of(texts));
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `parseJson()` with `handleNull=discard` where the columns read later under the prefix
    /// are names of members. Whether it is one; if not, the flow is as it was.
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
    pub(super) fn json_read(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((from, prefix, discards, exclude)) = json_asked(call) else {
            return false;
        };
        if !discards || exclude || !flow.cols.no_order() {
            return false;
        }
        let Some((stage, columns)) = self.later_columns(call, at) else {
            return false;
        };
        let Some(members) = members_of(&columns, prefix.as_str(), &flow.cols) else {
            return false;
        };
        if members.is_empty() {
            return false;
        }
        proof_decl! {
            let ghost (query, later) = (self.query@, call.at);
            let ghost named = read_or_outside(query, later, prefix@);
        }
        proof! {
            assert forall|name: Text| name.len() > 0 && #[trigger] named(name) && under(prefix@, name)
                implies exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == name by {
                let all = crate::cql::names::texts_of(columns@);
                assert(read_behind(query, later)(name));
                assert(all.contains(name));
                let c = choose|c: int| 0 <= c < all.len() && all[c] == name;
                assert(columns@[c]@ == name);
                assert(under(prefix@, columns@[c]@));
            }
            assert(asked_some(*call, from@, prefix@));
        }
        proof_decl! {
            let ghost (nulls, excluded): (Nulls, bool) = choose|nulls: Nulls, excluded: bool|
                #[trigger] asked_as(*call, from@, prefix@, nulls, excluded);
            assert(nulls == Nulls::Discard && !excluded);
        }
        proof_with! { Ghost(named), Ghost(prefix@) }
        self.json_read_nodes(flow, from.as_str(), &members, stage, at);
        proof! {
            let meant = crate::cql::stages::named::on_named(
                each_zero_or_one(json_gives(from@, prefix@, Nulls::Discard, false, false)),
                named,
            );
            assert(json_args(*call) == Some((from@, prefix@, Nulls::Discard, false)));
            assert(named == read_or_outside(query, call.at, prefix@));
            lemma_meant(query, *call, from@, prefix@, Nulls::Discard, false);
            assert(json_means(query, *call, meant));
        }
        true
    }

    /// The four nodes of [`Lowerer::json_read`].
    #[verus_spec(
        with
            Ghost(named): Ghost<Named>,
            Ghost(prefix): Ghost<Text>,
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            old(flow).cols.kept().1.len() == 0,
            from@.len() > 0,
            forall|k: int| 0 <= k < members@.len() ==> {
                &&& plain_under(prefix, (#[trigger] members@[k]).0@)
                &&& members@[k].1@ == members@[k].0@.skip(prefix.len() as int)
                &&& can_set(old(flow).cols.layout(), members@[k].0@)
            },
            forall|name: Text| name.len() > 0 && #[trigger] named(name) && under(prefix, name)
                ==> exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == name,
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == behind(
                old(flow).may(),
                crate::cql::stages::named::on_named(
                    each_zero_or_one(json_gives(from@, prefix, Nulls::Discard, false, false)),
                    named,
                ),
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn json_read_nodes(
        &self,
        flow: &mut Flow,
        from: &str,
        members: &[(String, String)],
        stage: usize,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols = was.cols.layout();
            let ghost s = was.shape(query);
            let ghost to: Seq<(Text, bool)> = Seq::new(members@.len(), |k: int| (members@[k].0@, false));
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under_plan = input.formal(); }
        let put = self.object_put(input, from, &flow.cols, at);
        proof_decl! { let ghost put_formal = put.formal(); }
        let passed = self.object_pass(put, at);
        proof_decl! { let ghost passed_formal = passed.formal(); }
        proof_with! { Ghost(prefix) }
        let set = self.members_set(members, &flow.cols, at);
        proof_decl! { let ghost of_set = set@; }
        let node = passed.map(set);
        let mapped = placed::plan(&self.s, node, at);
        proof_decl! { let ghost mapped_formal = mapped.formal(); }
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(mapped_formal, p) implies says_map(p, passed_formal, of_set, None, Seq::empty()) by {
                lemma_sets(node.formal(), passed_formal, of_set, p);
            }
        }
        flow.plan = self.object_gone(mapped, at);
        let mut next = 0;
        proof! { assert(to.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= members@.len(),
                to.len() == members@.len(),
                forall|k: int| 0 <= k < to.len() ==> #[trigger] to[k] == (members@[k].0@, false),
                flow.said == was.said,
                flow.cols.layout() == sets_in(cols, to.take(next as int)),
                flow.cols.kept().1 == was.cols.kept().1,
                flow.cols.kept().2 == was.cols.kept().2,
                forall|n: Text| #[trigger]
                    flow.cols.kept().0.contains(n) <==> was.cols.kept().0.contains(n)
                        && (forall|k: int| 0 <= k < next ==> (#[trigger] to[k]).0 != n),
            decreases members@.len() - next,
        ))]
        while next < members.len() {
            proof! {
                assert(to.take(next + 1).drop_last() =~= to.take(next as int));
                assert(to.take(next + 1).last() == (members@[next as int].0@, false));
            }
            proof_decl! { let ghost plan_was = flow.plan.formal(); }
            flow.cols.set(members[next].0.as_str(), false);
            next += 1;
        }
        proof_decl! { let ghost gone_formal = flow.plan.formal(); }
        wide::open(&mut flow.cols.open, stage, Names::new());
        proof! {
            assert(to.take(members@.len() as int) =~= to);
            let t = flow.shape(query);
            lemma_by_keys(was.cols.kept().1, false);
            assert(was.cols.kept().1 =~= Seq::empty());
            assert(t.by == s.by);
            lemma_query_alone(was.cols.kept().0, s);
            lemma_query_alone(flow.cols.kept().0, t);
            let may = was.may();
            let of = choose|of: Seq<(String, Term)>|
                #![trigger of.len()]
                of.len() == 1 && of[0].0@ == object()
                    && (forall|p: means::Plan| #[trigger] says_plan(put_formal, p) ==> says_map(p, under_plan, of, None, Seq::empty()))
                    && puts_object(names, query, cols, from@, of[0].1);
            let test = choose|test: Predicate| #[trigger] passes_object(names, passed_formal, put_formal, test);
            assert forall|k: int| 0 <= k < to.len() implies plain_under(prefix, (#[trigger] to[k]).0) && !to[k].1 && can_set(s.cols, to[k].0) by {
                assert(to[k] == (members@[k].0@, false));
                assert(plain_under(prefix, members@[k].0@));
            }
            assert forall|k: int| 0 <= k < to.len() implies (#[trigger] of_set[k]).0@ == column_of(to[k].0)
                && worth_there(names, s.query, s.cols, of_set[k].1, column_says(from@, prefix, to[k].0)) by {
                assert(to[k] == (members@[k].0@, false));
            }
            assert forall|name: Text| name.len() > 0 && #[trigger] named(name) && under(prefix, name)
                implies exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name by {
                let k = choose|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == name;
                assert(to[k].0 == name);
            }
            assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n) implies was.cols.kept().0.contains(n)
                && forall|k: int| 0 <= k < to.len() ==> (#[trigger] to[k]).0 != n by {}
            lemma_plain_nodes(
                under_plan, put_formal, passed_formal, mapped_formal, gone_formal, of, test, of_set,
                names, s, t, may, from@, prefix, to, was.cols.kept().0, flow.cols.kept().0, named,
            );
            let meant = crate::cql::stages::named::on_named(
                each_zero_or_one(json_gives(from@, prefix, Nulls::Discard, false, false)),
                named,
            );
            lemma_behind_closed(may, meant);
            flow.said@ = behind(may, meant);
            lemma_sets_elements(cols, to);
        }
    }

    /// The terms of the `map` that sets the members' columns.
    #[verus_spec(r =>
        with
            Ghost(prefix): Ghost<Text>,
        requires
            forall|k: int| 0 <= k < members@.len() ==> {
                &&& (#[trigger] members@[k]).0@.len() > 0
                &&& members@[k].1@ == members@[k].0@.skip(prefix.len() as int)
            },
        ensures
            r@.len() == members@.len(),
            forall|k: int| 0 <= k < members@.len() ==> (#[trigger] r@[k]).0@ == column_of(members@[k].0@),
            forall|k: int| #![trigger r@[k]] 0 <= k < members@.len() ==> worth_there(
                self.plans(), self.query@, cols.layout(), r@[k].1,
                column_says(Seq::empty(), prefix, members@[k].0@),
            ),
    )]
    fn members_set(
        &self,
        members: &[(String, String)],
        cols: &Columns,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= members@.len(),
                set@.len() == next,
                forall|k: int| 0 <= k < members@.len() ==> {
                    &&& (#[trigger] members@[k]).0@.len() > 0
                    &&& members@[k].1@ == members@[k].0@.skip(prefix.len() as int)
                },
                forall|k: int| 0 <= k < next ==> (#[trigger] set@[k]).0@ == column_of(members@[k].0@),
                forall|k: int| #![trigger set@[k]] 0 <= k < next ==> worth_there(
                    self.plans(), self.query@, cols.layout(), set@[k].1,
                    column_says(Seq::empty(), prefix, members@[k].0@),
                ),
            decreases members@.len() - next,
        ))]
        while next < members.len() {
            let name = members[next].0.as_str();
            proof_with! { Ghost(prefix) }
            let value = self.member_field(name, members[next].1.as_str(), cols, at);
            proof_decl! { let ghost was = set@; }
            set.push((stored(name), value));
            proof! {
                assert forall|k: int| #![trigger set@[k]] 0 <= k < next + 1 implies worth_there(
                    self.plans(), self.query@, cols.layout(), set@[k].1,
                    column_says(Seq::empty(), prefix, members@[k].0@),
                ) by {
                    if k < next {
                        assert(set@[k] == was[k]);
                    }
                }
            }
            next += 1;
        }
        set
    }

    /// The value of a column that a member of the object may have, and else the event's.
    #[verus_spec(r =>
        with
            Ghost(prefix): Ghost<Text>,
        requires
            name@.len() > 0,
            rest@ == name@.skip(prefix.len() as int),
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, column_says(Seq::empty(), prefix, name@)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_field(&self, name: &str, rest: &str, cols: &Columns, at: ByteSpan) -> Term {
        let old = self.read(name, cols, at).0;
        proof_decl! { let ghost old_term = old; }
        let value = self.member_value(rest, at);
        proof_decl! { let ghost value_term = value; }
        let values = vec![value, old];
        proof_decl! { let ghost args = values@; }
        let made = Term::call("coalesce", values);
        proof_decl! { let ghost made_call = made; }
        let r = term(&self.s, made, at);
        proof! {
            let query = self.query@;
            let layout = cols.layout();
            let says = column_says(Seq::empty(), prefix, name@);
            assert(args =~= seq![value_term, old_term]);
            assert forall|w: World, here: Scope|
                has_plans(w, self.plans()) && #[trigger] flow::sound(ground(w), query, layout, here.row)
                    implies #[trigger] worth(w, r, here, says(flow::asked(ground(w), query, layout, here.row))) by {
                let q = flow::asked(ground(w), query, layout, here.row);
                assert(q.env == w.env);
                assert(q.row == here.row);
                assert((super::super::super::seen::Place { query, cols: layout }).sees(q, w, here));
                lemma_field_settled(ground(w), query, layout, here.row, name@);
                lemma_member_field(w, here, q, prefix, name@, r, made_call, value_term, old_term, args);
            }
        }
        r
    }

    /// An array is not read.
    #[verus_spec(r =>
        ensures
            is_case(r, rest@, |u: Value| bracketed(u), |e: Env, u: Value| Value::Missing),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_listed(&self, rest: &str, at: ByteSpan) -> (Predicate, Term) {
        let test = self.member_listed(rest, at);
        let r = (test, self.missing_value(at));
        proof! {
            reveal(is_case);
            let holds = |u: Value| bracketed(u);
            let gives = |e: Env, u: Value| Value::Missing;
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, holds(child(held(q), rest@)))]
                q.row == s.row implies true_when(w, r.0, s, holds(child(held(q), rest@)))
                    && worth(w, r.1, s, gives(w.env, child(held(q), rest@))) by {
                let u = child(held(q), rest@);
                assert(true_when(w, r.0, s, bracketed(u)));
                assert(worth(w, r.1, s, Value::Missing));
            }
        }
        r
    }

    /// A text or a whole number is its text.
    #[verus_spec(r =>
        ensures
            is_case(r, rest@, |u: Value| of_kind(u, seq!["string"@, "int"@]), |e: Env, u: Value| cast(u, Kind::Str, None, Fraction::Cut)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_text(&self, rest: &str, at: ByteSpan) -> (Predicate, Term) {
        let texts = vec![self.kind_name("string", at), self.kind_name("int", at)];
        proof_decl! { let ghost kinds = seq!["string"@, "int"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(rest, texts, at);
        let got = self.member_get(rest, at);
        proof_decl! { let ghost got_term = got; }
        let value = self.text_of(got, at);
        let r = (test, value);
        proof! {
            reveal(is_case);
            let holds = |u: Value| of_kind(u, seq!["string"@, "int"@]);
            let gives = |e: Env, u: Value| cast(u, Kind::Str, None, Fraction::Cut);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, holds(child(held(q), rest@)))]
                q.row == s.row implies true_when(w, r.0, s, holds(child(held(q), rest@)))
                    && worth(w, r.1, s, gives(w.env, child(held(q), rest@))) by {
                let u = child(held(q), rest@);
                assert(worth(w, got_term, s, u));
                assert(worth(w, r.1, s, cast(u, Kind::Str, None, Fraction::Cut)));
                assert(true_when(w, r.0, s, of_kind(u, seq!["string"@, "int"@])));
            }
        }
        r
    }

    /// A number with a fraction is what JSON writes.
    #[verus_spec(r =>
        ensures
            is_case(r, rest@, |u: Value| of_kind(u, seq!["real"@]), |e: Env, u: Value| written_value(u)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_real(&self, rest: &str, at: ByteSpan) -> (Predicate, Term) {
        let texts = vec![self.kind_name("real", at)];
        proof_decl! { let ghost kinds = seq!["real"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(rest, texts, at);
        let value = self.member_written(rest, at);
        let r = (test, value);
        proof! {
            reveal(is_case);
            let holds = |u: Value| of_kind(u, seq!["real"@]);
            let gives = |e: Env, u: Value| written_value(u);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, holds(child(held(q), rest@)))]
                q.row == s.row implies true_when(w, r.0, s, holds(child(held(q), rest@)))
                    && worth(w, r.1, s, gives(w.env, child(held(q), rest@))) by {
                let u = child(held(q), rest@);
                assert(true_when(w, r.0, s, of_kind(u, seq!["real"@])));
            }
        }
        r
    }

    /// Of an object or an array nothing is read.
    #[verus_spec(r =>
        ensures
            is_case(r, rest@, |u: Value| of_kind(u, seq!["map"@, "list"@]), |e: Env, u: Value| Value::Missing),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_parts(&self, rest: &str, at: ByteSpan) -> (Predicate, Term) {
        let texts = vec![self.kind_name("map", at), self.kind_name("list", at)];
        proof_decl! { let ghost kinds = seq!["map"@, "list"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(rest, texts, at);
        let value = self.missing_value(at);
        let r = (test, value);
        proof! {
            reveal(is_case);
            let holds = |u: Value| of_kind(u, seq!["map"@, "list"@]);
            let gives = |e: Env, u: Value| Value::Missing;
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, holds(child(held(q), rest@)))]
                q.row == s.row implies true_when(w, r.0, s, holds(child(held(q), rest@)))
                    && worth(w, r.1, s, gives(w.env, child(held(q), rest@))) by {
                let u = child(held(q), rest@);
                assert(true_when(w, r.0, s, of_kind(u, seq!["map"@, "list"@])));
            }
        }
        r
    }

    /// Nobody states how `true` and `false` are written.
    #[verus_spec(r =>
        ensures
            is_case(r, rest@, |u: Value| of_kind(u, seq!["bool"@]), |e: Env, u: Value| (e.opened)(open_name("json_text"@)).value),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_bool(&self, rest: &str, at: ByteSpan) -> (Predicate, Term) {
        let texts = vec![self.kind_name("bool", at)];
        proof_decl! { let ghost kinds = seq!["bool"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(rest, texts, at);
        let why = self.unknown("json_text");
        let unsaid = Term::any(&why);
        proof_decl! { let ghost unsaid_made = unsaid; }
        let value = term(&self.s, unsaid, at);
        let r = (test, value);
        proof! {
            reveal(is_case);
            let holds = |u: Value| of_kind(u, seq!["bool"@]);
            let gives = |e: Env, u: Value| (e.opened)(open_name("json_text"@)).value;
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, holds(child(held(q), rest@)))]
                q.row == s.row implies true_when(w, r.0, s, holds(child(held(q), rest@)))
                    && worth(w, r.1, s, gives(w.env, child(held(q), rest@))) by {
                let u = child(held(q), rest@);
                assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies (
                    x matches means::Term::Open(of) && of.id == why.name() && of.candidates is None) by {
                    assert(says_term(unsaid_made.formal(), x));
                }
                lemma_unsaid_worth(w, value, why, s);
                assert(true_when(w, r.0, s, of_kind(u, seq!["bool"@])));
            }
        }
        r
    }

    /// What is read of the member of the object under a name: its text, and nothing of an
    /// object or an array.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, read_value(w.env, child(held(q), rest@)))]
                has_plans(w, self.plans()) && q.row == s.row && q.env == w.env
                    ==> worth(w, r, s, read_value(w.env, child(held(q), rest@))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_value(&self, rest: &str, at: ByteSpan) -> Term {
        let first = self.case_listed(rest, at);
        let second = self.case_text(rest, at);
        let third = self.case_real(rest, at);
        let fourth = self.case_bool(rest, at);
        let fifth = self.case_parts(rest, at);
        let cases = vec![first, second, third, fourth, fifth];
        proof_decl! { let ghost all = cases@; }
        let chosen = Term::choose(cases, None);
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            assert(all =~= seq![first, second, third, fourth, fifth]);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, read_value(w.env, child(held(q), rest@)))]
                has_plans(w, self.plans()) && q.row == s.row && q.env == w.env
                    implies worth(w, r, s, read_value(w.env, child(held(q), rest@))) by {
                assert(crate::cql::seen::vendors(w.env)) by {
                    assert((self.plans().given)(ground(w)));
                }
                lemma_member_value(w, s, q, rest@, r, choice, all);
            }
        }
        r
    }

    /// The member of the object under a name.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, child(held(q), rest@))]
                q.row == s.row ==> worth(w, r, s, child(held(q), rest@)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_get(&self, rest: &str, at: ByteSpan) -> Term {
        let of = self.column_of_row("$json", at);
        let key = term(&self.s, Term::text(rest), at);
        proof_decl! { let ghost (of_term, key_term) = (of, key); }
        let parts = vec![of, key];
        proof_decl! { let ghost args = parts@; }
        let made = Term::call("get", parts);
        proof_decl! { let ghost made_call = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(args =~= seq![of_term, key_term]);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, child(held(q), rest@))]
                q.row == s.row implies worth(w, r, s, child(held(q), rest@)) by {
                assert(worth(w, of_term, s, held(q)));
                lemma_text_worth(w, key_term, s, rest@);
                lemma_get_term(w, made_call, of_term, key_term, s, held(q), rest@);
                lemma_made_worth(w, r, made_call, s, child(held(q), rest@));
            }
        }
        r
    }

    /// `to_json` of the member.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, written_value(child(held(q), rest@)))]
                q.row == s.row ==> worth(w, r, s, written_value(child(held(q), rest@))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_written(&self, rest: &str, at: ByteSpan) -> Term {
        let value = self.member_get(rest, at);
        proof_decl! { let ghost value_term = value; }
        let made = plain_call_of_one("to_json", value);
        proof_decl! { let ghost made_call = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, written_value(child(held(q), rest@)))]
                q.row == s.row implies worth(w, r, s, written_value(child(held(q), rest@))) by {
                let v = child(held(q), rest@);
                assert(worth(w, value_term, s, v));
                lemma_written_worth(w, made_call, value_term, s, v);
                lemma_made_worth(w, r, made_call, s, written_value(v));
            }
        }
        r
    }

    /// Whether the member is an array, and so not read: its text opens with `[`.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, bracketed(child(held(q), rest@)))]
                q.row == s.row ==> true_when(w, r, s, bracketed(child(held(q), rest@))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_listed(&self, rest: &str, at: ByteSpan) -> Predicate {
        let value = self.member_get(rest, at);
        proof_decl! { let ghost value_term = value; }
        let written = plain_call_of_one("to_json", value);
        proof_decl! { let ghost written_call = written; }
        let written = term(&self.s, written, at);
        proof_decl! { let ghost written_placed = written; }
        let opening = term(&self.s, Term::text("["), at);
        proof_decl! { let ghost opening_term = opening; }
        let op = Op::Prefix(Choice::of(Case::Exact));
        proof_decl! { let ghost asked_op = op; }
        let list = self.holds(written, op, opening, at);
        proof_decl! { let ghost tested = list; }
        let steps = vec![list];
        proof_decl! { let ghost all = steps@; }
        let any = Predicate::some_of(steps);
        proof_decl! { let ghost any_made = any; }
        let r = put(&self.s, any, at);
        proof! {
            assert(all =~= seq![tested]);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, bracketed(child(held(q), rest@)))]
                q.row == s.row implies true_when(w, r, s, bracketed(child(held(q), rest@))) by {
                let v = child(held(q), rest@);
                assert(worth(w, value_term, s, v));
                lemma_bracket_test(w, written_call, written_placed, opening_term, tested, asked_op, value_term, s, v);
                assert forall|p: means::Predicate| #[trigger] says_predicate(r.formal(), p)
                    implies crate::told::tells(w, p, s, bracketed(v)) by {
                    assert(says_predicate(any_made.formal(), p));
                    let ps = p->Any_0;
                    assert(ps.len() == 1 && says_predicate(tested.formal(), ps[0]));
                    let hold = seq![bracketed(v)];
                    assert(crate::told::tells(w, ps[0], s, bracketed(v)));
                    lemma_any_tells(w, ps, s, hold);
                    assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == bracketed(v)) by {
                        assert(hold[0] == bracketed(v));
                    }
                }
            }
        }
        r
    }

    /// The name of a kind, as a term.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(name@)),
    )]
    fn kind_name(&self, name: &str, at: ByteSpan) -> Term {
        let r = term(&self.s, Term::text(name), at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(name@)) by {
                lemma_text_worth(w, r, s, name@);
            }
        }
        r
    }

    /// Whether the member is of one of some kinds.
    #[verus_spec(r =>
        with
            Ghost(texts): Ghost<Seq<Text>>,
        requires
            kinds@.len() == texts.len(),
            forall|i: int, w: World, s: Scope| 0 <= i < texts.len() ==> #[trigger] worth(w, kinds@[i], s, Value::Str(texts[i])),
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, of_kind(child(held(q), rest@), texts))]
                q.row == s.row ==> true_when(w, r, s, of_kind(child(held(q), rest@), texts)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_kind(&self, rest: &str, kinds: Vec<Term>, at: ByteSpan) -> Predicate {
        let value = self.member_get(rest, at);
        proof_decl! { let ghost value_term = value; }
        let made = plain_call_of_one("type_of", value);
        proof_decl! { let ghost made_call = made; }
        let kind = term(&self.s, made, at);
        proof_decl! { let ghost kind_term = kind; let ghost names = kinds@; }
        let test = crate::index::test(kind, Op::Eq(None), kinds);
        proof_decl! { let ghost tested = test; }
        let r = put(&self.s, test, at);
        proof! {
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, of_kind(child(held(q), rest@), texts))]
                q.row == s.row implies true_when(w, r, s, of_kind(child(held(q), rest@), texts)) by {
                let v = child(held(q), rest@);
                assert(worth(w, value_term, s, v));
                lemma_type_term(w, made_call, value_term, s, v);
                lemma_made_worth(w, kind_term, made_call, s, type_said(v));
                assert forall|i: int| 0 <= i < names.len() implies worth(w, #[trigger] names[i], s, Value::Str(texts[i])) by {}
                assert forall|p: means::Predicate| #[trigger] says_predicate(r.formal(), p)
                    implies crate::told::tests(p, kind_term, Op::Eq(None), names) by {
                    assert(says_predicate(tested.formal(), p));
                }
                lemma_kind_test(w, r, kind_term, names, texts, s, v);
            }
        }
        r
    }
}

/// The columns under the prefix, each with its name without it, where every one is a name
/// that a member of the whole object can have and a field that can be set.
#[verus_spec(r =>
    ensures
        r matches Some(members) ==> {
            &&& forall|k: int| 0 <= k < members@.len() ==> {
                &&& plain_under(prefix@, (#[trigger] members@[k]).0@)
                &&& members@[k].1@ == members@[k].0@.skip(prefix@.len() as int)
                &&& can_set(cols.layout(), members@[k].0@)
            }
            &&& forall|c: int| 0 <= c < columns@.len() && under(prefix@, (#[trigger] columns@[c])@)
                ==> exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == columns@[c]@
        },
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn members_of(columns: &[String], prefix: &str, cols: &Columns) -> Option<Vec<(String, String)>> {
    let mut members: Vec<(String, String)> = Vec::new();
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= columns@.len(),
            forall|k: int| 0 <= k < members@.len() ==> {
                &&& plain_under(prefix@, (#[trigger] members@[k]).0@)
                &&& members@[k].1@ == members@[k].0@.skip(prefix@.len() as int)
                &&& can_set(cols.layout(), members@[k].0@)
            },
            forall|c: int| 0 <= c < next && under(prefix@, (#[trigger] columns@[c])@)
                ==> exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == columns@[c]@,
        decreases columns@.len() - next,
    ))]
    while next < columns.len() {
        let column = columns[next].as_str();
        // A column of an array's objects is the module's own, and the old code's.
        if column.unicode_len() > 0 && column.get_char(0) == '$' {
            return None;
        }
        proof_decl! { let ghost was = members@; }
        if let Some(rest) = rest_of(column, prefix) {
            if !settable(cols, column) || (column.unicode_len() > 0 && column.get_char(0) == '@') {
                return None;
            }
            members.push((column.to_owned(), rest?));
        }
        proof! {
            assert forall|c: int| 0 <= c < next + 1 && under(prefix@, (#[trigger] columns@[c])@)
                implies exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == columns@[c]@ by {
                if c < next {
                    let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k])@.0 == columns@[c]@;
                    assert(members@[k] == was[k]);
                } else {
                    assert(members@[was.len() as int].0@ == columns@[c]@);
                }
            }
        }
        next += 1;
    }
    Some(members)
}

/// What a column that starts with the prefix has behind it; `Some(None)` where that is no
/// name that a member of the whole object can have.
#[verus_spec(r =>
    ensures
        r is None ==> !under(prefix@, column@),
        r matches Some(Some(rest)) ==> {
            &&& under(prefix@, column@)
            &&& rest@ == column@.skip(prefix@.len() as int)
            &&& rest@.len() > 0
            &&& !has_mark(rest@)
        },
)]
fn rest_of(column: &str, prefix: &str) -> Option<Option<String>> {
    let (n, m) = (prefix.unicode_len(), column.unicode_len());
    if n > m {
        return None;
    }
    let mut same = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == prefix@.len(),
            m == column@.len(),
            n <= m,
            same <= n,
            forall|i: int| 0 <= i < same ==> column@[i] == prefix@[i],
        decreases n - same,
    ))]
    while same < n {
        if column.get_char(same) != prefix.get_char(same) {
            proof! { assert(column@.take(n as int)[same as int] != prefix@[same as int]); }
            return None;
        }
        same += 1;
    }
    proof! { assert(column@.take(n as int) =~= prefix@); }
    let mut rest = String::new();
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= i <= m,
            m == column@.len(),
            rest@ == column@.subrange(n as int, i as int),
            forall|k: int| 0 <= k < rest@.len() ==> #[trigger] rest@[k] != '.' && rest@[k] != '[' && rest@[k] != ']',
        decreases m - i,
    ))]
    while i < m {
        let c = column.get_char(i);
        if c == '.' || c == '[' || c == ']' {
            return Some(None);
        }
        rest.push(c);
        proof! {
            assert(column@.subrange(n as int, i + 1) =~= column@.subrange(n as int, i as int).push(c));
        }
        i += 1;
    }
    proof! { assert(rest@ =~= column@.skip(n as int)); }
    if rest.as_str().unicode_len() == 0 {
        return Some(None);
    }
    Some(Some(rest))
}
