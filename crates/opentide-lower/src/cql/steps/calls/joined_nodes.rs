//! The terms and the nodes of a `join()`: the values that are set on the subquery's rows
//! ([`sets_right`](super::super::super::flow::joins_all::sets_right)), the three nodes over
//! its plan and the node of the pairs. For [`joined_all`](super::joined_all).
use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use crate::form::From;
use crate::form::{Keys, Limit, Order, Plan, Term};
use crate::placed;
use crate::words::{Clash, JoinKind, MissingKey};

#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::lemma_coalesce;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins::key_says;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins_all::{Joining, first_plan, included_says, keyed, right_plan};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_projects, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{asked, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, field};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::call_json;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    by_whom, each_equal, equal, is_node, lemma_count, lemma_join_says, lemma_keep_says,
    lemma_order, lemma_set,
};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, each, says_function, says_plan, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, lemma_node};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Clash as Ways, JoinKind as Kinds, KeepTies, ListKey, MissingKey as Missing, PastKeep,
};

verus! {

/// A node that keeps rows with no key: the first `n` of them.
#[verifier::spinoff_prover]
proof fn lemma_first_node(
    b: formal::Json,
    input: formal::Json,
    n: u32,
    of_n: formal::Json,
    order: Order,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        of_n == n.formal() || of_n == by_whom(n.formal(), From::Default),
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, of_n),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n: kept, per, order: said, ties, past }
            && says_plan(input, *q) && kept == means::Choice::Set(n as nat) && per.terms.len() == 0
            && per.missing is None && per.list == means::Choice::Set(ListKey::Whole) && said
            == means::Choice::Set(Seq::<means::OrderKey>::empty()) && ties == means::Choice::Set(
            KeepTies::Pick,
        ) && past == means::Choice::Set(PastKeep::Cut),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("ties");
    reveal_strlit("past");
    let of = seq![
        ("input"@, input),
        ("n"@, of_n),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(b, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "order"@);
    lemma_keep_says(b, p);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "missing_key"@) is None);
    assert(get(b, "ties"@) is None);
    assert(get(b, "past"@) is None);
    lemma_count(n, p->Keep_n);
    lemma_order(order, p->Keep_order);
    assert(p->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
}

/// A node that keeps `n` rows of each value of some terms.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_each_node(
    b: formal::Json,
    input: formal::Json,
    n: u32,
    of_n: formal::Json,
    keys: Seq<Term>,
    order: Order,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        of_n == n.formal() || of_n == by_whom(n.formal(), From::Default),
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, of_n),
                ("per"@, each(keys)),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n: kept, per, order: said, ties, past }
            && says_plan(input, *q) && kept == means::Choice::Set(n as nat) && per.terms.len()
            == keys.len() && (forall|i: int|
            0 <= i < keys.len() ==> says_term(keys[i].formal(), #[trigger] per.terms[i]))
            && per.missing == Some(means::Choice::Set(Missing::Drop)) && per.list
            == means::Choice::Set(ListKey::Whole) && said == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("ties");
    reveal_strlit("past");
    let of = seq![
        ("input"@, input),
        ("n"@, of_n),
        ("per"@, each(keys)),
        ("missing_key"@, MissingKey::Drop.formal()),
        ("order"@, order.formal()),
    ];
    lemma_node(b, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "missing_key"@
        && of[4].0 == "order"@);
    lemma_keep_says(b, p);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "ties"@) is None);
    assert(get(b, "past"@) is None);
    lemma_count(n, p->Keep_n);
    lemma_order(order, p->Keep_order);
    assert(p->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
    if let Some(c) = p->Keep_per.missing {
        lemma_set(Missing::Drop, c);
    }
    assert(each(keys)->List_0.len() == keys.len());
    assert forall|i: int| 0 <= i < keys.len() implies says_term(
        keys[i].formal(),
        #[trigger] p->Keep_per.terms[i],
    ) by {
        assert(each(keys)->List_0[i] == keys[i].formal());
    }
}

/// What the `join` node says, with what it does with a column of both sides.
#[verifier::spinoff_prover]
proof fn lemma_pairs_node(
    b: formal::Json,
    kind: JoinKind,
    left: formal::Json,
    right: formal::Json,
    on: Seq<(Term, Term)>,
    missing_key: MissingKey,
    adds: bool,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        kind == JoinKind::Inner || kind == JoinKind::Left,
        missing_key == MissingKey::Drop || missing_key == MissingKey::Alone,
        is_node(
            b,
            "join"@,
            seq![
                ("kind"@, kind.formal()),
                ("left"@, left),
                ("right"@, right),
                ("on"@, each_equal(on)),
                ("missing_key"@, missing_key.formal()),
            ] + if adds {
                seq![("clash"@, Clash::Right.formal())]
            } else {
                Seq::empty()
            },
        ),
    ensures
        p matches means::Plan::Join {
            kind: k,
            left: l,
            right: r,
            on: pairs,
            missing,
            list,
            condition,
            names,
            clash,
        } && {
            &&& k == if kind == JoinKind::Left {
                Kinds::Left
            } else {
                Kinds::Inner
            }
            &&& says_plan(left, *l)
            &&& says_plan(right, *r)
            &&& pairs.len() == on.len()
            &&& forall|i: int|
                0 <= i < on.len() ==> says_term(on[i].0.formal(), (#[trigger] pairs[i]).0)
                    && says_term(on[i].1.formal(), pairs[i].1)
            &&& missing == Some(
                means::Choice::Set(
                    if missing_key == MissingKey::Alone {
                        Missing::Alone
                    } else {
                        Missing::Drop
                    },
                ),
            )
            &&& list == means::Choice::Set(ListKey::Whole)
            &&& condition is None
            &&& names == Map::<Text, Text>::empty()
            &&& adds ==> clash == means::Choice::Set(Ways::Right)
        },
{
    reveal_strlit("node");
    reveal_strlit("kind");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("on");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("where");
    reveal_strlit("names");
    reveal_strlit("clash");
    let plain = seq![
        ("kind"@, kind.formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(on)),
        ("missing_key"@, missing_key.formal()),
    ];
    let members = plain + if adds {
        seq![("clash"@, Clash::Right.formal())]
    } else {
        Seq::empty()
    };
    assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).0 != "node"@ by {
        assert(i < 5 ==> members[i] == plain[i]);
    }
    lemma_node(b, "join"@, members);
    assert(members[0].0 == "kind"@ && members[1].0 == "left"@ && members[2].0 == "right"@
        && members[3].0 == "on"@ && members[4].0 == "missing_key"@);
    assert(adds ==> members.len() == 6 && members[5] == ("clash"@, Clash::Right.formal()));
    assert(!adds ==> members.len() == 5);
    lemma_join_says(b, p);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "where"@) is None);
    assert(get(b, "names"@) is None);
    assert(p->Join_kind == if kind == JoinKind::Left {
        Kinds::Left
    } else {
        Kinds::Inner
    }) by {
        Kinds::Left.lemma_reads();
        Kinds::Inner.lemma_reads();
    }
    if let Some(c) = p->Join_missing {
        if missing_key == MissingKey::Alone {
            lemma_set(Missing::Alone, c);
        } else {
            lemma_set(Missing::Drop, c);
        }
    }
    if adds {
        lemma_set(Ways::Right, p->Join_clash);
    }
    let all = each_equal(on);
    assert(all->List_0.len() == on.len());
    assert forall|i: int| 0 <= i < on.len() implies says_term(
        on[i].0.formal(),
        (#[trigger] p->Join_on[i]).0,
    ) && says_term(on[i].1.formal(), p->Join_on[i].1) by {
        assert(all->List_0[i] == equal(on[i]));
    }
}

/// A field or the empty text is the field of `include`.
#[verifier::spinoff_prover]
proof fn lemma_filled_empty(
    names: Names,
    query: Text,
    cols: Layout,
    first: Term,
    then: Term,
    both: Term,
    r: Term,
    name: Text,
)
    requires
        worth_there(names, query, cols, first, |q: Asked| field(q, name)),
        forall|x: means::Term| #[trigger]
            says_term(then.formal(), x) ==> x == means::Term::Const(Value::Str(""@)),
        both.formal() == call_json("coalesce"@, each(seq![first, then])),
        forall|x: means::Term| #[trigger]
            says_term(both.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![first, then]),
                xs,
            ) && says_function(call_json("coalesce"@, each(seq![first, then])), f)),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(both.formal(), x),
    ensures
        worth_there(names, query, cols, r, included_says(name)),
{
    hide(field);
    let held = |q: Asked| field(q, name);
    let none = |q: Asked| Value::Str(""@);
    assert forall|w: World, s: Scope| #[trigger] worth(w, then, s, Value::Str(""@)) by {
        lemma_text_worth(w, then, s, ""@);
    }
    assert(worth_there(names, query, cols, then, none));
    lemma_coalesce(names, query, cols, both, first, then, held, none);
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    let is = included_says(name);
    assert(is =~= (|q: Asked| or_else(held(q), none(q)))) by {
        assert forall|q: Asked| #[trigger] is(q) == or_else(held(q), none(q)) by {}
    }
    assert(worth_there(names, query, cols, both, is));
    assert forall|w: World, here: Scope|
        crate::told::plans::has_plans(w, names) && #[trigger] sound(
            crate::told::plans::ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        r,
        here,
        is(asked(crate::told::plans::ground(w), query, cols, here.row)),
    ) by {
        assert(worth(
            w,
            both,
            here,
            is(asked(crate::told::plans::ground(w), query, cols, here.row)),
        ));
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// The text of a field of the subquery's rows, under the name of a key.
    #[verus_spec(r =>
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, key_says(name@)),
    )]
    pub(super) fn key_text(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        let r = self.text_key(name, cols, at);
        proof! {
            lemma_plans_vendors(*self);
            lemma_worth_there(self.plans(), self.query@, cols.layout(), r, key_says(name@));
        }
        r
    }

    /// An included field, the empty text where a row lacks it.
    #[verus_spec(r =>
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, included_says(name@)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn or_empty_of(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        let read = self.read(name, cols, at).0;
        proof_decl! { let ghost first = read; }
        let made = Term::text("");
        let empty = placed::term(&self.s, made, at);
        proof_decl! { let ghost then = empty; }
        let either = Term::call("coalesce", vec![read, empty]);
        proof_decl! { let ghost both = either; }
        let r = placed::term(&self.s, either, at);
        proof! {
            let (plans, query, layout) = (self.plans(), self.query@, cols.layout());
            lemma_plans_vendors(*self);
            lemma_worth_there(plans, query, layout, first, |q: Asked| field(q, name@));
            lemma_filled_empty(plans, query, layout, first, then, both, r, name@);
        }
        r
    }

    /// The mark of a row found.
    #[verus_spec(r =>
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, |q: Asked| Value::Bool(true)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    pub(super) fn mark_value(&self, cols: &Columns, at: ByteSpan) -> Term {
        let made = Term::constant(crate::form::Constant::Bool(true));
        proof_decl! { let ghost constant = made; }
        let r = placed::plain_term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Bool(true)) by {
                lemma_constant_worth(w, crate::form::Constant::Bool(true), constant, s);
            }
            assert(worth_there(self.plans(), self.query@, cols.layout(), r, |q: Asked| Value::Bool(true)));
        }
        r
    }

    /// The rows of the right side: the first rows of the subquery's plan, up to `limit`,
    /// with `set` and nothing else, and `max` of them for each value of the keys.
    #[verus_spec(r =>
        with Ghost(a): Ghost<Joining>
        requires
            limit.formal() == (a.limit as u32).formal()
                || limit.formal() == by_whom((a.limit as u32).formal(), From::Default),
            max.formal() == (a.max as u32).formal()
                || max.formal() == by_whom((a.max as u32).formal(), From::Default),
            a.limit <= u32::MAX,
            a.max <= u32::MAX,
            a.by.len() > 0,
            per@.len() == a.by.len(),
            forall|i: int, x: means::Term| 0 <= i < per@.len() && #[trigger] says_term(per@[i].formal(), x)
                ==> x == means::Term::Field(keyed(i), None),
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p)
                ==> right_plan(p, sub.formal(), a, set@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn right_side(
        &self,
        sub: Plan,
        set: Vec<(String, Term)>,
        per: Vec<Term>,
        limit: Limit<u32>,
        max: Limit<u32>,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (from, of, terms) = (sub.formal(), set@, per@);
            let ghost (of_limit, of_max) = (limit.formal(), max.formal());
        }
        let order = Order(Vec::new());
        proof_decl! { let ghost no_keys = order; }
        let first = sub.keep(limit, Keys::None, order);
        proof_decl! { let ghost b_first = first.formal(); }
        proof! {
            assert(seq![("input"@, from), ("n"@, of_limit), ("per"@, each(Seq::<Term>::empty()))]
                + Seq::<(Seq<char>, formal::Json)>::empty() + seq![("order"@, no_keys.formal())] =~= seq![
                ("input"@, from),
                ("n"@, of_limit),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, no_keys.formal()),
            ]);
        }
        let first = placed::plan(&self.s, first, at);
        proof_decl! { let ghost j_first = first.formal(); }

        let none: Vec<String> = Vec::new();
        proof_decl! { let ghost kept = none@; }
        let keyed_rows = first.project(set, none);
        proof_decl! { let ghost b_set = keyed_rows.formal(); }
        let keyed_rows = placed::plan(&self.s, keyed_rows, at);
        proof_decl! { let ghost j_set = keyed_rows.formal(); }

        let order = Order(Vec::new());
        proof_decl! { let ghost no_more = order; }
        let keys = Keys::by(per, MissingKey::Drop);
        proof! {
            assert(keys.of() =~= terms);
            assert(keys.options() =~= seq![("missing_key"@, MissingKey::Drop.formal())]);
        }
        let one = keyed_rows.keep(max, keys, order);
        proof_decl! { let ghost b_one = one.formal(); }
        proof! {
            assert(seq![("input"@, j_set), ("n"@, of_max), ("per"@, each(terms))]
                + seq![("missing_key"@, MissingKey::Drop.formal())] + seq![("order"@, no_more.formal())] =~= seq![
                ("input"@, j_set),
                ("n"@, of_max),
                ("per"@, each(terms)),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, no_more.formal()),
            ]);
        }
        let one = placed::plan(&self.s, one, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(one.formal(), p) implies right_plan(p, from, a, of) by {
                assert(says_plan(b_one, p));
                lemma_each_node(b_one, j_set, a.max as u32, of_max, terms, no_more, p);
                let input = *p->Keep_input;
                assert(says_plan(b_set, input));
                lemma_projects(b_set, j_first, of, kept, input);
                assert(kept.map_values(|n: String| n@) =~= Seq::<Text>::empty());
                assert forall|q: means::Plan| #[trigger] says_plan(j_first, q) implies first_plan(q, from, a.limit) by {
                    assert(says_plan(b_first, q));
                    lemma_first_node(b_first, from, a.limit as u32, of_limit, no_keys, q);
                }
                assert(p->Keep_per.terms =~= Seq::new(a.by.len(), |i: int| means::Term::Field(keyed(i), None))) by {
                    assert forall|i: int| 0 <= i < a.by.len() implies #[trigger] p->Keep_per.terms[i]
                        == means::Term::Field(keyed(i), None) by {
                        assert(says_term(terms[i].formal(), p->Keep_per.terms[i]));
                    }
                }
                assert(says_map(input, j_first, of, Some(Seq::<Text>::empty()), Seq::empty()));
            }
        }
        one
    }

    /// The pairs of the rows of the query and of the right side: all of the query's rows
    /// stay with `left`, and a field of both sides is the right's where `adds`.
    #[verus_spec(r =>
        requires
            on@.len() > 0,
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (p matches means::Plan::Join {
                kind, left: l, right: other, on: pairs, missing, list, condition, names, clash,
            } && {
                &&& kind == if left { Kinds::Left } else { Kinds::Inner }
                &&& says_plan(main.formal(), *l)
                &&& says_plan(right.formal(), *other)
                &&& pairs.len() == on@.len()
                &&& forall|i: int| 0 <= i < on@.len() ==> says_term(on@[i].0.formal(), (#[trigger] pairs[i]).0)
                    && says_term(on@[i].1.formal(), pairs[i].1)
                &&& missing == Some(means::Choice::Set(if left { Missing::Alone } else { Missing::Drop }))
                &&& list == means::Choice::Set(ListKey::Whole)
                &&& condition is None
                &&& names == Map::<Text, Text>::empty()
                &&& adds ==> clash == means::Choice::Set(Ways::Right)
            }),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn pairs_of_sides(
        &self,
        main: Plan,
        right: Plan,
        on: Vec<(Term, Term)>,
        left: bool,
        adds: bool,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! { let ghost (from, with, said) = (main.formal(), right.formal(), on@); }
        // A left join gives every row of the main query.
        let (kind, missing) = if left {
            (JoinKind::Left, MissingKey::Alone)
        } else {
            (JoinKind::Inner, MissingKey::Drop)
        };
        let keys = Keys::by(on, missing);
        proof_decl! { let ghost given_keys = keys; }
        let pairs = Plan::join(kind, main, right, keys);
        proof_decl! { let ghost plain = pairs.formal(); }
        let pairs = if adds {
            pairs.clash(Clash::Right)
        } else {
            pairs
        };
        proof_decl! { let ghost node = pairs.formal(); }
        let pairs = placed::plan(&self.s, pairs, at);
        proof! {
            let members = seq![
                ("kind"@, kind.formal()),
                ("left"@, from),
                ("right"@, with),
                ("on"@, each_equal(said)),
                ("missing_key"@, missing.formal()),
            ];
            assert(given_keys.of() =~= said);
            assert(given_keys.options() =~= seq![("missing_key"@, missing.formal())]);
            assert(seq![
                ("kind"@, kind.formal()),
                ("left"@, from),
                ("right"@, with),
                ("on"@, each_equal(said)),
            ] + seq![("missing_key"@, missing.formal())] =~= members);
            assert(is_node(plain, "join"@, members));
            let more = if adds { seq![("clash"@, Clash::Right.formal())] } else { Seq::empty() };
            if !adds {
                assert(members + more =~= members);
            }
            assert(is_node(node, "join"@, members + more));
            assert forall|p: means::Plan| #[trigger] says_plan(pairs.formal(), p) implies says_plan(node, p) by {}
            assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies (p matches means::Plan::Join {
                kind: k, left: l, right: other, on: found, missing: m, list, condition, names, clash,
            } && {
                &&& k == if left { Kinds::Left } else { Kinds::Inner }
                &&& says_plan(from, *l)
                &&& says_plan(with, *other)
                &&& found.len() == said.len()
                &&& forall|i: int| 0 <= i < said.len() ==> says_term(said[i].0.formal(), (#[trigger] found[i]).0)
                    && says_term(said[i].1.formal(), found[i].1)
                &&& m == Some(means::Choice::Set(if left { Missing::Alone } else { Missing::Drop }))
                &&& list == means::Choice::Set(ListKey::Whole)
                &&& condition is None
                &&& names == Map::<Text, Text>::empty()
                &&& adds ==> clash == means::Choice::Set(Ways::Right)
            }) by {
                lemma_pairs_node(node, kind, from, with, said, missing, adds, p);
            }
        }
        pairs
    }
}
