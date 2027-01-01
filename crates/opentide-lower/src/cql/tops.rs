//! `top()` of the values of fields by how many events have them: LogScale counts exactly
//! "up to 0.75* maxMapSize items" and estimates past that (functions-top), so the module
//! counts both ways and shows the number that the page promises for that many values.
//!
//! Verus: pending #5245
use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::flow::aggregates::top_nodes::{keeps_most, numbers_groups};
use super::{Flow, Lowerer};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Choice, Constant, Frame, Keys, Limit, Op, Order, Plan, Predicate, Term,
};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, by_whom, is_node, lemma_count, lemma_frame, lemma_keep_says, lemma_order,
    lemma_order_key, lemma_set, lemma_window_says, order_key, says_aggregate, says_order_key,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, lemma_dressed_term, says_plan, says_term};
use crate::placed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, holds, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{env::Scope, json as formal};

#[cfg(verus_keep_ghost)]
use super::flow::aggregates::top_chain::most_first;
#[cfg(verus_keep_ghost)]
use super::flow::folds_count::lemma_counting;
#[cfg(verus_keep_ghost)]
use crate::form::From;
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use crate::told::rows::directions;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives};
use crate::words::{Dir, MissingKey, OnEmpty, Place, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;

/// "guaranteed to be exact for up to 0.75 * maxMapSize items", 8192 "in live queries"
/// (functions-top).
const EXACT: i64 = 6144;

impl Lowerer<'_> {
    /// The rows of `top()` without `rest`, `sum` and `max`: the groups of `pairs`, those
    /// with the most events first, at most `limit`, each with its count under `column`.
    pub(super) fn top_counted(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        pairs: Vec<(String, Term)>,
        column: &str,
        limit: Limit<u32>,
    ) {
        let count = self.name("count");
        let estimate = self.name("estimate");
        let groups = self.name("groups");
        let counted = self.at(Aggregate::new(&count, Agg::Rows), at);
        let estimated = self.at(Aggregate::new(&estimate, Agg::Rows).estimate(None), at);
        self.node(flow, at, |plan| {
            plan.group(
                Keys::by(pairs, MissingKey::Drop),
                vec![counted, estimated],
                OnEmpty::None,
            )
        });
        self.top_numbered(flow, at, &groups);
        self.top_most(flow, at, &count, limit);
        let few = self.few(&groups, at);
        let any = self.at(Predicate::literal(Truth::True), at);
        let shown = Predicate::open(&self.profile.unknown("top_shown"), few, any);
        let shown = self.at(shown, at);
        self.node(flow, at, |plan| plan.filter(shown));
        let few = self.few(&groups, at);
        let exact = self.at(Term::field(&count, None), at);
        let other = self.at(Term::field(&estimate, None), at);
        let said = self.at(Term::choose(vec![(few, exact)], Some(other)), at);
        let set = vec![(stored(column), said)];
        self.node(flow, at, |plan| plan.map(set));
        self.node(flow, at, |plan| plan.without(vec![count, estimate, groups]));
    }

    /// That there are no more values than LogScale counts exactly.
    fn few(&self, groups: &str, at: ByteSpan) -> Predicate {
        let number = self.at(Term::field(groups, None), at);
        let most = self.at(Term::constant(Constant::Int(EXACT)), at);
        self.at(
            Predicate::test(number, Op::Le, vec![most], Truth::False),
            at,
        )
    }
}

verus! {

/// The node that numbers the groups is read as that.
proof fn lemma_numbering(
    b: formal::Json,
    input: formal::Json,
    order: Order,
    counted: formal::Json,
    keys: Seq<Term>,
    total: Text,
    w: World,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        keys.len() == 0,
        dressed(counted, aggregate_json(total, Agg::Rows)),
        is_node(
            b,
            "window"@,
            seq![
                ("input"@, input),
                ("partition"@, each(keys)),
                ("order"@, order.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![counted])),
            ],
        ),
    ensures
        numbers_groups(w, p, total),
        says_plan(input, *p->Window_input),
{
    reveal(numbers_groups);
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("partition");
    reveal_strlit("order");
    reveal_strlit("frame");
    reveal_strlit("aggs");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("reset");
    reveal_strlit("window");
    let of = seq![
        ("input"@, input),
        ("partition"@, each(keys)),
        ("order"@, order.formal()),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(seq![counted])),
    ];
    assert("input"@.len() == 5 && "order"@.len() == 5 && "frame"@.len() == 5);
    assert("input"@[0] == 'i' && "order"@[0] == 'o' && "frame"@[0] == 'f');
    assert("aggs"@.len() == 4 && "partition"@.len() == 9 && "node"@.len() == 4);
    assert("aggs"@[0] == 'a' && "node"@[0] == 'n');
    lemma_node(b, "window"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "partition"@ && of[2].0 == "order"@ && of[3].0
        == "frame"@ && of[4].0 == "aggs"@);
    assert(get(b, "missing_key"@) is None);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "reset"@) is None);
    lemma_window_says(b, p);
    lemma_frame(Frame::All, p->Window_frame);
    lemma_order(order, p->Window_order);
    let a = p->Window_aggs[0];
    assert(says_aggregate(seq![counted][0], a));
    lemma_counting(counted, total, None, a);
}

/// The node that keeps the groups with the most events is read as that.
proof fn lemma_most(
    b: formal::Json,
    input: formal::Json,
    limit: formal::Json,
    most: u32,
    order: Order,
    count: Text,
    w: World,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        limit == most.formal() || exists|who: From| #[trigger] by_whom(most.formal(), who) == limit,
        order.0@.len() == 1,
        forall|x: means::Term| #[trigger]
            says_term(order.0@[0].0.formal(), x) ==> x == means::Term::Field(count, None),
        order.0@[0].1.formal() == Dir::Desc.formal(),
        order.0@[0].2.formal() == Place::Last.formal(),
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, limit),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        keeps_most(w, p, count, most as nat),
        says_plan(input, *p->Keep_input),
{
    reveal(keeps_most);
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
        ("n"@, limit),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(b, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "order"@);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "missing_key"@) is None);
    assert(get(b, "ties"@) is None);
    assert(get(b, "past"@) is None);
    lemma_keep_says(b, p);
    lemma_count(most, p->Keep_n);
    lemma_order(order, p->Keep_order);
    let key = p->Keep_order->Set_0[0];
    assert(says_order_key(order_key(order.0@[0]), key));
    lemma_order_key(order.0@[0], key);
    lemma_set(Dir::Desc, key.dir);
    lemma_set(Place::Last, key.missing);
    assert(directions(w.env, p->Keep_order->Set_0) =~= most_first());
    assert forall|here: Scope|
        holds(here.row, count) && value_at(here.row, count) is Int implies #[trigger] gives(
        w,
        key.by,
        here,
        value_at(here.row, count),
    ) by {
        assert(key.by == means::Term::Field(count, None));
        assert(column(Value::Map(here.row), count) == value_at(here.row, count)) by {
            reveal(opentide_semantics::value::column);
        }
        reveal_with_fuel(one, 2);
        lemma_plain_gives(w, key.by, here, value_at(here.row, count));
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The `window` of `top()`: the row of each group gets the number of the groups.
    #[verus_spec(
        ensures
            forall|w: World, p: means::Plan|
                #![trigger says_plan(final(flow).plan.formal(), p), numbers_groups(w, p, total@)]
                says_plan(final(flow).plan.formal(), p) ==> numbers_groups(w, p, total@)
                    && says_plan(old(flow).plan.formal(), *p->Window_input),
    )]
    pub(super) fn top_numbered(&self, flow: &mut Flow, at: ByteSpan, total: &str) {
        let numbered = Aggregate::new(total, Agg::Rows).at(self.s.place(at), self.s.via());
        proof_decl! { let ghost counted = numbered.formal(); }
        let aggs = vec![numbered];
        proof_decl! { let ghost listed = aggs@; }
        let keys: Keys<Term> = Keys::None;
        proof_decl! { let ghost given = keys.of(); }
        let order = Order(Vec::new());
        proof_decl! { let ghost by = order; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let window = input.window(keys, order, Frame::All, aggs);
        proof_decl! { let ghost node = window.formal(); }
        flow.plan = placed::plan(&self.s, window, at);
        proof! {
            assert(each(listed) == formal::Json::List(seq![counted])) by {
                assert(each(listed)->List_0 =~= seq![counted]);
            }
            assert(seq![("input"@, under), ("partition"@, each(given))]
                + Seq::<(Text, formal::Json)>::empty() + seq![("order"@, by.formal())]
                + seq![("frame"@, Frame::All.formal())] + seq![("aggs"@, each(listed))] =~= seq![
                ("input"@, under),
                ("partition"@, each(given)),
                ("order"@, by.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![counted])),
            ]);
            assert forall|w: World, p: means::Plan|
                #![trigger says_plan(flow.plan.formal(), p), numbers_groups(w, p, total@)]
                says_plan(flow.plan.formal(), p) implies numbers_groups(w, p, total@) && says_plan(
                old(flow).plan.formal(),
                *p->Window_input,
            ) by {
                lemma_numbering(node, under, by, counted, given, total@, w, p);
            }
        }
    }

    /// The `keep` of `top()`: the first `limit` groups by their exact counts.
    #[verus_spec(
        ensures
            forall|w: World, p: means::Plan, most: u32| #![trigger says_plan(final(flow).plan.formal(), p), keeps_most(w, p, count@, most as nat)]
                (limit.formal() == most.formal() || exists|who: From| #[trigger]
                    by_whom(most.formal(), who) == limit.formal())
                    && says_plan(final(flow).plan.formal(), p) ==> keeps_most(w, p, count@, most as nat)
                    && says_plan(old(flow).plan.formal(), *p->Keep_input),
    )]
    pub(super) fn top_most(&self, flow: &mut Flow, at: ByteSpan, count: &str, limit: Limit<u32>) {
        let field = Term::field(count, None);
        proof_decl! { let ghost written = field.formal(); }
        let greatest = field.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost by = greatest.formal(); }
        let order = Order(vec![(
            greatest,
            Choice::of(Dir::Desc),
            Choice::of(Place::Last),
        )]);
        proof_decl! { let ghost (key, said) = (order, limit.formal()); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let kept = input.keep(limit, Keys::None, order);
        proof_decl! { let ghost node = kept.formal(); }
        flow.plan = placed::plan(&self.s, kept, at);
        proof! {
            let given: Keys<Term> = Keys::None;
            assert(given.of() =~= Seq::<Term>::empty());
            assert(each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
            assert(seq![("input"@, under), ("n"@, said), ("per"@, each(given.of()))]
                + Seq::<(Text, formal::Json)>::empty() + seq![("order"@, key.formal())] =~= seq![
                ("input"@, under),
                ("n"@, said),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, key.formal()),
            ]);
            assert forall|x: means::Term| #[trigger] says_term(by, x) implies x
                == means::Term::Field(count@, None) by {
                lemma_dressed_term(by, written, x);
            }
            assert forall|w: World, p: means::Plan, most: u32|
                #![trigger says_plan(flow.plan.formal(), p), keeps_most(w, p, count@, most as nat)]
                (said == most.formal() || exists|who: From| #[trigger]
                    by_whom(most.formal(), who) == said)
                    && says_plan(flow.plan.formal(), p) implies keeps_most(w, p, count@, most as nat)
                && says_plan(old(flow).plan.formal(), *p->Keep_input) by {
                lemma_most(node, under, said, most, key, count@, w, p);
            }
        }
    }
}
