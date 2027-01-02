//! `group` and `top`, and the aggregates they take.

use std::cmp::Ordering as Stands;

use opentide_core::ByteSpan;
use opentide_mir::{Kind as Is, Value as Number, read_number, stand};
use opentide_s1ql::hunt::{self, Gives, Group, Set, Stage, Top};
use opentide_s1ql::reading::{Part, Says};

#[cfg(verus_keep_ghost)]
use super::super::calls::lemma_core;
#[cfg(verus_keep_ghost)]
use super::super::meaning;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{other as is_other, written_number};
#[cfg(verus_keep_ghost)]
use super::super::numbers::lemma_add_named;
#[cfg(verus_keep_ghost)]
use super::agg_numbers_told::{
    counted_above, fed, is_draft, lemma_draft_kept, lemma_fed, lemma_members, lemma_not_put, shown,
    shown_or_text, tells_text,
};
#[cfg(verus_keep_ghost)]
use super::boxed_told::lemma_drafted_box;
#[cfg(verus_keep_ghost)]
use super::by_told::{lemma_pushes_by, says_there};
#[cfg(verus_keep_ghost)]
use super::distinct_told::{
    adds_null, lemma_estimated, lemma_meets_again, lemma_pushes_distinct, lemma_says_nothing,
    lemma_settles, one_more, says_nothing,
};
#[cfg(verus_keep_ghost)]
use super::draft_told::{lemma_met, lemma_pushes_counted, lemma_pushes_listed, lemma_unmet};
#[cfg(verus_keep_ghost)]
use super::ends_told::{
    lemma_ends_allowed, lemma_pushes_end, lemma_stands_by, lemma_stands_in_time, stands_by,
};
#[cfg(verus_keep_ghost)]
use super::flows::{
    Hunting, Knows, Ordering, after_knows, carries, commands, found_at, gives_kept, goes_on,
    hunted, hunting, is_ours, is_plain, knows, lemma_asked, lemma_placed, makes, may_be_put, meets,
    names_of, neat, neat_key, nth_name, orders, plain, reads_written, score_keys, speaks_of,
    starts, windows_read,
};
#[cfg(verus_keep_ghost)]
use super::group_told::{
    agg_read, conditions_are, drafted, fit_together, group_read, grouped_so, is_kept,
    lemma_group_parts, pushes, sets_values,
};
#[cfg(verus_keep_ghost)]
use super::grouped_told::{
    assigns, drafts, is_with, lemma_fit, lemma_group_names, lemma_grouped, lemma_no_drafts,
    lemma_one_more_draft,
};
#[cfg(verus_keep_ghost)]
use super::lookup_pattern_told::{kind_value, lemma_type_comes, lemma_type_test};
#[cfg(verus_keep_ghost)]
use super::lookup_read_told::{
    lemma_called_worth, lemma_chosen_worth, lemma_dressed_worth, lemma_plain_functions,
};
#[cfg(verus_keep_ghost)]
use super::meaning::groups::{
    is_sure, may_be_nan, nan, nan_place, or_nan, percentage as is_percentage, top_names,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Flow, cell, is_box, on, second};
#[cfg(verus_keep_ghost)]
use super::node_told::{group_members, lemma_before_node, lemma_grouped_plan};
#[cfg(verus_keep_ghost)]
use super::numbers_told::{
    computes_numbers, is_open, lemma_pushes_any, lemma_pushes_reckoned, lemma_pushes_rows,
    lemma_reckons, lemma_set_once, lemma_told_greatest, lemma_told_read, lemma_told_set,
    reads_part, reckons, set_once, tells_part, told_by,
};
#[cfg(verus_keep_ghost)]
use super::order_told::{
    firsts_as_they_are, lemma_count_stated, lemma_field_read, lemma_keep_as_they_are,
};
#[cfg(verus_keep_ghost)]
use super::scored_told::{for_node, lemma_score_fits, lemma_scored, lemma_top_names};
#[cfg(verus_keep_ghost)]
use super::top_told::{lemma_marked, lemma_ranked, lemma_top_makes, ranked, sets_place, top_knows};
#[cfg(verus_keep_ghost)]
use super::whole::read_stage;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::lookup::lemma_above_zero;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, constant_says, dressed, each, each_pair, lemma_dressed, lemma_dressed_term,
    lemma_usual, says, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::tested::{lemma_made_so_tells, lemma_there_if_empty_tells, made_so};
#[cfg(verus_keep_ghost)]
use crate::told::passing::usual_how;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::Does;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, Value as Means, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{form, json as formal, module as means};
use vstd::prelude::*;

use crate::form::{
    Agg, Aggregate, Choice, Constant, Frame, From, Json, Keys as Per, Limit, Op, Order, Plan,
    Predicate, Term, Why, int,
};
use crate::words::{Dir, ListKey, Method, MissingKey, OfOne, OnEmpty, Over, PastGroups, Truth};

use super::super::kind::{Kind, kind_of, maybe_nan};

use crate::tested::there_if_empty;

use super::order::numbered;
use super::rows::named_once;
use super::{Keys, Known, Making, Refused};

/// The most rows a `group` keeps where no `nolimit` raises it.
#[verus_verify]
const MOST_GROUPS: u32 = 100_000;

/// What an aggregate of numbers gives where there is no number.
#[verus_verify]
const NAN: &str = "NaN";

/// By how many percent the engine's estimate of the different values is typically off: 1.3, as the
/// bits of the number.
#[verus_verify]
const TYPICAL: u64 = 0x3FF4_CCCC_CCCC_CCCD;

/// What an aggregate of numbers reads, to say when it is `NaN`.
#[verus_verify]
struct Numbers {
    of: Term,
    /// It is a number or null on every row.
    sure: bool,
    /// The aggregate is `NaN` where no row has a value.
    none_is_nan: bool,
}

/// One aggregate over the rows of a `group` that meet every condition.
#[verus_spec(r =>
    ensures
        is_draft(r.formal(), name@, of, conditions@),
        get(r.formal(), "one"@) == get(aggregate_json(name@, of), "one"@),
)]
fn over(name: &str, of: Agg, conditions: Vec<Predicate>) -> Aggregate {
    proof_decl! { let ghost (given, met) = (of, conditions@); }
    let mut conditions = conditions;
    let sum = matches!(of, Agg::Sum(_));
    let mut made = Aggregate::new(name, of);
    proof! {
        lemma_members(name@, given);
        lemma_not_put();
        reveal_strlit("one");
        reveal_strlit("where");
        reveal_strlit("empty");
        assert("one"@.len() == 3 && "empty"@.len() == 5 && "where"@.len() == 5);
        assert("where"@[0] == 'w' && "empty"@[0] == 'e');
    }
    // The sum of nothing is 0.
    if sum {
        made = made.with("empty", int(0));
    }
    let one = if conditions.len() == 1 {
        conditions.pop()
    } else {
        None
    };
    match one {
        Some(one) => made.only(one),
        None if conditions.is_empty() => made,
        None => made.only(Predicate::all(conditions)),
    }
}

/// The percentage of a percentile, from its digits as written.
#[verus_spec(r =>
    ensures
        r is Some == is_percentage(digits@),
        r matches Some(p) ==> form::a_number(json(p)) == written_number(digits@),
)]
fn percentage(digits: &str) -> Option<Json> {
    let p = read_number(digits)?;
    let below = matches!(stand(&p, &Number::Int(0)), Stands::Less);
    let above = matches!(stand(&p, &Number::Int(100)), Stands::Greater);
    match p {
        Number::Int(n) if !below && !above => Some(int(n)),
        Number::Real(bits) if !below && !above => Some(Json {
            at: 0,
            kind: Is::Real(bits),
        }),
        _ => None,
    }
}

/// Whether an aggregate of numbers surely reads a number or null on every row:
/// there is then no text to tell of.
#[verus_spec(r => ensures r == is_sure(*of))]
fn sure(of: &Part) -> bool {
    match kind_of(of) {
        Some(Kind::Time) => true,
        Some(Kind::Number) => !maybe_nan(of),
        _ => false,
    }
}

/// Whether the score of a `top` may be the text `NaN`, which is no number.
#[verus_spec(r => ensures r == may_be_nan(*of))]
fn unsure(of: &Top) -> bool {
    match &of.score.gives {
        Gives::Count => false,
        Gives::Sum(x) => !sure(x),
        _ => true,
    }
}

/// The columns that the rows of a `top` are in the order of: the score, and before it where a `NaN`
/// stands.
#[verus_spec(r => ensures r@.map_values(|k: (String, Dir)| (k.0@, k.1)) =~= score_keys(*of))]
pub(super) fn score_order(of: &Top) -> Vec<(String, Dir)> {
    let score = (of.score.column.clone(), Dir::Desc);
    if unsure(of) {
        vec![("$nan".to_string(), Dir::Desc), score]
    } else {
        vec![score]
    }
}

/// The keys of a `group`. A null is a key of its own, and the several values of a
/// field are one key.
#[verus_spec(r =>
    ensures
        r.of() == keys@,
        r is None <==> keys@.len() == 0,
        r.options() == if keys@.len() == 0 {
            Seq::empty()
        } else {
            seq![
                ("missing_key"@, MissingKey::Same.formal()),
                ("list_key"@, ListKey::Whole.formal()),
            ]
        },
)]
fn grouped(keys: Vec<(String, Term)>) -> Per<(String, Term)> {
    if keys.is_empty() {
        proof! { assert(keys@ =~= Seq::empty()); }
        return Per::None;
    }
    Per::By(
        keys,
        Choice::of(MissingKey::Same),
        Some(Choice::of(ListKey::Whole)),
    )
}

#[cfg(verus_keep_ghost)]
verus! {

/// Whether no part of an aggregate of a `group` reads a column of the lowering's own.
spec fn agg_read_all(of: Group) -> bool {
    forall|a: int| 0 <= a < of.aggs@.len() ==> agg_read(#[trigger] of.aggs@[a])
}

/// Whether the column of each is one that a query gives or one that the reader makes.
spec fn plain_columns(of: Group) -> bool {
    forall|a: int|
        0 <= a < of.aggs@.len() ==> is_plain((#[trigger] of.aggs@[a]).column@) || starts(
            of.aggs@[a].column@,
            "$agg"@,
        )
}

/// What the code says of the table of a `top` is what the proof does.
proof fn lemma_known_ranked(ranked: Known, top: Top)
    requires
        ranked.fresh && ranked.sorted && ranked.capped,
        ranked.defined@.len() == 0,
        ranked.keys matches Keys::Columns(keys) && keys@.map_values(|k: (String, Dir)| (k.0@, k.1))
            =~= score_keys(top),
    ensures
        knows(ranked) == top_knows(top),
{
    let (a, b) = (knows(ranked), top_knows(top));
    assert(ranked.defined@.map_values(|name: String| name@) =~= Seq::empty());
    assert(a.defined =~= b.defined);
    assert(a.keys->By_0 =~= b.keys->By_0);
}

/// Nothing that the lowering names is the column that a `top` is in the order of.
proof fn lemma_top_neat(k: Knows, top: Top)
    requires
        is_plain(top.score.column@),
    ensures
        neat(after_knows(k, Does::Top(top))),
{
    reveal_strlit("$keep");
    reveal_strlit("$nan");
    reveal_strlit("$value");
    reveal_strlit("$lookup");
    let nan = "$nan"@;
    assert(nan[1] == 'n' && "$keep"@[1] == 'k' && "$value"@[1] == 'v' && "$lookup"@[1] == 'l');
    assert forall|what: Seq<char>| what.len() > 1 && what[1] != 'n' implies !#[trigger] starts(
        nan,
        what,
    ) by {
        if starts(nan, what) {
            assert(nan.take(what.len() as int)[1] == what[1]);
        }
    }
    assert(!nan.contains('.')) by {
        assert(nan[0] != '.' && nan[1] != '.' && nan[2] != '.' && nan[3] != '.');
    }
    let name = top.score.column@;
    let keep = "$keep"@;
    assert(!starts(name, keep)) by {
        if starts(name, keep) {
            assert(name.take(keep.len() as int)[0] == keep[0]);
        }
    }
    assert(neat_key(name, 0));
    assert(neat_key(name, 1));
    assert(neat_key(nan, 0)) by {
        reveal_strlit("$table");
        reveal_strlit("$agg");
        reveal_strlit("$time");
        assert("$table"@[1] == 't' && "$agg"@[1] == 'a' && "$time"@[1] == 't');
        assert(is_ours(nan));
        assert(!starts(nan, "$value"@) && !starts(nan, "$lookup"@) && !starts(nan, "$keep"@));
    }
    let keys = score_keys(top);
    let after = after_knows(k, Does::Top(top));
    assert(after.keys == Ordering::By(keys));
    assert forall|i: int| 0 <= i < keys.len() implies neat_key(#[trigger] keys[i].0, i) by {
        if may_be_nan(top) {
            assert(keys[0].0 == nan && keys[1].0 == name);
        } else {
            assert(keys[0].0 == name);
        }
    }
}

/// The `keep` of a `top`.
proof fn lemma_kept_top(
    kept: formal::Json,
    bare: formal::Json,
    groups: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    top: Top,
    count: formal::Json,
    order: Order,
)
    requires
        dressed(kept, bare),
        is_node(
            bare,
            "keep"@,
            seq![("input"@, groups), ("n"@, count), ("per"@, each(Per::<Term>::None.of()))] + Per::<
                Term,
            >::None.options() + seq![("order"@, order.formal())],
        ),
        forall|c: means::Choice<nat>| #[trigger]
            form::count(count) == Some(c) ==> c == means::Choice::Set(top.n as nat),
        orders(order, names, of, top_knows(top)),
    ensures
        makes(kept, groups, names, terms, firsts_as_they_are(of, top_knows(top), top.n as nat)),
{
    assert(Per::<Term>::None.of() =~= Seq::empty());
    assert(seq![("input"@, groups), ("n"@, count), ("per"@, each(Per::<Term>::None.of()))] + Per::<
        Term,
    >::None.options() + seq![("order"@, order.formal())] =~= seq![
        ("input"@, groups),
        ("n"@, count),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ]);
    lemma_keep_as_they_are(
        bare,
        groups,
        names,
        terms,
        of,
        top_knows(top),
        count,
        top.n as nat,
        order,
    );
    lemma_placed(
        kept,
        bare,
        groups,
        names,
        terms,
        firsts_as_they_are(of, top_knows(top), top.n as nat),
    );
}

/// The `window` of a `top`.
proof fn lemma_window_top(
    to: formal::Json,
    bare: formal::Json,
    kept: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    top: Top,
    order: Order,
    rank: Aggregate,
)
    requires
        dressed(to, bare),
        is_node(
            bare,
            "window"@,
            seq![("input"@, kept), ("partition"@, each(Per::<Term>::None.of()))] + Per::<
                Term,
            >::None.options() + seq![("order"@, order.formal())] + seq![
                ("frame"@, Frame::All.formal()),
            ] + seq![("aggs"@, each(seq![rank]))],
        ),
        rank.formal() == aggregate_json("rank"@, Agg::RowNumber),
        orders(order, names, of, top_knows(top)),
    ensures
        makes(to, kept, names, terms, ranked(of, top_knows(top))),
{
    assert(Per::<Term>::None.of() =~= Seq::empty());
    assert(seq![("input"@, kept), ("partition"@, each(Per::<Term>::None.of()))] + Per::<
        Term,
    >::None.options() + seq![("order"@, order.formal())] + seq![("frame"@, Frame::All.formal())]
        + seq![("aggs"@, each(seq![rank]))] =~= seq![
        ("input"@, kept),
        ("partition"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, each(seq![rank])),
    ]);
    lemma_ranked(to, bare, kept, names, of, terms, top_knows(top), order, rank);
}

} // verus!

#[verus_verify]
impl Making<'_, '_> {
    /// The keys, each under its name.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            r@.len() == by@.len(),
            forall|k: int| 0 <= k < by@.len() ==> (#[trigger] r@[k]).0@ == by@[k].name@
                && gives_kept(*final(self), found@, r@[k].1, by@[k].value),
    )]
    fn keys(&mut self, by: &[Set], found: &[Term]) -> Vec<(String, Term)> {
        let mut keys: Vec<(String, Term)> = Vec::with_capacity(by.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                goes_on(*self, *old(self)),
                i <= by@.len(),
                keys@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] keys@[k]).0@ == by@[k].name@
                    && gives_kept(*self, found@, keys@[k].1, by@[k].value),
            decreases by@.len() - i,
        ))]
        while i < by.len() {
            keys.push((by[i].name.clone(), self.kept(&by[i].value, found)));
            i += 1;
        }
        keys
    }

    /// The conditions of the rows that an aggregate reads.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            r@.len() == of@.len(),
            forall|k: int| 0 <= k < of@.len() ==> meets(
                *final(self),
                found@,
                #[trigger] r@[k],
                of@[k],
                false,
            ),
    )]
    fn conditions(&mut self, of: &[Part], found: &[Term]) -> Vec<Predicate> {
        let mut made: Vec<Predicate> = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                goes_on(*self, *old(self)),
                i <= of@.len(),
                made@.len() == i,
                forall|k: int| 0 <= k < i ==> meets(
                    *self,
                    found@,
                    #[trigger] made@[k],
                    of@[k],
                    false,
                ),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            made.push(self.condition(&of[i], false, found));
            i += 1;
        }
        made
    }
}

#[verus_verify]
impl Making<'_, '_> {
    /// A plan up to a `group` node: what the command reads of the whole table, the columns
    /// `values`, and the node by these keys, which keeps at most 100,000 groups where it is
    /// `limited`.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
            keys@.len() == by@.len(),
            forall|b: int| 0 <= b < by@.len() ==> (#[trigger] keys@[b]).0@ == by@[b].name@
                && reads_written(by@[b].value)
                && gives_kept(*old(self), found@, keys@[b].1, by@[b].value),
            sets_values(names_of(*old(self)), hunting(*old(self)), found@, values@),
            fit_together(names_of(*old(self)), found@, by@, values@, aggs@),
        ensures
            goes_on(*final(self), *old(self)),
            neat(knows(*final(known))),
            may_be_put(knows(*old(known)), knows(*final(known))),
            makes(r.formal(), plan.formal(), names_of(*final(self)), found@, grouped_so(
                hunting(*final(self)), stage.windows@, by@, knows(*old(known)), knows(*final(known)),
                values@, aggs@, if limited { Some(100_000nat) } else { None })),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one node")]
    fn grouped_by(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        by: &[Set],
        keys: Vec<(String, Term)>,
        values: Vec<(String, Term)>,
        aggs: Vec<Aggregate>,
        limited: bool,
        found: &[Term],
    ) -> Plan {
        let at = stage.at;
        proof_decl! {
            let ghost from = plan.formal();
            let ghost k0 = knows(*known);
            let ghost (set, named, made) = (values@, keys@, aggs@);
            let ghost of = hunting(*self);
            let ghost names = names_of(*self);
            let ghost most = if limited { Some(MOST_GROUPS) } else { None::<u32> };
        }
        proof! {
            assert forall|b: int, w: World, here: Scope, values: Seq<Means>|
                0 <= b < by@.len() && carries(w, names) && plain(here) && #[trigger] found_at(
                    w,
                    found@,
                    values,
                ) implies #[trigger] worth(
                w,
                named[b].1,
                here,
                meaning::kept(on(hunted(ground(w), of), here.row, values), by@[b].value),
            ) by {
                assert(gives_kept(*old(self), found@, named[b].1, by@[b].value));
            }
        }
        let plan = self.windowed(plan, known, stage, found);
        proof_decl! {
            let ghost wide = plan.formal();
            let ghost k1 = knows(*known);
        }
        let plan = self.with(plan, values, at);
        proof_decl! { let ghost mid = plan.formal(); }
        proof! {
            assert(names_of(*self) == names);
            lemma_before_node(mid, wide, from, names, of, found@, stage.windows@, k0, k1, set);
        }
        // Measured: no rows give no row.
        let mut plan = plan.group(grouped(keys), aggs, OnEmpty::None);
        proof_decl! { let ghost first = plan.formal(); }
        proof! {
            assert(is_node(first, "group"@, group_members(mid, named, made))) by {
                let members = group_members(mid, named, made);
                if named.len() == 0 {
                    assert(named =~= Seq::empty());
                    assert(seq![("input"@, mid), ("keys"@, each_pair(named))] + Seq::empty() + seq![
                        ("aggs"@, each(made)),
                    ] + seq![("on_empty"@, OnEmpty::None.formal())] =~= members);
                } else {
                    assert(seq![("input"@, mid), ("keys"@, each_pair(named))] + seq![
                        ("missing_key"@, MissingKey::Same.formal()),
                        ("list_key"@, ListKey::Whole.formal()),
                    ] + seq![("aggs"@, each(made))] + Seq::empty() =~= members);
                }
            }
        }
        if limited {
            plan = plan.at_most(Limit::by(From::Default, MOST_GROUPS), PastGroups::Partial);
        }
        proof_decl! { let ghost bare = plan.formal(); }
        let r = plan.at(self.session.place(at), self.session.via());
        proof! {
            assert(names_of(*self) == names);
            lemma_grouped_plan(
                r.formal(),
                first,
                bare,
                mid,
                from,
                names,
                of,
                found@,
                stage.windows@,
                by@,
                k0,
                k1,
                named,
                set,
                made,
                most,
            );
        }
        r
    }

    /// `group a = count() by b`.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            read_stage(*stage),
            stage.does == Does::Group(*of),
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    pub(super) fn group(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        of: &Group,
        found: &[Term],
    ) -> Result<Plan, Refused> {
        if !named_once(&of.names) {
            return Err((plan, "group", Why::Unsupported));
        }
        let at = stage.at;
        let keys = self.keys(&of.by, found);
        let mut aggs = Vec::new();
        // The columns that aggregates read, which are set before the `group`.
        let mut values = Vec::new();
        // The columns that an aggregate is made into after the `group`.
        let mut made = Vec::new();
        proof_decl! {
            let ghost group = *of;
            let ghost names = names_of(*self);
            let ghost hunt = hunting(*self);
            let ghost terms = found@;
            let ghost k0 = knows(*known);
            let ghost mut d = lemma_no_drafts(names, hunt, terms, k0, group);
        }
        proof! {
            lemma_group_names(group);
            lemma_group_parts(group);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                goes_on(*self, *old(self)),
                names == names_of(*self),
                hunt == hunting(*self),
                terms == found@,
                group == *of,
                agg_read_all(group),
                plain_columns(group),
                neat(knows(*known)),
                *known == *old(known),
                k0 == knows(*known),
                i <= of.aggs@.len(),
                drafts(names, hunt, terms, k0, group, i as nat, values@, aggs@, made@, d),
            decreases of.aggs@.len() - i,
        ))]
        while i < of.aggs.len() {
            proof_decl! { let ghost (v0, a0, m0) = (values@, aggs@, made@); }
            proof! {
                assert(agg_read(group.aggs@[i as int]));
                assert(is_plain(group.aggs@[i as int].column@) || starts(
                    group.aggs@[i as int].column@,
                    "$agg"@,
                ));
            }
            let term = self.aggregate(&of.aggs[i], i, known, found, &mut values, &mut aggs);
            proof_decl! { let ghost given = term; }
            if let Some(term) = term {
                made.push((of.aggs[i].column.clone(), term));
            }
            proof! {
                if given is Some {
                    assert(made@.drop_last() =~= m0);
                }
                d = lemma_one_more_draft(
                    names, hunt, terms, k0, group, i as nat, v0, a0, m0, d, values@, aggs@, made@,
                    given,
                );
            }
            i += 1;
        }
        let mut after: Vec<(String, Term)> = Vec::with_capacity(of.after.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                goes_on(*self, *old(self)),
                names == names_of(*self),
                hunt == hunting(*self),
                terms == found@,
                group == *of,
                i <= of.after@.len(),
                after@.len() == i,
                forall|k: int|
                    0 <= k < i ==> (#[trigger] after@[k]).0@ == group.after@[k].name@ && is_kept(
                        names,
                        hunt,
                        terms,
                        after@[k].1,
                        group.after@[k].value,
                    ),
            decreases of.after@.len() - i,
        ))]
        while i < of.after.len() {
            after.push((
                of.after[i].name.clone(),
                self.kept(&of.after[i].value, found),
            ));
            i += 1;
        }
        let limited = !keys.is_empty() && !self.nolimit;
        proof! {
            lemma_fit(names, hunt, terms, k0, group, values@, aggs@, made@, d);
            assert forall|b: int| 0 <= b < of.by@.len() implies reads_written(
                (#[trigger] of.by@[b]).value,
            ) by {
                assert(group.by@[b] == of.by@[b]);
            }
        }
        proof_decl! { let ghost (from, set, drafted_aggs) = (plan.formal(), values@, aggs@); }
        let plan = self.grouped_by(
            plan, known, stage, &of.by, keys, values, aggs, limited, found,
        );
        proof_decl! {
            let ghost node = plan.formal();
            let ghost k = knows(*known);
            let ghost (mine, then) = (made@, after@);
        }
        let plan = self.with(plan, made, at);
        proof_decl! { let ghost mapped = plan.formal(); }
        let r = self.with(plan, after, at);
        proof! {
            let most = if limited {
                Some(100_000nat)
            } else {
                None::<nat>
            };
            assert(is_with(mapped, node, mine));
            assert(is_with(r.formal(), mapped, then));
            assert(assigns(names, hunt, terms, group, then));
            lemma_grouped(
                r.formal(), mapped, node, from, names, terms, hunt, *stage, group, k0, k, set,
                drafted_aggs, most, mine, then, d,
            );
            let after_k = after_knows(k, stage.does);
            assert(neat(after_k));
        }
        Ok(r)
    }

    /// `top K score by f`: the K groups with the greatest score, and their rank.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            read_stage(*stage),
            stage.does == Does::Top(*of),
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    pub(super) fn top(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        of: &Top,
        found: &[Term],
    ) -> Result<Plan, Refused> {
        proof! {
            assert(of.names@.map_values(|n: String| n@) =~= top_names(*of));
        }
        if !named_once(&of.names) {
            return Err((plan, "top", Why::Unsupported));
        }
        proof! { lemma_top_names(*of); }
        let at = stage.at;
        let keys = self.keys(&of.by, found);
        let mut aggs = Vec::new();
        let mut values = Vec::new();
        proof_decl! {
            let ghost top = *of;
            let ghost names = names_of(*self);
            let ghost hunt = hunting(*self);
            let ghost terms = found@;
            let ghost k0 = knows(*known);
            let ghost from = plan.formal();
        }
        let score = self.aggregate(&of.score, 0, known, found, &mut values, &mut aggs);
        proof_decl! { let ghost (set, drafts_of) = (values@, aggs@); }
        proof! {
            assert(values@.skip(0) =~= set);
            assert(aggs@.skip(0) =~= drafts_of);
        }
        if of.estimated && !aggs.is_empty() {
            // Only the score is one: how many texts are among its values is a count of its own.
            let first = aggs.remove(0).estimate(None);
            aggs.insert(0, first);
        }
        proof_decl! { let ghost used = aggs@; }
        proof! {
            assert(for_node(top, drafts_of, used));
            lemma_score_fits(names, hunt, terms, k0, top, set, drafts_of, used, score);
        }
        let limited = !keys.is_empty() && !self.nolimit;
        let plan = self.grouped_by(
            plan, known, stage, &of.by, keys, values, aggs, limited, found,
        );
        proof_decl! {
            let ghost node = plan.formal();
            let ghost k = knows(*known);
            let ghost given = score;
        }
        let made = match score {
            Some(term) => vec![(of.score.column.clone(), term)],
            None => Vec::new(),
        };
        proof_decl! { let ghost then = made@; }
        let plan = self.with(plan, made, at);
        proof_decl! { let ghost groups = plan.formal(); }
        let places = if unsure(of) {
            vec![("$nan".to_string(), self.place_of_nan(&of.score.column, at))]
        } else {
            Vec::new()
        };
        proof_decl! { let ghost (marks, bare_groups) = (places@, groups); }
        let plan = self.with(plan, places, at);
        proof_decl! { let ghost groups = plan.formal(); }
        let ranked = Known {
            fresh: true,
            defined: Vec::new(),
            keys: Keys::Columns(score_order(of)),
            sorted: true,
            capped: true,
        };
        proof! {
            let most = if limited {
                Some(100_000nat)
            } else {
                None::<nat>
            };
            assert(is_with(bare_groups, node, then));
            lemma_scored(
                bare_groups, node, from, names, terms, hunt, stage.windows@, top, k0, k, set,
                drafts_of, used, given, then, most,
            );
            assert(sets_place(names, hunt, top, marks));
            assert(is_with(groups, bare_groups, marks));
            lemma_marked(
                groups, bare_groups, from, names, terms, hunt, stage.windows@, top, k0, marks,
            );
            lemma_known_ranked(ranked, top);
        }
        let order = self.order(&ranked, at);
        let limit = Limit::stated(of.n);
        proof_decl! { let ghost (by, count) = (order, limit.formal()); }
        proof! { lemma_count_stated(of.n, count); }
        let plan = plan.keep(limit, Per::None, order);
        proof_decl! { let ghost bare = plan.formal(); }
        let plan = plan.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost kept = plan.formal(); }
        proof! {
            lemma_kept_top(kept, bare, groups, names, terms, hunt, top, count, by);
        }
        let rank = Aggregate::new("rank", Agg::RowNumber);
        proof_decl! { let ghost place = rank; }
        let order = self.order(&ranked, at);
        proof_decl! { let ghost by = order; }
        let ranks = vec![rank];
        proof! { assert(ranks@ =~= seq![place]); }
        let plan = plan.window(Per::None, order, Frame::All, ranks);
        proof_decl! { let ghost bare = plan.formal(); }
        let r = plan.at(self.session.place(at), self.session.via());
        proof! {
            lemma_window_top(r.formal(), bare, kept, names, terms, hunt, top, by, place);
            lemma_top_makes(
                r.formal(), kept, groups, from, names, hunt, terms, *stage, top, k0, k,
            );
            lemma_top_neat(k, top);
        }
        Ok(r)
    }

    /// Where a score stands before its own value is asked: whether the `NaN` of what has no number
    /// comes after or before the numbers is open.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope|
                carries(w, names_of(*self)) && plain(here) ==> #[trigger] worth(w, r, here,
                    nan_place(hunted(ground(w), hunting(*self)), one(cell(here.row, column@)))),
    )]
    fn place_of_nan(&self, column: &str, at: ByteSpan) -> Term {
        let field = Term::field(column, None);
        proof_decl! { let ghost named = field.formal(); }
        let read = self.term_at(field, at);
        proof! { lemma_field_read(read, named, column@); }
        proof_decl! { let ghost held = read; }
        let lower = self.lower(&[]);
        let again = read.again();
        proof_decl! { let ghost twin = again; }
        let text = lower.typed_text(again, at);
        let some = self.there(read, at);
        let unit = lower.constant(Constant::Int(1), at);
        let nothing = lower.constant(Constant::Missing, at);
        let first = lower.constant(Constant::Int(0), at);
        let zero = lower.constant(Constant::Int(0), at);
        proof_decl! {
            let ghost (is_text, is_there) = (text, some);
            let ghost (one_is, none_is, first_is, zero_is) = (unit, nothing, first, zero);
        }
        let cases = vec![(some, unit)];
        proof_decl! { let ghost there_or = cases@; }
        let choice = Term::choose(cases, Some(nothing));
        proof_decl! { let ghost other_made = choice; }
        let other = self.term_at(choice, at);
        proof_decl! { let ghost other_is = other; }
        let cases = vec![(text, zero)];
        proof_decl! { let ghost text_or = cases@; }
        let choice = Term::choose(cases, Some(other));
        proof_decl! { let ghost last_made = choice; }
        let last = self.term_at(choice, at);
        proof_decl! { let ghost last_is = last; }
        let r = lower.either_term("order-of-nan", first, last, at);
        proof! {
            let hunt = hunting(*self);
            assert forall|w: World, here: Scope|
                carries(w, names_of(*self)) && plain(here) implies #[trigger] worth(w, r, here,
                    nan_place(hunted(ground(w), hunt), one(cell(here.row, column@)))) by {
                let s = hunted(ground(w), hunt);
                let v = one(cell(here.row, column@));
                let none = Seq::<Means>::empty();
                let q = on(s, here.row, none);
                assert(is_other(q, "order-of-nan"@) == second(s, "order-of-nan"@)) by {
                    reveal_strlit("powerquery");
                    reveal_strlit(":");
                    reveal_strlit("powerquery:");
                    assert("powerquery"@ + ":"@ =~= "powerquery:"@);
                }
                assert(found_at(w, lower.found@, none));
                lemma_asked(lower, hunt, w, here, none);
                assert(worth(w, held, here, v));
                assert(worth(w, twin, here, v));
                assert(true_when(w, is_text, here, v is Str));
                assert(true_when(w, is_there, here, !(v is Missing))) by {
                    assert forall|p: means::Predicate| #[trigger] says(is_there.formal(), p) implies tells(
                        w, p, here, !(v is Missing)) by {
                        lemma_there_if_empty_tells(w, p->Present_0, here, v);
                    }
                }
                assert(worth(w, one_is, here, Means::Int(1)));
                assert(worth(w, none_is, here, Means::Missing));
                assert(worth(w, first_is, here, Means::Int(0)));
                assert(worth(w, zero_is, here, Means::Int(0)));
                let number = if v is Missing { Means::Missing } else { Means::Int(1) };
                lemma_chosen_worth(w, other_made, there_or, none_is, here, !(v is Missing),
                    Means::Int(1), Means::Missing, number);
                lemma_dressed_worth(w, other_is, other_made, here, number);
                let placed = if v is Str { Means::Int(0) } else { number };
                lemma_chosen_worth(w, last_made, text_or, other_is, here, v is Str, Means::Int(0),
                    number, placed);
                lemma_dressed_worth(w, last_is, last_made, here, placed);
            }
        }
        r
    }

    /// Adds an aggregate, saying where it is in the query.
    #[verus_spec(
        ensures
            final(aggs)@.len() == old(aggs)@.len() + 1,
            final(aggs)@.take(old(aggs)@.len() as int) == old(aggs)@,
            dressed(final(aggs)@.last().formal(), agg.formal()),
    )]
    fn push(&self, aggs: &mut Vec<Aggregate>, agg: Aggregate, of: &hunt::Agg) {
        aggs.push(agg.at(self.session.place(of.at), self.session.via()));
        proof! { assert(aggs@.take(old(aggs)@.len() as int) =~= old(aggs)@); }
    }

    /// The aggregates that one of a `group` needs, the columns that they read, and, where its column is not one
    /// of them as it is, the value that the column is after the `group`. `n` tells
    /// its columns from those of the others.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
        ensures
            goes_on(*final(self), *old(self)),
            final(values)@.len() >= old(values)@.len(),
            final(values)@.take(old(values)@.len() as int) == old(values)@,
            final(aggs)@.len() >= old(aggs)@.len(),
            final(aggs)@.take(old(aggs)@.len() as int) == old(aggs)@,
            drafted(names_of(*final(self)), hunting(*final(self)), found@, knows(*known), *of,
                n as nat, final(values)@.skip(old(values)@.len() as int),
                final(aggs)@.skip(old(aggs)@.len() as int), r),
    )]
    fn aggregate(
        &mut self,
        of: &hunt::Agg,
        n: usize,
        known: &Known,
        found: &[Term],
        values: &mut Vec<(String, Term)>,
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        proof! {
            assert(values@.take(values@.len() as int) =~= values@);
            assert(values@.skip(values@.len() as int) =~= Seq::empty());
            assert(aggs@.take(aggs@.len() as int) =~= aggs@);
            assert(aggs@.skip(aggs@.len() as int) =~= Seq::empty());
        }
        let conditions = self.conditions(&of.when, found);
        match &of.gives {
            Gives::Count => {
                self.rows(of, n, known, conditions, found, aggs);
                None
            }
            Gives::Any(x) => {
                self.any(of, x, n, known, conditions, found, aggs);
                None
            }
            Gives::Unread(name) => {
                let made = self.box_term(name, Why::Unsupported, of.at);
                proof! {
                    lemma_drafted_box(names_of(*self), hunting(*self), found@, knows(*known), *of,
                        n as nat, made);
                }
                Some(made)
            }
            Gives::Percentile(x, digits) => {
                let p = percentage(digits);
                if p.is_none() {
                    let made = self.box_term("pct", Why::Unsupported, of.at);
                    proof! {
                        lemma_drafted_box(names_of(*self), hunting(*self), found@, knows(*known),
                            *of, n as nat, made);
                    }
                    return Some(made);
                }
                self.reckoned(of, x, p, n, known, conditions, found, values, aggs)
            }
            Gives::Sum(x)
            | Gives::Mean(x)
            | Gives::Min(x)
            | Gives::Max(x)
            | Gives::Deviation(x) => {
                self.reckoned(of, x, None, n, known, conditions, found, values, aggs)
            }
            Gives::Distinct(x) => self.distinct(of, x, n, known, conditions, found, values, aggs),
            Gives::List(x, most) => {
                self.listed(of, x, false, *most, n, known, conditions, found, aggs)
            }
            Gives::Set(x, most) => {
                self.listed(of, x, true, *most, n, known, conditions, found, aggs)
            }
            Gives::AnyTrue(x) => self.counted(of, x, false, n, known, conditions, found, aggs),
            Gives::AllTrue(x) => self.counted(of, x, true, n, known, conditions, found, aggs),
            Gives::First(x) => self.ends(of, x, "first", n, known, conditions, found, aggs),
            Gives::Last(x) => self.ends(of, x, "last", n, known, conditions, found, aggs),
            Gives::Oldest(x) => self.ends(of, x, "oldest", n, known, conditions, found, aggs),
            Gives::Newest(x) => self.ends(of, x, "newest", n, known, conditions, found, aggs),
            Gives::MinBy(x, y) => {
                self.beside_extreme(of, x, y, true, n, known, conditions, found, values, aggs)
            }
            Gives::MaxBy(x, y) => {
                self.beside_extreme(of, x, y, false, n, known, conditions, found, values, aggs)
            }
        }
    }

    /// `count()`: how many rows there are.
    #[verus_spec(
        requires
            of.gives is Count,
            conditions_are(*old(self), found@, conditions@, of.when@),
        ensures
            goes_on(*final(self), *old(self)),
            pushes(*final(self), found@, knows(*known), *of, n as nat, Seq::empty(), old(aggs)@,
                final(aggs)@, None),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn rows(
        &mut self,
        of: &hunt::Agg,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) {
        proof_decl! { let ghost (read, before) = (conditions@, aggs@); }
        let agg = over(&of.column, Agg::Rows, conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        self.push(aggs, agg, of);
        proof! {
            lemma_draft_kept(aggs@.last().formal(), drawn, of.column@, Agg::Rows, read);
            lemma_pushes_rows(*self, found@, knows(*known), *of, n as nat, read, before, aggs@);
        }
    }

    /// `any(x)`: a value the engine picks.
    #[verus_spec(
        requires
            of.gives == Gives::Any(*x),
            conditions_are(*old(self), found@, conditions@, of.when@),
        ensures
            goes_on(*final(self), *old(self)),
            pushes(*final(self), found@, knows(*known), *of, n as nat, Seq::empty(), old(aggs)@,
                final(aggs)@, None),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn any(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) {
        proof_decl! { let ghost (read, before) = (conditions@, aggs@); }
        let value = self.kept(x, found);
        proof_decl! { let ghost given = value; }
        let agg = over(&of.column, Agg::Any(value), conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        self.push(aggs, agg, of);
        proof! {
            lemma_draft_kept(aggs@.last().formal(), drawn, of.column@, Agg::Any(given), read);
            lemma_pushes_any(*self, found@, knows(*known), *of, n as nat, *x, given, read, before,
                aggs@);
        }
    }

    /// What an aggregate of numbers reads, and what tells where that is a text: the value itself,
    /// where it can be no list of one, which an aggregate reads as what the list holds.
    #[verus_spec(r =>
        requires
            reads_written(*x),
        ensures
            goes_on(*final(self), *old(self)),
            final(values)@.len() >= old(values)@.len(),
            final(values)@.take(old(values)@.len() as int) == old(values)@,
            set_once(names_of(*final(self)), hunting(*final(self)), found@, n as nat,
                final(values)@.skip(old(values)@.len() as int)),
            fed(names_of(*final(self)), hunting(*final(self)), found@,
                final(values)@.skip(old(values)@.len() as int), r.0, *x, computed),
            r.1.sure == is_sure(*x),
            r.1.none_is_nan == none_is_nan,
            !is_sure(*x) ==> told_by(names_of(*final(self)), hunting(*final(self)), found@,
                final(values)@.skip(old(values)@.len() as int), r.1.of, *x, computed),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    fn number(
        &mut self,
        x: &Part,
        computed: bool,
        none_is_nan: bool,
        n: usize,
        at: ByteSpan,
        found: &[Term],
        values: &mut Vec<(String, Term)>,
    ) -> (Term, Numbers) {
        proof_decl! { let ghost before = values@; }
        let sure = sure(x);
        let value = if computed {
            self.computed(x, found)
        } else {
            self.kept(x, found)
        };
        proof_decl! {
            let ghost (given, names, hunt) = (value, names_of(*self), hunting(*self));
        }
        proof! {
            assert(tells_part(names, hunt, found@, given, *x, computed));
        }
        let had = values.len();
        let read = self.once(value, !sure, n, at, values);
        proof_decl! {
            let ghost set = values@.skip(before.len() as int);
            let ghost mut text = read;
        }
        proof! {
            if values@ == before {
                assert(set =~= Seq::empty());
                assert(values@.take(before.len() as int) =~= before);
            } else {
                assert(set =~= seq![values@.last()]);
                assert(values@.take(before.len() as int) =~= before);
            }
            lemma_set_once(names, hunt, found@, n as nat, set, given, *x, computed);
            lemma_fed(names, hunt, found@, set, given, read, *x, computed, n as nat);
        }
        let plain = matches!(x.says, Says::Field(_) | Says::Column(..));
        let of = if sure || plain || values.len() > had {
            let of = read.again();
            proof! {
                if !sure {
                    if values@.len() > before.len() {
                        lemma_told_set(names, hunt, found@, set, given, read, of, *x, computed,
                            n as nat);
                    } else {
                        lemma_told_read(names, hunt, found@, set, given, of, *x, computed);
                    }
                }
            }
            of
        } else {
            let once = read.again();
            proof_decl! { let ghost again = once; }
            let args = vec![once];
            proof! { assert(args@ =~= seq![again]); }
            let made = Term::call("greatest", args);
            proof_decl! { let ghost bare = made; }
            let of = self.term_at(made, at);
            proof! {
                lemma_told_greatest(names, hunt, found@, set, given, again, bare, of, *x, computed);
            }
            of
        };
        let numbers = Numbers {
            of,
            sure,
            none_is_nan,
        };
        (read, numbers)
    }

    /// The module's aggregate of a number, which is `NaN` at times: [`Self::numeric`].
    #[verus_spec(r =>
        requires
            computes_numbers(*of),
            of matches Gives::Percentile(_, digits) ==> (p matches Some(p)
                && form::a_number(json(p)) == written_number(digits@)
                && is_percentage(digits@)),
        ensures
            reckons(speaks_of(*self), *of, value, r),
    )]
    fn reckon(&self, of: &Gives, p: Option<Json>, value: Term) -> Agg {
        match (of, p) {
            (Gives::Mean(_), _) => Agg::Avg(value),
            (Gives::Min(_), _) => Agg::Min(value),
            (Gives::Max(_), _) => Agg::Max(value),
            (Gives::Percentile(..), Some(p)) => {
                let why = self.session.unknown("percentile-method");
                let method = Choice::open(&why, Method::Nearest, Method::Linear);
                Agg::Percentile(value, p, method)
            }
            // What one value gives is set on the aggregate that is made of it.
            (Gives::Deviation(_), _) => Agg::Stdev(value, Over::Sample, OfOne::Missing),
            _ => Agg::Sum(value),
        }
    }

    /// `sum`, `avg`, `min`, `max`, `pct` and `stddev`, a percentage being `p`.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            agg_read(*of),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            computes_numbers(of.gives),
            reads_part(of.gives, *x),
            of.gives matches Gives::Percentile(_, digits) ==> (p matches Some(p)
                && form::a_number(json(p)) == written_number(digits@)
                && is_percentage(digits@)),
            conditions_are(*old(self), found@, conditions@, of.when@),
        ensures
            goes_on(*final(self), *old(self)),
            final(values)@.len() >= old(values)@.len(),
            final(values)@.take(old(values)@.len() as int) == old(values)@,
            pushes(*final(self), found@, knows(*known), *of, n as nat,
                final(values)@.skip(old(values)@.len() as int), old(aggs)@, final(aggs)@, r),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    #[expect(
        clippy::many_single_char_names,
        reason = "the names that the meaning gives them"
    )]
    fn reckoned(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        p: Option<Json>,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        values: &mut Vec<(String, Term)>,
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        proof_decl! { let ghost (read, before, had) = (conditions@, aggs@, values@); }
        let computed = !matches!(of.gives, Gives::Min(_) | Gives::Max(_));
        // The sum of nothing is 0.
        let none_is_nan = !matches!(of.gives, Gives::Sum(_));
        let (value, numbers) = self.number(x, computed, none_is_nan, n, of.at, found, values);
        proof_decl! {
            let ghost (given, text, sure) = (value, numbers.of, numbers.sure);
            let ghost set = values@.skip(had.len() as int);
            let ghost (names, hunt) = (names_of(*self), hunting(*self));
        }
        let made = self.reckon(&of.gives, p, value);
        proof_decl! { let ghost draft = made; }
        let mut kept: Vec<Predicate> = Vec::with_capacity(conditions.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= conditions.len(),
                conditions@ == read,
                kept@.len() == i,
                forall|c: int| 0 <= c < i ==> (#[trigger] kept@[c]).formal() == read[c].formal(),
            decreases conditions.len() - i,
        ))]
        while i < conditions.len() {
            kept.push(conditions[i].again());
            i += 1;
        }
        proof_decl! { let ghost again = kept@; }
        let mut agg = over(&of.column, made, conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        if matches!(of.gives, Gives::Deviation(_)) {
            let why = self.session.unknown("one-value-stdev");
            agg = agg.with("one", Choice::open(&why, OfOne::Missing, OfOne::Zero));
            proof! {
                assert(is_open(get(agg.formal(), "one"@)->0, speaks_of(*self),
                    "one-value-stdev"@, OfOne::Missing, OfOne::Zero)) by {
                    assert(why.name() == speaks_of(*self) + seq![':'] + "one-value-stdev"@);
                }
            }
        }
        proof_decl! { let ghost whole = agg.formal(); }
        self.push(aggs, agg, of);
        proof_decl! { let ghost first = aggs@; }
        proof! {
            lemma_draft_kept(first.last().formal(), drawn, of.column@, draft, read);
            lemma_reckons(speaks_of(*self), of.gives, *x, given, draft, whole,
                first.last().formal());
        }
        let r = self.numeric(of, numbers, &of.column, n, kept, aggs);
        proof! {
            lemma_pushes_reckoned(*self, found@, knows(*known), *of, n as nat, *x, given, text,
                draft, read, again, set, before, first, aggs@, sure, r);
        }
        r
    }

    /// An aggregate of numbers is `NaN` where no row has one, and where a row has
    /// a text. `None` where the column is that as it is.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            r is None == (numbers.sure && !numbers.none_is_nan),
            numbers.sure ==> final(aggs)@ == old(aggs)@,
            numbers.sure ==> (r matches Some(t) ==> forall|w: World, here: Scope|
                #[trigger] worth(w, t, here, or_nan(one(cell(here.row, column@))))),
            !numbers.sure ==> final(aggs)@.len() == old(aggs)@.len() + 1,
            !numbers.sure ==> final(aggs)@.take(old(aggs)@.len() as int) == old(aggs)@,
            !numbers.sure ==> exists|p: Predicate| #[trigger]
                tells_text(p, numbers.of) && is_draft(
                    final(aggs)@.last().formal(),
                    nth_name("$text"@, n as nat),
                    Agg::Rows,
                    conditions@.push(p),
                ),
            !numbers.sure ==> (r matches Some(t) ==> forall|w: World, here: Scope|
                #![trigger worth(w, t, here, shown_or_text(
                    one(cell(here.row, nth_name("$text"@, n as nat))),
                    one(cell(here.row, column@)),
                    numbers.none_is_nan,
                ))]
                one(cell(here.row, nth_name("$text"@, n as nat))) is Int
                    && one(cell(here.row, nth_name("$text"@, n as nat)))->Int_0 >= 0 ==> worth(
                    w,
                    t,
                    here,
                    shown_or_text(
                        one(cell(here.row, nth_name("$text"@, n as nat))),
                        one(cell(here.row, column@)),
                        numbers.none_is_nan,
                    ),
                )),
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    fn numeric(
        &mut self,
        of: &hunt::Agg,
        numbers: Numbers,
        column: &str,
        n: usize,
        conditions: Vec<Predicate>,
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        proof_decl! { let ghost (met, drafts) = (conditions@, aggs@); }
        let mut conditions = conditions;
        let at = of.at;
        let field = Term::field(column, None);
        proof_decl! { let ghost named = field.formal(); }
        let read = self.term_at(field, at);
        proof! { lemma_field_read(read, named, column@); }
        proof_decl! { let ghost as_read = read; }
        let given = if numbers.none_is_nan {
            self.lower(&[]).or_nan(read, at)
        } else {
            read
        };
        proof_decl! { let ghost held = given; }
        proof! {
            assert forall|w: World, here: Scope| #[trigger] worth(
                w,
                held,
                here,
                shown(one(cell(here.row, column@)), numbers.none_is_nan),
            ) by {
                assert(worth(w, as_read, here, one(cell(here.row, column@))));
            }
        }
        if numbers.sure {
            proof! {
                assert forall|w: World, here: Scope| numbers.none_is_nan implies #[trigger] worth(
                    w,
                    held,
                    here,
                    or_nan(one(cell(here.row, column@))),
                ) by {
                    assert(worth(
                        w,
                        held,
                        here,
                        shown(one(cell(here.row, column@)), numbers.none_is_nan),
                    ));
                }
            }
            return if numbers.none_is_nan {
                Some(given)
            } else {
                None
            };
        }
        let text_column = numbered("$text", n);
        proof_decl! { let ghost (value, none_is_nan) = (numbers.of, numbers.none_is_nan); }
        let of_kind = vec![numbers.of];
        proof_decl! { let ghost kind_args = of_kind@; }
        let call = Term::call("type_of", of_kind);
        proof_decl! { let ghost kind_made = call; }
        let kind = self.term_at(call, at);
        let word = Term::text("string");
        proof_decl! { let ghost bare_word = word; }
        let string = self.term_at(word, at);
        proof_decl! { let ghost (kind_term, word_term) = (kind, string); }
        let words = vec![string];
        proof_decl! { let ghost listed = words@; }
        let text = Predicate::test(kind, Op::Eq(None), words, Truth::False);
        proof_decl! { let ghost made = text.formal(); }
        proof! { assert(each(listed)->List_0 =~= seq![word_term.formal()]); }
        let is = self.pred_at(text, at);
        proof_decl! { let ghost is_text = is; }
        conditions.push(is);
        let counts = over(&text_column, Agg::Rows, conditions);
        proof_decl! { let ghost counting = counts.formal(); }
        self.push(aggs, counts, of);
        proof! {
            assert forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, value, here, v)]
                worth(w, value, here, v) implies true_when(w, is_text, here, v is Str) by {
                assert forall|x: means::Term| #[trigger] says_term(kind_made.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && terms_say(each(kind_args), xs) && g
                    == means::Function::TypeOf) by {
                    lemma_plain_functions(each(kind_args), x->Call_0);
                }
                lemma_type_comes(w.env, v);
                lemma_called_worth(
                    w,
                    kind_term,
                    kind_made,
                    kind_args,
                    means::Function::TypeOf,
                    here,
                    seq![v],
                    kind_value(v),
                );
                lemma_text_worth(w, bare_word, here, "string"@);
                lemma_dressed_worth(w, word_term, bare_word, here, Value::Str("string"@));
                lemma_type_test(w, is_text, made, kind_term, word_term, here, v);
            }
            assert(tells_text(is_text, value));
            lemma_draft_kept(
                aggs@.last().formal(),
                counting,
                text_column@,
                Agg::Rows,
                met.push(is_text),
            );
        }
        let texts = self.some(&text_column, of);
        let word = Term::text(NAN);
        proof_decl! { let ghost bare_nan = word; }
        let nan_word = self.term_at(word, at);
        proof_decl! { let ghost (some_text, nan_term) = (texts, nan_word); }
        let cases = vec![(texts, nan_word)];
        proof_decl! { let ghost said = cases@; }
        let choice = Term::choose(cases, Some(given));
        proof_decl! { let ghost chosen = choice; }
        let r = self.term_at(choice, at);
        proof! {
            assert forall|w: World, here: Scope|
                #![trigger worth(w, r, here, shown_or_text(
                    one(cell(here.row, nth_name("$text"@, n as nat))),
                    one(cell(here.row, column@)),
                    none_is_nan,
                ))]
                one(cell(here.row, nth_name("$text"@, n as nat))) is Int
                    && one(cell(here.row, nth_name("$text"@, n as nat)))->Int_0 >= 0
            implies worth(
                w,
                r,
                here,
                shown_or_text(
                    one(cell(here.row, nth_name("$text"@, n as nat))),
                    one(cell(here.row, column@)),
                    none_is_nan,
                ),
            ) by {
                let count = one(cell(here.row, text_column@));
                let v = shown_or_text(count, one(cell(here.row, column@)), none_is_nan);
                assert(true_when(w, some_text, here, counted_above(count)));
                lemma_text_worth(w, bare_nan, here, "NaN"@);
                lemma_dressed_worth(w, nan_term, bare_nan, here, nan());
                assert(worth(w, held, here, shown(one(cell(here.row, column@)), none_is_nan)));
                lemma_chosen_worth(
                    w,
                    chosen,
                    said,
                    held,
                    here,
                    counted_above(count),
                    nan(),
                    shown(one(cell(here.row, column@)), none_is_nan),
                    v,
                );
                lemma_dressed_worth(w, r, chosen, here, v);
            }
        }
        Some(r)
    }

    /// Whether a count of rows is not 0.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope|
                #![trigger true_when(w, r, here, counted_above(one(cell(here.row, column@))))]
                one(cell(here.row, column@)) is Int && one(cell(here.row, column@))->Int_0 >= 0
                    ==> true_when(w, r, here, counted_above(one(cell(here.row, column@)))),
    )]
    fn some(&self, column: &str, of: &hunt::Agg) -> Predicate {
        let number = Constant::Int(0);
        let constant = Term::constant(number);
        proof_decl! { let ghost nothing = constant; }
        let zero = self.term_at(constant, of.at);
        let field = Term::field(column, None);
        proof_decl! { let ghost named = field.formal(); }
        let count = self.term_at(field, of.at);
        proof_decl! { let ghost (read, naught) = (count, zero); }
        let values = vec![zero];
        proof! { assert(values@ =~= seq![naught]); }
        let some = Predicate::test(count, Op::Gt, values, Truth::False);
        proof_decl! { let ghost bare = some.formal(); }
        let r = self.pred_at(some, of.at);
        proof! {
            lemma_field_read(read, named, column@);
            assert forall|w: World, here: Scope|
                #![trigger true_when(w, r, here, counted_above(one(cell(here.row, column@))))]
                one(cell(here.row, column@)) is Int && one(cell(here.row, column@))->Int_0 >= 0
            implies true_when(w, r, here, counted_above(one(cell(here.row, column@)))) by {
                let v = one(cell(here.row, column@));
                let n = v->Int_0 as nat;
                assert(v == Value::Int(n as int));
                assert(worth(w, read, here, v));
                assert forall|x: means::Term| #[trigger] says_term(naught.formal(), x) implies (
                x matches means::Term::Const(c) && constant_says(number.says(), c)) by {
                    lemma_dressed_term(naught.formal(), nothing.formal(), x);
                }
                lemma_constant_worth(w, number, naught, here);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    here,
                    counted_above(v),
                ) by {
                    lemma_dressed(r.formal(), bare, p);
                    lemma_usual(
                        bare,
                        read.formal(),
                        Op::Gt,
                        each(seq![naught]),
                        Truth::False.formal(),
                        p,
                    );
                    Truth::False.lemma_reads();
                    let test = p->Test_0;
                    assert(says_term(naught.formal(), test.values[0])) by {
                        assert(each(seq![naught])->List_0[0] == naught.formal());
                    }
                    assert(made_so(p, read, Op::Gt, seq![naught], usual_how()));
                    lemma_made_so_tells(
                        w,
                        p,
                        read,
                        Op::Gt,
                        seq![naught],
                        usual_how(),
                        here,
                        v,
                        seq![Value::Int(0)],
                    );
                    lemma_above_zero(w, usual_how(), n);
                }
            }
        }
        r
    }

    /// `array_agg` and `array_agg_distinct`, with the most values they give.
    #[verus_spec(r =>
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            conditions_are(*old(self), found@, conditions@, of.when@),
            of.gives == (if distinct { Gives::Set(*x, most) } else { Gives::List(*x, most) }),
        ensures
            goes_on(*final(self), *old(self)),
            pushes(*final(self), found@, knows(*known), *of, n as nat, Seq::empty(), old(aggs)@,
                final(aggs)@, r),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn listed(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        distinct: bool,
        most: Option<u32>,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        proof_decl! {
            let ghost read = conditions@;
            let ghost before = aggs@;
        }
        let value = self.computed(x, found);
        proof_decl! {
            let ghost made = *self;
            let ghost given = value;
        }
        let gives = if distinct {
            Agg::Set(value)
        } else {
            Agg::List(value)
        };
        let mut agg = over(&of.column, gives, conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        if let Some(most) = most {
            agg = agg.with("max", most);
        }
        proof_decl! { let ghost whole = agg.formal(); }
        self.push(aggs, agg, of);
        proof! {
            lemma_pushes_listed(*self, found@, knows(*known), *of, n as nat, *x, distinct, most,
                given, read, drawn, whole, before, aggs@);
        }
        None
    }

    /// `min_by` and `max_by`: the value of the row with the `least` or the greatest of another.
    #[verus_spec(r =>
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            conditions_are(*old(self), found@, conditions@, of.when@),
            of.gives == (if least { Gives::MinBy(*x, *y) } else { Gives::MaxBy(*x, *y) }),
        ensures
            goes_on(*final(self), *old(self)),
            final(values)@.len() >= old(values)@.len(),
            final(values)@.take(old(values)@.len() as int) == old(values)@,
            pushes(*final(self), found@, knows(*known), *of, n as nat,
                final(values)@.skip(old(values)@.len() as int), old(aggs)@, final(aggs)@, r),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn beside_extreme(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        y: &Part,
        least: bool,
        n: usize,
        known: &Known,
        mut conditions: Vec<Predicate>,
        found: &[Term],
        values: &mut Vec<(String, Term)>,
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        let at = of.at;
        proof_decl! { let ghost (read, before, had) = (conditions@, aggs@, values@); }
        let value = self.kept(x, found);
        proof_decl! { let ghost given = value; }
        let by = self.kept(y, found);
        proof_decl! { let ghost second = by; }
        // "Rows where x or y are null are ignored": an empty list is no null.
        let has_value = self.there(value.again(), at);
        let has_by = self.there(by.again(), at);
        proof_decl! { let ghost (first, then) = (has_value, has_by); }
        conditions.push(has_value);
        conditions.push(has_by);
        let dir = if least { Dir::Asc } else { Dir::Desc };
        // The order of an aggregate is asked where an element of a list is at hand, which the
        // query did not write.
        let by = self.aside(by, n, at, values);
        proof_decl! {
            let ghost placed = by;
            let ghost set = values@.skip(had.len() as int);
        }
        proof! {
            assert(set =~= seq![(values@.last().0, second)]);
            assert(values@.take(had.len() as int) =~= had);
        }
        let keys = vec![(by, dir)];
        proof! { assert(keys@ =~= seq![(placed, dir)]); }
        let order = self.order_of(keys);
        proof_decl! { let ghost way = order; }
        let made = Agg::First(value, Choice::of(order));
        proof_decl! { let ghost gives = made; }
        let agg = over(&of.column, made, conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        self.push(aggs, agg, of);
        proof! {
            lemma_draft_kept(aggs@.last().formal(), drawn, of.column@, gives,
                read.push(first).push(then));
            lemma_pushes_by(*self, found@, knows(*known), *of, n as nat, *x, *y, least, given,
                second, placed, set, way, gives, read, first, then, before, aggs@);
        }
        None
    }

    /// Whether there is a value, an empty list being one.
    #[verus_spec(r => ensures says_there(r, of))]
    fn there(&self, of: Term, at: ByteSpan) -> Predicate {
        let made = there_if_empty(of);
        proof_decl! { let ghost bare = made.formal(); }
        let r = self.pred_at(made, at);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies (
                p matches means::Predicate::Present(x, empty) && says_term(of.formal(), x)
                    && empty == means::Choice::Set(true)) by {
                lemma_dressed(r.formal(), bare, p);
            }
        }
        r
    }

    /// `any_true` and `all_true`: a count of the rows that `meets`, which is not 0,
    /// or, for `all`, is 0.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            conditions_are(*old(self), found@, conditions@, of.when@),
            of.gives == (if all { Gives::AllTrue(*x) } else { Gives::AnyTrue(*x) }),
        ensures
            goes_on(*final(self), *old(self)),
            pushes(*final(self), found@, knows(*known), *of, n as nat, Seq::empty(), old(aggs)@,
                final(aggs)@, r),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn counted(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        all: bool,
        n: usize,
        known: &Known,
        mut conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        let at = of.at;
        proof_decl! {
            let ghost read = conditions@;
            let ghost before = aggs@;
        }
        let mut meets = self.condition(x, false, found);
        if all {
            proof_decl! { let ghost base = meets; }
            let settled = Predicate::settle(meets);
            proof_decl! { let ghost unplaced = settled; }
            let settled = self.pred_at(settled, at);
            proof_decl! { let ghost placed = settled; }
            let negated = Predicate::not(settled);
            proof_decl! { let ghost bare = negated; }
            meets = self.pred_at(negated, at);
            proof! { lemma_unmet(*self, found@, *x, base, unplaced, placed, bare, meets); }
        }
        proof! {
            if !all {
                lemma_met(*self, found@, *x, meets);
            }
        }
        proof_decl! { let ghost first = meets; }
        let column = numbered("$met", n);
        conditions.insert(0, meets);
        let agg = over(&column, Agg::Rows, conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        self.push(aggs, agg, of);
        let nought = Term::constant(Constant::Int(0));
        proof_decl! { let ghost constant = nought; }
        let zero = self.term_at(nought, at);
        let field = Term::field(&column, None);
        proof_decl! { let ghost named = field; }
        let count = self.term_at(field, at);
        let op = if all { Op::Eq(None) } else { Op::Gt };
        proof_decl! {
            let ghost tested = count;
            let ghost against = zero;
            let ghost by = op;
        }
        let values = vec![zero];
        proof! {
            assert(values@.len() == 1 && values@[0] == against);
            assert(crate::made::each(values@)->List_0 =~= seq![against.formal()]);
        }
        let test = Predicate::test(count, op, values, Truth::False);
        proof_decl! { let ghost unplaced = test; }
        let test = self.pred_at(test, at);
        proof_decl! { let ghost placed = test; }
        let made = Term::bool(test);
        proof_decl! { let ghost said = made; }
        let made = self.term_at(made, at);
        proof! {
            lemma_pushes_counted(*self, found@, knows(*known), *of, n as nat, *x, all, first, read,
                column@, drawn, named, tested, constant, against, by, unplaced, placed, said, made,
                before, aggs@);
        }
        Some(made)
    }

    /// `estimate_distinct`: the different values, a null being one of them.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            conditions_are(*old(self), found@, conditions@, of.when@),
            of.gives == Gives::Distinct(*x),
            reads_written(*x),
        ensures
            goes_on(*final(self), *old(self)),
            final(values)@.len() >= old(values)@.len(),
            final(values)@.take(old(values)@.len() as int) == old(values)@,
            pushes(*final(self), found@, knows(*known), *of, n as nat,
                final(values)@.skip(old(values)@.len() as int), old(aggs)@, final(aggs)@, r),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn distinct(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        values: &mut Vec<(String, Term)>,
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        let at = of.at;
        proof_decl! { let ghost (read, before, had) = (conditions@, aggs@, values@); }
        let value = self.computed(x, found);
        proof_decl! { let ghost whole_value = value; }
        // A list of one null is a null, which a read of a column says and a value of a call does not.
        let reads = matches!(x.says, Says::Field(_) | Says::Column(..))
            && !matches!(kind_of(x), Some(Kind::Time));
        let value = if reads {
            value
        } else {
            self.aside(value, n, at, values)
        };
        proof_decl! {
            let ghost given = value;
            let ghost set = values@.skip(had.len() as int);
        }
        proof! {
            assert(values@.take(had.len() as int) =~= had);
            if reads {
                assert(set =~= Seq::empty());
            } else {
                assert(set =~= seq![(values@.last().0, whole_value)]);
            }
            lemma_settles(*self, found@, set, whole_value, given, *x, n as nat);
            assert(tells_part(names_of(*self), hunting(*self), found@, whole_value, *x, true));
            lemma_set_once(names_of(*self), hunting(*self), found@, n as nat, set, whole_value, *x,
                true);
        }
        let column = numbered("$distinct", n);
        let absent = numbered("$null", n);
        let same = value.again();
        proof_decl! { let ghost twice = same; }
        let none = self.without(same, at);
        proof_decl! { let ghost nothing = none; }
        let mut without: Vec<Predicate> = Vec::with_capacity(conditions.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= conditions@.len(),
                conditions@ == read,
                without@.len() == i,
                forall|c: int|
                    0 <= c < i ==> (#[trigger] without@[c]).formal() == conditions@[c].formal(),
            decreases conditions@.len() - i,
        ))]
        while i < conditions.len() {
            without.push(conditions[i].again());
            i += 1;
        }
        proof_decl! { let ghost again = without@; }
        without.push(none);
        let distinct = over(&column, Agg::Distinct(value), conditions);
        proof_decl! { let ghost bare = distinct.formal(); }
        let distinct = distinct.estimate(Some((
            "typical",
            Json {
                at: 0,
                kind: Is::Real(TYPICAL),
            },
        )));
        proof_decl! { let ghost whole = distinct.formal(); }
        self.push(aggs, distinct, of);
        proof_decl! { let ghost first = aggs@; }
        let counts = over(&absent, Agg::Rows, without);
        proof_decl! { let ghost counting = counts.formal(); }
        self.push(aggs, counts, of);
        let r = self.one_more(&column, &absent, of);
        proof! {
            lemma_estimated(bare, get(whole, "estimate"@)->0, whole, first.last().formal(), column@,
                Agg::Distinct(given), read);
            lemma_draft_kept(aggs@.last().formal(), counting, absent@, Agg::Rows,
                again.push(nothing));
            assert(conditions_are(*self, found@, again, of.when@)) by {
                assert forall|c: int| 0 <= c < of.when@.len() implies meets(*self, found@,
                    #[trigger] again[c], of.when@[c], false) by {
                    assert(meets(*self, found@, read[c], of.when@[c], false));
                    assert(again[c].formal() == read[c].formal());
                    lemma_meets_again(*self, found@, read[c], again[c], of.when@[c]);
                }
            }
            assert(says_nothing(nothing, given)) by {
                assert forall|w: World, here: Scope, v: Means|
                    #![trigger worth(w, given, here, v), true_when(w, nothing, here, v is Missing)]
                    worth(w, given, here, v) implies true_when(w, nothing, here, v is Missing) by {
                    assert(worth(w, twice, here, v));
                }
            }
            lemma_pushes_distinct(*self, found@, knows(*known), *of, n as nat, *x, given, set,
                read, again, nothing, before, first, aggs@, r);
        }
        Some(r)
    }

    /// Whether there is no value, an empty list being one.
    #[verus_spec(r => ensures says_nothing(r, of))]
    fn without(&self, of: Term, at: ByteSpan) -> Predicate {
        let there = there_if_empty(of);
        proof_decl! { let ghost bare = there; }
        let placed = self.pred_at(there, at);
        proof_decl! { let ghost inner = placed; }
        let settled = Predicate::settle(placed);
        proof_decl! { let ghost settles = settled; }
        let set = self.pred_at(settled, at);
        proof_decl! { let ghost within = set; }
        let turned = Predicate::not(set);
        proof_decl! { let ghost not = turned; }
        let r = self.pred_at(turned, at);
        proof! { lemma_says_nothing(of, bare, inner, settles, within, not, r); }
        r
    }

    /// How many different values a column counts, and one more where another counts a null.
    #[verus_spec(r => ensures adds_null(r, column@, absent@))]
    fn one_more(&self, column: &str, absent: &str, of: &hunt::Agg) -> Term {
        let at = of.at;
        let some = self.some(absent, of);
        proof_decl! { let ghost (naught, unit) = (Constant::Int(0), Constant::Int(1)); }
        let constant = Term::constant(Constant::Int(0));
        proof_decl! { let ghost bare_zero = constant; }
        let zero = self.term_at(constant, at);
        let constant = Term::constant(Constant::Int(1));
        proof_decl! { let ghost bare_one = constant; }
        let first = self.term_at(constant, at);
        proof_decl! { let ghost (nulls, none, single) = (some, zero, first); }
        let cases = vec![(some, first)];
        proof_decl! { let ghost said = cases@; }
        let choice = Term::choose(cases, Some(zero));
        proof_decl! { let ghost chosen = choice; }
        let null = self.term_at(choice, at);
        let field = Term::field(column, None);
        proof_decl! { let ghost named = field.formal(); }
        let values = self.term_at(field, at);
        proof_decl! { let ghost (count, beside) = (values, null); }
        let args = vec![values, null];
        proof_decl! { let ghost both = args@; }
        let sum = Term::call("add", args);
        proof_decl! { let ghost made = sum; }
        let r = self.term_at(sum, at);
        proof! {
            lemma_field_read(count, named, column@);
            assert forall|x: means::Term| #[trigger] says_term(none.formal(), x) implies (
                x matches means::Term::Const(c) && constant_says(naught.says(), c)) by {
                lemma_dressed_term(none.formal(), bare_zero.formal(), x);
            }
            assert forall|x: means::Term| #[trigger] says_term(single.formal(), x) implies (
                x matches means::Term::Const(c) && constant_says(unit.says(), c)) by {
                lemma_dressed_term(single.formal(), bare_one.formal(), x);
            }
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && terms_say(each(both), xs)
                    && g == means::Function::Add) by {
                lemma_add_named(each(both), x->Call_0);
            }
            assert forall|w: World, here: Scope|
                #![trigger worth(w, r, here, one_more(w, one(cell(here.row, column@)),
                    one(cell(here.row, absent@))))]
                one(cell(here.row, absent@)) is Int && one(cell(here.row, absent@))->Int_0 >= 0
            implies worth(w, r, here, one_more(w, one(cell(here.row, column@)),
                one(cell(here.row, absent@)))) by {
                let (v, c) = (one(cell(here.row, column@)), one(cell(here.row, absent@)));
                let above = counted_above(c);
                let more = Means::Int(if above { 1 } else { 0 });
                assert(true_when(w, nulls, here, counted_above(one(cell(here.row, absent@)))));
                lemma_constant_worth(w, naught, none, here);
                lemma_constant_worth(w, unit, single, here);
                lemma_chosen_worth(w, chosen, said, none, here, above, Means::Int(1),
                    Means::Int(0), more);
                lemma_dressed_worth(w, beside, chosen, here, more);
                assert(worth(w, count, here, v));
                let values = seq![v, more];
                assert forall|i: int| 0 <= i < both.len() implies worth(w, #[trigger] both[i], here,
                    values[i]) by {
                    assert(i == 0 || i == 1);
                }
                lemma_core(w.env, means::Function::Add, means::Function::Add, values);
                lemma_called_worth(w, r, made, both, means::Function::Add, here, values,
                    one_more(w, v, c));
            }
        }
        r
    }

    /// `first` and `last` in the order of a `sort` before, `newest` and `oldest`
    /// by the events' time.
    #[verus_spec(r =>
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            conditions_are(*old(self), found@, conditions@, of.when@),
            match of.gives {
                Gives::First(y) => name@ == "first"@ && y == *x,
                Gives::Last(y) => name@ == "last"@ && y == *x,
                Gives::Oldest(y) => name@ == "oldest"@ && y == *x,
                Gives::Newest(y) => name@ == "newest"@ && y == *x,
                _ => false,
            },
        ensures
            goes_on(*final(self), *old(self)),
            pushes(*final(self), found@, knows(*known), *of, n as nat, Seq::empty(), old(aggs)@,
                final(aggs)@, r),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    fn ends(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        name: &str,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        proof! {
            reveal_strlit("first");
            reveal_strlit("last");
            reveal_strlit("oldest");
            reveal_strlit("newest");
            assert("first"@.len() == 5 && "last"@.len() == 4);
            assert("oldest"@.len() == 6 && "newest"@.len() == 6);
            assert("oldest"@[0] == 'o' && "newest"@[0] == 'n');
        }
        let first = name == "first";
        if !first && name != "last" {
            return self.timed_end(of, x, name == "oldest", n, known, conditions, found, aggs);
        }
        let none = matches!(&known.keys, Keys::Columns(keys) if keys.is_empty());
        if none || !known.sorted {
            let made = self.unordered_end(of, name);
            proof! {
                if none {
                    let keys = knows(*known).keys->By_0;
                    assert(keys =~= Seq::empty());
                }
                assert(aggs@.take(aggs@.len() as int) =~= aggs@);
                assert(pushes(*self, found@, knows(*known), *of, n as nat, Seq::empty(), aggs@,
                    aggs@, Some(made)));
            }
            return Some(made);
        }
        let order = self.order(known, of.at);
        proof! {
            assert(knows(*known).keys is By && knows(*known).keys->By_0.len() > 0);
        }
        self.ordered_end(of, x, first, order, n, known, conditions, found, aggs);
        None
    }

    /// `first` or `last` where no `sort` before sets an order: a box.
    #[verus_spec(r =>
        requires
            of.gives is First || of.gives is Last,
        ensures
            forall|terms: Seq<Term>, k: Knows, n: nat, before: Seq<Aggregate>|
                (!k.sorted || k.keys == Ordering::By(Seq::empty())) ==> #[trigger] pushes(
                    *self, terms, k, *of, n, Seq::empty(), before, before, Some(r)),
    )]
    fn unordered_end(&self, of: &hunt::Agg, name: &str) -> Term {
        let r = self.box_term(name, Why::Closed, of.at);
        proof! {
            assert forall|terms: Seq<Term>, k: Knows, n: nat, before: Seq<Aggregate>|
                (!k.sorted || k.keys == Ordering::By(Seq::empty())) implies #[trigger] pushes(
                    *self, terms, k, *of, n, Seq::empty(), before, before, Some(r)) by {
                assert(before.take(before.len() as int) =~= before);
                assert(before.skip(before.len() as int) =~= Seq::empty());
                lemma_drafted_box(names_of(*self), hunting(*self), terms, k, *of, n, r);
            }
        }
        r
    }

    /// `first` or `last` in the order of the table.
    #[verus_spec(
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            conditions_are(*old(self), found@, conditions@, of.when@),
            of.gives == (if first { Gives::First(*x) } else { Gives::Last(*x) }),
            knows(*known).sorted,
            knows(*known).keys matches Ordering::By(keys) && keys.len() > 0,
            orders(order, names_of(*old(self)), hunting(*old(self)), knows(*known)),
        ensures
            goes_on(*final(self), *old(self)),
            pushes(*final(self), found@, knows(*known), *of, n as nat, Seq::empty(), old(aggs)@,
                final(aggs)@, None),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn ordered_end(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        first: bool,
        order: Order,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) {
        proof_decl! {
            let ghost read = conditions@;
            let ghost before = aggs@;
            let ghost by = order;
        }
        let value = self.kept(x, found);
        proof_decl! { let ghost taken = value; }
        let made = self.end(value, order, first);
        proof_decl! { let ghost gives = made; }
        // No page says whether a null is a first or last value.
        let why = self.session.unknown("null-as-end");
        let agg = over(&of.column, made, conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        let agg = agg.with("skip_missing", Choice::open(&why, true, false));
        proof_decl! { let ghost whole = agg.formal(); }
        self.push(aggs, agg, of);
        proof! {
            lemma_stands_by(*self, by, knows(*known));
            lemma_ends_allowed(knows(*known), *of);
            lemma_pushes_end(*self, found@, knows(*known), *of, n as nat, *x, !first, false, taken,
                by, gives, by.formal(), read, why, drawn, whole, before, aggs@);
        }
    }

    /// `oldest` and `newest`, by the events' time.
    #[verus_spec(r =>
        requires
            agg_read(*of),
            neat(knows(*known)),
            is_plain(of.column@) || starts(of.column@, "$agg"@),
            conditions_are(*old(self), found@, conditions@, of.when@),
            of.gives == (if oldest { Gives::Oldest(*x) } else { Gives::Newest(*x) }),
        ensures
            goes_on(*final(self), *old(self)),
            pushes(*final(self), found@, knows(*known), *of, n as nat, Seq::empty(), old(aggs)@,
                final(aggs)@, r),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: only the contract reads some of them"
        )
    )]
    fn timed_end(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        oldest: bool,
        n: usize,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        let at = of.at;
        proof_decl! { let ghost (read, before) = (conditions@, aggs@); }
        // They read the events' time, which a table no longer has, nor one that
        // `columns` made.
        if known.capped || known.fresh {
            let name = if oldest { "oldest" } else { "newest" };
            let made = self.box_term(name, Why::Closed, at);
            proof! {
                lemma_drafted_box(names_of(*self), hunting(*self), found@, knows(*known), *of,
                    n as nat, made);
                assert(aggs@.take(aggs@.len() as int) =~= aggs@);
                assert(aggs@.skip(aggs@.len() as int) =~= Seq::empty());
            }
            return Some(made);
        }
        let field = Term::field("$time", None);
        proof_decl! { let ghost named = field.formal(); }
        let time = self.term_at(field, at);
        proof_decl! { let ghost clock = time; }
        let keys = vec![(time, Dir::Asc)];
        proof! {
            lemma_field_read(clock, named, "$time"@);
            assert(keys@ =~= seq![(clock, Dir::Asc)]);
        }
        let order = self.order_of(keys);
        proof_decl! { let ghost by = order; }
        proof! { lemma_stands_in_time(*self, by, clock, knows(*known)); }
        proof_decl! { let ghost (names, hunt) = (names_of(*self), hunting(*self)); }
        let value = self.kept(x, found);
        proof_decl! { let ghost taken = value; }
        let made = self.end(value, order, oldest);
        proof_decl! { let ghost gives = made; }
        // No page says whether a null is a first or last value.
        let why = self.session.unknown("null-as-end");
        let agg = over(&of.column, made, conditions);
        proof_decl! { let ghost drawn = agg.formal(); }
        let agg = agg.with("skip_missing", Choice::open(&why, true, false));
        proof_decl! { let ghost whole = agg.formal(); }
        self.push(aggs, agg, of);
        proof! {
            assert(names_of(*self) == names && hunting(*self) == hunt);
            assert(stands_by(*self, by, knows(*known), true));
            lemma_ends_allowed(knows(*known), *of);
            lemma_pushes_end(*self, found@, knows(*known), *of, n as nat, *x, !oldest, true, taken,
                by, gives, by.formal(), read, why, drawn, whole, before, aggs@);
        }
        None
    }

    /// The aggregate of one end of an order.
    #[verus_spec(r =>
        ensures
            if first {
                r matches Agg::First(v, c) && v == value && c.formal() == order.formal()
            } else {
                r matches Agg::Last(v, c) && v == value && c.formal() == order.formal()
            },
    )]
    fn end(&self, value: Term, order: Order, first: bool) -> Agg {
        if first {
            Agg::First(value, Choice::of(order))
        } else {
            Agg::Last(value, Choice::of(order))
        }
    }
}
