//! `join()` by one field, inner, without `include` and without limits of its own: each event
//! that has a row of the subquery with its key, once.
//!
//! "Joins two LogScale searches"; `key` "Defaults to the value of the field parameter";
//! `max` is 1 and `limit` is 100000 unless given, and `mode` is `inner` (functions-join).
//! The subquery reads the events of the query's own search, and is a pipeline that the pages
//! read, one call deeper. Where the events of the query are in an order of their own (after
//! `sort()`), and every other form of `join()`, the call is left to `join_entry`.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::super::super::steps::written::{each_once, given, names_written, text_written};
use super::super::super::{DEPTH, Flow, Lowerer};
use super::tables::in_braces;
use crate::form::{From, Keys, Limit, Order, Plan, Term};
use crate::placed;
use crate::words::{JoinKind, MissingKey};

#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{first_layout, lemma_behind_closed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins::{inner_stage, key_says, lemma_inner_join, nodes_of_right};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_projects, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Stage, all_alike, behind};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Shape, flows, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, args_of, argument, field};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::composed;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::is_box;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::chain::{
    one_after_another, reads_chain, searched, step_means,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{names_given, of_parameters, once_each, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    braced, inner, join_means, join_says, joined, own_window, piped, stage_tried,
};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::lemma_behind_then;
#[cfg(verus_keep_ghost)]
use super::tables::{lemma_read_inside, lemma_told_more};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, each_equal, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Names;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, has_all};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Pipeline;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};

verus! {

/// "`limit`: 100000" (functions-join).
const LIMIT: u32 = 100_000;

/// Stages one after another are what may be behind them composed.
proof fn lemma_behind_all(may: May, said: Seq<Stage>)
    requires
        said.len() > 0,
    ensures
        one_after_another(may, said) == behind(may, composed(said)),
    decreases said.len(),
{
    reveal_with_fuel(one_after_another, 2);
    if said.len() == 1 {
        assert(said.drop_last() =~= Seq::<Stage>::empty());
    } else {
        lemma_behind_all(may, said.drop_last());
        lemma_behind_then(may, composed(said.drop_last()), said.last());
    }
}

/// What a subquery's rows may be is what its stages give of the events of the search.
proof fn lemma_of_subquery(may: May, said: Seq<Stage>, g: Ground, read: Events)
    requires
        one_after_another(may, said)(g, read),
    ensures
        exists|source: Events, result: Events|
            #![trigger piped(said)(g, source, result)]
            may(g, source) && piped(said)(g, source, result) && all_alike(result, read),
{
    assert(all_alike(read, read));
    if said.len() == 0 {
        assert(piped(said)(g, read, read));
    } else {
        lemma_behind_all(may, said);
        let (source, result) = choose|source: Events, result: Events|
            #![trigger composed(said)(g, source, result)]
            may(g, source) && composed(said)(g, source, result) && all_alike(result, read);
        assert(piped(said)(g, source, result));
    }
}

/// What a plan at its place is read as, the node it was written as is read as.
spec fn as_said(j: formal::Json, node: formal::Json) -> bool {
    forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_plan(node, p)
}

/// The node for the pairs of two plans whose rows hold one key.
spec fn join_of(
    j: formal::Json,
    left: formal::Json,
    right: formal::Json,
    main_key: Term,
    other: Term,
) -> bool {
    exists|node: formal::Json|
        #![trigger as_said(j, node)]
        as_said(j, node) && is_node(
            node,
            "join"@,
            seq![
                ("kind"@, JoinKind::Inner.formal()),
                ("left"@, left),
                ("right"@, right),
                ("on"@, each_equal(seq![(main_key, other)])),
                ("missing_key"@, MissingKey::Drop.formal()),
            ],
        )
}

/// The node for the first rows of a plan.
spec fn first_of(j: formal::Json, from: formal::Json) -> bool {
    exists|node: formal::Json, order: Order|
        #![trigger as_said(j, node), order.0@]
        order.0@.len() == 0 && as_said(j, node) && is_node(
            node,
            "keep"@,
            seq![
                ("input"@, from),
                ("n"@, by_whom(100000u32.formal(), From::Default)),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        )
}

/// The node for one row of each value of a term.
spec fn one_of(j: formal::Json, from: formal::Json, held: Term) -> bool {
    exists|node: formal::Json, order: Order|
        #![trigger as_said(j, node), order.0@]
        order.0@.len() == 0 && as_said(j, node) && is_node(
            node,
            "keep"@,
            seq![
                ("input"@, from),
                ("n"@, by_whom(1u32.formal(), From::Default)),
                ("per"@, each(seq![held])),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, order.formal()),
            ],
        )
}

/// Two orders by nothing are written alike.
proof fn lemma_no_order(a: Order, b: Order)
    requires
        a.0@.len() == 0,
        b.0@.len() == 0,
    ensures
        a.formal() == b.formal(),
{
    assert(a.0@ =~= b.0@);
}

/// Those three nodes are the right side of a join.
proof fn lemma_right_made(
    j_sub: formal::Json,
    j_first: formal::Json,
    set_node: formal::Json,
    j_set: formal::Json,
    j_one: formal::Json,
    names: Names,
    sub_shape: Shape,
    by: Text,
    of: Seq<(String, Term)>,
    kept_names: Seq<String>,
    held: Term,
)
    requires
        first_of(j_first, j_sub),
        of.len() == 1,
        of[0].0@ == "$k0"@,
        kept_names.len() == 0,
        is_node(
            set_node,
            "map"@,
            seq![("input"@, j_first), ("set"@, each_pair(of)), ("keep"@, each(kept_names))],
        ),
        as_said(j_set, set_node),
        one_of(j_one, j_set, held),
        forall|x: means::Term| #[trigger]
            says_term(held.formal(), x) ==> x == means::Term::Field("$k0"@, None),
        worth_there(names, sub_shape.query, sub_shape.cols, of[0].1, key_says(by)),
    ensures
        right_made(j_sub, j_one, names, sub_shape, by),
{
    let (b_first, first_order) = choose|node: formal::Json, order: Order|
        #![trigger as_said(j_first, node), order.0@]
        order.0@.len() == 0 && as_said(j_first, node) && is_node(
            node,
            "keep"@,
            seq![
                ("input"@, j_sub),
                ("n"@, by_whom(100000u32.formal(), From::Default)),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        );
    let (b_one, order) = choose|node: formal::Json, order: Order|
        #![trigger as_said(j_one, node), order.0@]
        order.0@.len() == 0 && as_said(j_one, node) && is_node(
            node,
            "keep"@,
            seq![
                ("input"@, j_set),
                ("n"@, by_whom(1u32.formal(), From::Default)),
                ("per"@, each(seq![held])),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, order.formal()),
            ],
        );
    lemma_no_order(first_order, order);
    assert forall|p: means::Plan| #[trigger] says_plan(j_set, p) implies says_map(
        p,
        j_first,
        of,
        Some(Seq::<Text>::empty()),
        Seq::empty(),
    ) by {
        lemma_projects(set_node, j_first, of, kept_names, p);
        assert(kept_names.map_values(|n: String| n@) =~= Seq::<Text>::empty());
    }
    assert(nodes_of_right(b_first, j_first, j_sub, j_set, b_one, j_one, of, held, order));
}

/// The three nodes over the subquery's plan that give one row of each of its keys.
spec fn right_made(
    j_sub: formal::Json,
    j_one: formal::Json,
    names: Names,
    sub_shape: Shape,
    by: Text,
) -> bool {
    exists|
        b_first: formal::Json,
        j_first: formal::Json,
        j_set: formal::Json,
        b_one: formal::Json,
        of: Seq<(String, Term)>,
        held: Term,
        order: Order,
    |
        #![trigger nodes_of_right(b_first, j_first, j_sub, j_set, b_one, j_one, of, held, order)]
        nodes_of_right(b_first, j_first, j_sub, j_set, b_one, j_one, of, held, order)
            && worth_there(names, sub_shape.query, sub_shape.cols, of[0].1, key_says(by))
}

proof fn lemma_right_nodes(
    j_sub: formal::Json,
    j_one: formal::Json,
    names: Names,
    sub_shape: Shape,
    by: Text,
) -> (r: (formal::Json, formal::Json, formal::Json, formal::Json, Seq<(String, Term)>, Term, Order))
    requires
        right_made(j_sub, j_one, names, sub_shape, by),
    ensures
        nodes_of_right(r.0, r.1, j_sub, r.2, r.3, j_one, r.4, r.5, r.6),
        worth_there(names, sub_shape.query, sub_shape.cols, r.4[0].1, key_says(by)),
{
    let (b_first, j_first, j_set, b_one, of, held, order) = choose|
        b_first: formal::Json,
        j_first: formal::Json,
        j_set: formal::Json,
        b_one: formal::Json,
        of: Seq<(String, Term)>,
        held: Term,
        order: Order,
    |
        #![trigger nodes_of_right(b_first, j_first, j_sub, j_set, b_one, j_one, of, held, order)]
        nodes_of_right(b_first, j_first, j_sub, j_set, b_one, j_one, of, held, order)
            && worth_there(names, sub_shape.query, sub_shape.cols, of[0].1, key_says(by));
    (b_first, j_first, j_set, b_one, of, held, order)
}

/// The nodes of a `join()` of this module's form give what the pages say of the call.
#[verifier::spinoff_prover]
proof fn lemma_join_step(
    j: formal::Json,
    j_main: formal::Json,
    j_sub: formal::Json,
    j_one: formal::Json,
    names: Names,
    start: Flow,
    sub_shape: Shape,
    sub_may: May,
    said: Seq<Stage>,
    query: Text,
    field_: Text,
    by: Text,
    main_key: Term,
    other: Term,
)
    requires
        flows(j_main, names, start.shape(query), start.may()),
        flows(j_sub, names, sub_shape, sub_may),
        start.cols.sorted@.len() == 0,
        field_.len() > 0,
        by.len() > 0,
        sub_may == one_after_another(searched(query, first_layout()), said),
        right_made(j_sub, j_one, names, sub_shape, by),
        forall|x: means::Term| #[trigger]
            says_term(other.formal(), x) ==> x == means::Term::Field("$k0"@, None),
        worth_there(names, query, start.cols.layout(), main_key, key_says(field_)),
        join_of(j, j_main, j_one, main_key, other),
    ensures
        flows(
            j,
            names,
            start.shape(query),
            behind(start.may(), inner_stage(query, piped(said), field_, by)),
        ),
{
    hide(flows);
    hide(joined);
    hide(searched);
    hide(one_after_another);
    hide(is_node);
    hide(worth_there);
    hide(nodes_of_right);
    let (b_first, j_first, j_set, b_one, of, first_held, order) = lemma_right_nodes(
        j_sub,
        j_one,
        names,
        sub_shape,
        by,
    );
    let shape = start.shape(query);
    let under = piped(said);
    let stage = inner_stage(query, under, field_, by);
    assert(shape.query == query && shape.cols == start.cols.layout());
    assert forall|g: Ground, a: Record, b: Record| #[trigger] (shape.by)(g, a, b) by {
        assert(start.cols.kept().1 =~= Seq::empty());
    }
    assert forall|g: Ground, a: Record, b: Record|
        #![trigger (shape.also)(g, a), (shape.also)(g, b)]
        (shape.also)(g, a) && (forall|c: Text|
            c != "$k0"@ ==> value_at(b, c) == #[trigger] value_at(a, c)) implies (shape.also)(
        g,
        b,
    ) by {
        let present = start.cols.kept().0;
        assert(all_there(present, a));
        assert forall|name: Text| #[trigger] present.contains(name) implies !(value_at(
            b,
            column_of(name),
        ) is Missing) by {
            lemma_not_the_key(name);
            assert(value_at(b, column_of(name)) == value_at(a, column_of(name)));
        }
        assert(all_there(present, b));
    }
    assert forall|g: Ground, read: Events| #[trigger] sub_may(g, read) implies exists|
        source: Events,
        result: Events,
    |
        #![trigger under(g, source, result)]
        searched(shape.query, first_layout())(g, source) && under(g, source, result) && all_alike(
            result,
            read,
        ) by {
        lemma_of_subquery(searched(query, first_layout()), said, g, read);
    }
    let b_join = choose|node: formal::Json|
        #![trigger as_said(j, node)]
        as_said(j, node) && is_node(
            node,
            "join"@,
            seq![
                ("kind"@, JoinKind::Inner.formal()),
                ("left"@, j_main),
                ("right"@, j_one),
                ("on"@, each_equal(seq![(main_key, other)])),
                ("missing_key"@, MissingKey::Drop.formal()),
            ],
        );
    lemma_inner_join(
        b_join,
        j,
        j_main,
        j_sub,
        b_first,
        j_first,
        j_set,
        b_one,
        j_one,
        names,
        shape,
        start.may(),
        sub_shape,
        sub_may,
        under,
        field_,
        by,
        main_key,
        other,
        of,
        first_held,
        order,
    );
}

/// A field's column is never the one a key is held in.
proof fn lemma_not_the_key(name: Text)
    ensures
        column_of(name) != "$k0"@,
{
    reveal_strlit("$k0");
    reveal_strlit("$");
    if name.len() > 0 && name[0] == '$' {
        assert(column_of(name)[1] == name[0]);
        assert("$k0"@[1] == 'k');
    } else if name.len() > 0 {
        assert(column_of(name)[0] == name[0]);
        assert("$k0"@[0] == '$');
    } else {
        assert(column_of(name).len() != "$k0"@.len());
    }
}

/// The parameters of the calls of this module's form.
spec fn join_parameters() -> Seq<Text> {
    seq!["field"@, "key"@, "query"@, "mode"@]
}

/// Where no argument is of a parameter, it has none.
proof fn lemma_left_out(args: Seq<(Text, Arg)>, name: Text)
    requires
        of_parameters(args, join_parameters()),
        !join_parameters().contains(name),
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert(join_parameters().contains(args[0].0));
        assert forall|i: int| 0 <= i < rest.len() implies join_parameters().contains(
            (#[trigger] rest[i]).0,
        ) by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_left_out(rest, name);
    }
}

/// What the pages say of a `join()` of this module's form.
#[verifier::spinoff_prover]
proof fn lemma_says_join(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    under: Stage,
    pipeline: Pipeline,
    query_arg: Arg,
    field_: Text,
    by: Text,
    after: Layout,
)
    requires
        call.name@ == "join"@,
        !call.stray,
        of_parameters(args_of(call), join_parameters()),
        once_each(args_of(call)),
        names_given(args_of(call), "field"@) == Some(seq![field_]),
        if argument(args_of(call), "key"@) is Some {
            names_given(args_of(call), "key"@) == Some(seq![by])
        } else {
            by == field_
        },
        argument(args_of(call), "mode"@) matches Some(a) ==> spelled(a) == Some("inner"@),
        argument(args_of(call), "query"@) == Some(query_arg),
        braced(query_arg) == Some(pipeline),
        inner(query, first_layout(), pipeline, depth, under),
    ensures
        join_means(query, before, call, depth, inner_stage(query, under, field_, by), after),
{
    let args = args_of(call);
    reveal_strlit("field");
    reveal_strlit("key");
    reveal_strlit("query");
    reveal_strlit("mode");
    reveal_strlit("include");
    reveal_strlit("max");
    reveal_strlit("limit");
    reveal_strlit("start");
    reveal_strlit("end");
    reveal_strlit("repo");
    reveal_strlit("view");
    let four = join_parameters();
    assert(!four.contains("include"@));
    assert(!four.contains("max"@));
    assert(!four.contains("limit"@));
    assert(!four.contains("start"@));
    assert(!four.contains("end"@));
    assert(!four.contains("repo"@));
    assert(!four.contains("view"@));
    lemma_left_out(args, "include"@);
    lemma_left_out(args, "max"@);
    lemma_left_out(args, "limit"@);
    lemma_left_out(args, "start"@);
    lemma_left_out(args, "end"@);
    lemma_left_out(args, "repo"@);
    lemma_left_out(args, "view"@);
    let all = seq![
        "field"@,
        "key"@,
        "include"@,
        "max"@,
        "limit"@,
        "mode"@,
        "query"@,
        "start"@,
        "end"@,
        "repo"@,
        "view"@,
        "live"@,
    ];
    assert forall|k: int| 0 <= k < args.len() implies all.contains((#[trigger] args[k]).0) by {
        assert(four.contains(args[k].0));
        let j = choose|j: int| 0 <= j < four.len() && four[j] == args[k].0;
        assert(all[0] == four[0] && all[1] == four[1] && all[6] == four[2] && all[5] == four[3]);
    }
    assert(of_parameters(args, all));
    assert(own_window(args));
    assert(stage_tried(under));
    reveal_with_fuel(join_means, 2);
    reveal_with_fuel(join_says, 2);
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `join()` of the form of this module. Whether the call is of it; where it is not, the
    /// flow and the plans are as they were.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn join_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, had, start) = (flow.may(), self.plans(), *flow);
            let ghost args = args_of(*call);
        }
        let parameters = ["field", "key", "query", "mode"];
        if call.name.as_str() != "join"
            || call.stray
            || self.depth >= DEPTH / 4
            || !each_once(call, &parameters)
            || !flow.cols.sorted.is_empty()
        {
            return false;
        }
        if given(call, "field").is_none() {
            return false;
        }
        let Some(fields) = names_written(call, "field") else {
            return false;
        };
        let keys = if given(call, "key").is_some() {
            names_written(call, "key")
        } else {
            names_written(call, "field")
        };
        let Some(keys) = keys else {
            return false;
        };
        if fields.len() != 1 || keys.len() != 1 {
            return false;
        }
        if fields[0].as_str().unicode_len() == 0 || keys[0].as_str().unicode_len() == 0 {
            return false;
        }
        if let Some(mode) = given(call, "mode") {
            let Some(mode) = text_written(mode) else {
                return false;
            };
            if mode.as_str() != "inner" {
                return false;
            }
        }
        let Some(query_arg) = given(call, "query") else {
            return false;
        };
        let Some(pipeline) = in_braces(query_arg) else {
            return false;
        };

        let mut sub = self.subquery_flow(pipeline.at);
        self.depth += 1;
        self.pipeline(pipeline, &mut sub);
        self.depth -= 1;
        proof_decl! {
            let ghost said = choose|said: Seq<Stage>| {
                &&& #[trigger] reads_chain(step_means(query, (depth + 1) as nat), first_layout(), pipeline.steps@, said, sub.cols.layout())
                &&& sub.may() == one_after_another(searched(query, first_layout()), said)
            };
            let ghost under = piped(said);
            let ghost now = self.plans();
        }
        proof! {
            lemma_read_inside(query, first_layout(), *pipeline, depth, said, sub.cols.layout());
            lemma_told_more(*flow, query, had, now);
        }
        proof_with! { Ghost(said) }
        self.join_pairs(flow, sub, fields[0].as_str(), keys[0].as_str(), at);
        proof! {
            let (field_, by) = (fields@[0]@, keys@[0]@);
            let stage = inner_stage(query, under, field_, by);
            lemma_behind_closed(was, stage);

            // The stage is what the pages say of the call.
            assert(names_given(args, "field"@) == Some(seq![field_]));
            assert(parameters@.map_values(|one: &str| one@) =~= join_parameters());
            assert(field_ == texts_of(fields@)[0] && by == texts_of(keys@)[0]);
            assert(texts_of(keys@) =~= seq![by]);
            lemma_says_join(query, before, *call, depth, under, *pipeline, *query_arg, field_, by, flow.cols.layout());
        }
        true
    }

    /// The first rows of a subquery, up to "`limit`".
    #[verus_spec(r =>
        ensures
            first_of(r.formal(), of.formal()),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn first_rows(&self, of: Plan, at: ByteSpan) -> Plan {
        proof_decl! { let ghost from = of.formal(); }
        let order = Order(Vec::new());
        proof_decl! { let ghost no_keys = order; }
        let limit = Limit::by(From::Default, LIMIT);
        let first = of.keep(limit, Keys::None, order);
        proof_decl! { let ghost node = first.formal(); }
        let first = placed::plan(&self.s, first, at);
        proof! {
            assert(seq![("input"@, from), ("n"@, by_whom(100000u32.formal(), From::Default)), ("per"@, each(Seq::<Term>::empty()))]
                + Seq::<(Seq<char>, formal::Json)>::empty() + seq![("order"@, no_keys.formal())] =~= seq![
                ("input"@, from),
                ("n"@, by_whom(100000u32.formal(), From::Default)),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, no_keys.formal()),
            ]);
            assert(is_node(node, "keep"@, seq![
                ("input"@, from),
                ("n"@, by_whom(100000u32.formal(), From::Default)),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, no_keys.formal()),
            ]));
            assert(as_said(first.formal(), node));
        }
        first
    }

    /// One row of each value of a column.
    #[verus_spec(r =>
        ensures
            one_of(r.formal(), of.formal(), held),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn one_of_each(&self, of: Plan, held: Term, at: ByteSpan) -> Plan {
        proof_decl! { let ghost (from, held_term) = (of.formal(), held); }
        let per: Vec<Term> = vec![held];
        let order = Order(Vec::new());
        proof_decl! { let ghost no_keys = order; }
        let keys = Keys::by(per, MissingKey::Drop);
        proof! {
            assert(keys.of() =~= seq![held_term]);
            assert(keys.options() =~= seq![("missing_key"@, MissingKey::Drop.formal())]);
        }
        let one = of.keep(Limit::by(From::Default, 1), keys, order);
        proof_decl! { let ghost node = one.formal(); }
        let one = placed::plan(&self.s, one, at);
        proof! {
            assert(seq![("input"@, from), ("n"@, by_whom(1u32.formal(), From::Default)), ("per"@, each(seq![held_term]))]
                + seq![("missing_key"@, MissingKey::Drop.formal())] + seq![("order"@, no_keys.formal())] =~= seq![
                ("input"@, from),
                ("n"@, by_whom(1u32.formal(), From::Default)),
                ("per"@, each(seq![held_term])),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, no_keys.formal()),
            ]);
            assert(is_node(node, "keep"@, seq![
                ("input"@, from),
                ("n"@, by_whom(1u32.formal(), From::Default)),
                ("per"@, each(seq![held_term])),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, no_keys.formal()),
            ]));
            assert(as_said(one.formal(), node));
        }
        one
    }

    /// The pairs of two plans whose rows hold one key.
    #[verus_spec(r =>
        ensures
            join_of(r.formal(), left.formal(), right.formal(), main_key, other),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn pairs_by(&self, left: Plan, right: Plan, main_key: Term, other: Term, at: ByteSpan) -> Plan {
        proof_decl! { let ghost (from, with, main_term, other_term) = (left.formal(), right.formal(), main_key, other); }
        let on: Vec<(Term, Term)> = vec![(main_key, other)];
        proof! { assert(on@ =~= seq![(main_term, other_term)]); }
        let keys = Keys::by(on, MissingKey::Drop);
        proof_decl! { let ghost given_keys = keys; }
        let pairs = Plan::join(JoinKind::Inner, left, right, keys);
        proof_decl! { let ghost node = pairs.formal(); }
        let pairs = placed::plan(&self.s, pairs, at);
        proof! {
            assert(given_keys.of() =~= seq![(main_term, other_term)]);
            assert(given_keys.options() =~= seq![("missing_key"@, MissingKey::Drop.formal())]);
            assert(seq![
                ("kind"@, JoinKind::Inner.formal()),
                ("left"@, from),
                ("right"@, with),
                ("on"@, each_equal(seq![(main_term, other_term)])),
            ] + seq![("missing_key"@, MissingKey::Drop.formal())] =~= seq![
                ("kind"@, JoinKind::Inner.formal()),
                ("left"@, from),
                ("right"@, with),
                ("on"@, each_equal(seq![(main_term, other_term)])),
                ("missing_key"@, MissingKey::Drop.formal()),
            ]);
            assert(is_node(node, "join"@, seq![
                ("kind"@, JoinKind::Inner.formal()),
                ("left"@, from),
                ("right"@, with),
                ("on"@, each_equal(seq![(main_term, other_term)])),
                ("missing_key"@, MissingKey::Drop.formal()),
            ]));
            assert(as_said(pairs.formal(), node));
        }
        pairs
    }

    /// The rows of the right side: one of each key of the subquery's first rows.
    #[verus_spec(r =>
        requires
            sub.told(old(self).query@, old(self).plans()),
            key@.len() > 0,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            right_made(
                sub.plan.formal(),
                r.formal(),
                final(self).plans(),
                sub.shape(old(self).query@),
                key@,
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn right_rows(&mut self, sub: Flow, key: &str, at: ByteSpan) -> Plan {
        proof_decl! {
            let ghost query = self.query@;
            let ghost (sub_plan, sub_shape) = (sub.plan.formal(), sub.shape(query));
        }
        let first = self.first_rows(sub.plan, at);
        proof_decl! { let ghost first_placed = first.formal(); }

        // The key of each.
        let held_key = self.text_key(key, &sub.cols, at);
        proof! {
            let by = key@;
            lemma_worth_there(self.plans(), sub_shape.query, sub_shape.cols, held_key, key_says(by));
        }
        let set: Vec<(String, Term)> = vec![("$k0".to_owned(), held_key)];
        self.closes(&sub.cols);
        proof_decl! { let ghost of = set@; }
        let keep: Vec<String> = Vec::new();
        proof_decl! { let ghost kept_names = keep@; }
        let keyed = first.project(set, keep);
        proof_decl! { let ghost keyed_node = keyed.formal(); }
        let keyed = placed::plan(&self.s, keyed, at);
        proof_decl! { let ghost keyed_placed = keyed.formal(); }

        // And one row of each key.
        let held = self.column_of_row("$k0", at);
        proof_decl! { let ghost held_term = held; }
        let one = self.one_of_each(keyed, held, at);
        proof! {
            assert(of.len() == 1 && of[0].0@ == "$k0"@);
            assert(as_said(keyed_placed, keyed_node));
            lemma_right_made(sub_plan, first_placed, keyed_node, keyed_placed, one.formal(), self.plans(), sub_shape, key@, of, kept_names, held_term);
        }
        one
    }

    /// The nodes of a `join()` over the flow of the query and that of its subquery.
    #[verus_spec(
        with Ghost(said): Ghost<Seq<Stage>>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            old(flow).cols.sorted@.len() == 0,
            sub.told(old(self).query@, old(self).plans()),
            sub.may() == one_after_another(searched(old(self).query@, first_layout()), said),
            field@.len() > 0,
            key@.len() > 0,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            final(flow).cols == old(flow).cols,
            final(flow).may() == behind(
                old(flow).may(),
                inner_stage(old(self).query@, piped(said), field@, key@),
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn join_pairs(&mut self, flow: &mut Flow, sub: Flow, field: &str, key: &str, at: ByteSpan) {
        proof_decl! {
            let ghost (query, before) = (self.query@, flow.cols.layout());
            let ghost (was, start, had, sub_flow) = (flow.may(), *flow, self.plans(), sub);
        }
        proof_decl! { let ghost (main_plan, sub_plan, sub_shape, sub_may) = (flow.plan.formal(), sub.plan.formal(), sub.shape(query), sub.may()); }

        let one = self.right_rows(sub, key, at);
        proof_decl! { let ghost one_placed = one.formal(); }
        let main_key = self.text_key(field, &flow.cols, at);
        let other = self.column_of_row("$k0", at);
        proof_decl! { let ghost other_term = other; }
        proof! {
            let field_ = field@;
            lemma_worth_there(self.plans(), query, before, main_key, key_says(field_));
        }

        // The pairs.
        let left = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost main_term = main_key; }
        flow.plan = self.pairs_by(left, one, main_key, other, at);

        proof! {
            let names = self.plans();
            lemma_told_more(start, query, had, names);
            lemma_told_more(sub_flow, query, had, names);
            lemma_join_step(flow.plan.formal(), main_plan, sub_plan, one_placed,
                names, start, sub_shape, sub_may, said, query, field@, key@, main_term, other_term);
            flow.said@ = behind(was, inner_stage(query, piped(said), field@, key@));
        }
    }
}
