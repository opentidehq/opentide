//! `mvexpand`: a row for each value of a field.
//!
//! The rows are numbered in their order first, so that the values of one row stay together and in
//! their order where two rows tie.
//!
//! What is proved: the rows that `mvexpand_command` says, in the order of the table, where that
//! order is known ([`spread_told`](super::spread_told), which names what is left out).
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
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{is_plain_row, lemma_reads_itself};
use super::expression::choose::or_else;
use super::expression::is;
#[cfg(verus_keep_ghost)]
use super::flows::{cols_of, flows, goes_on, lemma_flows_on, names};
use super::headed::{count_of, limit_of};
#[cfg(verus_keep_ghost)]
use super::mapped::{lemma_maps, maps, no_names, sets};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::at;
#[cfg(verus_keep_ghost)]
use super::meaning::{column_of, open_name};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::Stage;
#[cfg(verus_keep_ghost)]
use super::spread_read::{numbering, numbers, opener};
#[cfg(verus_keep_ghost)]
use super::spread_said::{has_place, is_early, or_else as first_of, place_name, row_name};
#[cfg(verus_keep_ghost)]
use super::spread_told::{
    by_its_place, left_with, lemma_early, lemma_spread, most_of, spread_cols, told_spread,
};
#[cfg(verus_keep_ghost)]
use super::staged::{given, reached, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::{Clock, Column, Kind, Running, Table, own, read_column};
#[cfg(verus_keep_ghost)]
use super::table::{keys_of, runs_by};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Constant, Frame, Keys, Op, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, each_two, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_text_worth, true_when, worth};
use crate::words::{DropKeep, Maps};

/// The column that numbers the rows before an `mvexpand`.
#[verus_verify]
const ROW: &str = "$row";
/// The column that has the place of a value in its field.
#[verus_verify]
const PLACE: &str = "$index";

/// `mvexpand`: a row for each value of a field, the first ones where `limit=` says how many. A
/// row without the field stays, with no value or an empty text.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => (told_spread(cols_of(table), *of, name@) ==> carries(*old(me), table, *final(me), to)) && forall|first: bool| #![trigger stage_said(*old(me), table, *final(me), to, *of, first)]
                (of.does matches Does::Mvexpand(Some(n)) && n@ == name@) ==> stage_said(*old(me), table, *final(me), to, *of, first),
            Err(from) => from == table && *final(me) == *old(me) && !told_spread(cols_of(table), *of, name@),
        },
)]
pub(super) fn spread(
    me: &mut Lowering<'_>,
    of: &Stage,
    name: &str,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_spread); }
    let most = match limit_of(of) {
        None => return Err(table),
        Some(None) => 0,
        Some(Some(written)) => match count_of(written) {
            None => return Err(table),
            Some(most) => most,
        },
    };
    // A column of times is its seconds first (`coded_stage`).
    if name != "_time" && !table.is_arrival(name) && matches!(table.column(name).kind, Kind::Time) {
        return Err(table);
    }
    proof_decl! { let ghost (was, from) = (*me, table); }
    let to = if name == "_time" && matches!(table.clock, Clock::Own) || table.is_arrival(name) {
        // The event's own time is one value.
        table.with(|plan| plan.map(Vec::new()))
    } else {
        opened(me, name, most, table)
    };
    me.note(
        "megabytes of an mvexpand",
        500,
        "An mvexpand that needs more memory is cut short (limits.conf, max_mem_usage_mb).",
    );
    proof! {
        lemma_noted(was, from, *me, to, *of, name@);
        if told_spread(cols_of(from), *of, name@) {
            super::flows::lemma_noted_goes_on(*me, was);
            super::stopped::lemma_carries_on(was, *me, to);
        }
    }
    Ok(to)
}

/// The rows of [`spread`], where the field is no time of the event.
#[verus_spec(r =>
    ensures
        forall|of: Stage| most_of(of) == Some(most as nat) ==> #[trigger] is_told(*me, table, r, of, name@),
        carries(*me, table, *me, r),
)]
fn opened(me: &Lowering<'_>, name: &str, most: u32, table: Table) -> Table {
    proof_decl! { let ghost from = table; }
    let field = own(name);
    let known = table.columns.contains_key(name) && table.knows(name);
    let mut table = table;
    if table.columns.contains_key(name) {
        let was = table.column(name);
        table.columns.insert(
            name,
            Column {
                kind: was.kind,
                list: false,
                evaluated: was.evaluated,
            },
        );
    }
    proof! { assert(from.columns.known() == cols_of(from).known); }
    let table = counted(me, table);
    proof_decl! { let ghost a = table.plan.formal(); }
    let pairs = vec![(own(name), own(name))];
    proof_decl! { let ghost both = pairs@; }
    let plan = table
        .plan
        .expand_numbered(pairs, PLACE, DropKeep::Keep, DropKeep::Drop, Maps::One);
    proof_decl! { let ghost b = plan.formal(); }
    let (place, last) = (
        read_column(PLACE),
        Term::constant(Constant::Int(i64::from(most))),
    );
    proof_decl! { let ghost (place_of, last_of) = (place, last); }
    let within = is(place, Op::Lt, last);
    proof_decl! { let ghost test = within; }
    let plan = if most > 0 { plan.filter(within) } else { plan };
    proof_decl! { let ghost d = plan.formal(); }
    // Measured: an empty text where other rows have the field, as rows known to have it do.
    let empty = left(me, &field, known);
    let read = read_column(&field);
    proof_decl! { let ghost (read_of, empty_of) = (read, empty); }
    let value = or_else(read, empty);
    proof_decl! { let ghost made = value; }
    let set = vec![(field, value)];
    proof_decl! { let ghost pair = set@; }
    let to = Table {
        plan: plan.map(set),
        columns: table.columns,
        closed: table.closed,
        clock: table.clock,
        arrival: table.arrival,
        order: table.order,
        listed: table.listed,
    };
    proof! {
        let c = column_of(name@);
        let text = formal::Json::Str(c);
        assert(each_two(both)->List_0 =~= seq![formal::Json::List(seq![text, text])]);
        assert(is_node(b, "expand"@, opener(a, c)));
        lemma_maps(to.plan.formal(), d, pair);
        reveal_strlit("node"); reveal_strlit("input"); reveal_strlit("columns"); reveal_strlit("index"); reveal_strlit("missing"); reveal_strlit("empty"); reveal_strlit("maps");
        super::stopped::lemma_node_rests(b, "expand"@, a, opener(a, c));
        if most > 0 {
            super::stopped::lemma_rests_over(d, b);
        }
        super::stopped::lemma_rests_over(to.plan.formal(), d);
        super::stopped::lemma_rests_through(to.plan.formal(), d, b);
        super::stopped::lemma_rests_through(to.plan.formal(), b, a);
        super::stopped::lemma_rests_through(to.plan.formal(), a, from.plan.formal());
        super::flows::lemma_goes_on_itself(*me);
        super::stopped::lemma_carries_rests(*me, from, *me, to);
        assert forall|of: Stage, first: bool| #![trigger stage_said(*me, from, *me, to, of, first)]
            (of.does matches Does::Mvexpand(Some(n)) && n@ == name@) && most_of(of) == Some(most as nat)
            implies stage_said(*me, from, *me, to, of, first) by {
            super::flows::lemma_goes_on_itself(*me);
            if told_spread(cols_of(from), of, name@) && from.order is By && me.speaks_spl() {
                let c = column_of(name@);
                let text = formal::Json::Str(c);
                assert(each_two(both)->List_0 =~= seq![formal::Json::List(seq![text, text])]);
                assert(is_node(b, "expand"@, opener(a, c)));
                lemma_maps(to.plan.formal(), d, pair);
                assert(sets(pair) =~= seq![(c, made.formal())]);
                assert forall|w: World, here: Scope| has_plans(w, names(*me)) && has_place(here.row) && most > 0
                    implies #[trigger] true_when(w, test, here, is_early(most as nat)(here.row)) by {
                    lemma_constant_worth(w, Constant::Int(most as i64), last_of, here);
                    lemma_early(w, here, test, place_of, last_of, most as nat);
                }
                assert forall|w: World, here: Scope| has_plans(w, names(*me)) && is_plain_row(here.row) implies
                    #[trigger] worth(w, made, here, first_of(at(here.row, c), left_with(c, known)(ground(w)))) by {
                    lemma_reads_itself(here.row, c);
                    assert(worth(w, read_of, here, at(here.row, c)));
                    assert(worth(w, empty_of, here, left_with(c, known)(ground(w))));
                }
                assert(cols_of(to) =~= spread_cols(cols_of(from), name@));
                lemma_spread(
                    *me, from, to, of, first, name@, most as nat, known, a, b, d, test, made,
                );
            }
        }
    }
    to
}

/// What a row without the field has after an `mvexpand`.
#[verus_spec(r =>
    ensures
        me.speaks_spl() ==> forall|w: World, here: Scope| #[trigger]
            worth(w, r, here, left_with(place@, known)(ground(w))),
)]
fn left(me: &Lowering<'_>, place: &str, known: bool) -> Term {
    // `_time` has no empty text to hold.
    if place == "_time" {
        let none = Term::constant(Constant::Missing);
        proof! {
            assert forall|w: World, here: Scope| #[trigger]
                worth(w, none, here, left_with(place@, known)(ground(w))) by {
                lemma_constant_worth(w, Constant::Missing, none, here);
            }
        }
        return none;
    }
    let text = Term::text("");
    proof_decl! { let ghost empty = text; }
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        assert forall|w: World, here: Scope| #[trigger] worth(w, empty, here, Value::Str(Seq::empty())) by {
            lemma_text_worth(w, empty, here, Seq::empty());
        }
    }
    if known {
        return text;
    }
    let why = me.session.unknown("mvexpand");
    let none = Term::constant(Constant::Missing);
    proof_decl! { let ghost (id, nothing) = (why.name(), none); }
    let r = Term::open(&why, none, text);
    proof! {
        if me.speaks_spl() {
            reveal_strlit("spl");
            reveal_strlit("spl:");
            assert(id =~= open_name("mvexpand"@));
            assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, left_with(place@, known)(ground(w))) by {
                let v = left_with(place@, known)(ground(w));
                lemma_constant_worth(w, Constant::Missing, nothing, here);
                assert(worth(w, empty, here, Value::Str(Seq::empty())));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, v) by {
                    if let means::Term::Open(open) = x {
                        lemma_open_term_taken(w, open, here, v);
                    }
                }
            }
        }
    }
    r
}

/// The rows numbered in their order, and in the order of the values that will stand in
/// [`PLACE`]. Rows in no known order stay as they are.
#[verus_spec(r =>
    ensures
        cols_of(r) == cols_of(table),
        table.order is By ==> by_its_place(r.order)
            && numbers(r.plan.formal(), table.plan.formal(), keys_of(table.order)),
        super::stopped::rests(r.plan.formal(), table.plan.formal()),
)]
fn counted(me: &Lowering<'_>, table: Table) -> Table {
    if !matches!(table.order, Running::By(_)) {
        return table;
    }
    let order = table.running(me.session.profile());
    let number = vec![Aggregate::new(ROW, Agg::RowNumber)];
    proof_decl! { let ghost (input, by, one, keys) = (table.plan.formal(), order.formal(), number@, keys_of(table.order)); }
    let r = Table {
        plan: table.plan.window(Keys::None, order, Frame::All, number),
        columns: table.columns,
        closed: table.closed,
        clock: table.clock,
        arrival: table.arrival,
        order: Running::By(vec![(read_column(ROW), false), (read_column(PLACE), false)]),
        listed: table.listed,
    };
    proof! {
        let ones = seq![aggregate_json("$row"@, Agg::RowNumber)];
        assert(each(one)->List_0 =~= ones);
        assert(each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
        let nothing = formal::Json::List(Seq::empty());
        let (every, only) = (Frame::All.formal(), formal::Json::List(ones));
        assert(seq![("input"@, input), ("partition"@, nothing)] + Seq::empty() + seq![("order"@, by)]
            + seq![("frame"@, every)] + seq![("aggs"@, only)] =~= numbering(input, by));
        assert(runs_by(by, keys));
        reveal_strlit("node"); reveal_strlit("input"); reveal_strlit("partition"); reveal_strlit("order"); reveal_strlit("frame"); reveal_strlit("aggs");
        super::stopped::lemma_node_rests(r.plan.formal(), "window"@, input, numbering(input, by));
    }
    r
}

verus! {

/// What is promised of a table for each place of the stage in its search.
spec fn is_told(me: Lowering, from: Table, to: Table, of: Stage, name: Text) -> bool {
    forall|first: bool|
        #![trigger stage_said(me, from, me, to, of, first)]
        (of.does matches Does::Mvexpand(Some(n)) && n@ == name) ==> stage_said(
            me,
            from,
            me,
            to,
            of,
            first,
        )
}

/// What the lowering notes of a whole module changes nothing of it.
proof fn lemma_noted(was: Lowering, from: Table, me: Lowering, to: Table, of: Stage, name: Text)
    requires
        me.stays(was),
        is_told(was, from, to, of, name) || !told_spread(cols_of(from), of, name),
    ensures
        forall|first: bool|
            #![trigger stage_said(was, from, me, to, of, first)]
            (of.does matches Does::Mvexpand(Some(n)) && n@ == name) ==> stage_said(
                was,
                from,
                me,
                to,
                of,
                first,
            ),
{
    super::flows::lemma_noted_goes_on(me, was);
    assert forall|first: bool|
        #![trigger stage_said(was, from, me, to, of, first)]
        (of.does matches Does::Mvexpand(Some(n)) && n@ == name) implies stage_said(
        was,
        from,
        me,
        to,
        of,
        first,
    ) by {
        assert(told_spread(cols_of(from), of, name) ==> stage_said(was, from, was, to, of, first));
        assert forall|
            may: spec_fn(crate::told::plans::Ground, super::meaning::stages::Flow) -> bool,
        |
            flows(was, to, may) implies #[trigger] flows(me, to, may) by {
            lemma_flows_on(me, was, to, may);
        }
    }
}

} // verus!
