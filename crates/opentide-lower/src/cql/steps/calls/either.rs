//! `head()` and `tail()` after a stage that changes the rows or assigns `@timestamp`, so
//! that no one column of the events has the time of each.
//!
//! "@timestamp ... If not available, the @ingesttimestamp field is used instead"
//! (functions-tail), event by event: `meaning`'s `ended` says so. A `map` sets a column of
//! the module's own to the first of the two that a row has, and the `keep` is ordered by
//! it. The order sees each event with that time as its `@timestamp` ([`picked`]).
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

#[cfg(verus_keep_ghost)]
use super::super::super::all_there as sorts_all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_field_settled, lemma_reads};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::of_the_event;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_ends::{lemma_newer, time_key};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_names::lemma_order_name;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::{lemma_field_steady, lemma_weaker, steady};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_page::page_order;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_rows::{lemma_keys_stand_as_viewed, sorts_said_as, viewed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_stages::{lemma_by_fields, lemma_first_behind};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_turned::{keeps_alike, lemma_viewed_by_fields, takes_newest};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    Before, May, Says, Shape, alike, arranged, asked, event_of, events, firsts, fit, flows,
    in_turn, sits, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    sort_keep, sort_keys, sort_names, sort_reads, sort_ready, sorts, ways,
};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::values::first_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, args_of, field, is_number};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::kept_order::{gives_order, in_its_order};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::{
    all_dated, dated, ended, ends_asked, held_times, in_any_order, least_limit, limit_given, plain,
    sort_means,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{rows, there};
use super::super::super::steps::sorts::{limit_written, only};
use super::super::super::texts::coalesced;
#[cfg(verus_keep_ghost)]
use super::super::super::texts::strings;
use super::super::super::transform::Compared;
#[cfg(verus_keep_ghost)]
use super::super::super::transform::lemma_says_of_key;
use super::super::super::transform::{SortKey, order_column};
#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
use crate::form::{Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{plans::has_plans, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one, value_at};

verus! {

/// The event with the first of its two times that is there as its `@timestamp`.
pub(super) open spec fn picked() -> spec_fn(Event) -> Event {
    |e: Event|
        |name: Text|
            if name == "@timestamp"@ && !there(e("@timestamp"@)) {
                e("@ingesttimestamp"@)
            } else {
                e(name)
            }
}

/// What a field's column holds.
spec fn field_of(name: Text) -> Says {
    |q: Asked| field(q, name)
}

/// What the column holds: the first of the two times that the row has.
spec fn first_time() -> Says {
    |q: Asked|
        if there(field(q, "@timestamp"@)) {
            field(q, "@timestamp"@)
        } else {
            field(q, "@ingesttimestamp"@)
        }
}

/// Whether each of some events has in its two times what a field of LogScale's holds, one
/// value each.
spec fn one_times(before: Events) -> bool {
    forall|i: int|
        0 <= i < before.len() ==> one_string((#[trigger] before[i])("@timestamp"@)) && one_string(
            before[i]("@ingesttimestamp"@),
        )
}

/// What a `keep` of the first rows is proved to give, and of the newest too.
spec fn out_of(newest: bool, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        one_times(before) ==> ended(newest, limit)(g, before, after)
}

/// An event with a time has, as it is picked, a time that a sort compares, and the same.
proof fn lemma_picked_time(e: Event)
    requires
        one_string(e("@timestamp"@)),
        one_string(e("@ingesttimestamp"@)),
        e("@timestamp"@) matches Value::Int(n) ==> opentide_semantics::text::fits(n),
        e("@ingesttimestamp"@) matches Value::Int(n) ==> opentide_semantics::text::fits(n),
        there(rows::time_of(e)),
    ensures
        rows::time_of(picked()(e)) == rows::time_of(e),
        dated("@timestamp"@, picked()(e)),
{
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    assert("@timestamp"@.len() != "@ingesttimestamp"@.len());
    let p = picked()(e);
    assert(p("@ingesttimestamp"@) == e("@ingesttimestamp"@));
    let v = p("@timestamp"@);
    assert(rows::time_of(e) == super::super::super::stages::number_of(v));
    assert(opentide_semantics::number::number(v) is Some);
    assert(plain(v));
}

/// A view of the events that keeps alike what is alike.
proof fn lemma_picked_alike()
    ensures
        keeps_alike(picked()),
{
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    assert forall|a: Event, b: Event| alike(a, b) implies #[trigger] alike(
        picked()(a),
        picked()(b),
    ) by {
        assert(a("@timestamp"@) == b("@timestamp"@));
        assert(a("@ingesttimestamp"@) == b("@ingesttimestamp"@));
    }
}

/// The first by the key of the picked time are the first by the events' time.
proof fn lemma_picked_first(
    g: Ground,
    ascending: bool,
    ways: Seq<ways::Way>,
    limit: nat,
    before: Events,
    made: Events,
)
    requires
        firsts(viewed(page_order(time_key("@timestamp"@, ascending), ways), picked()), limit)(
            g,
            before,
            made,
        ),
        one_times(before),
        held_times(before),
        rows::all_timed(before),
    ensures
        ascending ==> rows::first_of(
            before,
            |a: Event, b: Event| rows::not_newer(a, b),
            limit,
            made,
        ),
        !ascending ==> rows::first_of(
            before,
            |a: Event, b: Event| rows::not_newer(b, a),
            limit,
            made,
        ),
{
    let is = viewed(page_order(time_key("@timestamp"@, ascending), ways), picked());
    let one = |a: Event, b: Event| is(g, a, b);
    assert(rows::first_of(before, one, limit, made));
    let order = choose|order: Seq<int>|
        #![trigger is_order(order, before.len())]
        {
            &&& is_order(order, before.len())
            &&& forall|i: int, j: int|
                0 <= i < j < order.len() ==> one(
                    before[#[trigger] order[i]],
                    before[#[trigger] order[j]],
                )
            &&& made =~= Seq::new(rows::fewer(limit, before.len()), |i: int| before[order[i]])
        };
    assert forall|i: int, j: int| 0 <= i < j < order.len() implies {
        &&& ascending ==> rows::not_newer(before[#[trigger] order[i]], before[#[trigger] order[j]])
        &&& !ascending ==> rows::not_newer(before[order[j]], before[order[i]])
    } by {
        let (x, y) = (order[i], order[j]);
        assert(0 <= x < before.len() && 0 <= y < before.len());
        assert(one(before[x], before[y]));
        assert(there(rows::time_of(before[x])) && there(rows::time_of(before[y])));
        lemma_picked_time(before[x]);
        lemma_picked_time(before[y]);
        lemma_newer(g, "@timestamp"@, ascending, ways, picked()(before[x]), picked()(before[y]));
    }
    assert(is_order(order, before.len()));
}

/// The first by that key are what `head()` gives, and what `tail()` gives in either order.
proof fn lemma_picked_ended(ways: Seq<ways::Way>, limit: nat)
    ensures
        forall|g: Ground, before: Events, made: Events| #[trigger]
            firsts(viewed(page_order(time_key("@timestamp"@, true), ways), picked()), limit)(
                g,
                before,
                made,
            ) ==> out_of(false, limit)(g, before, made),
        takes_newest(out_of(true, limit), "@timestamp"@, ways, picked(), limit),
{
    let out = out_of(true, limit);
    let up = viewed(page_order(time_key("@timestamp"@, true), ways), picked());
    assert forall|g: Ground, before: Events, made: Events| #[trigger]
        firsts(up, limit)(g, before, made) implies out_of(false, limit)(g, before, made) by {
        if one_times(before) && held_times(before) && rows::all_timed(before) {
            lemma_picked_first(g, true, ways, limit, before, made);
        }
    }
    assert forall|g: Ground, before: Events, after: Events|
        !(all_dated("@timestamp"@, before.map_values(picked())) && rows::all_timed(
            before.map_values(picked()),
        )) implies #[trigger] out(g, before, after) by {
        if one_times(before) && held_times(before) && rows::all_timed(before) {
            let seen = before.map_values(picked());
            assert forall|i: int| 0 <= i < seen.len() implies dated(
                "@timestamp"@,
                #[trigger] seen[i],
            ) && there(rows::time_of(seen[i])) by {
                assert(there(rows::time_of(before[i])));
                lemma_picked_time(before[i]);
            }
        }
    }
    let turn = super::super::super::flow::sort_ends::other_way(ways);
    let down = viewed(page_order(time_key("@timestamp"@, false), turn), picked());
    assert forall|g: Ground, before: Events, newest: Events|
        all_dated("@timestamp"@, before.map_values(picked())) && rows::all_timed(
            before.map_values(picked()),
        ) && #[trigger] firsts(down, limit)(g, before, newest) implies out(g, before, newest)
        && out(g, before, newest.reverse()) by {
        if one_times(before) && held_times(before) && rows::all_timed(before) {
            lemma_picked_first(g, false, turn, limit, before, newest);
            assert(rows::newest_of(before, limit, newest));
            assert(rows::tail(
                super::super::super::stages::read::columns::rows_asked(g),
                before,
                limit,
                newest,
            ));
            assert(rows::tail(
                super::super::super::stages::read::columns::rows_asked(g),
                before,
                limit,
                newest.reverse(),
            ));
        }
    }
}

/// What `out_of` gives of events with one value for each time is what the meaning says.
proof fn lemma_out_ended(may: May, newest: bool, limit: nat, lost: bool, g: Ground, after: Events)
    requires
        behind(timed_may(may), in_any_order(lost, out_of(newest, limit)))(g, after),
    ensures
        behind(may, in_any_order(lost, ended(newest, limit)))(g, after),
{
    let had = out_of(newest, limit);
    let (before, made) = choose|before: Events, made: Events| #[trigger]
        timed_may(may)(g, before) && #[trigger] in_any_order(lost, had)(g, before, made)
            && all_alike(made, after);
    assert(may(g, before) && one_times(before));
    assert forall|some: Events| #[trigger] had(g, before, some) implies ended(newest, limit)(
        g,
        before,
        some,
    ) by {}
    assert(in_any_order(lost, ended(newest, limit))(g, before, made)) by {
        if lost {
            let (some, order) = choose|some: Events, order: Seq<int>|
                {
                    &&& #[trigger] had(g, before, some)
                    &&& #[trigger] is_order(order, some.len())
                    &&& made == arranged(some, order)
                };
            assert(ended(newest, limit)(g, before, some) && is_order(order, some.len()));
        }
    }
}

/// What a flow may have given, held to events with one value for each time.
spec fn timed_may(may: May) -> May {
    |g: Ground, after: Events| may(g, after) && one_times(after)
}

/// The events of sound rows are such, so a flow may be told of those alone.
proof fn lemma_told_timed(j: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(j, names, s, may),
    ensures
        flows(j, names, s, timed_may(may)),
{
    let more = timed_may(may);
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    assert forall|g: Ground, rows: Table| #[trigger] sits(g, s, may, rows) implies sits(
        g,
        s,
        more,
        rows,
    ) by {
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies more(
            g,
            arranged(events(g, s, rows), order),
        ) by {
            let after = arranged(events(g, s, rows), order);
            assert forall|i: int| 0 <= i < after.len() implies one_string(
                (#[trigger] after[i])("@timestamp"@),
            ) && one_string(after[i]("@ingesttimestamp"@)) by {
                let k = order[i];
                assert(0 <= k < rows.len());
                assert(fit(g, s, rows[k].row));
                super::super::super::flow::layouts::lemma_seen(g, s.query, s.cols, rows[k].row);
                lemma_field_settled(g, s.query, s.cols, rows[k].row, "@timestamp"@);
                lemma_field_settled(g, s.query, s.cols, rows[k].row, "@ingesttimestamp"@);
                assert(after[i] == event_of(g, s.query, s.cols, rows[k].row));
            }
        }
    }
    reveal(table_of);
}

/// The column that holds the first of the two times has it, and reads only what the
/// fields do.
#[verifier::spinoff_prover]
proof fn lemma_first_column(names: Names, query: Text, cols: Layout, value: Term, given: Seq<Term>)
    requires
        given.len() == 2,
        worth_there(names, query, cols, given[0], field_of("@timestamp"@)),
        worth_there(names, query, cols, given[1], field_of("@ingesttimestamp"@)),
        forall|w: World, s: Scope, values: Seq<Value>| #[trigger]
            all_worth(w, given, s, values) && strings(values) ==> worth(
                w,
                value,
                s,
                first_of(values, false),
            ),
    ensures
        worth_there(names, query, cols, value, first_time()),
{
    hide(field);
    hide(sound);
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        value,
        here,
        first_time()(asked(ground(w), query, cols, here.row)),
    ) by {
        reveal(sound);
        let q = asked(ground(w), query, cols, here.row);
        let values = seq![field(q, "@timestamp"@), field(q, "@ingesttimestamp"@)];
        assert(worth(w, given[0], here, field_of("@timestamp"@)(q)));
        assert(worth(w, given[1], here, field_of("@ingesttimestamp"@)(q)));
        assert(all_worth(w, given, here, values)) by {
            assert forall|k: int| 0 <= k < 2 implies worth(
                w,
                #[trigger] given[k],
                here,
                values[k],
            ) by {}
        }
        lemma_field_settled(ground(w), query, cols, here.row, "@timestamp"@);
        lemma_field_settled(ground(w), query, cols, here.row, "@ingesttimestamp"@);
        assert(strings(values));
        assert(first_of(values, false) == first_time()(q)) by {
            reveal_with_fuel(first_of, 3);
        }
    }
}

/// And it reads only what the fields do.
#[verifier::spinoff_prover]
proof fn lemma_first_steady(query: Text, cols: Layout)
    ensures
        steady(query, cols, first_time()),
{
    hide(field);
    hide(sound);
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    let (a, b) = (|q: Asked| field(q, "@timestamp"@), |q: Asked| field(q, "@ingesttimestamp"@));
    lemma_field_steady(query, cols, "@timestamp"@);
    lemma_field_steady(query, cols, "@ingesttimestamp"@);
    assert forall|g: Ground, row: Record, new: Record|
        #![trigger first_time()(asked(g, query, cols, new)), sound(g, query, cols, row)]
        sound(g, query, cols, row) && sound(g, query, cols, new)
            && super::super::super::flow::sort_nodes::same_columns(row, new) implies first_time()(
        asked(g, query, cols, new),
    ) == first_time()(asked(g, query, cols, row)) by {
        assert(a(asked(g, query, cols, new)) == a(asked(g, query, cols, row)));
        assert(b(asked(g, query, cols, new)) == b(asked(g, query, cols, row)));
    }
    assert forall|g: Ground, row: Record| #[trigger] sound(g, query, cols, row) implies one(
        first_time()(asked(g, query, cols, row)),
    ) == first_time()(asked(g, query, cols, row)) by {
        lemma_field_settled(g, query, cols, row, "@timestamp"@);
        lemma_field_settled(g, query, cols, row, "@ingesttimestamp"@);
        assert(one(a(asked(g, query, cols, row))) == a(asked(g, query, cols, row)));
        assert(one(b(asked(g, query, cols, row))) == b(asked(g, query, cols, row)));
    }
}

/// The `map` that sets that column leaves the rows ready for a `keep` by its key.
proof fn lemma_either_ready(
    j: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    present: Set<Text>,
    may: May,
    order: Seq<sorts::Key>,
    back: bool,
    way: ways::Way,
)
    requires
        flows(input, names, s, may),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) == sorts_all_there(present, row),
        set.len() == 1,
        worth_there(names, s.query, s.cols, set[0].1, first_time()),
        ways::plain_column(set[0].0@),
        !of_the_event(set[0].0@),
        set[0].0@ != "$time"@,
        way.0 == set[0].0@,
        sorts::key_says(names, s.query, s.cols, order, way, back, sorts::column_says(set[0].0@)),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, set, None, Seq::empty()),
    ensures
        sort_ready::ready(
            j,
            names,
            s.query,
            s.cols,
            present,
            may,
            order,
            back,
            seq![way],
            seq![first_time()],
            false,
        ),
{
    let (query, cols, column) = (s.query, s.cols, set[0].0@);
    let (source, says) = (first_time(), sorts::column_says(column));
    let also = sort_keys::also_in(query, cols, seq![way], seq![source], true);
    sorts::lemma_no_keys(names, query, cols, back, also);
    assert forall|g: Ground, row: Record|
        sound(g, query, cols, row) && #[trigger] also(g, row) implies says(
        asked(g, query, cols, row),
    ) == source(asked(g, query, cols, row)) by {
        assert(seq![way][0] == way);
        assert(one(value_at(row, seq![way][0].0)) == seq![source][0](asked(g, query, cols, row)));
        lemma_reads(g, query, cols, row, column);
    }
    sorts::lemma_one_more(
        names,
        query,
        cols,
        Seq::empty(),
        order,
        Seq::empty(),
        way,
        back,
        also,
        also,
        Seq::empty(),
        says,
        source,
    );
    assert(Seq::<sorts::Key>::empty() + order =~= order);
    assert(Seq::<ways::Way>::empty().push(way) =~= seq![way]);
    assert(Seq::<Says>::empty().push(source) =~= seq![source]);
    lemma_first_steady(query, cols);
    sort_ready::lemma_ready(
        j,
        input,
        set,
        names,
        s,
        present,
        may,
        seq![source],
        order,
        back,
        seq![way],
        seq![source],
        true,
        false,
    );
}

/// The key over that column has of each event what the order of the picked events asks.
proof fn lemma_picked_said(s: Shape, way: ways::Way)
    requires
        !way.1,
        way.2 == Compared::Mixed || (way.2 == Compared::AsTheyAre && forall|q: Asked|
            q.cols == s.cols ==> #[trigger] is_number(q, "@timestamp"@) && is_number(
                q,
                "@ingesttimestamp"@,
            )),
    ensures
        sorts_said_as(
            s,
            time_key("@timestamp"@, true),
            seq![way],
            seq![first_time()],
            false,
            picked(),
        ),
{
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    let by = time_key("@timestamp"@, true);
    let (w, sources) = (seq![way], seq![first_time()]);
    assert forall|g: Ground, row: Record, k: int|
        #![trigger sources[k](asked(g, s.query, s.cols, row)), fit(g, s, row), by[k]]
        fit(g, s, row) && 0 <= k < by.len()
            && super::super::super::stages::read::orders::compared_by(
            by,
            picked()(event_of(g, s.query, s.cols, row)),
        ) implies super::super::super::flow::sort_page::keyed(
        by[k],
        w[k],
        sources[k](asked(g, s.query, s.cols, row)),
        picked()(event_of(g, s.query, s.cols, row))(by[k].field),
    ) by {
        let q = asked(g, s.query, s.cols, row);
        let e = event_of(g, s.query, s.cols, row);
        lemma_field_settled(g, s.query, s.cols, row, "@timestamp"@);
        lemma_field_settled(g, s.query, s.cols, row, "@ingesttimestamp"@);
        assert(picked()(e)("@timestamp"@) == first_time()(q));
        assert(by[0].field == "@timestamp"@);
        assert(plain(picked()(e)(by[0].field)));
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `head()` and `tail()` by the first of the two times that each row has. Whether the
    /// call is lowered so; where it is not, the flow is as it was.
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
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (sort_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s)
                    && gives_order(*call, s, final(flow).cols.kept().2),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(super) fn ends_either(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
            let ghost start = *flow;
        }
        if !(call.name.as_str() == "head" || call.name.as_str() == "tail") {
            return false;
        }
        let parameters = ["limit"];
        let (Some(rows), true) = (self.rows(call), only(call, &parameters)) else {
            return false;
        };
        let tail = call.name.as_str() == "tail";
        // "Minimum 1" (functions-tail): `tail(0)` is the vendor's.
        let Some(least) = limit_written(call) else {
            return false;
        };
        if tail && least == 0 {
            return false;
        }
        // "If neither ... are available, the search will report the error" (functions-tail).
        let timed = !flow.cols.no_time
            || !flow.cols.changed
            || flow.cols.made.contains("@timestamp")
            || flow.cols.made.contains("@ingesttimestamp");
        if !timed || self.orders == usize::MAX {
            return false;
        }
        self.orders += 1;
        let column = order_column(self.orders);
        let (newest, numeric) = self.field("@timestamp", &flow.cols, at);
        let (ingested, also_numeric) = self.field("@ingesttimestamp", &flow.cols, at);
        proof_decl! {
            let ghost plans = self.plans();
            let ghost (kept, present) = (flow.cols.kept(), flow.cols.kept().0);
            let ghost shape = flow.shape(query);
            let ghost n = limit_given(args_of(*call))->0;
        }
        proof! {
            reveal_strlit("limit");
            reveal_strlit("head");
            reveal_strlit("tail");
            assert("head"@[0] != "tail"@[0]);
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["limit"@]);
            assert(ends_asked(*call, n));
            lemma_order_name(self.orders as nat);
        }
        let terms = vec![newest, ingested];
        proof_decl! { let ghost given = terms@; }
        let value = coalesced(terms, false);
        let read = placed::term(&self.s, Term::field(&column, None), at);
        let compared = if numeric && also_numeric {
            Compared::AsTheyAre
        } else {
            Compared::Mixed
        };
        let key = SortKey {
            field: "@timestamp".to_owned(),
            column: column.clone(),
            descending: false,
            compared,
            present: false,
        };
        proof_decl! {
            let ghost way = key.says();
            let ghost says = sorts::column_says(column@);
            let ghost source = first_time();
        }
        proof! {
            assert(field_of("@timestamp"@) =~= (|q: Asked| field(q, "@timestamp"@)));
            assert(field_of("@ingesttimestamp"@) =~= (|q: Asked| field(q, "@ingesttimestamp"@)));
            lemma_first_column(plans, query, before, value, given);
            lemma_says_of_key(key);
            sorts::lemma_column_worth(plans, query, before, read, column@);
            sort_reads::lemma_settled_column(plans, query, before, column@, says);
            lemma_told_timed(flow.plan.formal(), plans, shape, was);
            flow.said@ = timed_may(was);
        }
        let mut order = Vec::new();
        proof_with! { Ghost(before), Ghost(says) }
        self.sort_key(&key, read, at, tail, &mut order);
        proof! { assert(order@.skip(0) =~= order@); }
        let order = Order(order);
        let set = vec![(column, value)];
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost input_formal = input.formal(); }
        let node = input.map(set);
        flow.plan = placed::plan(&self.s, node, at);
        flow.cols.sorted = vec![key];
        flow.cols.lost = false;
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(flow.plan.formal(), p)
                implies says_map(p, input_formal, set@, None, Seq::empty()) by {
                lemma_sets(node.formal(), input_formal, set@, p);
            }
            assert(flow.cols.kept().1 =~= seq![way]);
            lemma_either_ready(flow.plan.formal(), input_formal, set@, plans, shape, present,
                timed_may(was), order.0@, tail, way);
            lemma_picked_alike();
            lemma_picked_ended(seq![way], n);
        }
        proof_decl! {
            let ghost up = time_key("@timestamp"@, true);
            let ghost is = viewed(page_order(up, seq![way]), picked());
            let ghost free = Shape {
                query,
                cols: before,
                by: super::super::super::flow::sort_nodes::any_order(),
                also: sort_ready::ready_also(query, before, present, seq![way], seq![source], false),
            };
        }
        proof_decl! {
            let ghost (found, sources) = (seq![way], seq![source]);
            let ghost str_may = timed_may(was);
            let ghost newest_out = out_of(true, n);
            let ghost view = picked();
        }
        if tail {
            proof! {
                lemma_picked_said(Shape { by: ways::by_keys(seq![way], true), ..free }, way);
            }
            proof_decl! { let ghost by_time = "@timestamp"@; }
            proof_with! { Ghost(str_may), Ghost(found), Ghost(sources),
            Ghost(by_time), Ghost(false), Ghost(n), Ghost(view), Ghost(newest_out) }
            self.keep_newest(flow, at, rows, order);
        } else {
            proof! {
                lemma_picked_said(free, way);
                lemma_keys_stand_as_viewed(free, up, seq![way], seq![source], false, picked());
                reveal_strlit("@timestamp");
                lemma_by_fields(up, seq![way]);
                lemma_viewed_by_fields(page_order(up, seq![way]), picked());
                assert(ways::all_own(seq![way]));
            }
            proof_with! { Ghost(str_may), Ghost(found), Ghost(sources), Ghost(is), Ghost(n) }
            self.keep_in_order(flow, at, rows, order);
        }
        flow.aggregated = true;
        proof! {
            let newest = call.name@ == "tail"@;
            let s = in_any_order(false, ended(newest, n));
            reveal_strlit("sort");
            reveal_strlit("table");
            reveal_strlit("top");
            assert("head"@.len() == 4 && "table"@.len() == 5 && "top"@.len() == 3 && "sort"@[0] == 's' && "head"@[0] == 'h' && "tail"@[0] == 't');
            assert(gives_order(*call, s, false));
            let made = behind(was, s);
            assert forall|g: Ground, after: Events| #[trigger] flow.may()(g, after) implies made(
                g,
                after,
            ) by {
                if !newest {
                    lemma_first_behind(timed_may(was), is, n, out_of(false, n), false, g, after);
                }
                lemma_out_ended(was, newest, n, false, g, after);
            }
            let now = flow.shape(query);
            lemma_weaker(flow.plan.formal(), plans, now, now.also, flow.may(), made);
            flow.said@ = made;
            assert(n >= least_limit(call.name@));
            assert(sort_means(query, before, *call, depth, s, flow.cols.layout()));
            lemma_behind_closed(was, s);
            assert(flow.cols.kept().1 =~= seq![way]);
            assert(!ways::columns(flow.cols.kept().1).contains("$event"@)) by {
                reveal_strlit("$event");
                reveal_strlit("$order");
                assert(way.0 == sort_names::order_name(self.orders as nat));
                assert("$event"@[1] == 'e');
                assert(way.0[1] == 'o');
                assert forall|k: int| 0 <= k < ways::columns(flow.cols.kept().1).len() implies ways::columns(
                    flow.cols.kept().1,
                )[k] != "$event"@ by {
                    assert(ways::columns(flow.cols.kept().1)[k] == way.0);
                }
            }
        }
        true
    }
}
