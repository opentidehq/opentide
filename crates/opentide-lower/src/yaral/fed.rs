//! What each input gives the joins: the rows of its variable's events, by the theorems of the
//! nodes that `Lowering::input_plan` and `Lowering::projected` put one above the other.
//!
//! What is proved ([`lemma_inputs_told`]): where the plan of an input is that of its rows
//! ([`feeds`]) and what is asked of its source and its lines holds ([`fed_right`]), a join gets
//! one row, as often, for each event of the variable and copy of it (`stages::events::options`)
//! of which the lines about it alone hold. So the rows of the joins are the members of the
//! meaning with no premise about the rows of the inputs ([`lemma_fed_rows`]).
//!
//! The plan of the source of an input of events or detections gives the rows that the world has in
//! that table ([`lemma_source_stored`]), so of such a source only those rows are asked about
//! ([`source_stored`]).
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, reached, table, time_or_missing};
use opentide_semantics::module as means;
use opentide_semantics::nodes;
use opentide_semantics::value::{Text, one};
use opentide_semantics::words::Clock;
use vstd::prelude::*;

use super::Lowering;
use super::beside::gives_some;
use super::carried::{carries, is_carried, lemma_carried_rows};
use super::chosen::{all_picks, lemma_filter_same, passes_upto};
use super::event_rows::{event_shaped, has_no_element};
use super::fields::Source as From;
use super::fits::{comes_from, own_root};
use super::joins::{is_source_of, reads_table};
use super::joint::own_rows;
use super::laid::{copies_none, copying, laid_out, layout_of, message_at, opens_for, unders};
use super::matched::{along, matched};
use super::meaning::asked::Typing;
use super::meaning::fields::{rootless, steps_of, zero};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::{Copy, groups_read, unnested};
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx, Picks, excluded, joined, options, rows_of, source_of,
};
use super::meaning::stages::reads::variables;
use super::members::{
    each_holds, lemma_events_rows, member_of, options_of, row_of_member, sifted_of, stands,
};
use super::node_rows::copied_plainly;
use super::paired::{Link, inputs_told, links_told, spine, vars_of};
use super::read_rows::{
    Reads, bound_holds, bound_told, lemma_options, lemma_read_rows, reads_over, row_is,
    sifting_told,
};
use super::spelled::unique::reader_steps;
use crate::form::{Predicate, Term};
use crate::made::nodes::{is_node, lemma_source_plain};
use crate::made::{dressed, lemma_dressed_plan, says_plan};
use crate::told::rows::within;

verus! {

/// One input of the joins: what its rows are read from, the tests of its filters with what they
/// say of an event and copy, the column that marks its rows and those of its placeholders, and
/// the plan of its source.
pub(super) ghost struct Fed {
    pub reads: Reads,
    pub tests: Seq<Predicate>,
    pub hold: spec_fn(int, Bound) -> bool,
    pub mark: Option<(String, Term)>,
    pub names: Seq<String>,
    pub base: formal::Json,
}

/// Whether a plan is that of the rows of an input for a join: its columns under the variable's
/// name (`projected`) over its rows (`over_input`).
pub(super) open spec fn feeds(f: Fed, j: formal::Json) -> bool {
    exists|m: formal::Json| #[trigger]
        carries(f.reads.input, j, m, f.mark, f.names) && reads_over(
            f.reads.input,
            m,
            f.base,
            f.reads.bound,
            f.tests,
        )
}

/// Whether the rows of the source are those of the meaning, where nothing of `setup` excludes
/// one and each is kept, each of the shape that the schema gives it.
pub(super) open spec fn source_right(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    var: Text,
    r: Reads,
    base: formal::Json,
) -> bool {
    source_told(ctx, keep, var, r) && base_gives(r, base)
}

/// What of that is of the rows alone, whatever plan gives them.
pub(super) open spec fn source_told(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    var: Text,
    r: Reads,
) -> bool {
    &&& r.came == source_of(ctx, var)
    &&& rows_of(ctx, var).len() == r.events.len()
    &&& forall|i: int|
        0 <= i < r.events.len() ==> (#[trigger] rows_of(ctx, var)[i]).record == r.events[i].row
            && keep(var, rows_of(ctx, var)[i])
    &&& forall|i: int, c: Copy|
        0 <= i < r.events.len() ==> !#[trigger] excluded(ctx, var, rows_of(ctx, var)[i].record, c)
    &&& forall|i: int|
        0 <= i < r.events.len() ==> event_shaped(layout_of(r.input), (#[trigger] r.events[i]).row)
            && has_no_element(r.events[i].row)
}

/// Whether the plan of a source gives those rows, if it has a table.
pub(super) open spec fn base_gives(r: Reads, base: formal::Json) -> bool {
    forall|p: means::Plan, at: Scope|
        says_plan(base, p) && within(at, r.at) ==> (#[trigger] table(r.world, p, at) matches Ok(
            rows,
        ) ==> rows == r.events)
}

/// The rows that a world has under the name of a table, over the window of the run by the time of
/// the events: nothing of a plan is in it.
pub(super) open spec fn stored_rows(w: World, name: Text) -> Table {
    nodes::source(
        w.run.events,
        seq![name],
        Clock::Time,
        time_or_missing(w.run.start),
        time_or_missing(w.run.end),
        w.run.edges,
    )
}

/// Whether the source of an input is right: of events and of detections by the rows that the world
/// has in their table, with nothing said of a plan but that it is the one that the lowering makes
/// for that input (`joins::is_source_of`, which `assemble` says of the plan that it returns).
pub(super) open spec fn source_stored(
    l: Lowering,
    input: int,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    var: Text,
    f: Fed,
) -> bool {
    &&& is_source_of(l, input, f.base)
    &&& comes_from(l.inputs@[input].source, source_of(ctx, var))
    &&& source_told(ctx, keep, var, f.reads)
    &&& match l.inputs@[input].source {
        From::Events => f.reads.events == stored_rows(f.reads.world, "events"@),
        From::Detections => f.reads.events == stored_rows(f.reads.world, "detection"@),
        _ => base_gives(f.reads, f.base),
    }
}

/// What a source reaches over the window of the run.
proof fn lemma_run_stored(w: World, name: Text, at: Scope)
    ensures
        reached(w, seq![name], means::Choice::Set(Clock::Time), means::Reach::Run, at) == Ok::<
            Table,
            Stop,
        >(stored_rows(w, name)),
{
    reveal(reached);
}

/// The table of a source is what it reaches.
proof fn lemma_table_reached(
    w: World,
    names: Seq<Text>,
    clock: means::Choice<Clock>,
    window: means::Reach,
    at: Scope,
)
    ensures
        table(w, means::Plan::Source { names, clock, window }, at) == reached(
            w,
            names,
            clock,
            window,
            at.part(9),
        ),
{
    reveal_with_fuel(table, 2);
    reveal_with_fuel(reached, 2);
}

/// The plan of a table of the world gives the rows that the world has in it.
proof fn lemma_table_stored(w: World, name: Text, base: formal::Json, p: means::Plan, at: Scope)
    requires
        reads_table(base, name),
        says_plan(base, p),
        0 < name.len(),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(stored_rows(w, name)),
{
    let bare = choose|bare: formal::Json| #[trigger]
        dressed(base, bare) && is_node(bare, "source"@, seq![("name"@, formal::Json::Str(name))]);
    lemma_dressed_plan(base, bare, p);
    lemma_source_plain(bare, formal::Json::Str(name), p);
    assert(opentide_semantics::form::a_name(formal::Json::Str(name)) == Some(name));
    if let means::Plan::Source { names, clock, window } = p {
        assert(names == seq![name]);
        let own = at.part(9);
        lemma_table_reached(w, names, clock, window, at);
        lemma_run_stored(w, name, own);
        assert(table(w, p, at) == reached(w, names, clock, window, own));
    }
}

/// So the source of such an input is right.
pub(super) proof fn lemma_source_stored(
    l: Lowering,
    input: int,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    var: Text,
    f: Fed,
)
    requires
        source_stored(l, input, ctx, keep, var, f),
    ensures
        source_right(ctx, keep, var, f.reads, f.base),
{
    let (r, base) = (f.reads, f.base);
    reveal_strlit("events");
    reveal_strlit("detection");
    assert forall|p: means::Plan, at: Scope| says_plan(base, p) && within(at, r.at) implies (
    #[trigger] table(r.world, p, at) matches Ok(rows) ==> rows == r.events) by {
        match l.inputs@[input].source {
            From::Events => lemma_table_stored(r.world, "events"@, base, p, at),
            From::Detections => lemma_table_stored(r.world, "detection"@, base, p, at),
            _ => {},
        }
    }
}

/// Whether an input sets and unnests what the paths that the query reads of its variable ask.
pub(super) open spec fn input_right(ctx: Ctx, var: Text, r: Reads) -> bool {
    let read = unnested(ctx.query, var);
    &&& r.q.env == r.world.env
    &&& one(zero(r.q, Typing::Unknown)) == zero(r.q, Typing::Unknown)
    &&& !(r.input.source is Stage)
    &&& laid_out(r.input.depths@, message_at(r.input.source))
    &&& opens_for(r.input.depths@, message_at(r.input.source), unders(copying(r.came, read)))
    &&& forall|i: int|
        0 <= i < read.len() ==> copies_none(r.came, #[trigger] read[i]) || copied_plainly(
            r.came,
            own_root(r.input.source),
            read[i],
        ) && reader_steps(rootless(steps_of(read[i])))
}

/// Whether the columns that a join takes of an input are told apart: the variable's name starts
/// with no `$`, those of placeholders do, and the mark is none of the input's.
pub(super) open spec fn names_right(f: Fed) -> bool {
    let input = f.reads.input;
    &&& input.shown@.len() > 0 ==> input.shown@[0] != '$'
    &&& forall|n: int| 0 <= n < f.names.len() ==> "$ph."@.is_prefix_of((#[trigger] f.names[n])@)
    &&& f.mark matches Some(m) ==> !is_carried(input, m.0@) && forall|s: Scope| #[trigger]
        gives_some(f.reads.world, m.1, s)
}

/// What is asked of an input: its source, its columns and its names are as they should be, and
/// the term of each placeholder and the test of each filter says what its line does.
pub(super) open spec fn fed_right(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    var: Text,
    f: Fed,
) -> bool {
    &&& source_right(ctx, keep, var, f.reads, f.base)
    &&& input_right(ctx, var, f.reads)
    &&& names_right(f)
    &&& bound_told(f.reads)
    &&& sifting_told(f.reads, f.tests, f.hold)
}

/// Whether the tests of an input all hold of an event and copy.
pub(super) open spec fn own_hold(f: Fed) -> spec_fn(Bound) -> bool {
    bound_holds(f.tests.len() as int, f.hold)
}

/// The same by the variable of the input.
pub(super) open spec fn held_by(vars: Seq<Text>, feds: Seq<Fed>) -> spec_fn(Text, Bound) -> bool {
    |v: Text, b: Bound|
        forall|i: int| 0 <= i < vars.len() && #[trigger] vars[i] == v ==> own_hold(feds[i])(b)
}

/// Which rows of a join are those of an event and copy of each input.
pub(super) open spec fn own_of_feds(feds: Seq<Fed>) -> spec_fn(int, Tuple, Bound) -> bool {
    own_rows(feds.map_values(|f: Fed| f.reads), feds.map_values(|f: Fed| f.names))
}

/// The rows of one input for a join are those of its variable's events and copies of which its
/// own lines hold.
pub(super) proof fn lemma_fed(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    var: Text,
    f: Fed,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    own: spec_fn(Tuple, Bound) -> bool,
)
    requires
        feeds(f, j),
        fed_right(ctx, keep, var, f),
        says_plan(j, p),
        within(at, f.reads.at),
        forall|low: Tuple, u: Tuple, b: Bound|
            #![trigger row_is(f.reads, low, b), own(u, b)]
            row_is(f.reads, low, b) && u.behind == low.behind && super::carried::carried_row(
                f.reads.input,
                f.names,
                low.row,
                u.row,
            ) && super::carried::only_carried(f.reads.input, f.names, u.row) ==> own(u, b),
    ensures
        table(f.reads.world, p, at) matches Ok(rows) ==> matched(
            rows,
            options(ctx, var, keep).filter(own_hold(f)),
            own,
        ),
{
    let (r, w) = (f.reads, f.reads.world);
    let m = choose|m: formal::Json| #[trigger]
        carries(r.input, j, m, f.mark, f.names) && reads_over(r.input, m, f.base, r.bound, f.tests);
    let mid = lemma_carried_rows(w, r.input, f.mark, f.names, m, j, p, at);
    let read = unnested(ctx.query, var);
    let low = lemma_read_rows(r, read, f.tests, f.hold, f.base, m, mid.0, mid.1);
    lemma_options(ctx, var, r.events, keep);
    if let Ok(rows) = table(w, p, at) {
        assert(table(w, low.0, low.1) == Ok::<_, opentide_semantics::env::Stop>(r.events));
        let below = table(w, mid.0, mid.1)->Ok_0;
        let is = |t: Tuple, b: Bound| row_is(r, t, b);
        let want = options(ctx, var, keep).filter(own_hold(f));
        assert(matched(below, want, is));
        let bs = choose|bs: Seq<Bound>| #[trigger]
            along(below, bs, is) && bs.to_multiset() == want.to_multiset();
        assert forall|i: int| 0 <= i < rows.len() implies own(#[trigger] rows[i], bs[i]) by {
            assert(is(below[i], bs[i]));
            assert(row_is(r, below[i], bs[i]));
        }
        assert(along(rows, bs, own));
    }
}

/// Each input gives the joins the rows of its variable's events that its own lines let through:
/// the premise of `paired::lemma_spine_rows` and `members::lemma_events_rows` about them.
pub(super) proof fn lemma_inputs_told(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    links: Seq<Link>,
    s: Scope,
    feds: Seq<Fed>,
)
    requires
        feds.len() == links.len(),
        vars_of(links).no_duplicates(),
        forall|i: int|
            0 <= i < links.len() ==> feeds(#[trigger] feds[i], links[i].plan) && fed_right(
                ctx,
                keep,
                links[i].var,
                feds[i],
            ) && feds[i].reads.world == w && feds[i].reads.at == s,
    ensures
        inputs_told(
            w,
            links,
            s,
            sifted_of(options_of(ctx, keep), held_by(vars_of(links), feds)),
            own_of_feds(feds),
        ),
{
    let vars = vars_of(links);
    let hold = held_by(vars, feds);
    let own = own_of_feds(feds);
    let of = sifted_of(options_of(ctx, keep), hold);
    assert forall|i: int, p: means::Plan, at: Scope|
        #![trigger links[i], table(w, p, at)]
        0 <= i < links.len() && says_plan(links[i].plan, p) && within(at, s) implies (table(
        w,
        p,
        at,
    ) matches Ok(rows) ==> matched(rows, of(links[i].var), |u: Tuple, b: Bound| own(i, u, b))) by {
        let (f, var) = (feds[i], links[i].var);
        assert(vars[i] == var);
        let mine = |u: Tuple, b: Bound| own(i, u, b);
        assert(feds.map_values(|f: Fed| f.reads)[i] == f.reads);
        assert(feds.map_values(|f: Fed| f.names)[i] == f.names);
        lemma_fed(ctx, keep, var, f, links[i].plan, p, at, mine);
        let all = options(ctx, var, keep);
        let by = |b: Bound| hold(var, b);
        assert forall|k: int| 0 <= k < all.len() implies own_hold(f)(#[trigger] all[k]) == by(
            all[k],
        ) by {
            assert forall|n: int| 0 <= n < vars.len() && #[trigger] vars[n] == var implies n
                == i by {}
        }
        lemma_filter_same(all, own_hold(f), by);
    }
}

/// The rows of the joins of a query whose events all have to be there are the members of
/// `joined`, by the plans of its inputs and of its joins. What is left to ask is that the joins
/// are written one after another with their keys and tests (`spine`), that those are told
/// (`links_told`), and that they, with the filters, hold where the lines of the query do
/// (`stands`).
pub(super) proof fn lemma_fed_rows(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    links: Seq<Link>,
    feds: Seq<Fed>,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    meets: spec_fn(int, Picks) -> bool,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        links.len() > 0,
        vars_of(links).no_duplicates(),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        feds.len() == links.len(),
        forall|i: int|
            0 <= i < links.len() ==> feeds(#[trigger] feds[i], links[i].plan) && fed_right(
                ctx,
                keep,
                links[i].var,
                feds[i],
            ) && feds[i].reads.world == w && feds[i].reads.at == s,
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        links_told(w, links, s, own_of_feds(feds), meets),
        forall|q: Picks| #[trigger] meets(0, q),
        forall|p: Picks| #[trigger]
            all_picks(vars_of(links), options_of(ctx, keep)).contains(p) ==> (each_holds(
                vars_of(links),
                held_by(vars_of(links), feds),
            )(p) && passes_upto(vars_of(links), meets, links.len() as int)(p)) == stands(
                ctx,
                member_of(ctx, p),
            ),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_member(ctx, vars_of(links), own_of_feds(feds)),
        ),
{
    let hold = held_by(vars_of(links), feds);
    lemma_inputs_told(ctx, keep, w, links, s, feds);
    lemma_events_rows(ctx, keep, w, links, j, p, at, s, own_of_feds(feds), hold, meets);
}

} // verus!
