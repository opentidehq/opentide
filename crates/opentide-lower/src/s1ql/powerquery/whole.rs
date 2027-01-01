//! What is said of each command of a hunt, of where its rows come from, and of a whole hunt:
//! that its plan gives a table in every run, and one that [`meaning`](super::meaning) allows.
//!
//! [`hunts`] is the theorem. It has no premise that names a witness: what it takes for granted
//! is of the query as it is read ([`read_hunt`]), which the reader sees to, and of the engine
//! ([`carries`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Branch, Does, Hunt, Stage, Start, Within};
use opentide_s1ql::reading::Part;
use opentide_semantics::env::{Scope, Table as Tuples};
use opentide_semantics::equation::{source_is, write_is};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, reached, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::Clock;
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

use super::super::meaning;
use super::Making;
use super::flows::{
    Hunting, Knows, Ordering, after_knows, carries, commands, does_so, flow_of, flows, found_at,
    given_of, has_all, hunted, lemma_filtered, lemma_flows_at, lemma_made, makes, names_of,
    one_run, plain, put_in_order, puts_beside, rank_of, reads_written, ways_of, windows_read,
};
use super::group_told::{group_read, top_read};
use super::meaning::{
    Flow, Hunted, a_table, all_found, boxed, command, first_rows, is_box, is_nested, of_events, on,
    pipeline, says_how_many, some_values, start,
};
use super::order_told::{firsts, lemma_limit};
use crate::form::{Predicate, Term, Value as _};
use crate::made::nodes::{is_node, lemma_write_says};
use crate::made::{dressed, lemma_dressed_plan, lemma_there, module_says, says, says_plan};
use crate::told::plans::{Names, ground, lemma_node};
use crate::told::true_when;

verus! {

// ---- What the reader of a hunt sees to
/// Whether a query is as the reader makes them, with each query inside.
pub open spec fn read_hunt(of: Hunt) -> bool
    decreases of, 3nat,
{
    &&& read_start(of.start)
    &&& forall|i: int| 0 <= i < of.stages@.len() ==> read_stage(#[trigger] of.stages@[i])
}

/// The same of where its rows come from.
pub open spec fn read_start(of: Start) -> bool
    decreases of, 3nat,
{
    match of {
        Start::Events(_, within) => read_within(within@),
        Start::Join(join) => read_branches(join.queries@),
        Start::Union(_, queries) => read_branches(queries@),
        _ => true,
    }
}

/// The same of a command.
pub open spec fn read_stage(of: Stage) -> bool
    decreases of, 3nat,
{
    &&& windows_read(of.windows@)
    &&& read_within(of.within@)
    &&& match of.does {
        Does::Sort(keys) => forall|i: int|
            0 <= i < keys@.len() ==> reads_written((#[trigger] keys@[i]).0),
        Does::Group(group) => group_read(group),
        Does::Top(top) => top_read(top),
        _ => true,
    }
}

/// The same of subqueries.
pub open spec fn read_within(of: Seq<Within>) -> bool
    decreases of, 2nat,
{
    forall|i: int| 0 <= i < of.len() ==> read_hunt((#[trigger] of[i]).hunt)
}

/// The same of the queries of a `join` or a `union`.
pub open spec fn read_branches(of: Seq<Branch>) -> bool
    decreases of, 2nat,
{
    forall|i: int| 0 <= i < of.len() ==> read_hunt((#[trigger] of[i]).hunt)
}

// ---- What may come of a part of a hunt
/// Any table: what a box gives.
pub open spec fn from_box() -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow| boxed(f)
}

/// The same where there is a table before it, as the box of a command has.
pub open spec fn box_after(may: spec_fn(Hunted, Flow) -> bool) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow| boxed(f) && exists|before: Flow| #[trigger] may(s, before)
}

/// The events.
pub open spec fn from_events() -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow| f == of_events(s)
}

/// What the rows that a query starts from may be.
pub open spec fn from_start(of: Start) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow| start(s, of, f)
}

/// What a whole query may give.
pub open spec fn from_query(of: Hunt, whole: bool) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow| pipeline(s, of, whole, f)
}

/// What the first commands of a query may give.
pub open spec fn from_run(of: Hunt, n: nat) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow| super::meaning::run(s, of, n, f)
}

/// What a command may give of a table that `may` holds of.
pub open spec fn then_stage(may: spec_fn(Hunted, Flow) -> bool, of: Stage) -> spec_fn(
    Hunted,
    Flow,
) -> bool {
    |s: Hunted, f: Flow| exists|before: Flow| #[trigger] may(s, before) && command(s, of, before, f)
}

// ---- What the lowering of each says
/// Whether a session may only have more plans than it had.
#[verifier::prophetic]
pub(in crate::s1ql) open spec fn grows(now: Making<'_, '_>, was: Making<'_, '_>) -> bool {
    &&& *final(now.session) == *final(was.session)
    &&& now.query == was.query
    &&& now.nolimit == was.nolimit
    &&& now.session.speaks() == was.session.speaks()
    &&& has_all(names_of(now), names_of(was))
    &&& sole(was.session.named()) ==> sole(now.session.named())
}

/// Whether each plan of a session has a name of its own, and none that of the last.
pub open spec fn sole(of: Seq<(Text, formal::Json)>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != "main"@
    &&& forall|i: int, j: int|
        0 <= i < j < of.len() ==> (#[trigger] of[i]).0 != (#[trigger] of[j]).0
}

/// Whether the values that subqueries found are worth these terms wherever they are read, and
/// the queries may give them.
pub open spec fn finds(terms: Seq<Term>, names: Names, of: Hunting, within: Seq<Within>) -> bool {
    forall|w: World| #[trigger]
        carries(w, names) ==> exists|values: Seq<Value>| #[trigger]
            found_at(w, terms, values) && all_found(hunted(ground(w), of), within, values)
}

/// A command that is lowered or a box, for what its subqueries found.
pub proof fn lemma_stage(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    stage: Stage,
    k: Knows,
    l: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(from, names, of, k, may),
        makes(to, from, names, terms, commands(of, stage, k, l)),
        finds(terms, names, of, stage.within@),
    ensures
        flows(to, names, of, l, then_stage(may, stage)),
{
    let found = |s: Hunted, values: Seq<Value>| all_found(s, stage.within@, values);
    let does = commands(of, stage, k, l);
    let more = then_stage(may, stage);
    assert forall|w: World| #[trigger] carries(w, names) implies exists|values: Seq<Value>|
     #[trigger]
        found_at(w, terms, values) && found(hunted(ground(w), of), values) by {
        let values = choose|values: Seq<Value>| #[trigger]
            found_at(w, terms, values) && all_found(hunted(ground(w), of), stage.within@, values);
        assert(found(hunted(ground(w), of), values));
    }
    assert forall|w: World, values: Seq<Value>, rows: _, out: _|
        carries(w, names) && found(hunted(ground(w), of), values) && may(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), k, rows),
        ) && #[trigger] does(w, values, rows, out) implies more(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), l, out),
    ) by {
        let s = hunted(ground(w), of);
        let (before, after) = (flow_of(s, k, rows), flow_of(s, l, out));
        if !is_box(stage, before) {
            let wide = choose|wide: Flow| #[trigger]
                a_table(wide) && super::meaning::rows::widened(
                    s,
                    stage.windows@,
                    values,
                    before,
                    wide,
                ) && super::meaning::does(s, stage.does, values, wide, after);
            assert(some_values(values) && a_table(wide));
        }
        assert(command(s, stage, before, after));
        assert(may(s, before));
    }
    lemma_made(to, from, names, of, terms, does, k, l, may, more, found);
}

/// A command that is a box gives any table, whatever its subqueries found.
pub proof fn lemma_boxed_stage(
    j: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    stage: Stage,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(j, names, of, known, box_after(may)),
        forall|before: Flow| is_box(stage, before),
    ensures
        flows(j, names, of, known, then_stage(may, stage)),
{
    assert forall|s: Hunted, f: Flow| #[trigger] box_after(may)(s, f) implies then_stage(
        may,
        stage,
    )(s, f) by {
        let before = choose|before: Flow| #[trigger] may(s, before);
        assert(command(s, stage, before, f));
    }
    lemma_less(j, names, of, known, box_after(may), then_stage(may, stage));
}

/// The next command of a query.
pub proof fn lemma_next(
    j: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    hunt: Hunt,
    n: nat,
)
    requires
        n < hunt.stages@.len(),
        flows(j, names, of, known, then_stage(from_run(hunt, n), hunt.stages@[n as int])),
    ensures
        flows(j, names, of, known, from_run(hunt, n + 1)),
{
    assert forall|s: Hunted, f: Flow| #[trigger]
        then_stage(from_run(hunt, n), hunt.stages@[n as int])(s, f) implies from_run(hunt, n + 1)(
        s,
        f,
    ) by {
        let before = choose|before: Flow| #[trigger]
            from_run(hunt, n)(s, before) && command(s, hunt.stages@[n as int], before, f);
        super::meaning::lemma_one_more(s, hunt, n, before, f);
    }
    lemma_less(
        j,
        names,
        of,
        known,
        then_stage(from_run(hunt, n), hunt.stages@[n as int]),
        from_run(hunt, n + 1),
    );
}

/// Less may be said of what a plan gives.
pub proof fn lemma_less(
    j: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
    less: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(j, names, of, known, may),
        forall|s: Hunted, f: Flow| #[trigger] may(s, f) ==> less(s, f),
    ensures
        flows(j, names, of, known, less),
{
    reveal(flows);
}

// ---- The start and the end of a query
/// The source gives the events.
pub proof fn lemma_events(j: formal::Json, names: Names, of: Hunting, known: Knows)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Source { names: of, clock, window } && of
                =~= seq!["events"@] && clock == means::Choice::Set(Clock::Time) && window is Run),
        known == nothing_known(),
    ensures
        flows(j, names, of, known, from_events()),
{
    reveal(flows);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(j, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && from_events()(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, rows),
    )) by {
        source_is(w, p, at);
        reveal(reached);
        let s = hunted(ground(w), of);
        let rows = gives_table(w, p, at)->Ok_0;
        let f = flow_of(s, known, rows);
        assert(f.ways =~= Seq::empty());
        assert(f.rows =~= of_events(s).rows) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies #[trigger] f.rows[i] == of_events(
                s,
            ).rows[i] by {
                assert(f.rows[i].rank =~= Seq::empty());
            }
        }
    }
}

/// What is known of the table of the events.
pub open spec fn nothing_known() -> Knows {
    Knows {
        fresh: false,
        defined: Set::empty(),
        keys: Ordering::By(Seq::empty()),
        sorted: false,
        capped: false,
    }
}

/// The initial filter of a query, over the events.
pub proof fn lemma_first_filter(
    to: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    test: Predicate,
    part: Part,
    within: Seq<Within>,
    at: Start,
    known: Knows,
)
    requires
        at matches Start::Events(Some(x), all) && x == part && all@ == within,
        finds(terms, names, of, within),
        first_tests(names, of, terms, test, part),
        flows(from, names, of, known, from_events()),
        dressed(to, bare),
        forall|p: means::Plan| #[trigger]
            says_plan(bare, p) ==> (p matches means::Plan::Filter { input, condition } && says_plan(
                from,
                *input,
            ) && says(test.formal(), condition)),
    ensures
        flows(to, names, of, known, from_start(at)),
{
    let does = does_so(of, Does::Filter(part), known, known);
    let found = |s: Hunted, values: Seq<Value>| all_found(s, within, values);
    lemma_filtered(to, bare, from, names, terms, of, test, part, known);
    assert forall|w: World| #[trigger] carries(w, names) implies exists|values: Seq<Value>|
     #[trigger]
        found_at(w, terms, values) && found(hunted(ground(w), of), values) by {
        let values = choose|values: Seq<Value>| #[trigger]
            found_at(w, terms, values) && all_found(hunted(ground(w), of), within, values);
        assert(found(hunted(ground(w), of), values));
    }
    assert forall|w: World, values: Seq<Value>, rows: Tuples, out: Tuples|
        carries(w, names) && found(hunted(ground(w), of), values) && from_events()(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), known, rows),
        ) && #[trigger] does(w, values, rows, out) implies from_start(at)(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, out),
    ) by {
        assert(some_values(values));
    }
    lemma_made(
        to,
        from,
        names,
        of,
        terms,
        does,
        known,
        known,
        from_events(),
        from_start(at),
        found,
    );
}

/// Whether a predicate is the condition of an initial filter.
pub open spec fn first_tests(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    test: Predicate,
    part: Part,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] true_when(
            w,
            test,
            here,
            meaning::holds(on(hunted(ground(w), of), here.row, found), part, true),
        )
}

/// "A query with no limit and no group clause gives its first 1,000 rows".
pub proof fn lemma_first_thousand(
    to: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    k: Knows,
    l: Knows,
    hunt: Hunt,
)
    requires
        flows(from, names, of, k, from_run(hunt, hunt.stages@.len())),
        makes(wide, from, names, Seq::empty(), puts_beside(of, k, l)),
        makes(to, wide, names, Seq::empty(), firsts(of, l, 1_000)),
        l == put_in_order(k),
        !is_nested(hunt),
        !says_how_many(hunt),
        !of.nolimit,
    ensures
        flows(to, names, of, l, from_query(hunt, false)),
{
    let limit = Does::Limit(Some(1_000u32));
    let does = does_so(of, limit, k, after_knows(l, limit));
    let any = |s: Hunted, values: Seq<Value>| true;
    let may = from_run(hunt, hunt.stages@.len());
    lemma_limit(to, wide, from, names, Seq::empty(), of, k, l, Some(1_000u32), 1_000);
    assert forall|w: World| #[trigger] carries(w, names) implies exists|values: Seq<Value>|
     #[trigger]
        found_at(w, Seq::empty(), values) && any(hunted(ground(w), of), values) by {
        assert(found_at(w, Seq::empty(), Seq::empty()));
        assert(any(hunted(ground(w), of), Seq::empty()));
    }
    assert forall|w: World, values: Seq<Value>, rows: Tuples, out: Tuples|
        carries(w, names) && any(hunted(ground(w), of), values) && may(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), k, rows),
        ) && #[trigger] does(w, values, rows, out) implies from_query(hunt, false)(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), l, out),
    ) by {
        let s = hunted(ground(w), of);
        let (all, after) = (flow_of(s, k, rows), flow_of(s, l, out));
        let given = flow_of(s, after_knows(l, limit), out);
        assert(ways_of(s, after_knows(l, limit)) =~= ways_of(s, l));
        assert(after.rows =~= given.rows) by {
            assert forall|i: int| 0 <= i < out.len() implies #[trigger] after.rows[i]
                == given.rows[i] by {
                assert(rank_of(s, l, out[i].row) =~= rank_of(s, after_knows(l, limit), out[i].row));
            }
        }
        assert(after == Flow { events: all.events, ..given });
        assert(first_rows(all, 1_000, after));
        assert(a_table(all));
    }
    lemma_made(to, from, names, of, Seq::empty(), does, k, l, may, from_query(hunt, false), any);
}

/// A query that says how many rows it gives, or of which all are asked, gives all of them.
pub proof fn lemma_all_rows(
    j: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    hunt: Hunt,
    whole: bool,
)
    requires
        flows(j, names, of, known, from_run(hunt, hunt.stages@.len())),
        whole || of.nolimit || says_how_many(hunt),
        !is_nested(hunt),
    ensures
        flows(j, names, of, known, from_query(hunt, whole)),
{
    reveal(flows);
}

/// What is saved of a table is the table.
pub proof fn lemma_written(
    from: formal::Json,
    bare: formal::Json,
    to: formal::Json,
    to_name: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
)
    requires
        dressed(to, bare),
        is_node(bare, "write"@, seq![("input"@, from), ("target"@, to_name)]),
    ensures
        forall|may: spec_fn(Hunted, Flow) -> bool|
            flows(from, names, of, known, may) ==> #[trigger] flows(to, names, of, known, may),
{
    reveal(flows);
    assert forall|may: spec_fn(Hunted, Flow) -> bool|
        flows(from, names, of, known, may) implies #[trigger] flows(to, names, of, known, may) by {
        assert forall|w: World, p: means::Plan, at: Scope|
            carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && may(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), known, rows),
        )) by {
            lemma_dressed_plan(to, bare, p);
            let parts = seq![("input"@, from), ("target"@, to_name)];
            assert("input"@ != "node"@ && "target"@ != "node"@ && "input"@ != "target"@) by {
                reveal_strlit("input");
                reveal_strlit("node");
                reveal_strlit("target");
            }
            lemma_node(bare, "write"@, parts);
            assert(parts[0].0 == "input"@ && parts[1].0 == "target"@);
            lemma_write_says(bare, p);
            write_is(w, p, at);
            assert(says_plan(from, *p->Write_input));
            assert(gives_table(w, *p->Write_input, at) is Ok);
        }
    }
}

// ---- The theorem
/// Whether a module is the hunt: in every run of it that the engine may make, its plan `main`
/// gives a table, and one that the meaning allows the query to give.
pub open spec fn hunts(m: means::Module, query: Text, of: Hunt) -> bool {
    &&& m.plans.contains_key("main"@)
    &&& exists|known: Knows| #[trigger] hunts_as(m, query, of, known)
}

/// The same, where this is known of the columns of the table: by which of them its rows stand.
pub open spec fn hunts_as(m: means::Module, query: Text, of: Hunt, known: Knows) -> bool {
    forall|w: World, at: Scope|
        w.module == m && runs(w) && plain(at) ==> (#[trigger] gives_table(
            w,
            m.plans["main"@],
            at,
        ) matches Ok(rows) && {
            let s = hunted(ground(w), Hunting { query, nolimit: of.unlimited });
            pipeline(s, of, false, flow_of(s, known, rows))
        })
}

/// What is taken for granted of a run: the engine answers as the module asks of it, the same
/// for the same question, it says nothing stops a box that says nothing of it, it reads the module
/// for one run, and it follows as many references as there are plans.
pub open spec fn runs(w: World) -> bool {
    &&& opentide_semantics::formed::admits(w.module, w.env)
    &&& given_of("powerquery"@)(ground(w))
    &&& one_run(w)
    &&& w.left >= w.module.plans.dom().len()
}

/// A module of the plans of a session and the one it ends with has each of them, and a run of
/// it may follow as many references.
proof fn lemma_has_each(m: means::Module, named: Seq<(Text, formal::Json)>, main: formal::Json)
    requires
        sole(named),
        module_says(m, named.push(("main"@, main))),
    ensures
        forall|i: int|
            0 <= i < named.len() ==> {
                let one = #[trigger] named[i];
                m.plans.contains_key(one.0) && says_plan(one.1, m.plans[one.0])
            },
        says_plan(main, m.plans["main"@]),
        m.plans.contains_key("main"@),
        named.len() <= m.plans.dom().len(),
{
    let all = named.push(("main"@, main));
    let last = named.len() as int;
    assert(all[last] == ("main"@, main));
    lemma_there(all, last);
    assert(m.plans.dom().contains("main"@));
    assert forall|i: int| 0 <= i < named.len() implies m.plans.contains_key((#[trigger] named[i]).0)
        && says_plan(named[i].1, m.plans[named[i].0]) by {
        assert(all[i] == named[i]);
        assert forall|n: int| i < n < all.len() implies (#[trigger] all[n]).0 != all[i].0 by {
            if n < last {
                assert(all[n] == named[n]);
            }
        }
        lemma_there(all, i);
        assert(m.plans.dom().contains(named[i].0));
    }
    let names = named.map_values(|one: (Text, formal::Json)| one.0);
    assert(names.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < names.len() && 0 <= j < names.len() && i != j implies names[i] != names[j] by {
            if i < j {
                assert(named[i].0 != named[j].0);
            } else {
                assert(named[j].0 != named[i].0);
            }
        }
    }
    names.unique_seq_to_set();
    assert(names.to_set().subset_of(m.plans.dom())) by {
        assert forall|name: Text| #[trigger]
            names.to_set().contains(name) implies m.plans.dom().contains(name) by {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
            assert(m.plans.contains_key(named[i].0));
        }
    }
    lemma_len_subset(names.to_set(), m.plans.dom());
}

/// What is proved of the plan of a query holds of the module's.
pub proof fn lemma_hunts(
    m: means::Module,
    named: Seq<(Text, formal::Json)>,
    main: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    hunt: Hunt,
)
    requires
        flows(main, names, of, known, from_query(hunt, false)),
        names.plans == named,
        names.given == given_of("powerquery"@),
        m.once == names.once.to_set(),
        of.nolimit == hunt.unlimited,
        sole(named),
        module_says(m, named.push(("main"@, main))),
    ensures
        hunts(m, of.query, hunt),
{
    lemma_has_each(m, named, main);
    let p = m.plans["main"@];
    assert forall|w: World, at: Scope| w.module == m && runs(w) && plain(at) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && {
        let s = hunted(ground(w), Hunting { query: of.query, nolimit: hunt.unlimited });
        pipeline(s, hunt, false, flow_of(s, known, rows))
    }) by {
        assert forall|i: int| 0 <= i < names.once.len() implies w.module.once.contains(
            #[trigger] names.once[i],
        ) by {
            assert(names.once.contains(names.once[i]));
        }
        assert(carries(w, names));
        lemma_flows_at(w, p, at, main, names, of, known, from_query(hunt, false));
    }
    assert(hunts_as(m, of.query, hunt, known));
}

} // verus!
