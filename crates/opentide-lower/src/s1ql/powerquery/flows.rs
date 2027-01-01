//! What a plan of the lowering gives, as a table of the meaning.
//!
//! A plan gives rows ([`Tuples`]); [`flow_of`] is the [`Flow`] that they are, by what is
//! [`Known`] of the table: what a row stands by is what the columns of the order hold. There
//! is no other relation between the two sides, and nothing is left to choose in it: the rows
//! of the plan are the rows that the meaning is asked about.
//!
//! - [`flows`]: wherever a plan stands it gives a table, and one of which `may` holds. `may` is
//!   what the meaning allows of the commands so far, as `meaning::run` of the first `n`.
//! - [`makes`]: a plan gives a table where another does, and `does` is what the one has to do
//!   with the other. What a part of a command makes of the plan before it is said so, for what
//!   the subqueries of the command found ([`found_at`]), and [`lemma_then`] puts parts together.
//! - [`lemma_made`] is the step from the one to the other.
//!
//! To use them: [`lemma_asked`] gives what `place::Lower` needs of a row.
//! [`lemma_filter_makes`] and [`lemma_map_makes`] are the two nodes that go row by row, and
//! [`lemma_placed`] and [`lemma_eased`] are what a place in the query and `Session::eased`
//! change: nothing.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Does, Stage, Window};
use opentide_s1ql::reading::{Against, Part, Says};
use opentide_semantics::demand::read_from;
use opentide_semantics::env::{
    Ask, Crumb, Env, Fate, RunId, Scope, Site, Table as Tuples, Tuple, is_order,
};
use opentide_semantics::equation::ref_is;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
use opentide_semantics::words::{Dir, Place};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::kind::Kind;
use super::super::meaning::{self, column_of, steady};
use super::super::place;
use super::meaning::rows::{
    column_names, filtered, is_window, made_in, null_place, one_step, rank_value, reads_window,
    set_in, set_names, stepped, widened,
};
use super::meaning::{Flow, Hunted, Row, a_table, boxed, cell, does, is_box, on, seen};
use super::{Keys, Known, Making};
use crate::form::{Order, Predicate, Term, Value as _};
use crate::made::nodes::{lemma_ref_says, says_order};
use crate::made::{dressed, lemma_dressed_plan, says, says_plan};
use crate::session::{Session, refers};
use crate::told::plans::{Ground, Names, ground, has_most, has_plans, lemma_node};
use crate::told::rows::{directions, lemma_filter_on, lemma_map_on, set_on, within};
use crate::told::{gives, kept, true_when, worth};

verus! {

// ---- What is known of a table
/// The keys of the order of a table.
pub ghost enum Ordering {
    /// Columns, and whether each descends.
    By(Seq<(Text, Dir)>),
    /// The keys of a `group`, and what each holds.
    Grouped(Seq<(Text, Option<Kind>)>),
}

/// What is known of a table, as the lowering has it.
pub ghost struct Knows {
    /// No column is the event's.
    pub fresh: bool,
    /// The columns that commands have set since.
    pub defined: Set<Text>,
    /// The keys of its order.
    pub keys: Ordering,
    /// A `sort` or a `top` set that order.
    pub sorted: bool,
    /// The rows are not the events.
    pub capped: bool,
}

/// The same of what the lowering holds.
pub(in crate::s1ql) open spec fn knows(of: Known) -> Knows {
    Knows {
        fresh: of.fresh,
        defined: of.defined@.map_values(|name: String| name@).to_set(),
        keys: match of.keys {
            Keys::Columns(keys) => Ordering::By(keys@.map_values(|k: (String, Dir)| (k.0@, k.1))),
            Keys::Grouped(keys) => Ordering::Grouped(
                keys@.map_values(|k: (String, Option<Kind>)| (k.0@, k.1)),
            ),
        },
        sorted: of.sorted,
        capped: of.capped,
    }
}

/// How each key is ordered: where a `sort` puts a null is open, and a `group` has it first.
pub open spec fn ways_of(s: Hunted, of: Knows) -> Seq<(Dir, Place)> {
    match of.keys {
        Ordering::By(keys) => Seq::new(
            keys.len(),
            |k: int|
                (
                    keys[k].1,
                    if of.sorted {
                        null_place(s, keys[k].1)
                    } else {
                        Place::First
                    },
                ),
        ),
        Ordering::Grouped(keys) => Seq::new(keys.len(), |k: int| (Dir::Asc, Place::First)),
    }
}

/// What a row stands by: "a list of one value is that value in every key", as a read of the
/// column gives it.
pub open spec fn rank_of(s: Hunted, of: Knows, row: Record) -> Seq<Value> {
    match of.keys {
        Ordering::By(keys) => Seq::new(keys.len(), |k: int| one(cell(row, keys[k].0))),
        Ordering::Grouped(keys) => Seq::new(
            keys.len(),
            |k: int| rank_value(s, keys[k].1, one(cell(row, keys[k].0))),
        ),
    }
}

/// A row of the plan as one of the meaning.
pub open spec fn row_of(s: Hunted, of: Knows, row: Record) -> Row {
    Row { cols: row, rank: rank_of(s, of, row) }
}

/// The rows of the plan as a table of the meaning.
pub open spec fn flow_of(s: Hunted, of: Knows, rows: Tuples) -> Flow {
    Flow {
        rows: rows.map_values(|t: Tuple| row_of(s, of, t.row)),
        ways: ways_of(s, of),
        sorted: of.sorted,
        events: !of.capped && !of.fresh,
        clock: !of.fresh && !of.defined.contains("timestamp"@),
    }
}

// ---- A run
/// What a hunt is lowered with.
pub ghost struct Hunting {
    /// The text of the query.
    pub query: Text,
    /// It has `nolimit`.
    pub nolimit: bool,
}

/// What its commands are asked with in a run.
pub open spec fn hunted(g: Ground, of: Hunting) -> Hunted {
    Hunted { env: g.env, own: g.own, query: of.query, run: g.run, nolimit: of.nolimit }
}

/// The plans that a session has names for, in the runs of which something is said: those where a
/// function answers the same for the same values.
pub open spec fn names(of: Session<'_>) -> Names {
    Names { plans: of.named(), once: of.alone(), given: given_of(of.speaks()) }
}

/// What is taken for granted of a run, for a session that speaks a language.
pub open spec fn given_of(speaks: Text) -> spec_fn(Ground) -> bool {
    |g: Ground| speaks == "powerquery"@ && steady(g.env) && replies(g.env) && estimates_some(g.env)
}

/// Whether the engine has an answer for each command, table and function that the module does not
/// say and that says nothing of what comes of a failure: a run that one of them stops gives no
/// rows, of which there is nothing to say.
pub open spec fn replies(e: Env) -> bool {
    forall|a: Ask| a.call.on_failure is None ==> !(#[trigger] (e.boxes)(a) is Fails)
}

/// Whether what the engine estimates of a value is a value: an estimate of a count is no null.
pub open spec fn estimates_some(e: Env) -> bool {
    forall|site: Site, v: Value| !(v is Missing) ==> !(#[trigger] (e.estimates)(site, v) is Missing)
}

/// Whether a plan is read where no element of a list is: a hunt has no plan inside an expression.
pub open spec fn plain(at: Scope) -> bool {
    at.elements == Map::<Text, Value>::empty()
}

/// Whether a module is read for one run: a plan that is evaluated once gives one table, of whichever
/// run a place is. Every place that is reached from `main` is of the run that it is read for, so
/// this is no more than that. It has to be said because [`gives`] is of a value wherever it stands,
/// in places of every run there is, and what an engine picks among ties may go by the place.
pub open spec fn one_run(w: World) -> bool {
    forall|left: nat, name: Text, a: RunId, b: RunId|
        w.module.once.contains(name) && w.module.plans.contains_key(name) ==> #[trigger] once_table(
            w,
            left,
            name,
            a,
        ) == #[trigger] once_table(w, left, name, b)
}

/// The table of a plan that is evaluated once.
pub open spec fn once_table(w: World, left: nat, name: Text, run: RunId) -> Fate<Tuples> {
    gives_table(
        World { left, ..w },
        w.module.plans[name],
        Scope::empty(Site { run, way: seq![Crumb::Plan(name)] }),
    )
}

/// Whether a module has the plans that a session has names for, and is read for one run of which
/// something is said.
pub open spec fn carries(w: World, of: Names) -> bool {
    &&& has_plans(w, of)
    &&& one_run(w)
    &&& forall|i: int| 0 <= i < of.once.len() ==> w.module.once.contains(#[trigger] of.once[i])
}

/// Whether a session has the names of another, and more.
pub open spec fn has_all(more: Names, of: Names) -> bool {
    &&& has_most(more, of)
    &&& of.once.len() <= more.once.len()
    &&& forall|i: int| 0 <= i < of.once.len() ==> #[trigger] of.once[i] == more.once[i]
}

/// Whether the subqueries of a command found these, wherever the command reads them.
pub open spec fn found_at(w: World, terms: Seq<Term>, found: Seq<Value>) -> bool {
    &&& found.len() == terms.len()
    &&& forall|i: int, there: Scope|
        0 <= i < found.len() ==> #[trigger] worth(w, terms[i], there, found[i])
}

/// What `place::Lower` needs to be asked of a row.
pub proof fn lemma_asked(
    lower: place::Lower<'_, '_>,
    of: Hunting,
    w: World,
    here: Scope,
    found: Seq<Value>,
)
    requires
        carries(w, names(*lower.s)),
        lower.query@ == of.query,
        lower.language@ == "powerquery"@,
        plain(here),
        found_at(w, lower.found@, found),
    ensures
        lower.fits(on(hunted(ground(w), of), here.row, found), w, here),
{
    assert((names(*lower.s).given)(ground(w)));
}

// ---- What a plan gives
/// Whether a plan gives a table wherever it stands, and one of which `may` holds. It never stops.
#[verifier::opaque]
pub open spec fn flows(
    j: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(j, p) ==> (#[trigger] gives_table(
            w,
            p,
            at,
        ) matches Ok(rows) && may(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), known, rows),
        ))
}

/// What a plan gives, at one place.
pub proof fn lemma_flows_at(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(j, names, of, known, may),
        carries(w, names),
        plain(at),
        says_plan(j, p),
    ensures
        gives_table(w, p, at) matches Ok(rows) && may(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), known, rows),
        ),
{
    reveal(flows);
}

/// Whether `to` gives a table where `from` gives one, with `does` between the two, for what the
/// subqueries of a command found.
#[verifier::opaque]
pub open spec fn makes(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    does: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
) -> bool {
    forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(w, terms, found)
            ==> #[trigger] made_at(w, p, at, from, found, does)
}

/// The same of one plan at one place.
pub open spec fn made_at(
    w: World,
    p: means::Plan,
    at: Scope,
    from: formal::Json,
    found: Seq<Value>,
    does: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
) -> bool {
    exists|q: means::Plan, here: Scope| #[trigger]
        says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(rows)
            ==> (gives_table(w, p, at) matches Ok(out) && does(w, found, rows, out)))
}

/// A plan made of one that gives a table gives one.
pub proof fn lemma_made(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    does: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
    before: Knows,
    after: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
    more: spec_fn(Hunted, Flow) -> bool,
    found: spec_fn(Hunted, Seq<Value>) -> bool,
)
    requires
        flows(from, names, of, before, may),
        makes(to, from, names, terms, does),
        forall|w: World| #[trigger]
            carries(w, names) ==> exists|values: Seq<Value>| #[trigger]
                found_at(w, terms, values) && found(hunted(ground(w), of), values),
        forall|w: World, values: Seq<Value>, rows: Tuples, out: Tuples|
            carries(w, names) && found(hunted(ground(w), of), values) && may(
                hunted(ground(w), of),
                flow_of(hunted(ground(w), of), before, rows),
            ) && #[trigger] does(w, values, rows, out) ==> more(
                hunted(ground(w), of),
                flow_of(hunted(ground(w), of), after, out),
            ),
    ensures
        flows(to, names, of, after, more),
{
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && more(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), after, rows),
    )) by {
        reveal(makes);
        let values = choose|values: Seq<Value>| #[trigger]
            found_at(w, terms, values) && found(hunted(ground(w), of), values);
        assert(made_at(w, p, at, from, values, does));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(
                rows,
            ) ==> (gives_table(w, p, at) matches Ok(out) && does(w, values, rows, out)));
        lemma_flows_at(w, q, here, from, names, of, before, may);
    }
    reveal(flows);
}

/// One part of a command after another.
pub proof fn lemma_then(
    to: formal::Json,
    mid: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    first: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
    second: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
    both: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
)
    requires
        makes(mid, from, names, terms, first),
        makes(to, mid, names, terms, second),
        forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
            carries(w, names) && #[trigger] first(w, found, rows, some) && #[trigger] second(
                w,
                found,
                some,
                out,
            ) ==> both(w, found, rows, out),
    ensures
        makes(to, from, names, terms, both),
{
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, both) by {
        assert(made_at(w, p, at, mid, found, second));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(mid, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(rows)
                ==> (gives_table(w, p, at) matches Ok(out) && second(w, found, rows, out)));
        assert(made_at(w, q, here, from, found, first));
        let (r, there) = choose|r: means::Plan, there: Scope| #[trigger]
            says_plan(from, r) && plain(there) && (#[trigger] gives_table(w, r, there) matches Ok(
                rows,
            ) ==> (gives_table(w, q, here) matches Ok(out) && first(w, found, rows, out)));
        assert(says_plan(from, r) && gives_table(w, r, there) == gives_table(w, r, there));
    }
}

/// A plan is made of itself.
pub proof fn lemma_itself(
    j: formal::Json,
    names: Names,
    terms: Seq<Term>,
    does: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
)
    requires
        forall|w: World, found: Seq<Value>, rows: Tuples| #[trigger] does(w, found, rows, rows),
    ensures
        makes(j, j, names, terms, does),
{
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(j, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, j, found, does) by {
        assert(says_plan(j, p) && gives_table(w, p, at) == gives_table(w, p, at));
    }
}

/// Less may be said of what a plan is made by.
pub proof fn lemma_made_less(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    does: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
    less: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
)
    requires
        makes(to, from, names, terms, does),
        forall|w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
            carries(w, names) && #[trigger] does(w, found, rows, out) ==> less(w, found, rows, out),
    ensures
        makes(to, from, names, terms, less),
{
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, less) by {
        assert(made_at(w, p, at, from, found, does));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(
                rows,
            ) ==> (gives_table(w, p, at) matches Ok(out) && does(w, found, rows, out)));
        assert(says_plan(from, q) && gives_table(w, q, here) == gives_table(w, q, here));
    }
}

// ---- A plan's place, and its name
/// The place of a plan in the query says nothing of what it gives.
pub proof fn lemma_placed(
    to: formal::Json,
    j: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    does: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool,
)
    requires
        makes(j, from, names, terms, does),
        dressed(to, j),
    ensures
        makes(to, from, names, terms, does),
{
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        lemma_dressed_plan(to, j, p);
        assert(made_at(w, p, at, from, found, does));
    }
}

/// The same of a plan with what may come of it.
pub proof fn lemma_placed_flows(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(from, names, of, known, may),
        dressed(to, from),
    ensures
        flows(to, names, of, known, may),
{
    reveal(flows);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && may(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, rows),
    )) by {
        lemma_dressed_plan(to, from, p);
    }
}

/// Names for more plans change nothing of what a plan gives.
pub proof fn lemma_more_flows(
    j: formal::Json,
    less: Names,
    more: Names,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(j, less, of, known, may),
        has_all(more, less),
    ensures
        flows(j, more, of, known, may),
{
    reveal(flows);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, more) && plain(at) && #[trigger] says_plan(j, p) implies (#[trigger] gives_table(
        w,
        p,
        at,
    ) matches Ok(rows) && may(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, rows),
    )) by {
        lemma_has_less(w, more, less);
    }
}

/// A module that has the plans of more names has those of fewer.
pub proof fn lemma_has_less(w: World, more: Names, less: Names)
    requires
        carries(w, more),
        has_all(more, less),
    ensures
        carries(w, less),
{
    assert((more.given)(ground(w)));
    assert forall|i: int| 0 <= i < less.once.len() implies w.module.once.contains(
        #[trigger] less.once[i],
    ) by {
        assert(less.once[i] == more.once[i]);
    }
    assert forall|i: int| 0 <= i < less.plans.len() implies {
        let one = #[trigger] less.plans[i];
        w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
    } by {
        assert(less.plans[i] == more.plans[i]);
    }
}

// ---- The nodes that go row by row
/// What a filter does to rows.
pub open spec fn kept_by(holds: spec_fn(World, Seq<Value>, Record) -> bool) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        out == kept(rows, |row: Record| holds(w, found, row))
}

/// What a `map` does to rows.
pub open spec fn mapped_by(made: spec_fn(World, Seq<Value>, Record) -> Record) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        out == mapped(rows, |row: Record| made(w, found, row))
}

/// A filter whose condition is true of the rows for which `holds` is.
pub proof fn lemma_filter_makes(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    test: Predicate,
    holds: spec_fn(World, Seq<Value>, Record) -> bool,
)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(to, p) ==> (p matches means::Plan::Filter { input, condition } && says_plan(
                from,
                *input,
            ) && says(test.formal(), condition)),
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] true_when(w, test, here, holds(w, found, here.row)),
    ensures
        makes(to, from, names, terms, kept_by(holds)),
{
    reveal(makes);
    let does = kept_by(holds);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        let input = *p->Filter_input;
        let keep = |row: Record| holds(w, found, row);
        let good = |row: Record| true;
        assert forall|here: Scope|
            within(here, at) && good(here.row) implies #[trigger] crate::told::tells(
            w,
            p->Filter_condition,
            here,
            keep(here.row),
        ) by {
            assert(plain(here) && found_at(w, terms, found));
            assert(true_when(w, test, here, holds(w, found, here.row)));
        }
        lemma_filter_on(w, p, at, keep, good);
        assert(says_plan(from, input) && gives_table(w, input, at.part(0)) == gives_table(
            w,
            input,
            at.part(0),
        ));
    }
}

/// A `map` whose terms have these values on each row.
pub proof fn lemma_map_makes(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    values: spec_fn(World, Seq<Value>, Record) -> Seq<Value>,
    made: spec_fn(World, Seq<Value>, Record) -> Record,
)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(to, p) ==> is_map(p, from, names, terms, values, made),
    ensures
        makes(to, from, names, terms, mapped_by(made)),
{
    reveal(makes);
    let does = mapped_by(made);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        assert(is_map(p, from, names, terms, values, made));
        if let means::Plan::Map { input, set, keep, drop } = p {
            let read = |row: Record| values(w, found, row);
            let good = |row: Record| true;
            assert forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
                w,
                set[k].1,
                here,
                read(here.row)[k],
            ) by {
                assert(plain(here) && found_at(w, terms, found));
                assert(gives(w, set[k].1, here, values(w, found, here.row)[k]));
            }
            lemma_map_on(w, p, at, read, good);
            assert(says_plan(from, *input) && gives_table(w, *input, at.part(0)) == gives_table(
                w,
                *input,
                at.part(0),
            ));
            if let Ok(rows) = gives_table(w, *input, at.part(0)) {
                assert(gives_table(w, p, at)->Ok_0 =~= mapped(
                    rows,
                    |row: Record| made(w, found, row),
                ));
            }
        }
    }
}

/// The rows, each as `made` makes it.
pub open spec fn mapped(rows: Tuples, made: spec_fn(Record) -> Record) -> Tuples {
    rows.map_values(|t: Tuple| Tuple { row: made(t.row), ..t })
}

/// Whether a plan is a `map` of another that makes of each row what `made` says.
pub open spec fn is_map(
    p: means::Plan,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    values: spec_fn(World, Seq<Value>, Record) -> Seq<Value>,
    made: spec_fn(World, Seq<Value>, Record) -> Record,
) -> bool {
    p matches means::Plan::Map { input, set, keep, drop } && {
        &&& says_plan(from, *input)
        &&& forall|w: World, here: Scope, found: Seq<Value>, k: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= k
                < set.len() ==> #[trigger] gives(w, set[k].1, here, values(w, found, here.row)[k])
        &&& forall|w: World, found: Seq<Value>, row: Record| #[trigger]
            made(w, found, row) == set_on(row, set, keep, drop, values(w, found, row))
    }
}

// ---- A plan under a name of its own
/// A reference to a plan gives what the plan does, where the plan has the last name that the
/// session gave.
pub proof fn lemma_named_flows(
    j: formal::Json,
    r: formal::Json,
    name: Text,
    less: Names,
    more: Names,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(j, less, of, known, may),
        refers(r, name),
        has_all(more, less),
        more.plans.len() == less.plans.len() + 1,
        more.plans.last() == (name, j),
    ensures
        flows(r, more, of, known, may),
{
    reveal(flows);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, more) && plain(at) && #[trigger] says_plan(r, p) implies (#[trigger] gives_table(
        w,
        p,
        at,
    ) matches Ok(rows) && may(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, rows),
    )) by {
        assert("plan"@ != "node"@) by {
            reveal_strlit("node");
            reveal_strlit("plan");
        }
        lemma_node(r, "ref"@, seq![("plan"@, formal::Json::Str(name))]);
        assert(seq![("plan"@, formal::Json::Str(name))][0].0 == "plan"@);
        lemma_ref_says(r, p);
        ref_is(w, p, at);
        let last = more.plans.len() - 1;
        assert(more.plans[last] == (name, j));
        let deeper = w.deeper();
        assert(carries(deeper, less)) by {
            lemma_has_less(w, more, less);
            assert(carries(w, less));
            assert forall|i: int| 0 <= i < less.once.len() implies deeper.module.once.contains(
                #[trigger] less.once[i],
            ) by {
                assert(w.module.once.contains(less.once[i]));
            }
            assert forall|i: int| 0 <= i < less.plans.len() implies {
                let one = #[trigger] less.plans[i];
                deeper.module.plans.contains_key(one.0) && says_plan(
                    one.1,
                    deeper.module.plans[one.0],
                )
            } by {
                assert(less.plans[i] == more.plans[i]);
            }
            assert forall|left: nat, name: Text, a: RunId, b: RunId|
                w.module.once.contains(name) && w.module.plans.contains_key(
                    name,
                ) implies #[trigger] once_table(deeper, left, name, a) == #[trigger] once_table(
                deeper,
                left,
                name,
                b,
            ) by {
                assert(World { left, ..deeper } == World { left, ..w });
                assert(once_table(w, left, name, a) == once_table(w, left, name, b));
            }
        }
        let there = if w.module.once.contains(name) {
            Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(name)] })
        } else {
            Scope { site: at.site.at(Crumb::Plan(name)), ..at }
        };
        assert(plain(there)) by {
            assert(Scope::empty(there.site).elements =~= Map::<Text, Value>::empty());
        }
        assert(says_plan(j, w.module.plans[name]));
        assert(gives_table(deeper, w.module.plans[name], there) is Ok);
        assert(ground(deeper) == ground(w));
    }
}

/// What `Session::eased` leaves is the plan, which may have a name now.
pub proof fn lemma_eased(
    from: formal::Json,
    to: formal::Json,
    was: Session<'_>,
    is: Session<'_>,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(from, names(was), of, known, may),
        is.speaks() == was.speaks(),
        is.alone() == was.alone(),
        to == from && is.named() == was.named() || exists|name: Text|
            is.named() == was.named().push((name, from)) && #[trigger] refers(to, name),
    ensures
        flows(to, names(is), of, known, may),
        has_all(names(is), names(was)),
{
    if to == from && is.named() == was.named() {
        lemma_more_flows(from, names(was), names(is), of, known, may);
    } else {
        let name = choose|name: Text|
            is.named() == was.named().push((name, from)) && #[trigger] refers(to, name);
        lemma_named_flows(from, to, name, names(was), names(is), of, known, may);
    }
}

// ---- The columns of the lowering's own
/// Whether a column is one that the lowering writes beside those of a command: `$sort0`, `$keep1`.
/// The event's time, what an expression reads of the table and an aggregate inside an assignment
/// are the hunt's.
pub open spec fn is_ours(name: Text) -> bool {
    own(name) && name != "$time"@ && !starts(name, "$table"@) && !starts(name, "$agg"@)
}

/// Whether a text starts with another.
pub open spec fn starts(text: Text, with: Text) -> bool {
    with.len() <= text.len() && text.take(with.len() as int) == with
}

/// A name of the lowering's with a number after it.
pub open spec fn nth_name(what: Text, n: nat) -> Text {
    what + decimal(n)
}

/// Whether a table is another with columns of the lowering's own set beside the others: the same
/// rows in the same places, which stand by the same.
pub open spec fn beside(s: Hunted, k: Knows, l: Knows, rows: Tuples, out: Tuples) -> bool {
    let (a, b) = (flow_of(s, k, rows), flow_of(s, l, out));
    &&& b == (Flow { rows: b.rows, ..a })
    &&& out.len() == rows.len()
    &&& forall|i: int| 0 <= i < out.len() ==> (#[trigger] b.rows[i]).rank == a.rows[i].rank
    &&& forall|i: int, name: Text|
        0 <= i < out.len() && !is_ours(name) ==> #[trigger] value_at(out[i].row, name) == value_at(
            rows[i].row,
            name,
        )
}

/// The same, as what one plan makes of another.
pub open spec fn puts_beside(of: Hunting, k: Knows, l: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        beside(hunted(ground(w), of), k, l, rows, out)
}

/// Whether the keys of an order are columns that a table can have: one of a `group` is a name of
/// the query's, and one of an order that is written too or is the lowering's. No `sort` has set
/// the order of a `group`.
pub open spec fn neat(of: Knows) -> bool {
    match of.keys {
        Ordering::By(keys) => forall|k: int|
            0 <= k < keys.len() ==> neat_key(#[trigger] keys[k].0, k),
        Ordering::Grouped(keys) => !of.sorted && forall|k: int|
            0 <= k < keys.len() ==> is_plain((#[trigger] keys[k]).0),
    }
}

/// Whether a name may be that of the key at `k` of an order. One of the lowering's has no dot
/// and is no `$value` or `$lookup`, which a command writes for itself, and a `$keep` has the
/// number of its place: no key is copied over another.
pub open spec fn neat_key(name: Text, k: int) -> bool {
    &&& is_ours(name) || is_plain(name)
    &&& is_ours(name) ==> !name.contains('.') && !starts(name, "$value"@) && !starts(
        name,
        "$lookup"@,
    )
    &&& starts(name, "$keep"@) ==> name == nth_name("$keep"@, k as nat)
}

/// Whether a column of the lowering's own may be the key at `k` of an order.
pub open spec fn is_key(name: Text, k: int) -> bool {
    is_ours(name) && neat_key(name, k)
}

/// The names that the lowering makes for the keys of an order may be those of keys.
pub proof fn lemma_made_name(what: Text, k: nat)
    requires
        what == "$sort"@ || what == "$order"@ || what == "$keep"@,
    ensures
        is_ours(nth_name(what, k)),
        neat_key(nth_name(what, k), k as int),
{
    reveal_strlit("$sort");
    reveal_strlit("$order");
    reveal_strlit("$keep");
    reveal_strlit("$time");
    reveal_strlit("$table");
    reveal_strlit("$agg");
    lemma_decimal(k);
    let name = nth_name(what, k);
    let digits = decimal(k);
    assert(name[0] == what[0] && name[1] == what[1]);
    assert(name != "$time"@) by {
        assert("$time"@[1] == 't');
    }
    assert(!starts(name, "$table"@)) by {
        assert("$table"@[1] == 't');
        if starts(name, "$table"@) {
            assert(name.take(6)[1] == name[1]);
        }
    }
    assert(!starts(name, "$agg"@)) by {
        assert("$agg"@[1] == 'a');
        if starts(name, "$agg"@) {
            assert(name.take(4)[1] == name[1]);
        }
    }
    assert(!name.contains('.')) by {
        assert forall|i: int| 0 <= i < name.len() implies name[i] != '.' by {
            if i < what.len() {
                assert(name[i] == what[i]);
            } else {
                assert(name[i] == digits[i - what.len()]);
            }
        }
    }
    assert(!starts(name, "$value"@)) by {
        reveal_strlit("$value");
        assert("$value"@[1] == 'v');
        if starts(name, "$value"@) {
            assert(name.take(6)[1] == name[1]);
        }
    }
    assert(!starts(name, "$lookup"@)) by {
        reveal_strlit("$lookup");
        assert("$lookup"@[1] == 'l');
        if starts(name, "$lookup"@) {
            assert(name.take(7)[1] == name[1]);
        }
    }
    if starts(name, "$keep"@) {
        assert("$keep"@[1] == 'k');
        assert(name.take(5)[1] == name[1]);
        assert(what == "$keep"@);
    }
}

/// Whether a name is one that a command of a query may give a column.
pub open spec fn is_plain(name: Text) -> bool {
    name.len() > 0 && name[0] != '$'
}

/// What is known of a table once the keys of a `group` are columns of their own.
pub open spec fn put_in_order(of: Knows) -> Knows {
    match of.keys {
        Ordering::By(_) => of,
        Ordering::Grouped(keys) => Knows {
            keys: Ordering::By(
                Seq::new(keys.len(), |k: int| (nth_name("$order"@, k as nat), Dir::Asc)),
            ),
            ..of
        },
    }
}

/// Whether an order is that of a table: each key is read as the value that a row stands by.
pub open spec fn orders(order: Order, names: Names, of: Hunting, known: Knows) -> bool {
    &&& known.keys matches Ordering::By(keys) && order.0@.len() == keys.len()
    &&& forall|w: World, here: Scope, k: int|
        carries(w, names) && 0 <= k < order.0@.len() ==> #[trigger] worth(
            w,
            order.0@[k].0,
            here,
            rank_of(hunted(ground(w), of), known, here.row)[k],
        )
    &&& forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
        #![trigger carries(w, names), says_order(order.formal(), o)]
        carries(w, names) && says_order(order.formal(), o) ==> (o matches means::Choice::Set(keys)
            && directions(w.env, keys) == ways_of(hunted(ground(w), of), known))
}

// ---- What a command makes
/// Whether each row of `out` has beside the columns of `rows` what the expressions of a command
/// read of the whole table.
pub open spec fn widens(of: Hunting, windows: Seq<Window>, k: Knows, l: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        {
            let s = hunted(ground(w), of);
            widened(s, windows, found, flow_of(s, k, rows), flow_of(s, l, out))
        }
}

/// Whether `out` is what a command that is no box makes of a table with its windows.
pub open spec fn does_so(of: Hunting, what: Does, k: Knows, l: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        {
            let s = hunted(ground(w), of);
            does(s, what, found, flow_of(s, k, rows), flow_of(s, l, out))
        }
}

/// Whether `out` is what a command makes of `rows`, for what its subqueries found.
pub open spec fn commands(of: Hunting, stage: Stage, k: Knows, l: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        {
            let s = hunted(ground(w), of);
            one_command(s, stage, found, flow_of(s, k, rows), flow_of(s, l, out))
        }
}

/// What a command gives once its subqueries have found their values (`meaning::command`).
pub open spec fn one_command(
    s: Hunted,
    stage: Stage,
    found: Seq<Value>,
    before: Flow,
    after: Flow,
) -> bool {
    if is_box(stage, before) {
        boxed(after)
    } else {
        exists|wide: Flow| #[trigger]
            a_table(wide) && widened(s, stage.windows@, found, before, wide) && does(
                s,
                stage.does,
                found,
                wide,
                after,
            )
    }
}

/// The windows of a command, and then the command.
pub proof fn lemma_commands(
    to: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    k: Knows,
    l: Knows,
    m: Knows,
)
    requires
        makes(wide, from, names, terms, widens(of, stage.windows@, k, l)),
        makes(to, wide, names, terms, does_so(of, stage.does, l, m)),
        forall|before: Flow| !is_box(stage, before),
    ensures
        makes(to, from, names, terms, commands(of, stage, k, m)),
{
    let (first, then, both) = (
        widens(of, stage.windows@, k, l),
        does_so(of, stage.does, l, m),
        commands(of, stage, k, m),
    );
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
        carries(w, names) && #[trigger] first(w, found, rows, some) && #[trigger] then(
            w,
            found,
            some,
            out,
        ) implies both(w, found, rows, out) by {
        let s = hunted(ground(w), of);
        assert(a_table(flow_of(s, l, some)));
    }
    lemma_then(to, wide, from, names, terms, first, then, both);
}

// ---- Steps that change only what is the lowering's own
/// Tables that the windows of a command made may have columns of the lowering's own set after.
pub proof fn lemma_widened_beside(
    s: Hunted,
    windows: Seq<Window>,
    found: Seq<Value>,
    k: Knows,
    l: Knows,
    m: Knows,
    rows: Tuples,
    some: Tuples,
    out: Tuples,
)
    requires
        widened(s, windows, found, flow_of(s, k, rows), flow_of(s, l, some)),
        beside(s, l, m, some, out),
        forall|i: int| 0 <= i < windows.len() ==> !is_ours((#[trigger] windows[i]).column@),
    ensures
        widened(s, windows, found, flow_of(s, k, rows), flow_of(s, m, out)),
{
    let (from, wide, last) = (flow_of(s, k, rows), flow_of(s, l, some), flow_of(s, m, out));
    let (steps, tables) = choose|steps: Seq<nat>, tables: Seq<Flow>| #[trigger]
        made_in(s, windows, found, steps, tables) && tables[0] == from && tables.last() == wide;
    let more = tables.push(last);
    let end = (tables.len() - 1) as nat;
    let which = Seq::new(some.len(), |i: int| i);
    assert(is_order(which, wide.rows.len()));
    assert(one_step(s, windows, found, steps, end, wide, last, which)) by {
        assert forall|i: int, name: Text|
            0 <= i < last.rows.len() && (seen(name) || is_window(windows, name)) && !set_in(
                windows,
                steps,
                end,
                name,
            ) implies #[trigger] value_at(last.rows[i].cols, name) == value_at(
            wide.rows[which[i]].cols,
            name,
        ) by {
            assert(!is_ours(name));
            assert(value_at(out[i].row, name) == value_at(some[i].row, name));
        }
        assert forall|j: int| 0 <= j < windows.len() implies steps[j] != end by {
            assert(steps[j] + 1 < tables.len());
        }
    }
    assert(made_in(s, windows, found, steps, more)) by {
        assert forall|t: nat| t + 1 < more.len() implies #[trigger] stepped(
            s,
            windows,
            found,
            steps,
            t,
            more[t as int],
            more[t as int + 1],
        ) by {
            if t < end {
                assert(more[t as int] == tables[t as int] && more[t as int + 1] == tables[t as int
                    + 1]);
                assert(stepped(
                    s,
                    windows,
                    found,
                    steps,
                    t,
                    tables[t as int],
                    tables[t as int + 1],
                ));
            } else {
                assert(more[t as int] == wide && more[t as int + 1] == last);
            }
        }
        assert forall|j: int| 0 <= j < windows.len() implies #[trigger] steps[j] + 1
            < more.len() by {
            assert(steps[j] + 1 < tables.len());
        }
    }
}

/// A table that no window has changed yet.
pub proof fn lemma_not_widened(s: Hunted, found: Seq<Value>, f: Flow)
    ensures
        widened(s, Seq::empty(), found, f, f),
{
    assert(made_in(s, Seq::empty(), found, Seq::empty(), seq![f]));
}

// ---- What the lowering of a command is told and says
/// The hunt that a lowering is of.
pub(in crate::s1ql) open spec fn hunting(me: Making<'_, '_>) -> Hunting {
    Hunting { query: me.query@, nolimit: me.nolimit }
}

/// What it is told and asks for names.
pub(in crate::s1ql) open spec fn session_of<'q>(me: Making<'_, 'q>) -> Session<'q> {
    *me.session
}

/// The plans that it has names for.
pub(in crate::s1ql) open spec fn names_of(me: Making<'_, '_>) -> Names {
    names(session_of(me))
}

/// Whether a lowering went on with no name for another plan.
#[verifier::prophetic]
pub(in crate::s1ql) open spec fn goes_on(now: Making<'_, '_>, was: Making<'_, '_>) -> bool {
    &&& *final(now.session) == *final(was.session)
    &&& now.query == was.query
    &&& now.nolimit == was.nolimit
    &&& now.session.named() == was.session.named()
    &&& now.session.alone() == was.session.alone()
    &&& now.session.speaks() == was.session.speaks()
}

/// Whether a term is worth what an expression that only copies, orders or is a key is.
pub(in crate::s1ql) open spec fn gives_kept(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    r: Term,
    of: Part,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            r,
            here,
            meaning::kept(on(hunted(ground(w), hunting(me)), here.row, found), of),
        )
}

/// The same of one that is computed with.
pub(in crate::s1ql) open spec fn gives_value(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    r: Term,
    of: Part,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            r,
            here,
            meaning::value(on(hunted(ground(w), hunting(me)), here.row, found), of),
        )
}

/// Whether a predicate is true of the rows that an expression is true of. `alone` is as
/// `meaning::holds` has it.
pub(in crate::s1ql) open spec fn meets(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    r: Predicate,
    of: Part,
    alone: bool,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] true_when(
            w,
            r,
            here,
            meaning::holds(on(hunted(ground(w), hunting(me)), here.row, found), of, alone),
        )
}

/// What the reader of a hunt sees to of what a command reads of the whole table: each has a
/// column of its own, `$table0` and so on, and reads only those before it. Only a count has no
/// expression (`overall_count()`): every other function is read with its one argument. There is no
/// `running_min` and no `running_max`.
pub open spec fn windows_read(of: Seq<Window>) -> bool {
    &&& forall|k: int|
        0 <= k < of.len() && !((#[trigger] of[k]).gives is Count) ==> of[k].of is Some
    &&& forall|k: int|
        0 <= k < of.len() && ((#[trigger] of[k]).gives is Min || of[k].gives is Max)
            ==> !of[k].so_far
    &&& forall|k: int| 0 <= k < of.len() ==> starts((#[trigger] of[k]).column@, "$table"@)
    &&& forall|j: int, k: int|
        0 <= j < k < of.len() ==> (#[trigger] of[j]).column@ != (#[trigger] of[k]).column@
    &&& forall|k: int, j: int|
        0 <= k < of.len() && 0 <= j < of.len() && #[trigger] reads_window(of, k, j) ==> j < k
}

/// Whether what is known of a table is that of another, but that the keys of a `group` may be
/// columns now.
pub open spec fn may_be_put(k: Knows, l: Knows) -> bool {
    l == k || l == put_in_order(k)
}

/// Whether an order reads none of the columns that a command sets: none is a key, or the start of
/// one up to a `.`.
pub open spec fn keeps_order(of: Knows, names: Seq<String>) -> bool {
    match of.keys {
        Ordering::By(keys) => forall|k: int, i: int|
            0 <= k < keys.len() && 0 <= i < names.len() ==> !#[trigger] read_from(
                keys[k].0,
                names[i]@,
            ),
        Ordering::Grouped(keys) => forall|k: int, i: int|
            0 <= k < keys.len() && 0 <= i < names.len() ==> !#[trigger] read_from(
                keys[k].0,
                names[i]@,
            ),
    }
}

// ---- What a part of a query reads
/// Whether a name, as a part reads it, is read from no column of the lowering's own.
pub open spec fn read_name(name: Text) -> bool {
    forall|column: Text| #[trigger] read_from(name, column) ==> !is_ours(column)
}

/// What is asked of the names that a part reads: none is read from a column of the lowering's
/// own. The names that the reader makes itself are `$time`, `$table0` and `$agg0`. A query can write
/// another with an escape (`\$sort0`), which the reader does not refuse yet (#5731): of such a query
/// nothing is claimed.
pub open spec fn reads_written(of: Part) -> bool
    decreases of, 1nat,
{
    match of.says {
        Says::Field(name) => read_name(column_of(name@)),
        Says::Column(name, _) => read_name(name@),
        Says::All(parts)
        | Says::Any(parts)
        | Says::Each(_, parts)
        | Says::Call(_, _, parts) => each_reads_written(parts@),
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => reads_written(*of),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => reads_written(*a)
            && reads_written(*b),
        Says::Choose(when, a, b) => reads_written(*when) && reads_written(*a) && reads_written(*b),
        Says::Compare(of, _, Against::Part(with)) => reads_written(*of) && reads_written(*with),
        Says::Compare(of, _, Against::List(_)) => reads_written(*of),
        _ => true,
    }
}

/// The same of each.
pub open spec fn each_reads_written(of: Seq<Part>) -> bool
    decreases of, 0nat,
{
    forall|i: int| 0 <= i < of.len() ==> reads_written(#[trigger] of[i])
}

// ---- `filter`
/// A filter of the rows that an expression is true of is what `filter` makes of a table.
pub proof fn lemma_filtered(
    to: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    test: Predicate,
    part: Part,
    known: Knows,
)
    requires
        dressed(to, bare),
        forall|p: means::Plan| #[trigger]
            says_plan(bare, p) ==> (p matches means::Plan::Filter { input, condition } && says_plan(
                from,
                *input,
            ) && says(test.formal(), condition)),
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] true_when(
                w,
                test,
                here,
                meaning::holds(on(hunted(ground(w), of), here.row, found), part, true),
            ),
    ensures
        makes(to, from, names, terms, does_so(of, Does::Filter(part), known, known)),
{
    let holds = |w: World, found: Seq<Value>, row: Record|
        meaning::holds(on(hunted(ground(w), of), row, found), part, true);
    lemma_filter_makes(bare, from, names, terms, test, holds);
    lemma_placed(to, bare, from, names, terms, kept_by(holds));
    let so = does_so(of, Does::Filter(part), known, known);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        carries(w, names) && #[trigger] kept_by(holds)(w, found, rows, out) implies so(
        w,
        found,
        rows,
        out,
    ) by {
        let s = hunted(ground(w), of);
        let keep = |row: Record| holds(w, found, row);
        lemma_kept_rows(
            s,
            known,
            rows,
            keep,
            |r: Row| meaning::holds(on(s, r.cols, found), part, true),
        );
        assert(flow_of(s, known, out) == filtered(s, part, found, true, flow_of(s, known, rows)));
    }
    lemma_made_less(to, from, names, terms, kept_by(holds), so);
}

/// The rows that are kept are kept of the table that they are.
pub proof fn lemma_kept_rows(
    s: Hunted,
    known: Knows,
    rows: Tuples,
    keep: spec_fn(Record) -> bool,
    holds: spec_fn(Row) -> bool,
)
    requires
        forall|r: Row| #[trigger] holds(r) == keep(r.cols),
    ensures
        flow_of(s, known, kept(rows, keep)).rows == flow_of(s, known, rows).rows.filter(holds),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let all = flow_of(s, known, rows).rows;
    if rows.len() == 0 {
        assert(kept(rows, keep) =~= Seq::<Tuple>::empty());
        assert(all.filter(holds) =~= Seq::<Row>::empty());
    } else {
        let less = rows.drop_last();
        lemma_kept_rows(s, known, less, keep, holds);
        assert(all.drop_last() =~= flow_of(s, known, less).rows);
        assert(all.last() == row_of(s, known, rows.last().row));
        assert(flow_of(s, known, kept(rows, keep)).rows =~= all.filter(holds));
    }
}

// ---- What is known after a command
/// A table whose columns a command made.
pub open spec fn new_table(capped: bool) -> Knows {
    Knows {
        fresh: true,
        defined: Set::empty(),
        keys: Ordering::By(Seq::empty()),
        sorted: false,
        capped,
    }
}

/// The keys of an order after a command that keeps no other columns: one of the lowering's own
/// stays, and another is copied to one.
pub open spec fn carried(of: Ordering) -> Seq<(Text, Dir)> {
    match of {
        Ordering::By(keys) => Seq::new(
            keys.len(),
            |k: int|
                if is_ours(keys[k].0) {
                    keys[k]
                } else {
                    (nth_name("$keep"@, k as nat), keys[k].1)
                },
        ),
        Ordering::Grouped(keys) => Seq::new(
            keys.len(),
            |k: int| (nth_name("$keep"@, k as nat), Dir::Asc),
        ),
    }
}

/// What is known after a command that is no box.
pub open spec fn after_knows(of: Knows, does: Does) -> Knows {
    match does {
        Does::Filter(_) | Does::Unlimited => of,
        Does::Columns(sets) => Knows {
            defined: set_names(sets@).to_set(),
            keys: Ordering::By(carried(of.keys)),
            sorted: of.sorted,
            ..new_table(of.capped)
        },
        Does::Let(sets, _) => Knows { defined: of.defined.union(set_names(sets@).to_set()), ..of },
        Does::Group(group) => Knows {
            keys: Ordering::Grouped(
                group.by@.map_values(|x: hunt::Set| (x.name@, meaning::kind_of(x.value))),
            ),
            ..new_table(true)
        },
        Does::Top(top) => Knows {
            keys: Ordering::By(seq![(top.score.column@, Dir::Desc)]),
            sorted: true,
            ..new_table(true)
        },
        Does::Sort(keys) => Knows {
            keys: Ordering::By(
                Seq::new(
                    keys@.len(),
                    |k: int|
                        (
                            nth_name("$sort"@, k as nat),
                            if keys@[k].1 {
                                Dir::Desc
                            } else {
                                Dir::Asc
                            },
                        ),
                ),
            ),
            sorted: true,
            capped: true,
            ..of
        },
        Does::Limit(_) => Knows { capped: true, ..of },
        Does::Parse(_, pieces) => Knows {
            defined: of.defined.union(column_names(pieces@).to_set()),
            ..of
        },
        Does::Lookup(lookup) => Knows {
            defined: of.defined.union(
                lookup.taken@.map_values(|x: (String, String)| x.1@).to_set(),
            ),
            ..of
        },
        Does::Save(_) | Does::Unread(_) => new_table(true),
    }
}

} // verus!
