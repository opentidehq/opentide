//! What a chain of commands gives, one command at a time, though the session cuts
//! a long plan into named ones while it is made.
//!
//! A lowering says `makes(named, plan, claim)` of the plan it has so far: in every
//! module that carries the named plans, the plan's table is as `claim` says. Each
//! command turns the claim of its input into the claim of its output (`then`).
//!
//! What is proved: a plan with a name, and `Session::eased`, give what the plan
//! itself gives; a filter, a `map` and a `keep` with an order say their claim from
//! their input's; and the module of `finish_boxing` gives in `main` what was said
//! of the whole query. Of no language.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{rows_of, world};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::member;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Crumb, Run, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::ref_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rows::{
    directions, is_sorted, lemma_filter_within, lemma_keep_sorted_tells, lemma_map_tells, set_on,
    within,
};
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_map_says, lemma_ref_says};
#[cfg(verus_keep_ghost)]
use crate::made::{
    dressed, each_pair, lemma_dressed_plan, lemma_under, module_says, says, says_plan,
};
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};

verus! {

/// What is said of the table of a plan, in the terms of a run of a module: its
/// environment, the module and the run. Nothing of where in the module the plan
/// stands, so it says the same of a plan and of the `ref` that names it.
pub type Claim = spec_fn(Env, means::Module, Run, Fate<Table>) -> bool;

/// What a command says of its output's table, given its input's rows.
pub type Step = spec_fn(Env, means::Module, Run, Table, Fate<Table>) -> bool;

/// Where the plans of a query's chain are read: no row around them, no side, no
/// parameter and no element. `at.part(0)` is such a place when `at` is, and so is
/// the place inside a `ref`.
pub open spec fn plain(at: Scope) -> bool {
    at == Scope::empty(at.site)
}

/// Where the terms of a command of the chain are read: the same, on any row.
pub open spec fn bare(here: Scope) -> bool {
    here.of == Map::<Text, Record>::empty() && here.params == Map::<Text, Value>::empty()
        && here.elements == Map::<Text, Value>::empty()
}

/// Whether a module has each of these plans under its name.
pub open spec fn carries(m: means::Module, named: Seq<(Text, formal::Json)>) -> bool {
    forall|i: int|
        0 <= i < named.len() ==> m.plans.contains_key((#[trigger] named[i]).0) && says_plan(
            named[i].1,
            m.plans[named[i].0],
        )
}

/// A world where the plans of a chain are read: its module carries them, and as
/// many `ref`s may still be followed as there are.
pub open spec fn reads_in(w: World, named: Seq<(Text, formal::Json)>) -> bool {
    carries(w.module, named) && admits(w.module, w.env) && w.left >= named.len()
}

/// Whether what is claimed holds of the table of a plan, wherever a chain reads it.
pub open spec fn makes(named: Seq<(Text, formal::Json)>, plan: formal::Json, claim: Claim) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        reads_in(w, named) && says_plan(plan, p) && plain(at) ==> claim(
            w.env,
            w.module,
            w.run,
            #[trigger] table(w, p, at),
        )
}

/// No two plans have one name, and none has the name of the query's own.
pub open spec fn differ(named: Seq<(Text, formal::Json)>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0
    &&& !is_named(named, "main"@)
}

/// Whether a session has the plans of an earlier one, and maybe more behind them.
pub open spec fn longer(named: Seq<(Text, formal::Json)>, more: Seq<(Text, formal::Json)>) -> bool {
    named.len() <= more.len() && forall|i: int|
        0 <= i < named.len() ==> (#[trigger] more[i]) == named[i]
}

/// A plan with one more name of its own keeps the names different.
pub proof fn lemma_differ_push(named: Seq<(Text, formal::Json)>, name: Text, plan: formal::Json)
    requires
        differ(named),
        !is_named(named, name),
        name != "main"@,
    ensures
        differ(named.push((name, plan))),
{
    let more = named.push((name, plan));
    assert forall|i: int, j: int| 0 <= i < j < more.len() implies (#[trigger] more[i]).0 != (
    #[trigger] more[j]).0 by {
        assert(more[i] == named[i]);
        if j == named.len() {
            assert(named[i].0 != name);
        } else {
            assert(more[j] == named[j]);
        }
    }
    if is_named(more, "main"@) {
        let i = choose|i: int| 0 <= i < more.len() && (#[trigger] more[i]).0 == "main"@;
        assert(more[i] == named[i]);
    }
}

/// What is made with fewer plans is made with more.
pub proof fn lemma_longer(
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    plan: formal::Json,
    claim: Claim,
)
    requires
        longer(named, more),
        makes(named, plan, claim),
    ensures
        makes(more, plan, claim),
{
    assert forall|w: World, p: means::Plan, at: Scope|
        reads_in(w, more) && says_plan(plan, p) && plain(at) implies claim(
        w.env,
        w.module,
        w.run,
        #[trigger] table(w, p, at),
    ) by {
        assert forall|i: int| 0 <= i < named.len() implies w.module.plans.contains_key(
            (#[trigger] named[i]).0,
        ) && says_plan(named[i].1, w.module.plans[named[i].0]) by {
            assert(more[i] == named[i]);
        }
        assert(reads_in(w, named));
    }
}

/// A claim that follows from a claim is made too.
pub proof fn lemma_weaker(
    named: Seq<(Text, formal::Json)>,
    plan: formal::Json,
    claim: Claim,
    then: Claim,
)
    requires
        makes(named, plan, claim),
        forall|e: Env, m: means::Module, run: Run, t: Fate<Table>|
            admits(m, e) && #[trigger] claim(e, m, run, t) ==> then(e, m, run, t),
    ensures
        makes(named, plan, then),
{
    assert forall|w: World, p: means::Plan, at: Scope|
        reads_in(w, named) && says_plan(plan, p) && plain(at) implies then(
        w.env,
        w.module,
        w.run,
        #[trigger] table(w, p, at),
    ) by {
        assert(claim(w.env, w.module, w.run, table(w, p, at)));
    }
}

/// Where a plan is written says nothing of its table: `.at(..)`.
pub proof fn lemma_at(
    named: Seq<(Text, formal::Json)>,
    plan: formal::Json,
    put: formal::Json,
    claim: Claim,
)
    requires
        makes(named, plan, claim),
        dressed(put, plan),
    ensures
        makes(named, put, claim),
{
    assert forall|w: World, p: means::Plan, at: Scope|
        reads_in(w, named) && says_plan(put, p) && plain(at) implies claim(
        w.env,
        w.module,
        w.run,
        #[trigger] table(w, p, at),
    ) by {
        lemma_dressed_plan(put, plan, p);
    }
}

/// A `ref` to a plan of a name of its own gives what the plan gives, whether the
/// plan is evaluated once or each time.
pub proof fn lemma_ref(
    named: Seq<(Text, formal::Json)>,
    name: Text,
    plan: formal::Json,
    r: formal::Json,
    claim: Claim,
)
    requires
        makes(named, plan, claim),
        refers(r, name),
    ensures
        longer(named, named.push((name, plan))),
        makes(named.push((name, plan)), r, claim),
{
    let more = named.push((name, plan));
    assert(longer(named, more));
    reveal_strlit("node");
    reveal_strlit("plan");
    let members = seq![("node"@, formal::Json::Str("ref"@)), ("plan"@, formal::Json::Str(name))];
    assert(seq![("node"@, formal::Json::Str("ref"@))] + seq![("plan"@, formal::Json::Str(name))]
        =~= members);
    assert("node"@[0] != "plan"@[0]);
    lemma_under(members, "node"@, 0);
    lemma_under(members, "plan"@, 1);
    assert forall|w: World, p: means::Plan, at: Scope|
        reads_in(w, more) && says_plan(r, p) && plain(at) implies claim(
        w.env,
        w.module,
        w.run,
        #[trigger] table(w, p, at),
    ) by {
        lemma_ref_says(r, p);
        assert(p == means::Plan::Ref { plan: name });
        assert(more[named.len() as int] == (name, plan));
        let q = w.module.plans[name];
        assert(w.module.plans.contains_key(name) && says_plan(plan, q));
        let inside = if w.module.once.contains(name) {
            Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(name)] })
        } else {
            Scope { site: at.site.at(Crumb::Plan(name)), ..at }
        };
        ref_is(w, p, at);
        assert(table(w, p, at) == table(w.deeper(), q, inside));
        assert(plain(inside));
        // Inside the `ref` there is one plan less to follow, and one less needed.
        assert forall|i: int| 0 <= i < named.len() implies w.module.plans.contains_key(
            (#[trigger] named[i]).0,
        ) && says_plan(named[i].1, w.module.plans[named[i].0]) by {
            assert(more[i] == named[i]);
        }
        assert(reads_in(w.deeper(), named));
        assert(claim(w.env, w.module, w.run, table(w.deeper(), q, inside)));
    }
}

/// What `Session::eased` gives makes what the plan it was given makes. The second
/// requirement is what `eased` ensures.
pub proof fn lemma_eased(
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    plan: formal::Json,
    r: formal::Json,
    claim: Claim,
)
    requires
        makes(named, plan, claim),
        r == plan && more == named || exists|name: Text|
            !is_named(named, name) && name != "main"@ && more == named.push((name, plan))
                && #[trigger] refers(r, name),
    ensures
        longer(named, more),
        makes(more, r, claim),
        differ(named) ==> differ(more),
{
    if !(r == plan && more == named) {
        let name = choose|name: Text|
            !is_named(named, name) && name != "main"@ && more == named.push((name, plan))
                && #[trigger] refers(r, name);
        lemma_ref(named, name, plan, r, claim);
        if differ(named) {
            lemma_differ_push(named, name, plan);
        }
    }
}

/// The claim of a command's output: where the run is one that `takes` has, its
/// input makes some table by the claim `before`, and it stops where that does, or
/// says of its rows what `step` says.
pub open spec fn then(takes: spec_fn(Env) -> bool, before: Claim, step: Step) -> Claim {
    |e: Env, m: means::Module, run: Run, t: Fate<Table>|
        takes(e) ==> exists|of: Fate<Table>| #[trigger]
            before(e, m, run, of) && follows(step, e, m, run, of, t)
}

/// A command stops where its input does, and says of the input's rows what `step`
/// says.
pub open spec fn follows(
    step: Step,
    e: Env,
    m: means::Module,
    run: Run,
    of: Fate<Table>,
    t: Fate<Table>,
) -> bool {
    match of {
        Err(stop) => t == Err::<Table, Stop>(stop),
        Ok(rows) => step(e, m, run, rows, t),
    }
}

/// Any command that is a node on top of its input: where what it gives follows
/// from what the input gives, it makes `then` of the input's claim.
pub proof fn lemma_then(
    named: Seq<(Text, formal::Json)>,
    takes: spec_fn(Env) -> bool,
    input: formal::Json,
    out: formal::Json,
    before: Claim,
    step: Step,
)
    requires
        makes(named, input, before),
        forall|w: World, p: means::Plan, at: Scope|
            #![trigger reads_in(w, named), says_plan(out, p), plain(at)]
            reads_in(w, named) && takes(w.env) && says_plan(out, p) && plain(at) ==> exists|
                q: means::Plan,
            | #[trigger]
                says_plan(input, q) && follows(
                    step,
                    w.env,
                    w.module,
                    w.run,
                    table(w, q, at.part(0)),
                    table(w, p, at),
                ),
    ensures
        makes(named, out, then(takes, before, step)),
{
    let claim = then(takes, before, step);
    assert forall|w: World, p: means::Plan, at: Scope|
        reads_in(w, named) && says_plan(out, p) && plain(at) implies claim(
        w.env,
        w.module,
        w.run,
        #[trigger] table(w, p, at),
    ) by {
        if takes(w.env) {
            let q = choose|q: means::Plan| #[trigger]
                says_plan(input, q) && follows(
                    step,
                    w.env,
                    w.module,
                    w.run,
                    table(w, q, at.part(0)),
                    table(w, p, at),
                );
            assert(plain(at.part(0)));
            assert(before(w.env, w.module, w.run, table(w, q, at.part(0))));
        }
    }
}

/// A filter's step: the rows that are kept, in their order.
pub open spec fn kept_by(hold: spec_fn(Env, means::Module, Run, Record) -> bool) -> Step {
    |e: Env, m: means::Module, run: Run, rows: Table, t: Fate<Table>|
        t == Ok::<Table, Stop>(kept(rows, |row: Record| hold(e, m, run, row)))
}

/// A filter: the rows of its input that `hold` has, and the input's stop. The
/// second requirement is what `Plan::filter` ensures.
pub proof fn lemma_filter(
    named: Seq<(Text, formal::Json)>,
    takes: spec_fn(Env) -> bool,
    input: formal::Json,
    out: formal::Json,
    meets: Predicate,
    before: Claim,
    hold: spec_fn(Env, means::Module, Run, Record) -> bool,
)
    requires
        makes(named, input, before),
        forall|p: means::Plan| #[trigger]
            says_plan(out, p) ==> (p matches means::Plan::Filter { input: of, condition }
                && says_plan(input, *of) && says(meets.formal(), condition)),
        forall|w: World, here: Scope|
            #![trigger reads_in(w, named), bare(here)]
            reads_in(w, named) && takes(w.env) && bare(here) ==> true_when(
                w,
                meets,
                here,
                hold(w.env, w.module, w.run, here.row),
            ),
    ensures
        makes(named, out, then(takes, before, kept_by(hold))),
{
    let step = kept_by(hold);
    assert forall|w: World, p: means::Plan, at: Scope|
        #![trigger reads_in(w, named), says_plan(out, p), plain(at)]
        reads_in(w, named) && takes(w.env) && says_plan(out, p) && plain(at) implies exists|
        q: means::Plan,
    | #[trigger]
        says_plan(input, q) && follows(
            step,
            w.env,
            w.module,
            w.run,
            table(w, q, at.part(0)),
            table(w, p, at),
        ) by {
        let holds = |row: Record| hold(w.env, w.module, w.run, row);
        let q = *p->Filter_input;
        let condition = p->Filter_condition;
        assert forall|here: Scope| within(here, at) implies #[trigger] tells(
            w,
            condition,
            here,
            holds(here.row),
        ) by {
            assert(reads_in(w, named) && bare(here));
            assert(true_when(w, meets, here, hold(w.env, w.module, w.run, here.row)));
        }
        lemma_filter_within(w, p, at, holds);
        assert(says_plan(input, q));
    }
    lemma_then(named, takes, input, out, before, step);
}

/// A row with these columns set.
pub open spec fn with_columns(row: Record, names: Seq<Text>, values: Seq<Value>) -> Record {
    opentide_semantics::value::over(row, Seq::new(names.len(), |k: int| (names[k], values[k])))
}

/// The rows with their new columns.
pub open spec fn all_set(
    rows: Table,
    names: Seq<Text>,
    values: spec_fn(Env, means::Module, Run, Record) -> Seq<Value>,
    e: Env,
    m: means::Module,
    run: Run,
) -> Table {
    rows.map_values(
        |one: Tuple| Tuple { row: with_columns(one.row, names, values(e, m, run, one.row)), ..one },
    )
}

/// A `map`'s step: each row with its new columns.
pub open spec fn set_by(
    names: Seq<Text>,
    values: spec_fn(Env, means::Module, Run, Record) -> Seq<Value>,
) -> Step {
    |e: Env, m: means::Module, run: Run, rows: Table, t: Fate<Table>|
        t == Ok::<Table, Stop>(all_set(rows, names, values, e, m, run))
}

/// The names of the columns that are set.
pub open spec fn names_of(set: Seq<(String, Term)>) -> Seq<Text> {
    set.map_values(|one: (String, Term)| one.0@)
}

/// A `map`: each row of its input with these columns, and the input's stop. The
/// second requirement is what `Plan::map` ensures.
pub proof fn lemma_map(
    named: Seq<(Text, formal::Json)>,
    takes: spec_fn(Env) -> bool,
    input: formal::Json,
    out: formal::Json,
    set: Seq<(String, Term)>,
    before: Claim,
    values: spec_fn(Env, means::Module, Run, Record) -> Seq<Value>,
)
    requires
        makes(named, input, before),
        is_node(out, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
        forall|w: World, here: Scope, k: int|
            #![trigger reads_in(w, named), bare(here), set[k]]
            reads_in(w, named) && takes(w.env) && bare(here) && 0 <= k < set.len() ==> worth(
                w,
                set[k].1,
                here,
                values(w.env, w.module, w.run, here.row)[k],
            ),
    ensures
        makes(named, out, then(takes, before, set_by(names_of(set), values))),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    let members = seq![
        ("node"@, formal::Json::Str("map"@)),
        ("input"@, input),
        ("set"@, each_pair(set)),
    ];
    assert(seq![("node"@, formal::Json::Str("map"@))] + seq![
        ("input"@, input),
        ("set"@, each_pair(set)),
    ] =~= members);
    assert("node"@[0] != "input"@[0] && "node"@[0] != "set"@[0] && "input"@[0] != "set"@[0]);
    lemma_under(members, "node"@, 0);
    lemma_under(members, "input"@, 1);
    lemma_under(members, "set"@, 2);
    assert("keep"@[0] != "node"@[0] && "keep"@[0] != "input"@[0] && "keep"@[0] != "set"@[0]);
    assert("keep_like"@[0] != "node"@[0] && "keep_like"@[0] != "input"@[0] && "keep_like"@[0]
        != "set"@[0]);
    assert("drop"@[0] != "node"@[0] && "drop"@[0] != "input"@[0] && "drop"@[0] != "set"@[0]);
    assert("drop_like"@[0] != "node"@[0] && "drop_like"@[0] != "input"@[0] && "drop_like"@[0]
        != "set"@[0]);
    lemma_under(members, "keep"@, -1);
    lemma_under(members, "keep_like"@, -1);
    lemma_under(members, "drop"@, -1);
    lemma_under(members, "drop_like"@, -1);
    let step = set_by(names_of(set), values);
    assert forall|w: World, p: means::Plan, at: Scope|
        #![trigger reads_in(w, named), says_plan(out, p), plain(at)]
        reads_in(w, named) && takes(w.env) && says_plan(out, p) && plain(at) implies exists|
        q: means::Plan,
    | #[trigger]
        says_plan(input, q) && follows(
            step,
            w.env,
            w.module,
            w.run,
            table(w, q, at.part(0)),
            table(w, p, at),
        ) by {
        lemma_map_says(out, p);
        let q = *p->Map_input;
        let (made, keep, drop) = (p->Map_set, p->Map_keep, p->Map_drop);
        assert(says_plan(input, q));
        assert(made.len() == set.len() && forall|k: int|
            0 <= k < set.len() ==> (#[trigger] made[k]).0 == set[k].0@ && crate::made::says_term(
                set[k].1.formal(),
                made[k].1,
            )) by {
            let all = each_pair(set)->List_0;
            assert(all.len() == set.len());
            assert forall|k: int| 0 <= k < set.len() implies (#[trigger] made[k]).0 == set[k].0@
                && crate::made::says_term(set[k].1.formal(), made[k].1) by {
                assert(all[k] == crate::made::pair(set[k]));
            }
        }
        let of = |row: Record| values(w.env, w.module, w.run, row);
        assert forall|here: Scope, k: int|
            within(here, at) && 0 <= k < made.len() implies #[trigger] gives(
            w,
            made[k].1,
            here,
            of(here.row)[k],
        ) by {
            assert(reads_in(w, named) && bare(here));
            assert(worth(w, set[k].1, here, values(w.env, w.module, w.run, here.row)[k]));
            assert(made[k].0 == set[k].0@);
        }
        lemma_map_tells(w, p, at, of);
        if let Ok(rows) = table(w, q, at.part(0)) {
            let got = table(w, p, at)->Ok_0;
            let want = all_set(rows, names_of(set), values, w.env, w.module, w.run);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] got[i] == want[i] by {
                let row = rows[i].row;
                lemma_all_stay(row, drop);
                assert(Seq::new(made.len(), |k: int| (made[k].0, of(row)[k])) =~= Seq::new(
                    names_of(set).len(),
                    |k: int| (names_of(set)[k], values(w.env, w.module, w.run, row)[k]),
                )) by {
                    assert forall|k: int| 0 <= k < made.len() implies (#[trigger] made[k]).0
                        == names_of(set)[k] by {}
                }
            }
            assert(got =~= want);
            assert(table(w, p, at) == Ok::<Table, Stop>(want));
        }
        assert(says_plan(input, q) && follows(
            step,
            w.env,
            w.module,
            w.run,
            table(w, q, at.part(0)),
            table(w, p, at),
        ));
    }
    lemma_then(named, takes, input, out, before, step);
}

/// Where no column is named to go, all stay.
proof fn lemma_all_stay(row: Record, drop: means::Naming)
    requires
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        opentide_semantics::nodes::staying(row, None, drop) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    let stays = |c: (Text, Value)|
        !opentide_semantics::nodes::names_it(drop, c.0) && match None::<means::Naming> {
            Some(of) => opentide_semantics::nodes::names_it(of, c.0),
            None => true,
        };
    if row.len() > 0 {
        lemma_all_stay(row.drop_last(), drop);
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// Whether a plan is the first rows of another in an order, with no `per`, the
/// engine picking between those that tie.
pub open spec fn first_rows(p: means::Plan, input: formal::Json) -> bool {
    p matches means::Plan::Keep { input: of, per, order, ties, past, .. } && says_plan(input, *of)
        && per.terms.len() == 0 && ties == means::Choice::Set(KeepTies::Pick) && past
        == means::Choice::Set(PastKeep::Cut) && order is Set
}

/// A `keep`'s step: the first `count` rows in an order by `values`.
pub open spec fn first_by(
    count: spec_fn(Env) -> nat,
    ways: spec_fn(Env) -> Seq<(opentide_semantics::words::Dir, opentide_semantics::words::Place)>,
    values: spec_fn(Env, means::Module, Run, Record) -> Seq<Value>,
) -> Step {
    |e: Env, m: means::Module, run: Run, rows: Table, t: Fate<Table>|
        t matches Ok(out) && exists|found: Seq<int>| #[trigger]
            is_order(found, rows.len()) && is_sorted(
                rows,
                found,
                ways(e),
                |row: Record| values(e, m, run, row),
            ) && out == first_in(rows, found, count(e))
}

/// A `keep` with an order: the first rows of its input as the order has them.
pub proof fn lemma_keep(
    named: Seq<(Text, formal::Json)>,
    takes: spec_fn(Env) -> bool,
    input: formal::Json,
    out: formal::Json,
    before: Claim,
    count: spec_fn(Env) -> nat,
    ways: spec_fn(Env) -> Seq<(opentide_semantics::words::Dir, opentide_semantics::words::Place)>,
    values: spec_fn(Env, means::Module, Run, Record) -> Seq<Value>,
)
    requires
        makes(named, input, before),
        forall|p: means::Plan| #[trigger] says_plan(out, p) ==> first_rows(p, input),
        forall|e: Env, m: means::Module, run: Run, row: Record| #[trigger]
            values(e, m, run, row).len() == ways(e).len(),
        forall|w: World, p: means::Plan|
            #![trigger reads_in(w, named), says_plan(out, p)]
            reads_in(w, named) && takes(w.env) && says_plan(out, p) ==> taken(w.env, p->Keep_n)
                == count(w.env) && directions(w.env, p->Keep_order->Set_0) == ways(w.env),
        forall|w: World, p: means::Plan, here: Scope, k: int|
            #![trigger reads_in(w, named), says_plan(out, p), bare(here), p->Keep_order->Set_0[k]]
            reads_in(w, named) && takes(w.env) && says_plan(out, p) && bare(here) && 0 <= k
                < p->Keep_order->Set_0.len() ==> gives(
                w,
                p->Keep_order->Set_0[k].by,
                here,
                values(w.env, w.module, w.run, here.row)[k],
            ),
    ensures
        makes(named, out, then(takes, before, first_by(count, ways, values))),
{
    let step = first_by(count, ways, values);
    assert forall|w: World, p: means::Plan, at: Scope|
        #![trigger reads_in(w, named), says_plan(out, p), plain(at)]
        reads_in(w, named) && takes(w.env) && says_plan(out, p) && plain(at) implies exists|
        q: means::Plan,
    | #[trigger]
        says_plan(input, q) && follows(
            step,
            w.env,
            w.module,
            w.run,
            table(w, q, at.part(0)),
            table(w, p, at),
        ) by {
        assert(first_rows(p, input));
        let q = *p->Keep_input;
        let order = p->Keep_order->Set_0;
        let of = |row: Record| values(w.env, w.module, w.run, row);
        assert(directions(w.env, order).len() == order.len());
        assert forall|here: Scope, k: int|
            within(here, at) && 0 <= k < order.len() implies #[trigger] gives(
            w,
            order[k].by,
            here,
            of(here.row)[k],
        ) by {
            assert(reads_in(w, named) && bare(here));
        }
        assert forall|row: Record| #[trigger] of(row).len() == order.len() by {
            assert(values(w.env, w.module, w.run, row).len() == ways(w.env).len());
        }
        lemma_keep_sorted_tells(w, p, at, of);
        assert(says_plan(input, q));
    }
    lemma_then(named, takes, input, out, before, step);
}

/// The module that `finish_boxing` makes of a query, with nothing unread and as
/// drafted: what was claimed of the whole query is so of `main` in every run. A
/// run of a module (`rows_of`, `opentide_semantics::alert::world`) follows as many
/// `ref`s as the module has plans, which is more than the chain has named.
pub proof fn lemma_whole(
    m: means::Module,
    e: Env,
    run: Run,
    named: Seq<(Text, formal::Json)>,
    main: formal::Json,
    claim: Claim,
)
    requires
        module_says(m, named.push(("main"@, main))),
        differ(named),
        makes(named, main, claim),
        admits(m, e),
    ensures
        m.plans.contains_key("main"@),
        claim(
            e,
            m,
            run,
            table(
                world(m, e, run),
                m.plans["main"@],
                Scope::empty(Site { run: run.id, way: seq![Crumb::Plan("main"@)] }),
            ),
        ),
        run.started_by is None ==> claim(e, m, run, rows_of(m, "main"@, e, run)),
{
    let all = named.push(("main"@, main));
    let names = all.map_values(|one: (Text, formal::Json)| one.0);
    assert forall|i: int| 0 <= i < all.len() implies m.plans.dom().contains((#[trigger] all[i]).0)
        && says_plan(all[i].1, m.plans[all[i].0]) by {
        let name = all[i].0;
        assert forall|k: int| i < k < all.len() implies (#[trigger] all[k]).0 != name by {
            if k < named.len() {
                assert(named[i].0 != named[k].0);
            } else {
                assert(named[i].0 == name);
            }
        }
        lemma_under(all, name, i);
        assert(member(all, name) == Some(all[i].1));
        assert(m.plans.dom().contains(name));
    }
    assert(all[named.len() as int] == ("main"@, main));
    assert(names.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < names.len() && 0 <= j < names.len() && i != j implies names[i] != names[j] by {
            let (a, b) = if i < j {
                (i, j)
            } else {
                (j, i)
            };
            if b < named.len() {
                assert(named[a].0 != named[b].0);
            } else {
                assert(named[a].0 != "main"@);
            }
        }
    }
    names.unique_seq_to_set();
    assert(names.to_set().subset_of(m.plans.dom())) by {
        assert forall|name: Text| names.to_set().contains(name) implies m.plans.dom().contains(
            name,
        ) by {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
            assert(all[i].0 == name);
        }
    }
    vstd::set_lib::lemma_len_subset(names.to_set(), m.plans.dom());
    let w = world(m, e, run);
    assert forall|i: int| 0 <= i < named.len() implies w.module.plans.contains_key(
        (#[trigger] named[i]).0,
    ) && says_plan(named[i].1, w.module.plans[named[i].0]) by {
        assert(all[i] == named[i]);
    }
    assert(reads_in(w, named));
    let at = Scope::empty(Site { run: run.id, way: seq![Crumb::Plan("main"@)] });
    assert(plain(at));
    assert(claim(e, m, run, table(w, m.plans["main"@], at)));
}

/// What two filters keep in turn: the rows that both have.
pub open spec fn both(
    one: spec_fn(Env, means::Module, Run, Record) -> bool,
    other: spec_fn(Env, means::Module, Run, Record) -> bool,
) -> spec_fn(Env, means::Module, Run, Record) -> bool {
    |e: Env, m: means::Module, run: Run, row: Record| one(e, m, run, row) && other(e, m, run, row)
}

/// A filter of a filter is one filter of the rows that meet both.
pub proof fn lemma_filters(
    named: Seq<(Text, formal::Json)>,
    takes: spec_fn(Env) -> bool,
    plan: formal::Json,
    before: Claim,
    one: spec_fn(Env, means::Module, Run, Record) -> bool,
    other: spec_fn(Env, means::Module, Run, Record) -> bool,
)
    requires
        makes(named, plan, then(takes, then(takes, before, kept_by(one)), kept_by(other))),
    ensures
        makes(named, plan, then(takes, before, kept_by(both(one, other)))),
{
    let first = then(takes, before, kept_by(one));
    let two = then(takes, first, kept_by(other));
    let joined = then(takes, before, kept_by(both(one, other)));
    assert forall|e: Env, m: means::Module, run: Run, t: Fate<Table>|
        admits(m, e) && #[trigger] two(e, m, run, t) implies joined(e, m, run, t) by {
        if takes(e) {
            let of = choose|of: Fate<Table>| #[trigger]
                first(e, m, run, of) && follows(kept_by(other), e, m, run, of, t);
            let source = choose|source: Fate<Table>| #[trigger]
                before(e, m, run, source) && follows(kept_by(one), e, m, run, source, of);
            if let Ok(rows) = source {
                let a = |row: Record| one(e, m, run, row);
                let b = |row: Record| other(e, m, run, row);
                let ab = |row: Record| a(row) && b(row);
                lemma_kept_twice(rows, a, b);
                assert(ab =~= (|row: Record| both(one, other)(e, m, run, row)));
            }
            assert(follows(kept_by(both(one, other)), e, m, run, source, t));
        }
    }
    lemma_weaker(named, plan, two, joined);
}

/// Two filters with a cut between them, as a language's proof says them: each
/// filter's condition is true of just the rows its meaning has, the second reads
/// what `eased` gave of the first, and `main` keeps the rows that meet both.
proof fn lemma_two_filters(
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    takes: spec_fn(Env) -> bool,
    input: formal::Json,
    first: formal::Json,
    cut: formal::Json,
    second: formal::Json,
    meets: Predicate,
    then_meets: Predicate,
    before: Claim,
    hold: spec_fn(Env, means::Module, Run, Record) -> bool,
    then_hold: spec_fn(Env, means::Module, Run, Record) -> bool,
)
    requires
        makes(named, input, before),
        forall|p: means::Plan| #[trigger]
            says_plan(first, p) ==> (p matches means::Plan::Filter { input: of, condition }
                && says_plan(input, *of) && says(meets.formal(), condition)),
        // What `eased` ensures of `first`.
        cut == first && more == named || exists|name: Text|
            !is_named(named, name) && name != "main"@ && more == named.push((name, first))
                && #[trigger] refers(cut, name),
        forall|p: means::Plan| #[trigger]
            says_plan(second, p) ==> (p matches means::Plan::Filter { input: of, condition }
                && says_plan(cut, *of) && says(then_meets.formal(), condition)),
        forall|w: World, here: Scope|
            #![trigger bare(here), admits(w.module, w.env)]
            admits(w.module, w.env) && takes(w.env) && bare(here) ==> true_when(
                w,
                meets,
                here,
                hold(w.env, w.module, w.run, here.row),
            ) && true_when(w, then_meets, here, then_hold(w.env, w.module, w.run, here.row)),
    ensures
        longer(named, more),
        makes(more, second, then(takes, before, kept_by(both(hold, then_hold)))),
{
    let one = then(takes, before, kept_by(hold));
    assert forall|w: World, here: Scope|
        #![trigger reads_in(w, named), bare(here)]
        reads_in(w, named) && takes(w.env) && bare(here) implies true_when(
        w,
        meets,
        here,
        hold(w.env, w.module, w.run, here.row),
    ) by {
        assert(admits(w.module, w.env));
    }
    lemma_filter(named, takes, input, first, meets, before, hold);
    lemma_eased(named, more, first, cut, one);
    assert forall|w: World, here: Scope|
        #![trigger reads_in(w, more), bare(here)]
        reads_in(w, more) && takes(w.env) && bare(here) implies true_when(
        w,
        then_meets,
        here,
        then_hold(w.env, w.module, w.run, here.row),
    ) by {
        assert(admits(w.module, w.env));
    }
    lemma_filter(more, takes, cut, second, then_meets, one, then_hold);
    lemma_filters(more, takes, second, before, hold, then_hold);
}

} // verus!
