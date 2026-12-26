//! What a written plan gives, in the terms of `results`: the rows of a result, each with
//! what the last `ORDER-BY` sorts it by.
//!
//! `given(j, how, by, may)` says of a plan written as `j` that, wherever a run reads it,
//! it gives a table, and that `may` holds of its rows. Each step of the lowering of a
//! search takes such a plan and says what it makes of it, for every `may`: so the steps
//! are proved apart, and a search is one after the other.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply, Scope, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{box_is, source_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, added, present_rows, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, in_order, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFailure;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::{Column, Shown, names_of};
#[cfg(verus_keep_ghost)]
use super::given_told::{
    lemma_box_all, lemma_box_answers, lemma_box_asks, lemma_filter_reads, lemma_filter_steps,
    lemma_gives_then, lemma_inputs_said, lemma_one_input, lemma_reads_ref,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, field_of, source_at, value_of};
#[cfg(verus_keep_ghost)]
use super::place::{Lower, declared, is_given};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting};
#[cfg(verus_keep_ghost)]
use super::{events_read, of_events};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_box_says};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_plan, plainly, says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_source_in_order;
#[cfg(verus_keep_ghost)]
use crate::told::rows::lemma_ref_tells;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use crate::words::BoxRows;
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Selected, Statement};

verus! {

/// Which rows may come of a setting.
pub type May = spec_fn(Setting, Seq<Row>) -> bool;

/// How the lowering has a plan read: in which query, inside which `FOREACH`, and beside
/// which plans that have a name.
pub ghost struct How {
    /// The text of the query.
    pub query: Text,
    /// The field of the `FOREACH` around it.
    pub each: Option<Text>,
    /// The plans that the session has names for.
    pub named: Seq<(Text, Json)>,
    /// Whether the module declares the three tokenizers, which a filter needs.
    pub cut: bool,
    /// The runs that are looked at: those that a search of which this holds is asked in.
    pub when: spec_fn(Setting) -> bool,
}

/// Whether a record that a box answers with has its names in order, as the definition
/// has every record.
pub open spec fn is_orderly(v: Value) -> bool {
    &&& in_order(added(v, None))
    &&& forall|n: int|
        0 <= n < present_rows(v).len() ==> in_order(added(#[trigger] present_rows(v)[n], None))
}

/// Whether every record that a run is given, by its events or by a box, has its names in
/// order. It says nothing of Exabeam: it is how the definition writes a record.
pub open spec fn orderly(w: World) -> bool {
    &&& forall|i: int| 0 <= i < w.run.events.len() ==> in_order((#[trigger] w.run.events[i]).fields)
    &&& forall|a: Ask| #[trigger] (w.env.boxes)(a) matches Reply::Gives(v) ==> is_orderly(v)
}

/// Whether a module has these plans under their names.
pub open spec fn has_plans(m: means::Module, named: Seq<(Text, Json)>) -> bool {
    forall|i: int|
        0 <= i < named.len() ==> m.plans.contains_key((#[trigger] named[i]).0) && says_plan(
            named[i].1,
            m.plans[named[i].0],
        )
}

/// What a search is asked of where it is the whole query.
pub open spec fn whole_setting(w: World, query: Text) -> Setting {
    Setting { env: w.env, query, events: rows_of(w.env, Seq::empty(), events_read(w)), each: None }
}

/// Whether a world is one that a module of the lowering is read in, and looked at. What a
/// plan with a name needs of `left` is one for each such plan before it.
pub open spec fn runs_in(w: World, how: How) -> bool {
    &&& admits(w.module, w.env)
    &&& how.cut ==> declared(w.module.tokenizers)
    &&& w.module.once == Set::<Text>::empty()
    &&& has_plans(w.module, how.named)
    &&& w.left >= how.named.len()
    &&& orderly(w)
    &&& (how.when)(whole_setting(w, how.query))
}

/// Whether a plan is read there: with the value of the `FOREACH` around it, where there
/// is one, which is no list.
pub open spec fn is_read(how: How, w: World, at: Scope) -> bool {
    &&& runs_in(w, how)
    &&& how.each is Some ==> at.params.contains_key("v"@) && !(one(at.params["v"@]) is List)
}

/// What rows are sorted by, of columns of theirs.
pub open spec fn place_of(e: Env, by: Seq<Named>, row: Record) -> Seq<Value> {
    by.map_values(|of: Named| value_of(row_alone(e, row), of))
}

/// A row, of which nothing else is asked.
pub open spec fn row_alone(e: Env, row: Record) -> Asked {
    Asked {
        env: e,
        query: Seq::empty(),
        row,
        each: None,
        shown: Seq::empty(),
        closed: false,
        before: None,
    }
}

/// The rows of a table, each with what these columns sort it by.
pub open spec fn rows_of(e: Env, by: Seq<Named>, t: Table) -> Seq<Row> {
    t.map_values(|t: Tuple| Row { row: t.row, place: place_of(e, by, t.row) })
}

/// What a search is asked of where a plan is read.
pub open spec fn setting(how: How, w: World, at: Scope) -> Setting {
    Setting {
        each: match how.each {
            Some(field) => Some((field, at.params["v"@])),
            None => None,
        },
        ..whole_setting(w, how.query)
    }
}

/// Whether the rows of a table have their names in order.
pub open spec fn all_in_order(t: Table) -> bool {
    forall|i: int| 0 <= i < t.len() ==> in_order((#[trigger] t[i]).row)
}

/// Whether a plan gives rows that may come of the setting, wherever it is read.
pub open spec fn gives_so(
    p: means::Plan,
    how: How,
    w: World,
    at: Scope,
    by: Seq<Named>,
    may: May,
) -> bool {
    table(w, p, at) matches Ok(t) && all_in_order(t) && may(
        setting(how, w, at),
        rows_of(w.env, by, t),
    )
}

/// Whether every plan that is written so does.
pub open spec fn given(j: Json, how: How, by: Seq<Named>, may: May) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(how, w, at) ==> #[trigger] gives_so(p, how, w, at, by, may)
}

/// Whether what lowers a part of a statement is where such a plan is.
pub open spec fn lowers(of: Lower<'_, '_>, how: How) -> bool {
    &&& how.query == of.query@
    &&& how.named == of.s.named()
    &&& how.each == match of.each {
        Some(field) => Some(field@),
        None => None,
    }
}

/// Some columns, as the meaning has them.
pub open spec fn sorts(of: Seq<Column>) -> Seq<Named> {
    of.map_values(|one: Column| one.means())
}

/// The same beside the plans that have a name now.
pub open spec fn beside(how: How, named: Seq<(Text, Json)>) -> How {
    How { named, ..how }
}

/// What comes of the rows that may come before.
pub open spec fn then(may: May, step: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool) -> May {
    |s: Setting, out: Seq<Row>|
        exists|before: Seq<Row>| #[trigger] may(s, before) && step(s, before, out)
}

/// Whether the names that the lowering has are those that a query can say.
pub open spec fn knows(shown: Shown, k: Known) -> bool {
    k.shown == names_of(shown.names@) && k.closed == shown.closed && k.before
        == super::column::before_of(shown.before)
}

/// What the lowering knows of a result, sorted so and with this name.
pub open spec fn known_by(
    shown: Shown,
    sorted: Option<Seq<Option<bool>>>,
    called: Option<Text>,
) -> Known {
    Known {
        shown: names_of(shown.names@),
        closed: shown.closed,
        before: super::column::before_of(shown.before),
        sorted,
        called,
    }
}

// ---- What a step of the lowering needs of a plan
/// Whether a plan does this to the rows of its input, which another place of the same
/// world is asked for.
pub open spec fn steps(
    of: (means::Plan, World, Scope),
    input: (means::Plan, World, Scope),
    by: Seq<Named>,
    into: Seq<Named>,
    s: Setting,
    step: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool,
) -> bool {
    let ((p, w, at), (q, v, below)) = (of, input);
    match table(v, q, below) {
        Ok(before) => all_in_order(before) ==> (table(w, p, at) matches Ok(after) && all_in_order(
            after,
        ) && step(s, rows_of(w.env, by, before), rows_of(w.env, into, after))),
        Err(_) => true,
    }
}

/// Whether a plan is read where it is and `below` is where it reads its input.
pub open spec fn is_below(
    how: How,
    w: World,
    at: Scope,
    inner: How,
    v: World,
    below: Scope,
) -> bool {
    &&& is_read(inner, v, below)
    &&& v.env == w.env
    &&& setting(inner, v, below) == setting(how, w, at)
}

/// A plan that does a step to the rows of its input gives what comes of it.
pub proof fn lemma_given_step(
    input: Json,
    node: Json,
    how: How,
    by: Seq<Named>,
    into: Seq<Named>,
    may: May,
    step: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool,
)
    requires
        given(input, how, by, may),
        forall|p: means::Plan, w: World, at: Scope|
            #![trigger says_plan(node, p), is_read(how, w, at)]
            says_plan(node, p) && is_read(how, w, at) ==> exists|q: means::Plan, below: Scope|
                says_plan(input, q) && is_below(how, w, at, how, w, below) && #[trigger] steps(
                    (p, w, at),
                    (q, w, below),
                    by,
                    into,
                    setting(how, w, at),
                    step,
                ),
    ensures
        given(node, how, into, then(may, step)),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        into,
        then(may, step),
    ) by {
        let (q, below) = choose|q: means::Plan, below: Scope|
            says_plan(input, q) && is_below(how, w, at, how, w, below) && #[trigger] steps(
                (p, w, at),
                (q, w, below),
                by,
                into,
                setting(how, w, at),
                step,
            );
        assert(gives_so(q, how, w, below, by, may));
        let before = rows_of(w.env, by, table(w, q, below)->Ok_0);
        assert(may(setting(how, w, at), before));
    }
}

/// The place of a part of a plan is one where the same is asked.
pub proof fn lemma_part_is_below(how: How, w: World, at: Scope, n: nat)
    requires
        is_read(how, w, at),
    ensures
        is_below(how, w, at, how, w, at.part(n)),
{
}

/// What stands beside a node, as its place, changes nothing.
pub proof fn lemma_given_dressed(r: Json, node: Json, how: How, by: Seq<Named>, may: May)
    requires
        dressed(r, node),
        given(node, how, by, may),
    ensures
        given(r, how, by, may),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        by,
        may,
    ) by {
        lemma_dressed_plan(r, node, p);
    }
}

/// A plan gives the same where more is asked of the module: more plans with a name, and
/// the tokenizers.
pub proof fn lemma_given_more(j: Json, how: How, more: How, by: Seq<Named>, may: May)
    requires
        more.query == how.query,
        more.each == how.each,
        more.when == how.when,
        how.named.is_prefix_of(more.named),
        how.cut ==> more.cut,
        given(j, how, by, may),
    ensures
        given(j, more, by, may),
{
    let named = more.named;
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(more, w, at) implies #[trigger] gives_so(
        p,
        more,
        w,
        at,
        by,
        may,
    ) by {
        assert forall|i: int| 0 <= i < how.named.len() implies w.module.plans.contains_key(
            (#[trigger] how.named[i]).0,
        ) && says_plan(how.named[i].1, w.module.plans[how.named[i].0]) by {
            assert(named[i] == how.named[i]);
        }
        assert(is_read(how, w, at));
        assert(gives_so(p, how, w, at, by, may));
    }
}

/// What may come of a setting that is one of the runs looked at: outside a `FOREACH` it
/// is what a search is asked of, inside one that with a value.
pub open spec fn looked(how: How, may: May) -> May {
    |s: Setting, out: Seq<Row>|
        may(s, out) && (how.when)(Setting { each: None, ..s }) && (how.each is None
            ==> s.each is None)
}

/// A plan is only asked of the runs that are looked at.
pub proof fn lemma_given_looked(j: Json, how: How, by: Seq<Named>, may: May)
    requires
        given(j, how, by, may),
    ensures
        given(j, how, by, looked(how, may)),
{
    let looked = looked(how, may);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        by,
        looked,
    ) by {
        assert(gives_so(p, how, w, at, by, may));
        assert(Setting { each: None, ..setting(how, w, at) } == whole_setting(w, how.query));
    }
}

/// What holds of every such row, and more.
pub proof fn lemma_given_wider(j: Json, how: How, by: Seq<Named>, may: May, wider: May)
    requires
        given(j, how, by, may),
        forall|s: Setting, out: Seq<Row>| #[trigger] may(s, out) ==> wider(s, out),
    ensures
        given(j, how, by, wider),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        by,
        wider,
    ) by {
        assert(gives_so(p, how, w, at, by, may));
    }
}

/// Two steps are one.
pub proof fn lemma_given_twice(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    one: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool,
    two: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool,
    both: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool,
)
    requires
        given(j, how, by, then(then(may, one), two)),
        forall|s: Setting, a: Seq<Row>, b: Seq<Row>, c: Seq<Row>|
            #![trigger one(s, a, b), two(s, b, c)]
            one(s, a, b) && two(s, b, c) ==> both(s, a, c),
    ensures
        given(j, how, by, then(may, both)),
{
    let twice = then(then(may, one), two);
    assert forall|s: Setting, out: Seq<Row>| #[trigger] twice(s, out) implies then(may, both)(
        s,
        out,
    ) by {
        let b = choose|b: Seq<Row>| #[trigger] then(may, one)(s, b) && two(s, b, out);
        let a = choose|a: Seq<Row>| #[trigger] may(s, a) && one(s, a, b);
        assert(both(s, a, out));
    }
    lemma_given_wider(j, how, by, twice, then(may, both));
}

/// The source of the events gives them.
pub proof fn lemma_given_events(j: Json, how: How)
    requires
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> of_events(p),
    ensures
        given(j, how, Seq::empty(), |s: Setting, out: Seq<Row>| out == s.events),
{
    let may = |s: Setting, out: Seq<Row>| out == s.events;
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        Seq::empty(),
        may,
    ) by {
        source_is(w, p, at);
        reveal(opentide_semantics::meaning::reached);
        assert(table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(events_read(w)));
        lemma_source_in_order(
            w.run.events,
            seq!["events"@],
            opentide_semantics::words::Clock::Time,
            opentide_semantics::meaning::time_or_missing(w.run.start),
            opentide_semantics::meaning::time_or_missing(w.run.end),
            w.run.edges,
        );
    }
}

/// A plan with a name gives, where it is named, what it gives.
pub proof fn lemma_given_named(j: Json, r: Json, name: Text, how: How, by: Seq<Named>, may: May)
    requires
        refers(r, name),
        given(j, how, by, may),
    ensures
        given(r, beside(how, how.named.push((name, j))), by, may),
{
    let named = how.named.push((name, j));
    let more = beside(how, named);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(more, w, at) implies #[trigger] gives_so(
        p,
        more,
        w,
        at,
        by,
        may,
    ) by {
        lemma_reads_ref(r, name, p);
        let last = how.named.len() as int;
        assert(named[last] == (name, j));
        assert(w.module.plans.contains_key(name) && says_plan(j, w.module.plans[name]));
        lemma_ref_tells(w, p, at);
        let below = Scope { site: at.site.at(opentide_semantics::env::Crumb::Plan(name)), ..at };
        assert forall|i: int| 0 <= i < how.named.len() implies w.module.plans.contains_key(
            (#[trigger] how.named[i]).0,
        ) && says_plan(how.named[i].1, w.module.plans[how.named[i].0]) by {
            assert(named[i] == how.named[i]);
        }
        assert(is_read(how, w.deeper(), below));
        assert(gives_so(w.module.plans[name], how, w.deeper(), below, by, may));
        assert(setting(how, w.deeper(), below) == setting(more, w, at));
    }
}

/// A filter keeps the rows that its predicate is true of.
pub proof fn lemma_given_filter(
    input: Json,
    node: Json,
    meets: Predicate,
    how: How,
    by: Seq<Named>,
    may: May,
    finds: spec_fn(Setting, Record) -> bool,
)
    requires
        given(input, how, by, may),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> (p matches means::Plan::Filter { input: q, condition }
                && says_plan(input, *q) && says(meets.formal(), condition)),
        forall|w: World, here: Scope|
            is_read(how, w, here) ==> #[trigger] true_when(
                w,
                meets,
                here,
                finds(setting(how, w, here), here.row),
            ),
    ensures
        given(
            node,
            how,
            by,
            then(
                may,
                |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    out == before.filter(|one: Row| finds(s, one.row)),
            ),
        ),
{
    let kept_by = |s: Setting, before: Seq<Row>, out: Seq<Row>|
        out == before.filter(|one: Row| finds(s, one.row));
    let both = then(may, kept_by);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        by,
        both,
    ) by {
        let s = setting(how, w, at);
        let of = |one: Row| finds(s, one.row);
        let q = *p->Filter_input;
        lemma_filter_reads(meets, how, finds, p->Filter_condition, w, at);
        lemma_part_is_below(how, w, at, 0);
        assert(gives_so(q, how, w, at.part(0), by, may));
        assert forall|before: Seq<Row>| #[trigger] kept_by(s, before, before.filter(of)) by {
            assert(of =~= (|one: Row| finds(s, one.row)));
        }
        lemma_filter_steps(how, by, finds, of, kept_by, p, w, at);
        lemma_gives_then((p, w, at), (q, w, at.part(0)), how, by, may, kept_by);
    }
}

/// Whether an argument of a box is the row, a text or a column, so that reading it
/// stops nothing.
pub open spec fn reads_plainly(of: Argument) -> bool {
    match of {
        Argument::Row => true,
        Argument::Of(t) => plainly(t.formal()) && forall|x: means::Term| #[trigger]
            says_term(t.formal(), x) ==> x is Const || x is Field,
        Argument::Named(..) => false,
    }
}

/// Whether a box stops no run: it says what a failure does, which is not to fail the
/// run, and its arguments stop nothing. A box that leaves that out may fail the run,
/// which then has no rows at all.
pub open spec fn never_stops(of: Boxed) -> bool {
    &&& of.on_failure matches Some(how) && !(how is Fail)
    &&& forall|i: int| 0 <= i < of.args@.len() ==> reads_plainly(#[trigger] of.args@[i])
}

/// Any rows may come of a box that stops no run, whatever sorts them.
pub proof fn lemma_given_boxed(
    of: Boxed,
    input: Json,
    rows: BoxRows,
    node: Json,
    how: How,
    by: Seq<Named>,
    into: Seq<Named>,
    may: May,
)
    requires
        given(input, how, by, may),
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, Json::List(seq![input]))).push(
                ("rows"@, rows.formal()),
            ),
        ),
        never_stops(of),
    ensures
        given(node, how, into, |s: Setting, out: Seq<Row>| true),
{
    let may_be = |s: Setting, out: Seq<Row>| true;
    let listed = Json::List(seq![input]);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        into,
        may_be,
    ) by {
        let members = of.says().insert(1, ("inputs"@, listed)).push(("rows"@, rows.formal()));
        assert(members + Seq::<(Text, Json)>::empty() =~= members);
        lemma_box_says(of, listed, rows.formal(), None, node, p);
        lemma_inputs_said(of, listed, rows.formal(), node);
        let call = p->Opaque_call;
        let inputs = p->Opaque_inputs;
        let below = at.part(0);
        let q = inputs[0];
        assert(says_plan(seq![input][0], inputs[0]));
        lemma_part_is_below(how, w, at, 0);
        assert(gives_so(q, how, w, below, by, may));
        let found = seq![table(w, q, below)->Ok_0];
        lemma_one_input(w, inputs, at, found[0]);
        box_is(w, p, at);
        lemma_box_answers(w, of, call, found, p->Opaque_rows, p->Opaque_sets, at.part(9));
    }
}

/// The step of a form that no page gives a meaning, written at `place`.
pub open spec fn boxing(place: ByteSpan) -> spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>| results::is_boxed(s, place, before, out)
}

/// A box that is asked the text of a form, and is not to fail the search, gives what
/// Exabeam answers for that text and the rows of its input.
pub proof fn lemma_given_asked(
    of: Boxed,
    input: Json,
    node: Json,
    written: Term,
    how: How,
    by: Seq<Named>,
    into: Seq<Named>,
    may: May,
    place: ByteSpan,
)
    requires
        given(input, how, by, may),
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, Json::List(seq![input]))).push(
                ("rows"@, BoxRows::Any.formal()),
            ),
        ),
        of.on_failure == Some(crate::words::OnFailure::Missing),
        of.args@ == seq![Argument::Of(written)],
        plainly(written.formal()),
        forall|x: means::Term| #[trigger]
            says_term(written.formal(), x) ==> x == means::Term::Const(
                Value::Str(source_at(how.query, place)),
            ),
    ensures
        given(node, how, into, then(may, boxing(place))),
{
    let step = boxing(place);
    let both = then(may, step);
    let listed = Json::List(seq![input]);
    assert(reads_plainly(of.args@[0]));
    assert(never_stops(of));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        into,
        both,
    ) by {
        let members = of.says().insert(1, ("inputs"@, listed)).push(
            ("rows"@, BoxRows::Any.formal()),
        );
        assert(members + Seq::<(Text, Json)>::empty() =~= members);
        lemma_box_says(of, listed, BoxRows::Any.formal(), None, node, p);
        lemma_inputs_said(of, listed, BoxRows::Any.formal(), node);
        BoxRows::Any.lemma_reads();
        let call = p->Opaque_call;
        let inputs = p->Opaque_inputs;
        let q = inputs[0];
        assert(says_plan(seq![input][0], inputs[0]));
        lemma_part_is_below(how, w, at, 0);
        assert(gives_so(q, how, w, at.part(0), by, may));
        let found = seq![table(w, q, at.part(0))->Ok_0];
        lemma_one_input(w, inputs, at, found[0]);
        box_is(w, p, at);
        lemma_box_answers(w, of, call, found, p->Opaque_rows, p->Opaque_sets, at.part(9));
        let s = setting(how, w, at);
        lemma_box_asks(w, of, call, written, source_at(how.query, place), at.part(9));
        let ask = Ask {
            call,
            args: seq![Value::Str(source_at(how.query, place))],
            inputs: found,
            site: at.part(9).site,
        };
        lemma_box_all(w, call, found, p->Opaque_rows, p->Opaque_sets, at.part(9), ask.args);
        let before = rows_of(w.env, by, found[0]);
        let out = rows_of(w.env, into, table(w, p, at)->Ok_0);
        assert(found[0].map_values(|one: Tuple| one.row) =~= before.map_values(|one: Row| one.row));
        assert(table(w, p, at)->Ok_0.map_values(|one: Tuple| one.row) =~= out.map_values(
            |one: Row| one.row,
        ));
        assert(results::is_asked_of(s, ask, place, before));
        assert(results::is_boxed(s, place, before, out));
        assert(may(s, before));
        assert(step(s, before, out));
    }
}

impl Lower<'_, '_> {
    /// Whether a term is asked of the row that a module reads there. A test of words also
    /// needs the tokenizers, which `fits` asks.
    pub open spec fn on_row(self, q: Asked, w: World, at: Scope) -> bool {
        &&& q.env == w.env
        &&& admits(w.module, w.env)
        &&& q.query == self.query@
        &&& q.row == at.row
        &&& q.shown == names_of(self.shown.names@)
        &&& q.closed == self.shown.closed
        &&& q.before == super::column::before_of(self.shown.before)
        &&& match (self.each, q.each) {
            (None, None) => true,
            (Some(field), Some((name, v))) => name == field@ && is_given(at, v) && !(one(
                v,
            ) is List),
            _ => false,
        }
    }
}

// ---- What the names of a result depend on
/// Two rows of results that have the same names are asked the same of them.
pub proof fn lemma_same_names(a: Asked, b: Asked, columns: Seq<Selected>)
    requires
        a.shown == b.shown,
        a.closed == b.closed,
        a.before == b.before,
    ensures
        forall|name: Text| #[trigger] field_of(a, name) == field_of(b, name),
        forall|name: Text| #[trigger] results::is_there(a, name) == results::is_there(b, name),
        forall|i: int|
            0 <= i < columns.len() ==> #[trigger] results::name_of(a, columns, i)
                == results::name_of(b, columns, i),
        results::names_of(a, columns) == results::names_of(b, columns),
        forall|of: Statement| #[trigger]
            results::keys_of(a, of, columns) == results::keys_of(b, of, columns),
        results::clash(a, columns) == results::clash(b, columns),
        results::has_own_name(a, columns) == results::has_own_name(b, columns),
        forall|n: int| #[trigger]
            results::shown_names(a, columns, n) == results::shown_names(b, columns, n),
{
    assert forall|name: Text| #[trigger] field_of(a, name) == field_of(b, name) by {}
    assert forall|name: Text| #[trigger]
        results::is_there(a, name) == results::is_there(b, name) by {
        assert(field_of(a, name) == field_of(b, name));
    }
    assert forall|i: int| 0 <= i < columns.len() implies #[trigger] results::name_of(a, columns, i)
        == results::name_of(b, columns, i) by {
        lemma_same_name(a, b, columns, i);
    }
    assert(results::names_of(a, columns) =~= results::names_of(b, columns)) by {
        assert forall|i: int| 0 <= i < columns.len() implies results::name_of(a, columns, i)
            == results::name_of(b, columns, i) by {
            lemma_same_name(a, b, columns, i);
        }
    }
    assert forall|of: Statement| #[trigger]
        results::keys_of(a, of, columns) == results::keys_of(b, of, columns) by {
        assert(results::group_fields(of).map_values(|field: String| field_of(a, field@))
            =~= results::group_fields(of).map_values(|field: String| field_of(b, field@)));
        assert(columns.map_values(|column: Selected| results::read_by(a, column))
            =~= columns.map_values(|column: Selected| results::read_by(b, column)));
    }
    assert forall|i: int, j: int| 0 <= i < j < columns.len() implies #[trigger] results::name_twice(
        a,
        columns,
        i,
        j,
    ) == results::name_twice(b, columns, i, j) && results::field_at(a, columns[i])
        == results::field_at(b, columns[i]) && results::field_at(a, columns[j])
        == results::field_at(b, columns[j]) by {
        lemma_same_name(a, b, columns, i);
        lemma_same_name(a, b, columns, j);
    }
    assert(results::clash(a, columns) == results::clash(b, columns)) by {
        if results::clash(a, columns) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < j < columns.len() && #[trigger] results::name_twice(a, columns, i, j) && !(
                results::field_at(a, columns[i]) is Some && results::field_at(a, columns[i])
                    == results::field_at(a, columns[j]));
            assert(results::name_twice(b, columns, i, j));
        }
        if results::clash(b, columns) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < j < columns.len() && #[trigger] results::name_twice(b, columns, i, j) && !(
                results::field_at(b, columns[i]) is Some && results::field_at(b, columns[i])
                    == results::field_at(b, columns[j]));
            lemma_same_name(a, b, columns, i);
            lemma_same_name(a, b, columns, j);
            assert(results::name_twice(a, columns, i, j));
        }
    }
    assert(results::has_own_name(a, columns) == results::has_own_name(b, columns)) by {
        if results::has_own_name(a, columns) {
            let i = choose|i: int|
                0 <= i < columns.len() && (#[trigger] results::name_of(a, columns, i) matches Some(
                    name,
                ) && super::meaning::starts(name, "$"@));
            lemma_same_name(a, b, columns, i);
            assert(results::name_of(b, columns, i) == results::name_of(a, columns, i));
        }
        if results::has_own_name(b, columns) {
            let i = choose|i: int|
                0 <= i < columns.len() && (#[trigger] results::name_of(b, columns, i) matches Some(
                    name,
                ) && super::meaning::starts(name, "$"@));
            lemma_same_name(a, b, columns, i);
            assert(results::name_of(a, columns, i) == results::name_of(b, columns, i));
        }
    }
    assert forall|n: int| #[trigger]
        results::shown_names(a, columns, n) == results::shown_names(b, columns, n) by {
        lemma_same_shown(a, b, columns, n);
    }
}

/// A column has the same name in both.
proof fn lemma_same_name(a: Asked, b: Asked, columns: Seq<Selected>, i: int)
    requires
        a.shown == b.shown,
        a.closed == b.closed,
        a.before == b.before,
    ensures
        results::name_of(a, columns, i) == results::name_of(b, columns, i),
        results::field_at(a, columns[i]) == results::field_at(b, columns[i]),
{
    assert forall|name: Text| #[trigger] field_of(a, name) == field_of(b, name) by {}
}

/// The first columns are shown by the same names in both.
proof fn lemma_same_shown(a: Asked, b: Asked, columns: Seq<Selected>, n: int)
    requires
        a.shown == b.shown,
        a.closed == b.closed,
        a.before == b.before,
    ensures
        results::shown_names(a, columns, n) == results::shown_names(b, columns, n),
    decreases n,
{
    assert forall|name: Text| #[trigger] field_of(a, name) == field_of(b, name) by {}
    if 0 < n <= columns.len() {
        lemma_same_shown(a, b, columns, n - 1);
        lemma_same_name(a, b, columns, n - 1);
    }
}

} // verus!
