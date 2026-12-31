//! The exclusions that deploy writes beside a rule's query, not in it.
//!
//! An Elastic rule that takes `filters`, every type but `esql`, has one more filter,
//! which Elasticsearch puts beside the query, and beside each event query of an EQL
//! sequence. So [`filtered`] puts them on each `source` of the query's module: below a
//! sequence, and below the step of an event that must be missing. It reads the clauses
//! that deploy sends (`opentide_workspace::exclusions`), and no other: `term` and
//! `wildcard` of one value, and a `bool` of them.
//!
//! A Sysdig rule has one more Falco exception for each, which Falco writes after the
//! condition: [`excepted`].
//!
//! Verus: proved in #5252
//!
//! [`filtered`]: of an admitted world, each plan that is a filtered
//! source gives the rows it gave that no clause holds for. What it makes of the steps of
//! an EQL sequence is not told. And [`excepted`]: within the limits of the Falco
//! lowering, the rows of the new plan are sifted from those of the old one.

use opentide_core::json::Json as Filter;
use opentide_mir::{Checked, Kind as Is};
#[cfg(verus_keep_ghost)]
use opentide_mir::{is_form, json};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::below;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{canonical, get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::source_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, is_plain, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

use super::Entry;
#[cfg(verus_keep_ghost)]
use super::apart::less;
#[cfg(verus_keep_ghost)]
use super::noted::{
    is_kept, lemma_note_gone, lemma_nothing, lemma_one_list, lemma_one_object, lemma_said,
    members_say,
};
#[cfg(verus_keep_ghost)]
use super::related::{is_a, lemma_inside, lemma_node};
#[cfg(not(verus_keep_ghost))]
use super::unchecked;
#[cfg(verus_keep_ghost)]
use super::{lemma_plans, unchecked};
use crate::falco;
#[cfg(verus_keep_ghost)]
use crate::falco::excluded::{lemma_one_each, sifted_by, theorem_excepted, within_exceptions};
use crate::form::{From, Json, Plan, Predicate, Value as _};
use crate::form::{copy, list, object, text, under};
use crate::index::{any_of, negated};
#[cfg(verus_keep_ghost)]
use crate::kuery::{meaning as kibana, reads_all};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_filter_says};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_all, lemma_dress, lemma_dressed};
#[cfg(verus_keep_ghost)]
use crate::made::{
    lemma_json, lemma_one_form, lemma_one_form_plan, listed, members_of, module_says, says,
    says_plan,
};
use crate::session::Lowered;
#[cfg(verus_keep_ghost)]
use crate::told::{
    kept, lemma_filter_tells, lemma_kept_twice, lemma_not_tells, lemma_one_of_tells, one_of, tells,
    true_when,
};

mod clauses;
#[cfg(verus_keep_ghost)]
pub mod meaning;

use clauses::Clauses;

verus! {

/// Whether one of some exclusions' clauses holds for an event.
pub open spec fn taken(
    w: World,
    lucene: bool,
    ecs: bool,
    row: Record,
    entries: Seq<(Entry, Filter)>,
) -> bool {
    exists|i: int|
        0 <= i < entries.len() && meaning::holds(
            meaning::Asked { env: w.env, own: w.module.tokenizers, lucene, ecs, row },
            (#[trigger] entries[i]).1,
        )
}

/// Whether an event stays: no clause holds for it.
pub open spec fn remains(
    w: World,
    lucene: bool,
    ecs: bool,
    row: Record,
    entries: Seq<(Entry, Filter)>,
) -> bool {
    !taken(w, lucene, ecs, row, entries)
}

/// Whether a plan is a source behind filters alone.
pub open spec fn sourced(p: means::Plan) -> bool
    decreases p,
{
    match p {
        means::Plan::Source { .. } => true,
        means::Plan::Filter { input, .. } => sourced(*input),
        _ => false,
    }
}

/// Whether a plan is another one with a filter of this condition over its source.
pub open spec fn covered(p: means::Plan, q: means::Plan, c: means::Predicate) -> bool
    decreases p,
{
    match p {
        means::Plan::Source { .. } => q matches means::Plan::Filter { input, condition } && *input
            == p && condition == c,
        means::Plan::Filter { input, condition } => q matches means::Plan::Filter {
            input: other,
            condition: same,
        } && same == condition && covered(*input, *other, c),
        _ => true,
    }
}

/// Whether indices hold documents of ECS, as `filtered` and the languages read it.
pub open spec fn ecs_of(indices: Seq<&str>) -> bool {
    indices.len() > 0 && kibana::hold_ecs(indices)
}

/// Whether a condition is true at a place just of the events that stay there, for a module
/// of this language and these indices.
pub open spec fn drops(
    w: World,
    c: means::Predicate,
    here: Scope,
    language: Seq<char>,
    indices: Seq<&str>,
    entries: Seq<(Entry, Filter)>,
) -> bool {
    tells(w, c, here, remains(w, language == "lucene"@, ecs_of(indices), here.row, entries))
}

/// Whether a plan is another one with a filter over its source that keeps the events that
/// stay, wherever it is read.
pub open spec fn narrowing(
    p: means::Plan,
    q: means::Plan,
    c: means::Predicate,
    language: Seq<char>,
    indices: Seq<&str>,
    entries: Seq<(Entry, Filter)>,
) -> bool {
    covered(p, q, c) && forall|w: World, here: Scope|
        admits(w.module, w.env) ==> #[trigger] drops(w, c, here, language, indices, entries)
}

/// Whether what a lowering says beside its module is what another one says.
pub open spec fn beside_module(a: Lowered, b: Lowered) -> bool {
    &&& b.left_out == a.left_out
    &&& b.gave_up == a.gave_up
    &&& b.mended == a.mended
    &&& b.unread == a.unread
}

/// Whether a module is another one that reads of each source only the events that no
/// clause holds for. With no exclusion it is the other one. What the module's language
/// says is whether the clauses are asked beside a query of Lucene.
pub open spec fn narrowed(
    m: means::Module,
    n: means::Module,
    entries: Seq<(Entry, Filter)>,
    indices: Seq<&str>,
) -> bool {
    if entries.len() == 0 {
        n == m
    } else {
        &&& n == means::Module { plans: n.plans, ..m }
        &&& forall|name: Seq<char>| #[trigger]
            m.plans.dom().contains(name) ==> n.plans.dom().contains(name) && (sourced(m.plans[name])
                ==> exists|c: means::Predicate| #[trigger]
                narrowing(m.plans[name], n.plans[name], c, m.language, indices, entries))
    }
}

/// A source without a window gives the same rows wherever it is read.
proof fn lemma_source_anywhere(w: World, p: means::Plan, a: Scope, b: Scope, names: Seq<Seq<char>>)
    requires
        reads_all(p, names),
    ensures
        table(w, p, a) == table(w, p, b),
{
    source_is(w, p, a);
    source_is(w, p, b);
    reveal(opentide_semantics::meaning::reached);
}

/// **A source, or a filter of one, that is narrowed gives the rows it gave that are not
/// `described`**, in their order, when the narrowing filter keeps those.
proof fn lemma_narrowed(
    w: World,
    p: means::Plan,
    q: means::Plan,
    c: means::Predicate,
    at: Scope,
    names: Seq<Seq<char>>,
    hold: spec_fn(Record) -> bool,
    stays: spec_fn(Record) -> bool,
    described: spec_fn(Record) -> bool,
)
    requires
        reads_all(p, names) || (p matches means::Plan::Filter { input, condition } && reads_all(
            *input,
            names,
        ) && forall|here: Scope| #[trigger] tells(w, condition, here, hold(here.row))),
        covered(p, q, c),
        forall|here: Scope| #[trigger] tells(w, c, here, stays(here.row)),
        forall|row: Record| #[trigger] stays(row) == !described(row),
    ensures
        table(w, q, at) == less(table(w, p, at), described),
{
    assert(stays =~= (|row: Record| !described(row)));
    if reads_all(p, names) {
        lemma_filter_tells(w, q, at, stays);
        lemma_source_anywhere(w, p, at.part(0), at, names);
    } else {
        let input = *p->Filter_input;
        let inner = *q->Filter_input;
        assert(covered(input, inner, c));
        lemma_filter_tells(w, p, at, hold);
        lemma_filter_tells(w, q, at, hold);
        lemma_filter_tells(w, inner, at.part(0), stays);
        lemma_source_anywhere(w, input, at.part(0).part(0), at.part(0), names);
        if let Ok(rows) = table(w, input, at.part(0)) {
            lemma_kept_twice(rows, stays, hold);
            lemma_kept_twice(rows, hold, stays);
            assert((|row: Record| stays(row) && hold(row)) =~= (|row: Record|
                hold(row) && stays(row)));
        }
    }
}

/// Of no exclusion every row stays.
proof fn lemma_none_taken(rows: Fate<Table>, described: spec_fn(Record) -> bool)
    requires
        forall|row: Record| !#[trigger] described(row),
    ensures
        less(rows, described) == rows,
{
    if let Ok(rows) = rows {
        lemma_kept_every(rows, |row: Record| !described(row));
    }
}

/// A test that holds of every row keeps them all.
proof fn lemma_kept_every(rows: Table, holds: spec_fn(Record) -> bool)
    requires
        forall|row: Record| #[trigger] holds(row),
    ensures
        kept(rows, holds) == rows,
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_kept_every(rows.drop_last(), holds);
        assert(holds(rows.last().row));
        assert(rows.drop_last().push(rows.last()) =~= rows);
    }
}

/// **The plan `main` of a narrowed module gives the rows of the other's that no clause
/// holds for**, where the other is a source, or a filter of one whose condition tells
/// `hold`. What a language proves of its queries is such a plan.
pub(crate) proof fn lemma_gives(
    m: means::Module,
    n: means::Module,
    entries: Seq<(Entry, Filter)>,
    indices: Seq<&str>,
    w: World,
    at: Scope,
    names: Seq<Seq<char>>,
    hold: spec_fn(Record) -> bool,
)
    requires
        narrowed(m, n, entries, indices),
        m.plans.dom().contains("main"@),
        admits(w.module, w.env),
        reads_all(m.plans["main"@], names) || (m.plans["main"@] matches means::Plan::Filter {
            input,
            condition,
        } && reads_all(*input, names) && forall|here: Scope| #[trigger]
            tells(w, condition, here, hold(here.row))),
    ensures
        n.plans.dom().contains("main"@),
        table(w, n.plans["main"@], at) == less(
            table(w, m.plans["main"@], at),
            |row: Record|
                taken(
                    w,
                    m.language == "lucene"@,
                    indices.len() > 0 && kibana::hold_ecs(indices),
                    row,
                    entries,
                ),
        ),
{
    let lucene = m.language == "lucene"@;
    let ecs = ecs_of(indices);
    let p = m.plans["main"@];
    let described = |row: Record| taken(w, lucene, ecs, row, entries);
    if entries.len() == 0 {
        lemma_none_taken(table(w, p, at), described);
    } else {
        let q = n.plans["main"@];
        assert(m.plans.dom().contains("main"@));
        assert(sourced(p)) by {
            reveal_with_fuel(sourced, 2);
        }
        let c = choose|c: means::Predicate| #[trigger]
            narrowing(p, q, c, m.language, indices, entries);
        let stays = |row: Record| remains(w, lucene, ecs, row, entries);
        assert forall|here: Scope| #[trigger] tells(w, c, here, stays(here.row)) by {
            assert(drops(w, c, here, m.language, indices, entries));
        }
        lemma_narrowed(w, p, q, c, at, names, hold, stays, described);
    }
}

/// Whether `b` is `a` with the filter of `meets` over its source: of a value that is
/// neither a source nor a filter it says nothing.
spec fn sifted(a: formal::Json, b: formal::Json, meets: formal::Json) -> bool
    decreases a,
    via sifted_decreases
{
    if is_a(a, "source"@) {
        &&& is_a(b, "filter"@)
        &&& get(b, "input"@) == Some(a)
        &&& get(b, "where"@) == Some(meets)
    } else if is_a(a, "filter"@) {
        &&& is_a(b, "filter"@)
        &&& get(b, "where"@) == get(a, "where"@)
        &&& match (get(a, "input"@), get(b, "input"@)) {
            (Some(x), Some(y)) => sifted(x, y, meets),
            (None, None) => true,
            _ => false,
        }
    } else {
        true
    }
}

#[via_fn]
proof fn sifted_decreases(a: formal::Json, b: formal::Json, meets: formal::Json) {
    if get(a, "input"@) is Some {
        lemma_inside(a, "input"@);
    }
}

/// The plans as they are read: each sifted plan is covered.
proof fn lemma_sifted(
    a: formal::Json,
    b: formal::Json,
    meets: formal::Json,
    p: means::Plan,
    q: means::Plan,
) -> (c: means::Predicate)
    requires
        sifted(a, b, meets),
        says_plan(a, p),
        says_plan(b, q),
        is_plain(a),
        is_plain(b),
        sourced(p),
    ensures
        says(meets, c),
        covered(p, q, c),
    decreases p,
{
    lemma_node(a, p);
    reveal_strlit("source");
    reveal_strlit("filter");
    lemma_filter_says(b, q);
    lemma_inside(b, "input"@);
    lemma_inside(b, "where"@);
    let condition = q->Filter_condition;
    if p is Source {
        lemma_one_form_plan(a, a, *q->Filter_input, p);
        condition
    } else {
        assert(!is_a(a, "source"@));
        lemma_filter_says(a, p);
        lemma_inside(a, "input"@);
        lemma_inside(a, "where"@);
        let w = get(a, "where"@)->0;
        lemma_one_form(w, w, p->Filter_condition, condition);
        lemma_sifted(
            get(a, "input"@)->0,
            get(b, "input"@)->0,
            meets,
            *p->Filter_input,
            *q->Filter_input,
        )
    }
}

/// Whether what is under a name in both is as `rel` says, when the members of one have the
/// names of the other's, one for one.
proof fn lemma_member_rel(
    x: Seq<(Seq<char>, formal::Json)>,
    y: Seq<(Seq<char>, formal::Json)>,
    name: Seq<char>,
    rel: spec_fn(formal::Json, formal::Json) -> bool,
)
    requires
        x.len() == y.len(),
        forall|i: int|
            0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && (x[i].0 == name ==> rel(
                x[i].1,
                y[i].1,
            )),
    ensures
        match (member(x, name), member(y, name)) {
            (Some(a), Some(b)) => rel(a, b),
            (None, None) => true,
            _ => false,
        },
    decreases x.len(),
{
    if x.len() > 0 {
        assert(x.last() == x[x.len() - 1] && y.last() == y[x.len() - 1]);
        assert forall|i: int| 0 <= i < x.len() - 1 implies (#[trigger] x.drop_last()[i]).0
            == y.drop_last()[i].0 && (x.drop_last()[i].0 == name ==> rel(
            x.drop_last()[i].1,
            y.drop_last()[i].1,
        )) by {
            assert(x.drop_last()[i] == x[i]);
        }
        lemma_member_rel(x.drop_last(), y.drop_last(), name, rel);
    }
}

/// Two modules whose forms differ in what is under `plans` alone are the same but for
/// their plans.
proof fn lemma_same_but_plans(a: formal::Json, b: formal::Json, m: means::Module, n: means::Module)
    requires
        is_form(a, m),
        is_form(b, n),
        is_plain(a),
        forall|name: Seq<char>| name != "plans"@ ==> #[trigger] get(a, name) == get(b, name),
    ensures
        n == (means::Module { plans: n.plans, ..m }),
        get(a, "language"@) == Some(formal::Json::Str(m.language)),
{
    reveal(is_form);
    reveal(form::module_of);
    reveal_strlit("plans");
    reveal_strlit("language");
    reveal_strlit("profile");
    reveal_strlit("once");
    reveal_strlit("tokenizers");
    reveal_strlit("context");
    reveal_strlit("bounds");
    reveal_strlit("alert");
    assert(get(a, "language"@) == get(b, "language"@));
    assert(get(a, "profile"@) == get(b, "profile"@));
    assert(get(a, "once"@) == get(b, "once"@));
    assert(get(a, "tokenizers"@) == get(b, "tokenizers"@));
    assert(get(a, "context"@) == get(b, "context"@));
    assert(get(a, "bounds"@) == get(b, "bounds"@));
    assert(get(a, "alert"@) == get(b, "alert"@));
    let v = get(a, "alert"@)->0;
    if !(v is Null) {
        lemma_inside(a, "alert"@);
        let deep = below(v);
        let again = readers(deep);
        let (r, q) = (readers(form::depth(a)), readers(form::depth(b)));
        opentide_semantics::same_module::lemma_agree(form::depth(a), deep, deep);
        opentide_semantics::same_module::lemma_agree(form::depth(b), deep, deep);
        opentide_semantics::same_module::lemma_alert(r, again, v);
        opentide_semantics::same_module::lemma_alert(q, again, v);
        assert(form::alert_form(r, v) == form::alert_form(again, canonical(v)));
        assert(form::alert_form(q, v) == form::alert_form(again, canonical(v)));
    }
}

} // verus!
/// The module `lowered` of an Elastic rule's query with its exclusions: each entry, and
/// the clause that deploy sends for it. `indices` are the rule's.
///
/// # Errors
///
/// When a clause is none that deploy writes, or the module does not check: a bug,
/// never the query's.
#[verus_spec(r =>
    ensures
        entries@.len() == 0 ==> r == Ok::<Lowered, String>(lowered),
        r matches Ok(it) ==> narrowed(lowered.module@, it.module@, entries@, indices@),
        r matches Ok(it) ==> beside_module(lowered, it),
        r is Ok ==> forall|k: int| 0 <= k < entries@.len() ==> meaning::sent_within((#[trigger] entries@[k]).1, 16),
)]
pub fn filtered(
    lowered: Lowered,
    entries: &[(Entry, Filter)],
    indices: &[&str],
) -> Result<Lowered, String> {
    if entries.is_empty() {
        return Ok(lowered);
    }
    let draft = copy(lowered.module.json());
    let read = Clauses {
        lucene: says_lucene(&draft),
        ecs: !indices.is_empty() && crate::kuery::indices_are_ecs(indices),
    };
    let Some((names, tests)) = read_entries(&read, entries) else {
        return Err("an exclusion's filter is not one that deploy writes".to_owned());
    };
    proof_decl! { let ghost given = tests@; }
    let excluded = Excluded::of(&names, tests);
    let draft = over_module(draft, &excluded);
    let module = match Checked::of(draft) {
        Ok(module) => module,
        Err(problems) => return Err(unchecked(&problems)),
    };
    proof! {
        let (a, b) = (lowered.module.form(), module.form());
        let (m, n) = (lowered.module@, module@);
        lemma_plans(a, m);
        lemma_plans(b, n);
        lemma_same_but_plans(a, b, m, n);
        let lucene = m.language == "lucene"@;
        let ecs = ecs_of(indices@);
        assert(read.lucene == lucene && read.ecs == ecs);
        let (x, y) = (get(a, "plans"@)->0->Object_0, get(b, "plans"@)->0->Object_0);
        let meets = excluded.meets.formal();
        lemma_inside(a, "plans"@);
        lemma_inside(b, "plans"@);
        assert forall|name: Seq<char>| #[trigger] m.plans.dom().contains(name) implies
            n.plans.dom().contains(name) && (sourced(m.plans[name]) ==> exists|c: means::Predicate|
                #[trigger] narrowing(m.plans[name], n.plans[name], c, m.language, indices@, entries@)) by {
            lemma_member_rel(x, y, name, |p: formal::Json, q: formal::Json| sifted(p, q, meets));
            assert(n.plans.dom().contains(name));
            if sourced(m.plans[name]) {
                lemma_inside(formal::Json::Object(x), name);
                lemma_inside(formal::Json::Object(y), name);
                let c = lemma_sifted(member(x, name)->0, member(y, name)->0, meets, m.plans[name], n.plans[name]);
                assert forall|w: World, here: Scope| admits(w.module, w.env) implies #[trigger] drops(w, c, here, m.language, indices@, entries@) by {
                    let q = meaning::Asked { env: w.env, own: w.module.tokenizers, lucene, ecs, row: here.row };
                    let hold = Seq::new(entries@.len(), |k: int| meaning::holds(q, entries@[k].1));
                    assert forall|k: int| 0 <= k < given.len() implies true_when(w, #[trigger] given[k], here, hold[k]) by {
                        assert(true_when(w, given[k], here, meaning::holds(q, entries@[k].1)));
                    }
                    assert(true_when(w, excluded.meets, here, none_of(hold)));
                    assert(none_of(hold) == remains(w, lucene, ecs, here.row, entries@)) by {
                        if exists|k: int| 0 <= k < hold.len() && hold[k] {
                            let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                            assert(meaning::holds(q, entries@[k].1));
                        }
                        if taken(w, lucene, ecs, here.row, entries@) {
                            let k = choose|k: int| 0 <= k < entries@.len() && meaning::holds(q, (#[trigger] entries@[k]).1);
                            assert(hold[k]);
                        }
                    }
                }
                assert(narrowing(m.plans[name], n.plans[name], c, m.language, indices@, entries@));
            }
        }
    }
    Ok(Lowered {
        module,
        left_out: lowered.left_out,
        gave_up: lowered.gave_up,
        mended: lowered.mended,
        as_drafted: false,
        unread: lowered.unread,
        large: lowered.large,
        guessed: lowered.guessed,
    })
}

/// Each exclusion's entry, and the test of the events that its clause holds for. `None`
/// just where a clause is none that deploy writes, or has more than 16 `bool`s in one
/// another.
#[verus_spec(r =>
    ensures
        r is Some == (forall|k: int| 0 <= k < entries@.len() ==> meaning::sent_within((#[trigger] entries@[k]).1, 16)),
        r matches Some((names, tests)) ==> {
            &&& names@.len() == entries@.len()
            &&& tests@.len() == entries@.len()
            &&& forall|k: int| 0 <= k < entries@.len() ==> *(#[trigger] names@[k]) == entries@[k].0
            &&& forall|k: int, w: World, at: Scope|
                #![trigger true_when(w, tests@[k], at, meaning::holds(meaning::Asked { env: w.env, own: w.module.tokenizers, lucene: read.lucene, ecs: read.ecs, row: at.row }, entries@[k].1))]
                0 <= k < entries@.len() && admits(w.module, w.env) ==> true_when(w, tests@[k], at, meaning::holds(meaning::Asked { env: w.env, own: w.module.tokenizers, lucene: read.lucene, ecs: read.ecs, row: at.row }, entries@[k].1))
        },
)]
fn read_entries<'e>(
    read: &Clauses,
    entries: &'e [(Entry, Filter)],
) -> Option<(Vec<&'e Entry>, Vec<Predicate>)> {
    let mut tests: Vec<Predicate> = Vec::new();
    let mut names: Vec<&Entry> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= entries@.len(),
            tests@.len() == i,
            names@.len() == i,
            forall|k: int| 0 <= k < i ==> meaning::sent_within((#[trigger] entries@[k]).1, 16),
            forall|k: int| 0 <= k < i ==> *(#[trigger] names@[k]) == entries@[k].0,
            forall|k: int, w: World, at: Scope|
                #![trigger true_when(w, tests@[k], at, meaning::holds(meaning::Asked { env: w.env, own: w.module.tokenizers, lucene: read.lucene, ecs: read.ecs, row: at.row }, entries@[k].1))]
                0 <= k < i && admits(w.module, w.env) ==> true_when(w, tests@[k], at, meaning::holds(meaning::Asked { env: w.env, own: w.module.tokenizers, lucene: read.lucene, ecs: read.ecs, row: at.row }, entries@[k].1)),
        decreases entries@.len() - i
    ))]
    while i < entries.len() {
        let (entry, clause) = &entries[i];
        let test = read.clause(clause, 16)?;
        names.push(entry);
        proof_decl! { let ghost was = tests@; }
        tests.push(test);
        proof! {
            assert forall|k: int, w: World, at: Scope|
                #![trigger true_when(w, tests@[k], at, meaning::holds(meaning::Asked { env: w.env, own: w.module.tokenizers, lucene: read.lucene, ecs: read.ecs, row: at.row }, entries@[k].1))]
                0 <= k < i + 1 && admits(w.module, w.env) implies true_when(w, tests@[k], at, meaning::holds(meaning::Asked { env: w.env, own: w.module.tokenizers, lucene: read.lucene, ecs: read.ecs, row: at.row }, entries@[k].1)) by {
                if k < i {
                    assert(tests@[k] == was[k]);
                } else {
                    assert(clauses::asked_of(w, read.lucene, read.ecs, at.row) == meaning::Asked { env: w.env, own: w.module.tokenizers, lucene: read.lucene, ecs: read.ecs, row: at.row });
                }
            }
        }
        i += 1;
    }
    Some((names, tests))
}

/// The module `lowered` of a Falco condition with the exclusions of its rule: each
/// entry, and the exception that deploy sends for it. `definitions` are the rule's.
///
/// # Errors
///
/// When the module does not check: a bug, never the query's.
#[verus_spec(r =>
    ensures
        r matches Ok(it) ==> excepted_rows(lowered.module@, it.module@, *definitions, exceptions_of(entries@)),
        r matches Ok(it) ==> beside_module(lowered, it),
)]
#[expect(clippy::too_many_lines, reason = "the proof stands with what it is of")]
pub fn excepted(
    lowered: Lowered,
    entries: &[(Entry, falco::Exception)],
    definitions: &falco::Definitions,
) -> Result<Lowered, String> {
    let mut exceptions: Vec<&falco::Exception> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= entries@.len(),
            exceptions@ == exceptions_of(entries@).take(i as int),
        decreases entries@.len() - i
    ))]
    while i < entries.len() {
        exceptions.push(&entries[i].1);
        i += 1;
        proof! { assert(exceptions@ =~= exceptions_of(entries@).take(i as int)); }
    }
    proof! { assert(exceptions@ =~= exceptions_of(entries@)); }
    let made = falco::excepted(&exceptions, definitions)?;
    proof! { lemma_one_each(made@, exceptions@, *definitions); }
    let mut names: Vec<&Entry> = Vec::new();
    let mut placed: Vec<Json> = Vec::new();
    let mut tests: Vec<Predicate> = Vec::new();
    proof_decl! { let ghost mut which: Seq<int> = Seq::empty(); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= made@.len(),
            made@.len() == entries@.len(),
            names.len() == which.len(),
            placed@.len() == which.len(),
            tests@.len() == which.len(),
            forall|k: int| 0 <= k < which.len() ==> 0 <= #[trigger] which[k] < i && made@[which[k]] is Some,
            forall|j: int| 0 <= j < i && (#[trigger] made@[j]) is Some ==> exists|k: int| 0 <= k < which.len() && which[k] == j,
            forall|k: int| 0 <= k < which.len() ==> json(#[trigger] placed@[k]) == made@[which[k]]->0.formal(),
            forall|k: int| 0 <= k < which.len() ==> canonical((#[trigger] tests@[k]).formal()) == canonical(json(placed@[k]))
                && (is_plain(json(placed@[k])) ==> is_plain(tests@[k].formal())),
        decreases made@.len() - i
    ))]
    while i < made.len() {
        // One without values excludes nothing.
        if let Some(test) = &made[i] {
            names.push(&entries[i].0);
            placed.push(copy(test.draft()));
            tests.push(Predicate::from_json(unplaced(copy(test.draft()))));
            proof_decl! { let ghost was = which; }
            proof! {
                which = which.push(i as int);
                assert forall|j: int| 0 <= j < i + 1 && (#[trigger] made@[j]) is Some implies exists|k: int| 0 <= k < which.len() && which[k] == j by {
                    if j < i {
                        let k = choose|k: int| 0 <= k < was.len() && was[k] == j;
                        assert(which[k] == j);
                    } else {
                        assert(which[was.len() as int] == j);
                    }
                }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost es = exceptions@; }
    if tests.is_empty() {
        proof! {
            assert forall|j: int| 0 <= j < es.len() implies falco::meaning::exception_text(*#[trigger] es[j]) is Nothing by {
                if made@[j] is Some {
                    let k = choose|k: int| 0 <= k < which.len() && which[k] == j;
                }
            }
        }
        return Ok(lowered);
    }
    let draft = copy(lowered.module.json());
    if !has_main(&draft) {
        return Err("the module has no plan".to_owned());
    }
    // The tests as they were made, read beside the module's own: what they say is what
    // the same say without their places, which are places of no text.
    proof_decl! { let ghost made_tests = placed@; }
    let check = Excluded {
        names: via(&names),
        meets: Predicate::from_json(object(vec![("all", list(placed))])),
    };
    let _placed_module = match Checked::of(over_main(copy(lowered.module.json()), &check)) {
        Ok(module) => module,
        Err(problems) => return Err(unchecked(&problems)),
    };
    proof_decl! { let ghost bare = tests@; }
    let excluded = Excluded::of(&names, tests);
    let module = match Checked::of(over_main(draft, &excluded)) {
        Ok(module) => module,
        Err(problems) => return Err(unchecked(&problems)),
    };
    proof! {
        let (a, b, c) = (lowered.module.form(), module.form(), _placed_module.form());
        let (m, n) = (lowered.module@, module@);
        lemma_replaced_main(a, b, m, n, excluded.meets.formal());
        let check_form = check.meets.formal();
        assert(check_form->Object_0 =~= seq![("all"@, listed(made_tests))]);
        lemma_replaced_main(a, c, m, _placed_module@, check_form);
        let whole = _placed_module@.plans["main"@]->Filter_condition;
        lemma_all_of(check_form, made_tests, whole);
        let d = *definitions;
        let may = exceptions_of(entries@);
        assert(es == may);
        if within_exceptions(d, may) {
            let condition = n.plans["main"@]->Filter_condition;
            let (q, named) = lemma_gathered(excluded.meets, bare, condition);
            assert forall|k: int, s: means::Predicate|
                #![trigger says(bare[k].formal(), s)]
                0 <= k < which.len() && says(bare[k].formal(), s) implies says(made@[which[k]]->0.formal(), s) by {
                let other = whole->All_0[k];
                assert(says(json(made_tests[k]), other));
                lemma_one_form(bare[k].formal(), json(made_tests[k]), s, other);
            }
            assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] sifted_at(w, at, m.plans["main"@], n.plans["main"@], d, may) by {
                theorem_excepted(w, m.plans["main"@], n.plans["main"@], at, d, may, made@, q, named, bare, which);
            }
        }
    }
    Ok(Lowered {
        module,
        left_out: lowered.left_out,
        gave_up: lowered.gave_up,
        mended: lowered.mended,
        as_drafted: false,
        unread: lowered.unread,
        large: lowered.large,
        guessed: lowered.guessed,
    })
}

verus! {

/// Whether none of some holds.
spec fn none_of(hold: Seq<bool>) -> bool {
    !exists|i: int| 0 <= i < hold.len() && hold[i]
}

/// Whether `c` says that none of `q` holds, `q` any of `named`, each of which says what
/// the test in its place does.
spec fn gathers(
    c: means::Predicate,
    q: means::Predicate,
    named: Seq<Predicate>,
    tests: Seq<Predicate>,
) -> bool {
    &&& c == means::Predicate::Not(Box::new(means::Predicate::Settle(Box::new(q))))
    &&& one_of(q, named)
    &&& named.len() == tests.len()
    &&& forall|k: int, p: means::Predicate|
        #![trigger says(named[k].formal(), p)]
        0 <= k < tests.len() && says(named[k].formal(), p) ==> says(tests[k].formal(), p)
}

/// Whether what some tests are gathered into is read as that.
spec fn gathered(meets: Predicate, tests: Seq<Predicate>) -> bool {
    forall|c: means::Predicate| #[trigger]
        says(meets.formal(), c) ==> exists|q: means::Predicate, named: Seq<Predicate>|
            gathers(c, q, named, tests)
}

/// The parts of what tests are gathered into.
proof fn lemma_gathered(meets: Predicate, tests: Seq<Predicate>, c: means::Predicate) -> (r: (
    means::Predicate,
    Seq<Predicate>,
))
    requires
        gathered(meets, tests),
        says(meets.formal(), c),
    ensures
        gathers(c, r.0, r.1, tests),
{
    choose|q: means::Predicate, named: Seq<Predicate>| gathers(c, q, named, tests)
}

/// The exceptions of some entries, in their order.
pub open spec fn exceptions_of<'a>(entries: Seq<(Entry, falco::Exception)>) -> Seq<
    &'a falco::Exception,
> {
    Seq::new(entries.len(), |i: int| &entries[i].1)
}

/// Whether at a place the rows of the new plan are sifted from those of the old one.
pub open spec fn sifted_at(
    w: World,
    at: Scope,
    p: means::Plan,
    q: means::Plan,
    d: falco::Definitions,
    exceptions: Seq<&falco::Exception>,
) -> bool {
    sifted_by(table(w, q, at), table(w, p, at.part(0)), w, d, exceptions)
}

/// What `excepted` makes of a module: the same one where no exception says anything, and
/// else one whose plan `main` alone is another, which, within the limits of the Falco
/// lowering, gives rows sifted from those the old one gives.
pub open spec fn excepted_rows(
    m: means::Module,
    n: means::Module,
    d: falco::Definitions,
    exceptions: Seq<&falco::Exception>,
) -> bool {
    ||| n == m && forall|i: int|
        0 <= i < exceptions.len() ==> falco::meaning::exception_text(
            *#[trigger] exceptions[i],
        ) is Nothing
    ||| {
        &&& m.plans.dom().contains("main"@)
        &&& n == means::Module { plans: m.plans.insert("main"@, n.plans["main"@]), ..m }
        &&& within_exceptions(d, exceptions) ==> forall|w: World, at: Scope|
            admits(w.module, w.env) ==> #[trigger] sifted_at(
                w,
                at,
                m.plans["main"@],
                n.plans["main"@],
                d,
                exceptions,
            )
    }
}

/// Whether a module's JSON is another one with a filter of `meets` over its plan `main`.
spec fn replaced(a: formal::Json, b: formal::Json, meets: formal::Json) -> bool {
    &&& forall|name: Seq<char>| name != "plans"@ ==> #[trigger] get(b, name) == get(a, name)
    &&& get(a, "plans"@) matches Some(formal::Json::Object(x)) ==> (get(b, "plans"@) matches Some(
        formal::Json::Object(y),
    ) && x.len() == y.len() && forall|i: int|
        0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && if x[i].0 == "main"@ {
            &&& is_a(y[i].1, "filter"@)
            &&& get(y[i].1, "input"@) == Some(x[i].1)
            &&& get(y[i].1, "where"@) == Some(meets)
        } else {
            y[i].1 == x[i].1
        })
}

/// Such a module has the other's plans, but `main`, which is a filter of the other's.
proof fn lemma_replaced_main(
    a: formal::Json,
    b: formal::Json,
    m: means::Module,
    n: means::Module,
    meets: formal::Json,
)
    requires
        is_form(a, m),
        is_form(b, n),
        replaced(a, b, meets),
        get(a, "plans"@) matches Some(p) && get(p, "main"@) is Some,
    ensures
        m.plans.dom().contains("main"@),
        n == (means::Module { plans: m.plans.insert("main"@, n.plans["main"@]), ..m }),
        n.plans["main"@] matches means::Plan::Filter { input, condition } && *input
            == m.plans["main"@] && says(meets, condition),
        is_plain(meets),
{
    lemma_plans(a, m);
    lemma_plans(b, n);
    lemma_same_but_plans(a, b, m, n);
    let (x, y) = (get(a, "plans"@)->0->Object_0, get(b, "plans"@)->0->Object_0);
    lemma_inside(a, "plans"@);
    lemma_inside(b, "plans"@);
    reveal_strlit("node");
    reveal_strlit("filter");
    assert forall|name: Seq<char>|
        #![trigger m.plans.dom().contains(name)]
        m.plans.dom().contains(name) == n.plans.dom().contains(name) && (name != "main"@
            && m.plans.dom().contains(name) ==> m.plans[name] == n.plans[name]) by {
        lemma_member_rel(x, y, name, |p: formal::Json, q: formal::Json| true);
        if name != "main"@ {
            lemma_member_rel(x, y, name, |p: formal::Json, q: formal::Json| p == q);
            if m.plans.dom().contains(name) {
                lemma_inside(formal::Json::Object(x), name);
                let one = member(x, name)->0;
                assert(member(y, name) == Some(one));
                assert(n.plans.dom().contains(name));
                lemma_one_form_plan(one, one, m.plans[name], n.plans[name]);
            }
        }
    }
    let rel = |p: formal::Json, q: formal::Json|
        is_a(q, "filter"@) && get(q, "input"@) == Some(p) && get(q, "where"@) == Some(meets);
    lemma_member_rel(x, y, "main"@, rel);
    lemma_inside(formal::Json::Object(x), "main"@);
    lemma_inside(formal::Json::Object(y), "main"@);
    let (p, q) = (member(x, "main"@)->0, member(y, "main"@)->0);
    assert(m.plans.dom().contains("main"@));
    assert(n.plans.dom().contains("main"@));
    let filter = n.plans["main"@];
    lemma_filter_says(q, filter);
    lemma_inside(q, "input"@);
    lemma_inside(q, "where"@);
    lemma_one_form_plan(p, p, *filter->Filter_input, m.plans["main"@]);
    // Key by key, which the solver does not always find by itself.
    let put = m.plans.insert("main"@, n.plans["main"@]);
    assert forall|name: Seq<char>|
        #![trigger put.dom().contains(name)]
        put.dom().contains(name) == n.plans.dom().contains(name) by {
        assert(m.plans.dom().contains(name) == n.plans.dom().contains(name));
    }
    assert forall|name: Seq<char>| #![trigger put[name]] put.dom().contains(name) implies put[name]
        == n.plans[name] by {
        if name != "main"@ {
            assert(m.plans.dom().contains(name));
        }
    }
    assert(n.plans =~= put);
}

/// What `all` of some values is read as is all of what they say, each plain.
proof fn lemma_all_of(j: formal::Json, of: Seq<Json>, c: means::Predicate)
    requires
        j == formal::Json::Object(seq![("all"@, listed(of))]),
        says(j, c),
        is_plain(j),
    ensures
        c matches means::Predicate::All(qs) && qs.len() == of.len() && forall|k: int|
            0 <= k < of.len() ==> says(json(#[trigger] of[k]), qs[k]) && is_plain(json(of[k])),
{
    let all = listed(of)->List_0;
    lemma_all(all, c);
    reveal_with_fuel(is_plain, 3);
    assert(is_plain(j->Object_0[0].1));
    assert forall|k: int| 0 <= k < of.len() implies says(json(#[trigger] of[k]), c->All_0[k])
        && is_plain(json(of[k])) by {
        assert(all[k] == json(of[k]));
    }
}

/// Whether some plans by their names are others but for `main`, a filter of the other's.
spec fn replaced_plans(a: formal::Json, b: formal::Json, meets: formal::Json) -> bool {
    a matches formal::Json::Object(x) ==> (b matches formal::Json::Object(y) && x.len() == y.len()
        && forall|i: int|
        0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && if x[i].0 == "main"@ {
            &&& is_a(y[i].1, "filter"@)
            &&& get(y[i].1, "input"@) == Some(x[i].1)
            &&& get(y[i].1, "where"@) == Some(meets)
        } else {
            y[i].1 == x[i].1
        })
}

/// Whether some plans by their names are others, each sifted.
spec fn over_plans(a: formal::Json, b: formal::Json, meets: formal::Json) -> bool {
    a matches formal::Json::Object(x) ==> (b matches formal::Json::Object(y) && x.len() == y.len()
        && forall|i: int|
        0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && sifted(x[i].1, y[i].1, meets))
}

} // verus!

/// Whether a module has a plan `main`.
#[verus_spec(r =>
    ensures
        r == (get(json(*module), "plans"@) matches Some(p) && get(p, "main"@) is Some),
)]
fn has_main(module: &Json) -> bool {
    match under(module, "plans") {
        Some(plans) => under(plans, "main").is_some(),
        None => false,
    }
}

/// A module with `excluded` over its plan `main`. All else stays.
#[verus_spec(r =>
    ensures
        replaced(json(module), json(r), excluded.meets.formal()),
)]
fn over_main(module: Json, excluded: &Excluded) -> Json {
    proof! { lemma_json(module); }
    proof_decl! { let ghost j = json(module); }
    let at = module.at;
    let members = match module.kind {
        Is::Object(members) => members,
        kind => return Json { at, kind },
    };
    let mut all: Vec<(String, Json)> = Vec::new();
    proof_decl! { let ghost of = members_of(members@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == members@,
            of == members_of(members@),
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == members@[i].0@,
            forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ != "plans"@ ==> json(all@[i].1) == json(members@[i].1),
            forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ == "plans"@ ==> replaced_plans(json(members@[i].1), json(all@[i].1), excluded.meets.formal()),
    ))]
    for (name, one) in members {
        let one = if name.as_str() == "plans" {
            over_main_named(one, excluded)
        } else {
            one
        };
        all.push((name, one));
    }
    let r = Json {
        at,
        kind: Is::Object(all),
    };
    proof! {
        lemma_json(r);
        let (x, y) = (of, members_of(all@));
        assert forall|name: Seq<char>| name != "plans"@ implies #[trigger] get(json(r), name) == get(j, name) by {
            lemma_member_rel(x, y, name, |a: formal::Json, b: formal::Json| a == b);
        }
        let meets = excluded.meets.formal();
        lemma_member_rel(x, y, "plans"@, |a: formal::Json, b: formal::Json| replaced_plans(a, b, meets));
    }
    r
}

/// The plans of a module, with `excluded` over `main`.
#[verus_spec(r =>
    ensures
        replaced_plans(json(plans), json(r), excluded.meets.formal()),
)]
fn over_main_named(plans: Json, excluded: &Excluded) -> Json {
    proof! { lemma_json(plans); }
    let at = plans.at;
    let members = match plans.kind {
        Is::Object(members) => members,
        kind => return Json { at, kind },
    };
    let mut all: Vec<(String, Json)> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == members@,
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == members@[i].0@,
            forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ != "main"@ ==> json(all@[i].1) == json(members@[i].1),
            forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ == "main"@ ==> is_a(json(all@[i].1), "filter"@)
                && get(json(all@[i].1), "input"@) == Some(json(members@[i].1)) && get(json(all@[i].1), "where"@) == Some(excluded.meets.formal()),
    ))]
    for (name, one) in members {
        let one = if name.as_str() == "main" {
            excluded.over(one)
        } else {
            one
        };
        all.push((name, one));
    }
    let r = Json {
        at,
        kind: Is::Object(all),
    };
    proof! { lemma_json(r); }
    r
}

/// The filter of some exclusions.
#[verus_verify]
struct Excluded {
    /// What an event that stays meets.
    meets: Predicate,
    /// What names all of them.
    names: Json,
}

#[verus_verify]
impl Excluded {
    /// Of the entries, each with the test of the events it takes away.
    #[verus_spec(r =>
        requires
            entries@.len() == tests@.len(),
        ensures
            forall|w: World, at: Scope, hold: Seq<bool>|
                #![trigger true_when(w, r.meets, at, none_of(hold))]
                hold.len() == tests@.len() && (forall|i: int| 0 <= i < tests@.len() ==> true_when(w, #[trigger] tests@[i], at, hold[i]))
                    ==> true_when(w, r.meets, at, none_of(hold)),
            gathered(r.meets, tests@),
    )]
    fn of(entries: &[&Entry], tests: Vec<Predicate>) -> Self {
        let mut named: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= tests@.len(),
                entries@.len() == tests@.len(),
                named@.len() == i,
                forall|k: int, p: means::Predicate|
                    #![trigger says(named@[k].formal(), p), tests@[k]]
                    0 <= k < i && says(named@[k].formal(), p) ==> says(tests@[k].formal(), p),
            decreases tests@.len() - i
        ))]
        while i < tests.len() {
            let test = tests[i].again();
            let test = if under(test.draft(), "via").is_none() {
                let via = via(&[entries[i]]);
                let r = test.with("via", via);
                proof! {
                    lemma_dress(r.formal(), test.formal(), "via"@);
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(test.formal(), p) by {
                        lemma_dressed(r.formal(), test.formal(), p);
                    }
                }
                r
            } else {
                test
            };
            named.push(test);
            i += 1;
        }
        proof_decl! { let ghost given = named@; }
        let some = any_of(named);
        proof_decl! { let ghost one = some.formal(); }
        let meets = negated(some);
        proof! {
            assert forall|w: World, at: Scope, hold: Seq<bool>|
                #![trigger true_when(w, meets, at, none_of(hold))]
                hold.len() == tests@.len() && (forall|i: int| 0 <= i < tests@.len() ==> true_when(w, #[trigger] tests@[i], at, hold[i]))
                    implies true_when(w, meets, at, none_of(hold)) by {
                let any = exists|i: int| 0 <= i < hold.len() && hold[i];
                assert forall|k: int| 0 <= k < given.len() implies true_when(w, #[trigger] given[k], at, hold[k]) by {
                    assert(true_when(w, tests@[k], at, hold[k]));
                    assert forall|p: means::Predicate| #[trigger] says(given[k].formal(), p) implies tells(w, p, at, hold[k]) by {
                        assert(says(tests@[k].formal(), p));
                    }
                }
                assert forall|p: means::Predicate| #[trigger] says(meets.formal(), p) implies tells(w, p, at, !any) by {
                    let q = *p->Not_0->Settle_0;
                    lemma_one_of_tells(w, q, given, at, hold);
                    lemma_not_tells(w, q, at, any);
                }
            }
        }
        proof! {
            assert forall|c: means::Predicate| #[trigger] says(meets.formal(), c) implies exists|q: means::Predicate, named: Seq<Predicate>|
                gathers(c, q, named, tests@) by {
                let q = *c->Not_0->Settle_0;
                assert(gathers(c, q, given, tests@));
            }
        }
        Self {
            meets,
            names: via(entries),
        }
    }

    /// The rows of a plan without what they take away.
    #[verus_spec(r =>
        ensures
            is_a(json(r), "filter"@),
            get(json(r), "input"@) == Some(json(plan)),
            get(json(r), "where"@) == Some(self.meets.formal()),
    )]
    fn over(&self, plan: Json) -> Json {
        let kept = Plan::from_json(plan).filter(self.meets.again());
        proof_decl! { let ghost first = kept.formal(); }
        let set = kept.from(From::Rule);
        proof_decl! { let ghost second = set.formal(); }
        let r = set.with("via", copy(&self.names)).json();
        proof! {
            reveal_strlit("node");
            reveal_strlit("input");
            reveal_strlit("where");
            reveal_strlit("from");
            reveal_strlit("via");
            reveal_strlit("filter");
            let of = seq![("input"@, json(plan)), ("where"@, self.meets.formal())];
            let all = seq![("node"@, formal::Json::Str("filter"@))] + of;
            reveal_with_fuel(member, 4);
            assert(all =~= seq![("node"@, formal::Json::Str("filter"@)), ("input"@, json(plan)), ("where"@, self.meets.formal())]);
            assert(all.drop_last() =~= seq![("node"@, formal::Json::Str("filter"@)), ("input"@, json(plan))]);
            assert(all.drop_last().drop_last() =~= seq![("node"@, formal::Json::Str("filter"@))]);
            assert(is_node(first, "filter"@, of));
            assert(get(first, "node"@) == member(all, "node"@));
            assert(get(first, "input"@) == member(all, "input"@));
            assert(get(first, "where"@) == member(all, "where"@));
            assert(is_node(second, "filter"@, of + seq![("from"@, From::Rule.formal())]));
            let more = all.push(("from"@, From::Rule.formal()));
            assert(seq![("node"@, formal::Json::Str("filter"@))] + (of + seq![("from"@, From::Rule.formal())]) =~= more);
            assert(more.drop_last() =~= all);
            assert(get(second, "node"@) == member(more, "node"@));
            assert(get(second, "input"@) == member(more, "input"@));
            assert(get(second, "where"@) == member(more, "where"@));
        }
        r
    }
}

/// Whether a module is one of Lucene.
#[verus_spec(r => ensures r == (get(json(*module), "language"@) == Some(formal::Json::Str("lucene"@))))]
fn says_lucene(module: &Json) -> bool {
    match under(module, "language") {
        Some(of) => match &of.kind {
            Is::Str(is) => is.as_str() == "lucene",
            _ => false,
        },
        None => false,
    }
}

/// A module with `excluded` over every source of its plans. Its other members stay.
#[verus_spec(r =>
    ensures
        forall|name: Seq<char>| name != "plans"@ ==> #[trigger] get(json(r), name) == get(json(module), name),
        get(json(module), "plans"@) matches Some(formal::Json::Object(x)) ==> (get(json(r), "plans"@)
            matches Some(formal::Json::Object(y)) && x.len() == y.len() && forall|i: int|
            0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && sifted(x[i].1, y[i].1, excluded.meets.formal())),
)]
fn over_module(module: Json, excluded: &Excluded) -> Json {
    proof! { lemma_json(module); }
    proof_decl! { let ghost j = json(module); }
    let at = module.at;
    let members = match module.kind {
        Is::Object(members) => members,
        kind => return Json { at, kind },
    };
    let mut all: Vec<(String, Json)> = Vec::new();
    proof_decl! { let ghost of = members_of(members@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == members@,
            of == members_of(members@),
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == members@[i].0@,
            forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ != "plans"@ ==> json(all@[i].1) == json(members@[i].1),
            forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ == "plans"@ ==> over_plans(json(members@[i].1), json(all@[i].1), excluded.meets.formal()),
    ))]
    for (name, one) in members {
        let one = if name.as_str() == "plans" {
            over_named(one, excluded)
        } else {
            one
        };
        all.push((name, one));
    }
    let r = Json {
        at,
        kind: Is::Object(all),
    };
    proof! {
        lemma_json(r);
        let (x, y) = (of, members_of(all@));
        assert forall|name: Seq<char>| name != "plans"@ implies #[trigger] get(json(r), name) == get(j, name) by {
            lemma_member_rel(x, y, name, |a: formal::Json, b: formal::Json| a == b);
        }
        let meets = excluded.meets.formal();
        lemma_member_rel(x, y, "plans"@, |a: formal::Json, b: formal::Json| over_plans(a, b, meets));
    }
    r
}

/// The plans of a module, each with `excluded` over its sources.
#[verus_spec(r =>
    ensures
        over_plans(json(plans), json(r), excluded.meets.formal()),
)]
fn over_named(plans: Json, excluded: &Excluded) -> Json {
    proof! { lemma_json(plans); }
    let at = plans.at;
    let members = match plans.kind {
        Is::Object(members) => members,
        kind => return Json { at, kind },
    };
    let mut all: Vec<(String, Json)> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == members@,
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == members@[i].0@
                && sifted(json(members@[i].1), json(all@[i].1), excluded.meets.formal()),
    ))]
    for (name, one) in members {
        all.push((name, over_plan(one, excluded)));
    }
    let r = Json {
        at,
        kind: Is::Object(all),
    };
    proof! { lemma_json(r); }
    r
}

/// A plan with `excluded` over its sources: over itself where it is one, under a filter,
/// and elsewhere, as below a sequence, over every source but in data.
#[verus_spec(r =>
    ensures
        sifted(json(part), json(r), excluded.meets.formal()),
    decreases json(part),
)]
fn over_plan(part: Json, excluded: &Excluded) -> Json {
    proof! {
        lemma_json(part);
        reveal_strlit("source");
        reveal_strlit("filter");
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("where");
    }
    if is_node_of(&part, "source") {
        return excluded.over(part);
    }
    let filter = is_node_of(&part, "filter");
    proof_decl! { let ghost j = json(part); }
    let at = part.at;
    let kind = match part.kind {
        Is::List(items) => {
            let mut all: Vec<Json> = Vec::new();
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == items@,
                    j == json(part),
                    j == listed(items@),
            ))]
            for one in items {
                proof! { assert(j->List_0[iter.index() as int] == json(one)); }
                all.push(over_plan(one, excluded));
            }
            Is::List(all)
        }
        Is::Object(members) => {
            let mut all: Vec<(String, Json)> = Vec::new();
            proof_decl! { let ghost whole = formal::Json::Object(members_of(members@)); }
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == members@,
                    j == json(part),
                    j == whole,
                    whole == formal::Json::Object(members_of(members@)),
                    all@.len() == iter.index(),
                    forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == members@[i].0@,
                    filter ==> forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ != "input"@ ==> json(all@[i].1) == json(members@[i].1),
                    filter ==> forall|i: int| 0 <= i < all@.len() && (#[trigger] members@[i]).0@ == "input"@ ==> sifted(json(members@[i].1), json(all@[i].1), excluded.meets.formal()),
            ))]
            for (name, one) in members {
                proof! {
                    let i = iter.index() as int;
                    assert(whole->Object_0[i].1 == json(one));
                    assert(is_smaller_than_lexicographic((whole->Object_0[i].1,), (whole,)));
                }
                let goes = if filter {
                    name.as_str() == "input"
                } else {
                    !is_data(&name)
                };
                let one = if goes { over_plan(one, excluded) } else { one };
                all.push((name, one));
            }
            proof! {
                if filter {
                    let (x, y) = (members_of(members@), members_of(all@));
                    let meets = excluded.meets.formal();
                    lemma_member_rel(x, y, "node"@, |a: formal::Json, b: formal::Json| a == b);
                    lemma_member_rel(x, y, "where"@, |a: formal::Json, b: formal::Json| a == b);
                    lemma_member_rel(x, y, "input"@, |a: formal::Json, b: formal::Json| sifted(a, b, meets));
                }
            }
            Is::Object(all)
        }
        kind => kind,
    };
    let r = Json { at, kind };
    proof! { lemma_json(r); }
    r
}

/// Whether a part is a node of this kind.
#[verus_spec(r => ensures r == is_a(json(*part), kind@))]
fn is_node_of(part: &Json, kind: &str) -> bool {
    match under(part, "node") {
        Some(of) => match &of.kind {
            Is::Str(is) => is.as_str() == kind,
            _ => false,
        },
        None => false,
    }
}

/// Whether what is under this key is data, in which nothing is a part of a plan.
#[verus_spec(r => ensures r == (name@ == "const"@ || name@ == "example"@ || name@ == "empty"@))]
fn is_data(name: &str) -> bool {
    name == "const" || name == "example" || name == "empty"
}

/// A part without its places and what it was expanded from, but in data and where the
/// keys are names: it says what it did.
#[expect(clippy::too_many_lines, reason = "one walk of a part, with its proof")]
#[verus_spec(r =>
    ensures
        canonical(json(r)) == canonical(json(part)),
        is_plain(json(part)) ==> is_plain(json(r)),
    decreases json(part),
)]
fn unplaced(part: Json) -> Json {
    proof! {
        lemma_json(part);
        reveal_strlit("at");
        reveal_strlit("via");
    }
    proof_decl! { let ghost j = json(part); }
    let at = part.at;
    let kind = match part.kind {
        Is::List(items) => {
            let mut all: Vec<Json> = Vec::new();
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == items@,
                    j == json(part),
                    j == listed(items@),
                    all@.len() == iter.index(),
                    forall|k: int| 0 <= k < all@.len() ==> canonical(json(#[trigger] all@[k])) == canonical(json(items@[k]))
                        && (is_plain(json(items@[k])) ==> is_plain(json(all@[k]))),
            ))]
            for one in items {
                proof! { assert(j->List_0[iter.index() as int] == json(one)); }
                all.push(unplaced(one));
            }
            proof! {
                lemma_one_list(listed(items@)->List_0, listed(all@)->List_0);
                reveal_with_fuel(is_plain, 2);
                if is_plain(j) {
                    assert forall|k: int| 0 <= k < all@.len() implies is_plain(#[trigger] listed(all@)->List_0[k]) by {
                        assert(is_plain(j->List_0[k]));
                    }
                }
            }
            Is::List(all)
        }
        Is::Object(members) => {
            let mut all: Vec<(String, Json)> = Vec::new();
            proof_decl! {
                let ghost before = members_of(members@);
                let ghost whole = formal::Json::Object(before);
                let ghost mut from: Seq<int> = Seq::empty();
            }
            proof! {
                assert(before.take(0) =~= Seq::empty());
                assert(members_of(all@) =~= Seq::empty());
                lemma_nothing();
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == members@,
                    j == json(part),
                    j == whole,
                    before == members_of(members@),
                    whole == formal::Json::Object(before),
                    members_say(before.take(iter.index() as int), members_of(all@)),
                    from.len() == all@.len(),
                    forall|a: int| 0 <= a < from.len() ==> 0 <= #[trigger] from[a] < iter.index() && all@[a].0@ == members@[from[a]].0@,
                    forall|a: int, b: int| 0 <= a < b < from.len() ==> from[a] < from[b],
                    forall|a: int| 0 <= a < from.len() ==> (is_plain(json(members@[#[trigger] from[a]].1)) ==> is_plain(json(all@[a].1))),
            ))]
            for (name, one) in members {
                proof_decl! {
                    let ghost i = iter.index() as int;
                    let ghost was = all@;
                    let ghost first = before.take(i);
                }
                proof! {
                    reveal_strlit("at");
                    reveal_strlit("via");
                    assert(before[i] == (name@, json(one)));
                    assert(before.take(i + 1) =~= first.push(before[i]));
                    assert(is_smaller_than_lexicographic((whole->Object_0[i].1,), (whole,)));
                }
                if name.as_str() == "at" || name.as_str() == "via" {
                    proof! { lemma_note_gone(first, members_of(was), before[i]); }
                } else {
                    let value = if is_name_or_data(&name) {
                        one
                    } else {
                        unplaced(one)
                    };
                    proof! { lemma_said(first, members_of(was), name@, before[i].1, json(value)); }
                    all.push((name, value));
                    proof! {
                        assert(members_of(all@) =~= members_of(was).push((name@, json(value))));
                        from = from.push(i);
                    }
                }
            }
            proof! {
                assert(before.take(before.len() as int) =~= before);
                lemma_one_object(before, members_of(all@));
                if is_plain(j) {
                    reveal_with_fuel(is_plain, 2);
                    let after = members_of(all@);
                    assert forall|a: int, b: int| 0 <= a < b < after.len() implies (#[trigger] after[a]).0 != (#[trigger] after[b]).0 by {
                        assert(before[from[a]].0 != before[from[b]].0);
                    }
                    assert forall|a: int| 0 <= a < after.len() implies is_plain((#[trigger] after[a]).1) by {
                        assert(is_plain(before[from[a]].1));
                    }
                }
            }
            Is::Object(all)
        }
        kind => kind,
    };
    let r = Json { at, kind };
    proof! { lemma_json(r); }
    r
}

/// Whether what is under this key has names for its keys, or is data: `at` is no place
/// there.
#[verus_spec(r => ensures r == is_kept(name@))]
fn is_name_or_data(name: &str) -> bool {
    name == "plans" || name == "tokenizers" || name == "names" || is_data(name)
}

/// What names exclusions on a part of a module: notes, which say nothing of what it is.
#[verus_spec(r =>
    ensures
        json(r) matches formal::Json::List(steps) && steps.len() == entries@.len(),
)]
fn via(entries: &[&Entry]) -> Json {
    let mut steps: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= entries@.len(), steps@.len() == i,
        decreases entries@.len() - i
    ))]
    while i < entries.len() {
        let entry = entries[i];
        let mut name = "exclusion::".to_owned();
        name.push_str(&entry.name);
        steps.push(object(vec![
            ("name", text(&name)),
            ("definition", text(&entry.home)),
        ]));
        i += 1;
    }
    list(steps)
}
