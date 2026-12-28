//! What the module of a search with stages gives: what [`super::piped`] promises, and why
//! what `stages` says of the plan "main" holds of the module's.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
use opentide_exabeam::statements::{Stage, Stages};
use opentide_semantics::env::Scope;
use opentide_semantics::formed::admits;
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

use super::given::{
    How, given, gives_so, has_plans, is_read, orderly, rows_of, setting, whole_setting,
};
use super::meaning::Named;
use super::meaning::holds;
use super::place::declared;
use super::results::{self, Row, Setting, asked};
use super::stages::{first_filter, searching};
use super::stages_told::apart;
use crate::made::{lemma_there, module_says, says_plan};
use crate::session::is_named;

verus! {

/// The field of a stage that is a `FOREACH` and names one.
pub open spec fn each_field(of: Stage) -> Option<Text> {
    match of.says {
        Stages::Each(each) => match each.field {
            Some(field) => Some(field@),
            None => None,
        },
        _ => None,
    }
}

/// The events that the filter of a search finds: where its stages start.
pub open spec fn search_start(s: Setting, filter: Option<Part>) -> Seq<Row> {
    s.events.filter(
        |one: Row|
            filter matches Some(of) ==> holds(asked(s, results::as_events(), one.row), of, 0),
    )
}

/// Whether the `FOREACH` that is stage `i` of a search may run for `v`: it is one that is
/// lowered, and `v` is a value of its field in rows that the stages before it may give.
pub open spec fn runs_for(
    s: Setting,
    filter: Option<Part>,
    stages: Seq<Stage>,
    i: int,
    before: Seq<Row>,
    v: Value,
) -> bool {
    let preceded = filter is Some;
    let k = results::known(stages, preceded, i);
    &&& 0 <= i < stages.len()
    &&& each_field(stages[i]) is Some
    &&& !results::unread_stage(k, stages[i], preceded || i > 0)
    &&& results::stages_give(s, stages, preceded, i, search_start(s, filter), before)
    &&& results::is_value_among(s, k, each_field(stages[i])->0, before, v)
}

/// Whether no `FOREACH` of a search meets a list inside a list: at each, whatever rows the
/// stages before it may give, no value that it may run for is itself a list. Rows that a
/// box answers count too, as the environment of the run gives them.
///
/// `@field` stands for one value at a time, and the module says nothing of a run of the
/// statement for a value that is a list. No field that Exabeam documents is a list of lists.
pub open spec fn lists_are_flat(s: Setting, filter: Option<Part>, stages: Seq<Stage>) -> bool {
    forall|i: int, before: Seq<Row>, v: Value| #[trigger]
        runs_for(s, filter, stages, i, before, v) ==> !(v is List)
}

/// The runs that the theorem on a search looks at: no `FOREACH` meets a list inside a
/// list.
pub open spec fn looked_at(filter: Option<Part>, stages: Seq<Stage>) -> spec_fn(Setting) -> bool {
    |s: Setting| lists_are_flat(s, filter, stages)
}

/// Whether a plan gives rows that a search may give.
pub open spec fn gives_search(
    w: World,
    p: means::Plan,
    at: Scope,
    query: Text,
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
) -> bool {
    table(w, p, at) matches Ok(t) && exists|by: Seq<Named>|
        results::search_gives(
            whole_setting(w, query),
            first_filter(filter),
            stages,
            #[trigger] rows_of(w.env, by, t),
        )
}

/// Whether the plan "main" of a module gives, wherever a run of it reads it, rows that a
/// search may give, in the runs that the theorem looks at ([`looked_at`]). A run has one
/// step left for each plan of the module.
pub open spec fn answers_search(
    m: means::Module,
    query: Text,
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
) -> bool {
    forall|w: World, at: Scope|
        w.module == m && admits(w.module, w.env) && orderly(w) && w.left >= m.plans.dom().len() && (
        looked_at(first_filter(filter), stages))(whole_setting(w, query))
            ==> #[trigger] gives_search(w, m.plans["main"@], at, query, filter, stages)
}

/// Where each part has a name of its own and none is "main", a module of these plans and
/// that one has each of them, and a run of it has a step left for each.
proof fn lemma_has_parts(m: means::Module, named: Seq<(Text, Json)>, main: Json)
    requires
        apart(named),
        !is_named(named, "main"@),
        module_says(m, named.push(("main"@, main))),
    ensures
        has_plans(m, named),
        says_plan(main, m.plans["main"@]),
        m.plans.dom().contains("main"@),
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
            } else {
                assert(named[i].0 != "main"@);
            }
        }
        lemma_there(all, i);
        assert(m.plans.dom().contains(named[i].0));
    }
    let names = named.map_values(|one: (Text, Json)| one.0);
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

/// What a search says of its plan "main" holds of the module's.
pub proof fn lemma_answers(
    m: means::Module,
    named: Seq<(Text, Json)>,
    main: Json,
    how: How,
    by: Seq<Named>,
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
)
    requires
        given(main, how, by, searching(filter, stages)),
        how.named == named,
        how.each is None,
        apart(named),
        !is_named(named, "main"@),
        module_says(m, named.push(("main"@, main))),
        m.once == Set::<Text>::empty(),
        how.cut ==> declared(m.tokenizers),
        how.when == looked_at(first_filter(filter), stages),
    ensures
        m.plans.dom().contains("main"@),
        answers_search(m, how.query, filter, stages),
{
    lemma_has_parts(m, named, main);
    let p = m.plans["main"@];
    assert forall|w: World, at: Scope|
        w.module == m && admits(w.module, w.env) && orderly(w) && w.left >= m.plans.dom().len() && (
        looked_at(first_filter(filter), stages))(
            whole_setting(w, how.query),
        ) implies #[trigger] gives_search(w, p, at, how.query, filter, stages) by {
        assert(is_read(how, w, at));
        assert(gives_so(p, how, w, at, by, searching(filter, stages)));
        let t = table(w, p, at)->Ok_0;
        assert(setting(how, w, at) == whole_setting(w, how.query));
        assert(results::search_gives(
            whole_setting(w, how.query),
            first_filter(filter),
            stages,
            rows_of(w.env, by, t),
        ));
    }
}

} // verus!
