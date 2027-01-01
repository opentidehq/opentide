//! What a plan of a draft gives, wherever it stands and whatever the environment
//! answers, while a session gives names to some of the plans.
//!
//! What is proved: a plan and a reference to it by its name give the same tables, a
//! filter, a `map` and a `keep` give what [`super::rows`] says of their input's, and
//! a plan goes on giving what it gave when the session has names for more plans.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Crumb, Env, Run, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::ref_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_ref_says};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there, says_plan};
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};

verus! {

/// What a run of a module is told besides its plans: all that what a plan gives may
/// be said with.
pub ghost struct Ground {
    /// What the environment answers.
    pub env: Env,
    /// The tokenizers the module declares by itself.
    pub own: Map<Text, Text>,
    /// The run.
    pub run: Run,
}

/// That of a world, which is the same behind each `ref`.
pub open spec fn ground(w: World) -> Ground {
    Ground { env: w.env, own: w.module.tokenizers, run: w.run }
}

/// The plans a session has names for, which of them are evaluated once, and what is
/// taken for granted of a run.
pub ghost struct Names {
    /// Each name with its plan.
    pub plans: Seq<(Text, formal::Json)>,
    /// The names of those that are evaluated once.
    pub once: Seq<Text>,
    /// What a language takes for granted, as that a vendor's answers are its values.
    pub given: spec_fn(Ground) -> bool,
}

/// Whether a module has the plans of a session under their names, evaluates those once that
/// the session says, and enough `ref`s may be followed to reach each; and whether it is a
/// run of which something is said.
pub open spec fn has_plans(w: World, of: Names) -> bool {
    &&& admits(w.module, w.env)
    &&& (of.given)(ground(w))
    &&& w.left >= of.plans.len()
    &&& forall|i: int|
        0 <= i < of.plans.len() ==> {
            let one = #[trigger] of.plans[i];
            w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
        }
    &&& forall|i: int| 0 <= i < of.once.len() ==> w.module.once.contains(#[trigger] of.once[i])
}

/// Whether a plan of a draft gives a table wherever it stands, and one of which `may`
/// holds. It never stops: a run lost that way would be a translation that finds
/// nothing, and nobody would see it.
#[verifier::opaque]
pub open spec fn table_of(j: formal::Json, of: Names, may: spec_fn(Ground, Table) -> bool) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, of) && #[trigger] says_plan(j, p) ==> (#[trigger] table(w, p, at) matches Ok(
            rows,
        ) && may(ground(w), rows))
}

/// What is under each name of a node, the last where a name is there twice.
pub proof fn lemma_node(j: formal::Json, name: Text, of: Seq<(Text, formal::Json)>)
    requires
        is_node(j, name, of),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != "node"@,
    ensures
        get(j, "node"@) == Some(formal::Json::Str(name)),
        forall|i: int|
            0 <= i < of.len() && (forall|n: int|
                i < n < of.len() ==> (#[trigger] of[n]).0 != of[i].0) ==> get(
                j,
                (#[trigger] of[i]).0,
            ) == Some(of[i].1),
        forall|k: Text|
            k != "node"@ && (forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != k)
                ==> #[trigger] get(j, k) is None,
{
    let head = seq![("node"@, formal::Json::Str(name))];
    let all = head + of;
    assert forall|i: int| 0 < i < all.len() implies #[trigger] all[i] == of[i - 1] by {}
    lemma_there(all, 0);
    assert forall|i: int|
        0 <= i < of.len() && (forall|n: int|
            i < n < of.len() ==> (#[trigger] of[n]).0 != of[i].0) implies get(
        j,
        (#[trigger] of[i]).0,
    ) == Some(of[i].1) by {
        assert forall|n: int| i + 1 < n < all.len() implies (#[trigger] all[n]).0 != all[i
            + 1].0 by {
            assert(all[n] == of[n - 1]);
        }
        lemma_there(all, i + 1);
    }
    lemma_absent(all);
    assert forall|k: Text|
        k != "node"@ && (forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i]).0 != k) implies #[trigger] get(
        j,
        k,
    ) is None by {
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).0 != k by {
            if i > 0 {
                assert(all[i] == of[i - 1]);
            }
        }
    }
}

/// What a plan gives, at one place.
pub proof fn lemma_table_of(
    w: World,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    of: Names,
    may: spec_fn(Ground, Table) -> bool,
)
    requires
        table_of(j, of, may),
        has_plans(w, of),
        says_plan(j, p),
    ensures
        table(w, p, at) matches Ok(rows) && may(ground(w), rows),
{
    reveal(table_of);
}

/// Whether a session has the plans of another, and may have more.
pub open spec fn has_all(more: Names, of: Names) -> bool {
    &&& more.given == of.given
    &&& of.plans.len() <= more.plans.len()
    &&& forall|i: int| 0 <= i < of.plans.len() ==> #[trigger] of.plans[i] == more.plans[i]
    &&& of.once.len() <= more.once.len()
    &&& forall|i: int| 0 <= i < of.once.len() ==> #[trigger] of.once[i] == more.once[i]
}

/// The same of a session that may also take more for granted of a run.
pub open spec fn has_most(more: Names, of: Names) -> bool {
    &&& forall|g: Ground| #[trigger] (more.given)(g) ==> (of.given)(g)
    &&& of.plans.len() <= more.plans.len()
    &&& forall|i: int| 0 <= i < of.plans.len() ==> #[trigger] of.plans[i] == more.plans[i]
    &&& of.once.len() <= more.once.len()
    &&& forall|i: int| 0 <= i < of.once.len() ==> #[trigger] of.once[i] == more.once[i]
}

/// A plan that refers to a name is a reference to it.
pub proof fn lemma_a_ref(r: formal::Json, name: Text, p: means::Plan)
    requires
        refers(r, name),
        says_plan(r, p),
    ensures
        p matches means::Plan::Ref { plan } && plan == name,
{
    assert("plan"@ != "node"@) by {
        reveal_strlit("node");
        reveal_strlit("plan");
    }
    lemma_node(r, "ref"@, seq![("plan"@, formal::Json::Str(name))]);
    assert(seq![("plan"@, formal::Json::Str(name))][0].0 == "plan"@);
    lemma_ref_says(r, p);
}

/// Names for more plans change nothing of what a plan gives.
pub proof fn lemma_more_names(
    j: formal::Json,
    of: Names,
    more: Names,
    may: spec_fn(Ground, Table) -> bool,
)
    requires
        table_of(j, of, may),
        has_most(more, of),
    ensures
        table_of(j, more, may),
{
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, more) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && may(ground(w), rows)) by {
        assert(has_plans(w, of)) by {
            assert forall|i: int| 0 <= i < of.plans.len() implies {
                let one = #[trigger] of.plans[i];
                w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
            } by {
                assert(of.plans[i] == more.plans[i]);
            }
        }
    }
}

/// What holds of every table a plan gives holds also where less is said of it.
pub proof fn lemma_table_less(
    j: formal::Json,
    of: Names,
    may: spec_fn(Ground, Table) -> bool,
    less: spec_fn(Ground, Table) -> bool,
)
    requires
        table_of(j, of, may),
        forall|g: Ground, rows: Table| #[trigger] may(g, rows) ==> less(g, rows),
    ensures
        table_of(j, of, less),
{
    reveal(table_of);
}

/// "Every `ref` reads that table": a reference to a plan gives what the plan does.
/// The plan has the last name the session gave, and reads only those before it.
pub proof fn lemma_named_table(
    j: formal::Json,
    r: formal::Json,
    name: Text,
    of: Names,
    more: Names,
    may: spec_fn(Ground, Table) -> bool,
)
    requires
        table_of(j, of, may),
        refers(r, name),
        has_most(more, of),
        more.plans.len() == of.plans.len() + 1,
        more.plans.last() == (name, j),
    ensures
        table_of(r, more, may),
{
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, more) && #[trigger] says_plan(r, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && may(ground(w), rows)) by {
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
        assert(has_plans(deeper, of)) by {
            assert forall|i: int| 0 <= i < of.plans.len() implies {
                let one = #[trigger] of.plans[i];
                deeper.module.plans.contains_key(one.0) && says_plan(
                    one.1,
                    deeper.module.plans[one.0],
                )
            } by {
                assert(of.plans[i] == more.plans[i]);
            }
        }
        assert(p matches means::Plan::Ref { plan } && plan == name);
        let there = if w.module.once.contains(name) {
            Scope::empty(
                opentide_semantics::env::Site { run: at.site.run, way: seq![Crumb::Plan(name)] },
            )
        } else {
            Scope { site: at.site.at(Crumb::Plan(name)), ..at }
        };
        assert(says_plan(j, w.module.plans[name]));
        assert(table(deeper, w.module.plans[name], there) is Ok);
        assert(ground(deeper) == ground(w));
    }
}

} // verus!
