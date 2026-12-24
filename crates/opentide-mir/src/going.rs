//! Where a walk through a module's plans has come to: what is read of its
//! sources, and what is asked of the plans it has not gone through.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{is_named, is_read};
#[cfg(verus_keep_ghost)]
use opentide_semantics::brought;
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::Columns;
#[cfg(verus_keep_ghost)]
use opentide_semantics::followed::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{apart, each_once, no_plan_refers_to_itself};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage as formal_need;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::named as is_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Way, part_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sources::{asks_for, has_column};

use crate::asked::Asked;
#[cfg(verus_keep_ghost)]
use crate::asked::asked_of;
use crate::demand::same;
#[cfg(verus_keep_ghost)]
use crate::gathered::{lemma_at, lemma_number, plan_roots};
#[cfg(verus_keep_ghost)]
use crate::heights::ref_to;
use crate::module::*;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
#[cfg(verus_keep_ghost)]
use crate::view::*;

/// What is read of the events of some sources.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    /// The sources, as a `source` node names them: a `*` stands for any text,
    /// and one with a `-` before it is left out.
    pub names: Vec<String>,
    /// Which columns of theirs. That the events are there is always read:
    /// their identities, their number and their times.
    pub columns: Asked,
}

/// Where a walk has come to.
#[verus_verify]
pub struct Going {
    /// What is asked of each plan that is still to be gone through.
    pub waiting: Vec<Option<Asked>>,
    /// What is read so far.
    pub out: Vec<Read>,
}

verus! {

/// Whether it says that a column of a source is read, or the whole row.
#[verifier::opaque_outside_module]
pub open spec fn reads_it(of: Read, source: Seq<char>, column: Option<Seq<char>>) -> bool {
    is_of(names_of(of.names), source) && has_column(asked_of(of.columns), column)
}

/// Whether one of some does.
#[verifier::opaque_outside_module]
pub open spec fn gives(out: Seq<Read>, source: Seq<char>, column: Option<Seq<char>>) -> bool {
    exists|k: int| 0 <= k < out.len() && reads_it(#[trigger] out[k], source, column)
}

/// Whether one of some names a source.
#[verifier::opaque_outside_module]
pub open spec fn speaks(out: Seq<Read>, source: Seq<char>) -> bool {
    exists|k: int| 0 <= k < out.len() && is_of(names_of((#[trigger] out[k]).names), source)
}

/// Whether a part, when some columns are asked of it, asks a source for a
/// column, or for the whole row, through any number of plans.
#[verifier::opaque_outside_module]
pub open spec fn asks_it(
    m: means::Module,
    of: formal::Part,
    columns: Columns,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    asks_for(m, of, columns, source, m.plans.dom().len(), column)
}

/// Whether what waits at a plan asks for a column of a source.
#[verifier::opaque_outside_module]
pub open spec fn waits_at(
    m: means::Module,
    of: formal::Part,
    one: Option<Asked>,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    one matches Some(columns) && asks_it(m, of, asked_of(columns), source, column)
}

/// Whether what waits at one of them does.
#[verifier::opaque_outside_module]
pub open spec fn waits(
    m: means::Module,
    roots: Seq<formal::Part>,
    waiting: Seq<Option<Asked>>,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    exists|j: int|
        0 <= j < waiting.len() && waits_at(m, roots[j], #[trigger] waiting[j], source, column)
}

} // verus!

/// Whether two lists have the same names, in the same order.
#[verus_spec(r =>
    ensures
        r ==> names_of(*a) == names_of(*b),
)]
fn same_names(a: &Vec<String>, b: &Vec<String>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] a@[k])@ == b@[k]@,
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i].as_str() != b[i].as_str() {
            return false;
        }
        i += 1;
    }
    proof! { assert(names_of(*a) =~= names_of(*b)); }
    true
}

/// Adds some columns of some sources to what is read.
#[verus_spec(
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger] gives(final(out)@, source, column)
            == (gives(old(out)@, source, column)
                || is_of(names_of(names), source) && has_column(asked_of(*columns), column)),
        forall|source: Seq<char>| #[trigger] speaks(final(out)@, source)
            == (speaks(old(out)@, source) || is_of(names_of(names), source)),
)]
pub(crate) fn give(out: &mut Vec<Read>, names: Vec<String>, columns: &Asked) {
    proof_decl! { let ghost was = out@; }
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= out@.len(),
            out@ == was,
        ensures
            at <= out@.len(),
            out@ == was,
            at < out@.len() ==> names_of(out@[at as int].names) == names_of(names),
        decreases out@.len() - at,
    ))]
    while at < out.len() {
        if same_names(&out[at].names, &names) {
            break;
        }
        at += 1;
    }
    let one = Read {
        names,
        columns: if at < out.len() {
            out[at].columns.and(columns)
        } else {
            same(columns)
        },
    };
    if at < out.len() {
        out.set(at, one);
    } else {
        out.push(one);
    }
    proof! {
        assert forall|k: int| 0 <= k < was.len() && k != at implies #[trigger] out@[k] == was[k] by {}
        assert(out@[at as int] == one);
        assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger] gives(out@, source, column)
            == (gives(was, source, column)
                || is_of(names_of(names), source) && has_column(asked_of(*columns), column)) by {
            if gives(was, source, column) {
                let k = choose|k: int| 0 <= k < was.len() && reads_it(#[trigger] was[k], source, column);
                assert(reads_it(out@[k], source, column));
            }
            if is_of(names_of(names), source) && has_column(asked_of(*columns), column) {
                assert(reads_it(out@[at as int], source, column));
            }
            if gives(out@, source, column) {
                let k = choose|k: int| 0 <= k < out@.len() && reads_it(#[trigger] out@[k], source, column);
                if k != at {
                    assert(reads_it(was[k], source, column));
                } else if at < was.len() {
                    assert(reads_it(was[k], source, column) || has_column(asked_of(*columns), column));
                }
            }
        }
        assert forall|source: Seq<char>| #[trigger] speaks(out@, source)
            == (speaks(was, source) || is_of(names_of(names), source)) by {
            if speaks(was, source) {
                let k = choose|k: int| 0 <= k < was.len() && is_of(names_of((#[trigger] was[k]).names), source);
                assert(is_of(names_of(out@[k].names), source));
            }
            if is_of(names_of(names), source) {
                assert(is_of(names_of(out@[at as int].names), source));
            }
            if speaks(out@, source) {
                let k = choose|k: int| 0 <= k < out@.len() && is_of(names_of((#[trigger] out@[k]).names), source);
                if k != at {
                    assert(is_of(names_of(was[k].names), source));
                }
            }
        }
    }
}

/// Has some columns wait at a plan, with those that do already.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>, Ghost(roots): Ghost<Seq<formal::Part>>
    requires
        j < old(waiting)@.len(),
    ensures
        final(waiting)@.len() == old(waiting)@.len(),
        forall|k: int| 0 <= k < old(waiting)@.len() && k != j ==> #[trigger] final(waiting)@[k] == old(waiting)@[k],
        final(waiting)@[j as int] is Some,
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] waits(m, roots, final(waiting)@, source, column)
            == (waits(m, roots, old(waiting)@, source, column)
                || asks_it(m, roots[j as int], asked_of(*columns), source, column)),
)]
pub(crate) fn wait(waiting: &mut Vec<Option<Asked>>, j: usize, columns: &Asked) {
    proof_decl! { let ghost was = waiting@; }
    let all = match &waiting[j] {
        Some(there) => there.and(columns),
        None => same(columns),
    };
    waiting.set(j, Some(all));
    proof! {
        let of = roots[j as int];
        assert forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] waits(m, roots, waiting@, source, column)
            == (waits(m, roots, was, source, column)
                || asks_it(m, of, asked_of(*columns), source, column)) by {
            let here = waits_at(m, of, was[j as int], source, column);
            assert(waits_at(m, of, waiting@[j as int], source, column) == (here
                || asks_it(m, of, asked_of(*columns), source, column))) by {
                if let Some(there) = was[j as int] {
                    lemma_asks_both(m, of, asked_of(there), asked_of(*columns), source, m.plans.dom().len(), column);
                }
            }
            if waits(m, roots, was, source, column) {
                let k = choose|k: int| 0 <= k < was.len() && waits_at(m, roots[k], #[trigger] was[k], source, column);
                assert(waits_at(m, roots[k], waiting@[k], source, column));
            }
            if waits(m, roots, waiting@, source, column) {
                let k = choose|k: int| 0 <= k < was.len() && waits_at(m, roots[k], #[trigger] waiting@[k], source, column);
                if k != j {
                    assert(waits_at(m, roots[k], was[k], source, column));
                }
            }
        }
    }
}

verus! {

/// The sources that a part names itself.
#[verifier::opaque_outside_module]
pub open spec fn names_by(of: formal::Part) -> Option<Seq<Seq<char>>> {
    match of {
        formal::Part::Plan(p) => brought::names_of(p),
        _ => None,
    }
}

} // verus!

/// The sources that a part names itself.
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
#[verus_spec(r =>
    ensures
        names_by(part_of(of)) == match r {
            Some(names) => Some(names_of(names)),
            None => None,
        },
)]
pub(crate) fn sources_named(of: Part<'_>) -> Option<Vec<String>> {
    match of {
        Part::Plan(plan) => match plan {
            Plan::Source { names, .. } => {
                let all = copied(names);
                Some(all)
            }
            Plan::Alerts { rule, .. } => {
                let mut name = "alerts:".to_owned();
                name.push_str(rule);
                let mut all = Vec::new();
                all.push(name);
                proof! { assert(names_of(all) =~= seq!["alerts:"@ + rule@]); }
                Some(all)
            }
            _ => None,
        },
        _ => None,
    }
}

/// The same names.
#[verus_spec(r =>
    ensures
        names_of(r) == names_of(*of),
)]
pub(crate) fn copied(of: &Vec<String>) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == of@[k]@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(of[i].clone());
        i += 1;
    }
    proof! { assert(names_of(all) =~= names_of(*of)); }
    all
}

/// Takes what waits at a plan.
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>, Ghost(roots): Ghost<Seq<formal::Part>>
    requires
        j < old(waiting)@.len(),
    ensures
        final(waiting)@.len() == old(waiting)@.len(),
        forall|k: int| 0 <= k < old(waiting)@.len() && k != j ==> #[trigger] final(waiting)@[k] == old(waiting)@[k],
        final(waiting)@[j as int] is None,
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] waits(m, roots, old(waiting)@, source, column)
            == (waits(m, roots, final(waiting)@, source, column)
                || (r matches Some(columns) && asks_it(m, roots[j as int], asked_of(columns), source, column))),
)]
pub(crate) fn take(waiting: &mut Vec<Option<Asked>>, j: usize) -> Option<Asked> {
    proof_decl! { let ghost was = waiting@; }
    let there = match &waiting[j] {
        Some(there) => Some(same(there)),
        None => None,
    };
    waiting.set(j, None);
    proof! {
        assert forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] waits(m, roots, was, source, column)
            == (waits(m, roots, waiting@, source, column)
                || (there matches Some(columns) && asks_it(m, roots[j as int], asked_of(columns), source, column))) by {
            let one = was[j as int];
            assert(waits_at(m, roots[j as int], one, source, column)
                == (there matches Some(columns) && asks_it(m, roots[j as int], asked_of(columns), source, column)));
            if waits(m, roots, was, source, column) {
                let k = choose|k: int| 0 <= k < was.len() && waits_at(m, roots[k], #[trigger] was[k], source, column);
                if k != j {
                    assert(waits_at(m, roots[k], waiting@[k], source, column));
                }
            }
            if waits(m, roots, waiting@, source, column) {
                let k = choose|k: int| 0 <= k < was.len() && waits_at(m, roots[k], #[trigger] waiting@[k], source, column);
                assert(waits_at(m, roots[k], was[k], source, column));
            }
        }
    }
    there
}

verus! {

/// Where none waits, nothing is asked for.
pub(crate) proof fn lemma_none_waits(
    m: means::Module,
    roots: Seq<formal::Part>,
    waiting: Seq<Option<Asked>>,
)
    requires
        forall|j: int| 0 <= j < waiting.len() ==> (#[trigger] waiting[j]) is None,
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>|
            !#[trigger] waits(m, roots, waiting, source, column),
{
}

/// What is read of a source that is named nowhere is nothing.
pub(crate) proof fn lemma_speaks(out: Seq<Read>)
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            gives(out, source, column) ==> speaks(out, source),
{
}

} // verus!
