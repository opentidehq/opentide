//! How high a plan stands: what keeps a long or deep query inside the nesting
//! that a small stack and a module allow.
//!
//! What is proved: how high a chain of arithmetic stands ([`reached`]). The rest of the file is
//! pending #5246.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::starts;
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

use super::NEST;
#[cfg(verus_keep_ghost)]
use super::conditions::{is_filtered, is_sifted, tests_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::is_aggregate;
#[cfg(verus_keep_ghost)]
use super::meaning::{aggregated, asked_there, call_storeys, reach, reach_under};
use super::parts::under;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, pointed};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Json, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed, lemma_dressed_plan, says_plan};
use crate::words::BoxRows;

/// The most filters or columns in a row before they are written as one, so
/// that a long section does not nest a plan past what a module may.
#[verus_verify]
pub(super) const APART: usize = 8;

/// The most objects above one another in a plan: its nodes, predicates and
/// terms together. The check of a module takes stack for each, and on a stack
/// of 1 MB a debug build fails a little above this. A module that nests past it
/// is written as a box.
pub(super) const TALL: usize = 30;

/// The most inputs whose joins are written. Each takes at least one level.
pub(super) const INPUTS: usize = TALL;

/// The whole query as a box, where its plan would nest too far.
pub(super) fn too_tall(at: ByteSpan) -> Plan {
    let of = Boxed::new(
        "yaral.nesting",
        Why::Unsupported,
        vec![Argument::Of(Term::text("a plan that nests this deeply"))],
    );
    Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[])
}

/// How many objects of a draft are above one another, counted without
/// recursion.
pub(super) fn height(draft: &Json) -> usize {
    let mut todo = vec![(draft, 1)];
    let mut most = 0;
    while let Some((one, high)) = todo.pop() {
        match &one.kind {
            opentide_mir::Kind::Object(members) => {
                most = most.max(high);
                todo.extend(members.iter().map(|(_, value)| (value, high + 1)));
            }
            opentide_mir::Kind::List(items) => todo.extend(items.iter().map(|item| (item, high))),
            _ => {}
        }
    }
    most
}

/// The stages [`filtered`] makes of conditions written at these places: one
/// for each, or one for all where they are too many to stand apart.
pub(super) fn stages(written: &[ByteSpan]) -> Vec<ByteSpan> {
    if written.len() > APART {
        vec![hull(written.iter().copied())]
    } else {
        written.to_vec()
    }
}

fn hull(places: impl Iterator<Item = ByteSpan> + Clone) -> ByteSpan {
    let start = places.clone().map(|at| at.start).min().unwrap_or(0);
    let end = places.map(|at| at.end).max().unwrap_or(start);
    ByteSpan::new(start, end)
}

/// The filters in the order they are written, or their `and` where there are
/// many.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> is_sifted(plan.formal(), filters@, p),
)]
pub(super) fn filtered(plan: Plan, filters: Vec<(Predicate, ByteSpan)>) -> Plan {
    let mut plan = plan;
    let mut filters = filters;
    proof_decl! { let ghost (from, given) = (plan.formal(), filters@); }
    if filters.len() > APART {
        let at = hull_of(&filters);
        let mut all: Vec<Predicate> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all@.len() + filters@.len() == given.len(),
                forall|k: int| 0 <= k < all@.len() ==> #[trigger] all@[k] == given[k].0,
                forall|k: int|
                    0 <= k < filters@.len() ==> #[trigger] filters@[k] == given[all@.len() + k],
            decreases filters@.len(),
        ))]
        while !filters.is_empty() {
            let (one, _) = filters.remove(0);
            all.push(one);
        }
        proof_decl! { let ghost each = all@; }
        let whole = Predicate::all(all);
        proof_decl! { let ghost bare = whole; }
        let placed = whole.at(at, &[]);
        proof_decl! { let ghost test = placed; }
        let first = plan.filter(placed);
        proof_decl! { let ghost made = first; }
        let r = first.at(at, &[]);
        proof! {
            assert(each =~= tests_of(given));
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies is_sifted(from, given, p) by {
                lemma_dressed_plan(r.formal(), made.formal(), p);
                lemma_dressed(test.formal(), bare.formal(), p->Filter_condition);
            }
        }
        return r;
    }
    proof_decl! { let ghost mut n: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n,
            given.len() <= APART,
            n + filters@.len() == given.len(),
            forall|k: int| 0 <= k < filters@.len() ==> #[trigger] filters@[k] == given[n + k],
            forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) ==> is_filtered(
                from,
                given.take(n),
                p,
            ),
        decreases filters@.len(),
    ))]
    while !filters.is_empty() {
        proof_decl! { let ghost was = plan.formal(); }
        let (one, at) = filters.remove(0);
        let first = plan.filter(one);
        proof_decl! { let ghost made = first; }
        plan = first.at(at, &[]);
        proof! {
            let now = given.take(n + 1);
            assert(now.drop_last() =~= given.take(n));
            assert(now.last() == given[n]);
            assert forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) implies is_filtered(from, now, p) by {
                lemma_dressed_plan(plan.formal(), made.formal(), p);
            }
            n = n + 1;
        }
    }
    proof! { assert(given.take(n) =~= given); }
    plan
}

/// Where all of some filters are together.
// unproved(library): it claims nothing
#[verus_verify(external_body)]
fn hull_of(filters: &[(Predicate, ByteSpan)]) -> ByteSpan {
    hull(filters.iter().map(|(_, at)| *at))
}

/// The columns, each in the order it is written: one `map` for those that read
/// none of each other.
pub(super) fn mapped(mut plan: Plan, columns: Vec<(String, Term, ByteSpan)>) -> Plan {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut first: Option<ByteSpan> = None;
    for (name, term, at) in columns {
        let depends = set
            .iter()
            .any(|(made, _)| *made == name || reads(term.draft(), made));
        if depends && let Some(at) = first.take() {
            plan = plan.map(std::mem::take(&mut set)).at(at, &[]);
        }
        first.get_or_insert(at);
        set.push((name, term));
    }
    match first {
        Some(at) => plan.map(set).at(at, &[]),
        None => plan,
    }
}

/// Whether a term reads a column of this name.
fn reads(of: &Json, name: &str) -> bool {
    let mut todo = vec![of];
    while let Some(one) = todo.pop() {
        match &one.kind {
            opentide_mir::Kind::Object(members) => {
                for (key, value) in members {
                    if key == "field"
                        && matches!(&value.kind, opentide_mir::Kind::Str(s) if s == name)
                    {
                        return true;
                    }
                    todo.push(value);
                }
            }
            opentide_mir::Kind::List(items) => todo.extend(items),
            _ => {}
        }
    }
    false
}

/// The operators of a chain from which on it is a box: forty operands are lowered, the
/// first and what follows each operator.
#[verus_verify]
pub(super) const OPERANDS: usize = 40;

/// The most terms above one another in arithmetic. A chain of operators nests
/// one term for each, so a long one is a box of its own, and the rest of the
/// query is lowered.
#[verus_verify]
pub(super) const HIGH: usize = 22;

/// The terms that a function puts above its arguments (`call_storeys`).
#[verus_spec(r =>
    ensures
        r == call_storeys(*call),
        r <= 7,
)]
fn above_arguments(call: &Call) -> usize {
    proof! { reveal(call_storeys); }
    let name = call.name.as_str();
    let one = call.args.len() <= 1;
    if name == "strings.length"
        || name == "strings.to_lower"
        || name == "strings.to_upper"
        || name == "strings.reverse"
        || name == "hash.sha256"
    {
        1
    } else if name == "arrays.max"
        || name == "arrays.index_to_str"
        || name == "arrays.index_to_int"
        || name == "arrays.index_to_float"
        || name == "cast.as_string"
        || name == "strings.coalesce"
        || name == "strings.split"
        || name == "math.ceil"
        || name == "math.floor"
        || name == "math.sqrt"
        || name == "math.pow"
        || name == "re.regex"
        || name == "net.ip_in_range_cidr"
        || name == "strings.contains"
        || name == "timestamp.get_date"
        || name == "timestamp.get_hour"
        || name == "timestamp.get_minute"
        || name == "timestamp.as_unix_seconds"
        || (name == "arrays.min" && one)
    {
        3
    } else if name == "arrays.contains"
        || name == "cast.as_bool"
        || name == "cast.as_float"
        || name == "math.is_increasing"
        || name == "strings.count_substrings"
        || name == "strings.trim"
        || name == "strings.ltrim"
        || name == "strings.rtrim"
    {
        4
    } else if name == "arrays.min"
        || (name == "math.round" && !one)
        || name == "arrays.length"
        || name == "strings.starts_with"
        || name == "strings.ends_with"
        || name == "timestamp.get_day_of_week"
    {
        5
    } else if name == "timestamp.get_week" {
        6
    } else if name == "timestamp.get_timestamp" {
        7
    } else {
        2
    }
}

/// Whether a function aggregates the rows of a group.
#[verus_spec(r =>
    ensures
        r == is_aggregate(name@),
)]
fn aggregates(name: &str) -> bool {
    name == "count"
        || name == "count_distinct"
        || name == "sum"
        || name == "avg"
        || name == "min"
        || name == "max"
        || name == "stddev"
        || name == "array"
        || name == "array_distinct"
        || name == "earliest"
        || name == "latest"
        || of_window(name)
}

/// Whether a function is one of `window.*`.
#[verus_spec(r =>
    ensures
        r == starts(name@, "window."@),
)]
fn of_window(name: &str) -> bool {
    proof! { reveal_strlit("window."); }
    let r = name.unicode_len() >= 7
        && name.get_char(0) == 'w'
        && name.get_char(1) == 'i'
        && name.get_char(2) == 'n'
        && name.get_char(3) == 'd'
        && name.get_char(4) == 'o'
        && name.get_char(5) == 'w'
        && name.get_char(6) == '.';
    proof! {
        if name@.len() >= 7 {
            let start = name@.take(7);
            assert(start[0] == name@[0] && start[1] == name@[1] && start[2] == name@[2]);
            assert(start[3] == name@[3] && start[4] == name@[4] && start[5] == name@[5]);
            assert(start[6] == name@[6]);
            assert(r ==> start =~= "window."@);
        }
    }
    r
}

/// How many terms a part puts above one another ([`reach`]), counted before it is
/// lowered. It goes no deeper than the lowering does.
#[verus_spec(r =>
    ensures
        r == reach(*part, depth as nat),
        r <= HIGH + 7 * (NEST - depth) || r == 1,
    decreases *part, 1nat,
)]
pub(super) fn reached(part: &Part, depth: u32) -> usize {
    proof! { reveal(aggregated); }
    if depth >= NEST {
        return 1;
    }
    let own = match &part.is {
        Kind::Math(_, rest) if rest.len() >= OPERANDS => return 1,
        Kind::Math(_, rest) => rest.len(),
        Kind::Call(call) if aggregates(&call.name) => return 2,
        Kind::Call(call) => above_arguments(call),
        Kind::Not(_) => 2,
        Kind::In(_, _, right, _) => match &right.is {
            Kind::Column(..) => 6,
            _ => 5,
        },
        _ => 1,
    };
    let own = own + reached_under(part, depth);
    if own > HIGH && matches!(part.is, Kind::Math(..)) {
        1
    } else {
        own
    }
}

/// Whether a part right under a part is a call that the profile has as a test, and stands
/// where a test is asked for.
#[verus_spec(r =>
    requires
        i < children(*part).len(),
        *child == children(*part)[i as int],
    ensures
        r == asked_there(*part, i as int),
)]
fn is_asked_there(part: &Part, child: &Part, i: usize) -> bool {
    proof! { reveal(asked_there); }
    let asked = match &part.is {
        Kind::And(_) | Kind::Or(_) | Kind::Not(_) => true,
        Kind::If(_) => i == 0,
        _ => false,
    };
    if !asked {
        return false;
    }
    match &child.is {
        Kind::Call(call) => {
            let name = call.name.as_str();
            name == "re.regex"
                || name == "net.ip_in_range_cidr"
                || name == "strings.contains"
                || name == "strings.starts_with"
                || name == "strings.ends_with"
                || name == "arrays.contains"
                || name == "cast.as_bool"
                || name == "math.is_increasing"
        }
        _ => false,
    }
}

/// The most that a part right under a part does.
#[verus_spec(r =>
    requires
        depth < NEST,
    ensures
        r == reach_under(*part, depth as nat, children(*part).len()),
        r <= HIGH + 7 * (NEST - depth - 1) || r <= 1,
    decreases *part, 0nat,
)]
pub(super) fn reached_under(part: &Part, depth: u32) -> usize {
    let mut below = Vec::new();
    under(part, &mut below);
    proof! { assert(pointed(below@) =~= children(*part)); }
    let mut most = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            depth < NEST,
            pointed(below@) == children(*part),
            i <= below@.len(),
            most == reach_under(*part, depth as nat, i as nat),
            most <= HIGH + 7 * (NEST - depth - 1) || most <= 1,
        decreases below@.len() - i,
    ))]
    while i < below.len() {
        proof! {
            lemma_child_below(*part, i as int);
            assert(*below@[i as int] == pointed(below@)[i as int]);
        }
        let whole = reached(below[i], depth + 1);
        let one = if whole > 2 && is_asked_there(part, below[i], i) {
            whole - 2
        } else {
            whole
        };
        if one > most {
            most = one;
        }
        i += 1;
    }
    most
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::{APART, height, stages};
    use crate::form::{Json, list, object, text};

    #[test]
    fn the_height_of_a_draft_counts_the_objects_above_one_another_through_lists() {
        let leaf = || text("x");
        let one = || object(vec![("a", leaf())]);
        let cases: [(Json, usize); 4] = [
            (leaf(), 0),
            (one(), 1),
            (object(vec![("a", one())]), 2),
            (
                object(vec![("a", list(vec![leaf(), object(vec![("b", one())])]))]),
                3,
            ),
        ];
        for (draft, high) in cases {
            assert_eq!(height(&draft), high);
        }
    }

    #[test]
    fn filters_are_a_stage_each_until_they_are_too_many_to_stand_apart() {
        let written = |n: usize| {
            (0..n)
                .map(|i| ByteSpan::new(2 * i, 2 * i + 1))
                .collect::<Vec<_>>()
        };
        for n in [1, APART] {
            assert_eq!(stages(&written(n)), written(n));
        }
        assert_eq!(
            stages(&written(APART + 1)),
            [ByteSpan::new(0, 2 * APART + 1)]
        );
    }
}
