//! A whole query: which event variables it has, what each condition of
//! `events` reads, the joins, `match`, `outcome`, `condition` and what comes
//! after them.
//!
//! What is proved: `assemble` gives a box, or the plan of `whole::is_plan_of`, with what `outcome`
//! and `condition` make of the lines of the query, in their order, by the keys, the window and
//! the lowering that `read_first` gives (`assembled`), which reads the lines of `events` by
//! `Lowering::events` (`is_read`), and its joined rows are made of these (`has_joins`); `scan` makes one input of each
//! variable that the query reads and `named_first` changes only the names beside it
//! (`started::names_first`); and what `match_names`, `assignment` and `bare_variable` read. Whether a `$e`, an `#e` or a
//! count beside a literal asks for an event is what the meaning says (`lemma_leaf_forces`). What
//! `match` lists (`field_paths`) and what the sections behind `condition` name (`variables_shown`)
//! are said too.
#[cfg(verus_keep_ghost)]
use super::apart::stands_up;
#[cfg(verus_keep_ghost)]
use super::spelled::written_of_path;
use std::collections::BTreeSet;

use std::cmp::Ordering;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Listed, Sorted};
use vstd::prelude::*;

use super::clauses::written_of;
use super::compare::Compare;
#[cfg(verus_keep_ghost)]
use super::compare::swapped;
#[cfg(verus_keep_ghost)]
use super::expr::only_told;
use super::fields::{self, Raw, Source};
#[cfg(verus_keep_ghost)]
use super::fits::comes_from;
#[cfg(verus_keep_ghost)]
use super::given::{gives_field, used_told};
#[cfg(verus_keep_ghost)]
use super::keyed::{names_part, names_parts};
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::lines::assigned;
#[cfg(verus_keep_ghost)]
use super::marked::{definitions_told, names_in};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::From;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::conditions::{forces, holds_without, stands_for};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::{from_of, is_table, table_var};
use super::named::Named;
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_pointed_push, lemma_preorder, pointed, preorder};
#[cfg(verus_keep_ghost)]
use super::read_vars::{lemma_crossed, lemma_uses_wanted};
#[cfg(verus_keep_ghost)]
use super::shape::is_a_box;
#[cfg(verus_keep_ghost)]
use super::sorting::is_sorted;
#[cfg(verus_keep_ghost)]
use super::sourced::{
    Want, all_shaped, from_found, from_one, inputs_sourced, is_pair, lemma_found_sources,
    lemma_name_again, lemma_name_first, lemma_one_more_wanted, lemma_one_pair, lemma_one_sign,
    lines_wanted, match_wanted, names_found, names_sourced, one_wanted, one_way, parts_wanted,
    query_wanted, reads_wanted, shaped, sources_plain,
};
#[cfg(verus_keep_ghost)]
use super::started::{
    all_differ, are_added, are_found, gives_name, groups_first, has_name, has_named, has_part,
    is_found, is_named_by, is_sourced, is_taken, lemma_all_events, lemma_are_found,
    lemma_one_added, lemma_one_found, lemma_one_named, lemma_one_sourced, lemma_same_sourced,
    line_assigns, lines_assign, lines_cross, lines_name, match_names_one, may_name, names_apart,
    names_first, names_input, names_one, names_told, no_stages, nothing_later, one_names,
    parts_name, reads_name, said_by,
};
#[cfg(verus_keep_ghost)]
use super::whole::{
    Joining, Made, Whole, is_beside, is_joined_up, is_plan_of, is_whole, joins_plainly, lemma_made,
    taken_by,
};
use super::{Lowering, Matched};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Plan, Predicate, Term};

/// Whether there is nothing that reads or says what to read.
#[verus_spec(r =>
    ensures
        r == says_nothing(*parts),
)]
pub(super) fn is_empty(parts: &Query) -> bool {
    parts.events.is_empty()
        && parts.matched.is_empty()
        && parts.outcome.is_empty()
        && parts.condition.is_empty()
        && parts.dedup.is_empty()
        && parts.limit.is_empty()
        && !parts.limit_unsaid
        && parts.select.is_empty()
}

/// The expression a line says: of a `left join`, what it joins on.
#[verus_spec(r =>
    ensures
        match r {
            Some(part) => said_by(*line) == Some(*part),
            None => said_by(*line) is None,
        },
)]
pub(super) fn said(line: &Line) -> Option<&Part> {
    match &line.says {
        Says::Part(part) | Says::Outer(Some(part)) => Some(part),
        Says::Cross(_) | Says::Outer(None) => None,
    }
}

/// The comparison a line is, where no parentheses stand around it.
#[verus_spec(r =>
    ensures
        match r {
            Some((left, sign, right)) => line.says matches Says::Part(part) && part.at == line.at
                && (part.is matches Kind::Compare(a, by, b, _) && *a == *left && by == sign && *b == *right),
            None => assigned(*line) is None && !(line.says matches Says::Part(part)
                && part.at == line.at && part.is is Compare),
        },
)]
pub(super) fn assignment(line: &Line) -> Option<(&Part, Sign, &Part)> {
    match &line.says {
        Says::Part(Part {
            at,
            is: Kind::Compare(left, sign, right, _),
        }) if at.start == line.at.start && at.end == line.at.end => Some((left, *sign, right)),
        _ => None,
    }
}

/// A condition of `events`, and the inputs it reads.
#[verus_verify]
pub(super) struct Conjunct<'p> {
    pub(super) part: &'p Part,
    pub(super) reads: BTreeSet<usize>,
    /// The inputs of which it needs an event, one of each set.
    pub(super) needs: Vec<BTreeSet<usize>>,
}

/// An equality between two inputs, the key of a join.
#[verus_verify]
pub(super) struct Pair {
    pub(super) left: usize,
    pub(super) right: usize,
    pub(super) terms: (Term, Term),
}

/// The variable an expression is about, and how.
#[verus_spec(r =>
    ensures
        viewed(r) == (match part.is {
            Kind::Variable(name) => Some((name@, false)),
            Kind::Count(name) => Some((name@, true)),
            _ => None,
        }),
)]
pub(super) fn counted(part: &Part) -> Option<(String, bool)> {
    match &part.is {
        Kind::Variable(name) => Some((name.clone(), false)),
        Kind::Count(name) => Some((name.clone(), true)),
        _ => None,
    }
}

/// The name of `#e`.
#[verus_spec(r =>
    ensures
        name_viewed(r) == count_name(*part),
)]
fn count_named(part: &Part) -> Option<String> {
    match counted(part) {
        Some((name, true)) => Some(name),
        _ => None,
    }
}

/// Whether a condition also holds where its variable has no event, as `#e = 0`,
/// `#e < 2` and `#e >= 0` do, and `$e` and `#e > 1` do not.
#[verus_spec(r =>
    ensures
        viewed(r) == of_part(*part),
)]
pub(super) fn part_of(part: &Part) -> Option<(String, bool)> {
    match &part.is {
        Kind::Variable(name) | Kind::Count(name) => Some((name.clone(), false)),
        Kind::Compare(left, sign, right, _) => compared_to_none(left, *sign, right, &count_named),
        _ => None,
    }
}

/// The number of a literal.
#[verus_spec(r =>
    ensures
        r == int_of(*part),
)]
fn number(part: &Part) -> Option<i64> {
    match part.is {
        Kind::Int(n) => Some(n),
        _ => None,
    }
}

/// The number that `named` finds the name of, in a comparison with a literal,
/// and whether the comparison holds of 0.
#[verus_spec(r =>
    requires
        forall|e: &Part| #[trigger] named.requires((e,)),
    ensures
        forall|f: spec_fn(Part) -> Option<Text>|
            (forall|e: &Part, o: Option<String>| #[trigger]
                named.ensures((e,), o) ==> name_viewed(o) == f(*e)) ==> viewed(r)
                == #[trigger] compared(f, *left, sign, *right),
)]
pub(super) fn compared_to_none<N: Fn(&Part) -> Option<String>>(
    left: &Part,
    sign: Sign,
    right: &Part,
    named: &N,
) -> Option<(String, bool)> {
    let op = Compare::read(sign);
    let (name, op, n) = match (named(left), number(right)) {
        (Some(name), Some(n)) => (name, op, n),
        _ => {
            let name = named(right)?;
            let n = number(left)?;
            (name, op.swapped(), n)
        }
    };
    let holds = match op {
        Compare::Eq => n == 0,
        Compare::Ne => n != 0,
        Compare::Lt => 0 < n,
        Compare::Le => 0 <= n,
        Compare::Gt => 0 > n,
        Compare::Ge => 0 >= n,
    };
    Some((name, holds))
}

/// The same of the parts of a list.
#[verus_spec(
    ensures
        forall|v: Text| #[trigger]
            is_found(final(out)@, v) == (is_found(old(out)@, v) || exists|k: int|
                0 <= k < of@.len() && reads_name(#[trigger] of@[k], v)),
)]
fn variables_listed(of: &[Part], out: &mut Vec<(String, Option<Root0>)>) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|v: Text| #[trigger]
                is_found(out@, v) == (is_found(old(out)@, v) || exists|k: int|
                    0 <= k < i && reads_name(#[trigger] of@[k], v)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        variables_of(&of[i], out);
        i += 1;
    }
}

verus! {

/// Whether a part of one of the first sections of lists reads a name.
pub(super) open spec fn listed_reads(sections: Seq<Listed>, n: int, v: Text) -> bool {
    exists|s: int, k: int|
        0 <= s < n && 0 <= k < sections[s].of@.len() && reads_name(#[trigger] sections[s].of@[k], v)
}

/// The same of the sections of `order`.
pub(super) open spec fn ordered_reads(sections: Seq<Sorted>, n: int, v: Text) -> bool {
    exists|s: int, k: int|
        0 <= s < n && 0 <= k < sections[s].by@.len() && reads_name(
            (#[trigger] sections[s].by@[k]).0,
            v,
        )
}

/// Whether `dedup`, `select` of what is no stage, or `order` reads a name.
pub(super) open spec fn shown_reads(query: Query, staged: bool, v: Text) -> bool {
    ||| listed_reads(query.dedup@, query.dedup@.len() as int, v)
    ||| !staged && listed_reads(query.select@, query.select@.len() as int, v)
    ||| ordered_reads(query.order@, query.order@.len() as int, v)
}

} // verus!
/// The event variables, tables and bare fields a part reads, in order.
#[verus_spec(
    ensures
        forall|v: Text| #[trigger]
            is_found(final(out)@, v) == (is_found(old(out)@, v) || reads_name(*part, v)),
        forall|v: Text, root: Root0|
            root != Root0::Table ==> #[trigger] is_pair(final(out)@, v, Some(root)) == (is_pair(
                old(out)@,
                v,
                Some(root),
            ) || reads_wanted(*part, Want::From(v, root))),
        all_shaped(old(out)@) && !reads_wanted(*part, Want::Misshapen) ==> all_shaped(final(out)@),
)]
fn variables_of(part: &Part, out: &mut Vec<(String, Option<Root0>)>) {
    let mut parts = Vec::new();
    parts_of(part, &mut parts);
    let mut n = 0;
    proof! {
        assert(pointed(parts@) =~= preorder(*part));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            pointed(parts@) == preorder(*part),
            forall|v: Text| #[trigger]
                is_found(out@, v) == (is_found(old(out)@, v) || one_names(
                    preorder(*part),
                    n as int,
                    v,
                )),
            forall|v: Text, root: Root0|
                root != Root0::Table ==> #[trigger] is_pair(out@, v, Some(root)) == (is_pair(
                    old(out)@,
                    v,
                    Some(root),
                ) || one_wanted(preorder(*part), n as int, Want::From(v, root))),
            all_shaped(old(out)@) && !one_wanted(preorder(*part), n as int, Want::Misshapen)
                ==> all_shaped(out@),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof_decl! { let ghost had = out@; }
        proof! { assert(pointed(parts@)[n as int] == *parts@[n as int]); }
        match &parts[n].is {
            Kind::Field(Path { of, steps, .. }) => {
                let root = root0(steps.first());
                out.push((of.clone(), root));
                proof! {
                    assert(out@.drop_last() =~= had);
                    lemma_one_found(had, out@);
                    lemma_one_pair(had, out@);
                }
            }
            Kind::Column(table, _) => {
                let mut name = "%".to_owned();
                name.push_str(table.as_str());
                out.push((name, Some(Root0::Table)));
                proof! {
                    reveal_strlit("%");
                    assert(out@.last().0@ =~= table_var(table@));
                    assert(out@.drop_last() =~= had);
                    lemma_one_found(had, out@);
                    lemma_one_pair(had, out@);
                }
            }
            _ => {}
        }
        proof! {
            lemma_one_named(preorder(*part), n as int);
            lemma_one_more_wanted(preorder(*part), n as int);
        }
        n += 1;
    }
}

/// The same of some lines.
#[verus_spec(
    ensures
        forall|v: Text| #[trigger]
            is_found(final(out)@, v) == (is_found(old(out)@, v) || lines_name(
                lines@,
                lines@.len() as int,
                v,
            )),
        forall|v: Text, root: Root0|
            root != Root0::Table ==> #[trigger] is_pair(final(out)@, v, Some(root)) == (is_pair(
                old(out)@,
                v,
                Some(root),
            ) || lines_wanted(lines@, lines@.len() as int, Want::From(v, root))),
        all_shaped(old(out)@) && !lines_wanted(lines@, lines@.len() as int, Want::Misshapen) ==> all_shaped(
            final(out)@,
        ),
)]
fn variables_in(lines: &[Line], out: &mut Vec<(String, Option<Root0>)>) {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= lines@.len(),
            forall|v: Text| #[trigger]
                is_found(out@, v) == (is_found(old(out)@, v) || lines_name(lines@, n as int, v)),
            forall|v: Text, root: Root0|
                root != Root0::Table ==> #[trigger] is_pair(out@, v, Some(root)) == (is_pair(
                    old(out)@,
                    v,
                    Some(root),
                ) || lines_wanted(lines@, n as int, Want::From(v, root))),
            all_shaped(old(out)@) && !lines_wanted(lines@, n as int, Want::Misshapen) ==> all_shaped(out@),
        decreases lines@.len() - n,
    ))]
    while n < lines.len() {
        if let Some(part) = said(&lines[n]) {
            variables_of(part, out);
        }
        n += 1;
    }
}

/// The same of some parts.
#[verus_spec(
    ensures
        forall|v: Text| #[trigger]
            is_found(final(out)@, v) == (is_found(old(out)@, v) || parts_name(
                parts@,
                parts@.len() as int,
                v,
            )),
        forall|v: Text, root: Root0|
            root != Root0::Table ==> #[trigger] is_pair(final(out)@, v, Some(root)) == (is_pair(
                old(out)@,
                v,
                Some(root),
            ) || parts_wanted(parts@, parts@.len() as int, Want::From(v, root))),
        all_shaped(old(out)@) && !parts_wanted(parts@, parts@.len() as int, Want::Misshapen) ==> all_shaped(
            final(out)@,
        ),
)]
fn variables_among(parts: &[Part], out: &mut Vec<(String, Option<Root0>)>) {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            forall|v: Text| #[trigger]
                is_found(out@, v) == (is_found(old(out)@, v) || parts_name(parts@, n as int, v)),
            forall|v: Text, root: Root0|
                root != Root0::Table ==> #[trigger] is_pair(out@, v, Some(root)) == (is_pair(
                    old(out)@,
                    v,
                    Some(root),
                ) || parts_wanted(parts@, n as int, Want::From(v, root))),
            all_shaped(old(out)@) && !parts_wanted(parts@, n as int, Want::Misshapen) ==> all_shaped(out@),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        variables_of(&parts[n], out);
        n += 1;
    }
}

/// The variables of the lines that are a `cross join`.
#[verus_spec(
    ensures
        forall|v: Text| #[trigger]
            is_found(final(out)@, v) == (is_found(old(out)@, v) || lines_cross(
                lines@,
                lines@.len() as int,
                v,
            )),
        forall|v: Text, root: Root0| #[trigger]
            is_pair(final(out)@, v, Some(root)) == is_pair(old(out)@, v, Some(root)),
        all_shaped(old(out)@) && (forall|v: Text| #[trigger]
            lines_cross(lines@, lines@.len() as int, v) ==> !is_table(v)) ==> all_shaped(
            final(out)@,
        ),
)]
fn variables_crossed(lines: &[Line], out: &mut Vec<(String, Option<Root0>)>) {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= lines@.len(),
            forall|v: Text| #[trigger]
                is_found(out@, v) == (is_found(old(out)@, v) || lines_cross(lines@, n as int, v)),
            forall|v: Text, root: Root0| #[trigger]
                is_pair(out@, v, Some(root)) == is_pair(old(out)@, v, Some(root)),
            all_shaped(old(out)@) && (forall|v: Text| #[trigger]
                lines_cross(lines@, lines@.len() as int, v) ==> !is_table(v)) ==> all_shaped(out@),
        decreases lines@.len() - n,
    ))]
    while n < lines.len() {
        if let Says::Cross(variables) = &lines[n].says {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n < lines@.len(),
                    lines@[n as int].says == Says::Cross(*variables),
                    k <= variables@.len(),
                    forall|v: Text| #[trigger]
                        is_found(out@, v) == (is_found(old(out)@, v) || lines_cross(
                            lines@,
                            n as int,
                            v,
                        ) || names_one(variables@, k as int, v)),
        forall|v: Text, root: Root0| #[trigger]
            is_pair(out@, v, Some(root)) == is_pair(old(out)@, v, Some(root)),
        all_shaped(old(out)@) && (forall|v: Text| #[trigger]
            lines_cross(lines@, lines@.len() as int, v) ==> !is_table(v)) ==> all_shaped(out@),
                decreases variables@.len() - k,
            ))]
            while k < variables.len() {
                proof_decl! { let ghost had = out@; }
                out.push((variables[k].clone(), None));
                proof! {
                    assert(names_one(variables@, variables@.len() as int, variables@[k as int]@));
                    assert(lines_cross(lines@, lines@.len() as int, variables@[k as int]@));
                    assert(out@.drop_last() =~= had);
                    lemma_one_found(had, out@);
                    lemma_one_pair(had, out@);
                }
                k += 1;
            }
        }
        n += 1;
    }
}

/// The data source a path starts with.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Root0 {
    Graph,
    Detection,
    Table,
}

#[verus_spec(r =>
    ensures
        r == source_named(match first {
            Some(step) => Some(*step),
            None => None,
        }),
)]
pub(super) fn root0(first: Option<&Raw>) -> Option<Root0> {
    proof! {
        reveal_strlit("graph");
        reveal_strlit("detection");
    }
    match first {
        Some(Raw::Name(n)) if n.as_str() == "graph" => Some(Root0::Graph),
        Some(Raw::Name(n)) if n.as_str() == "detection" => Some(Root0::Detection),
        _ => None,
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Finds every event variable, table and bare field, and makes its input.
    #[verus_spec(
        ensures
            *final(self) == (Lowering { inputs: final(self).inputs, ..*old(self) }),
            old(self).inputs@.len() == 0 && nothing_later(*parts) ==> are_found(
                final(self).inputs@,
                *parts,
            ),
            old(self).inputs@.len() == 0 && nothing_later(*parts) && no_stages(*old(self))
                && sources_plain(*parts) && parts.matched@.len() <= 1 ==> inputs_sourced(
                *parts,
                final(self).inputs@,
            ),
    )]
    pub(super) fn scan(&mut self, parts: &Query) {
        let mut found: Vec<(String, Option<Root0>)> = Vec::new();
        variables_in(&parts.events, &mut found);
        variables_in(&parts.outcome, &mut found);
        variables_in(&parts.condition, &mut found);
        let mut n = 0;
        proof_decl! { let ghost had = found@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.matched@.len(),
                forall|v: Text| #[trigger]
                    is_found(found@, v) == (is_found(had, v) || match_names_one(*parts, n as int, v)),
                forall|v: Text, root: Root0|
                    root != Root0::Table ==> #[trigger] is_pair(found@, v, Some(root)) == (is_pair(
                        had,
                        v,
                        Some(root),
                    ) || match_wanted(*parts, n as int, Want::From(v, root))),
                all_shaped(had) && !match_wanted(*parts, n as int, Want::Misshapen) ==> all_shaped(
                    found@,
                ),
            decreases parts.matched@.len() - n,
        ))]
        while n < parts.matched.len() {
            variables_among(&parts.matched[n].by, &mut found);
            n += 1;
        }
        proof_decl! { let ghost matched = found@; }
        self.variables_later(parts, &mut found);
        variables_crossed(&parts.events, &mut found);
        proof! {
            if nothing_later(*parts) {
                assert forall|v: Text| #[trigger] is_found(found@, v) == names_input(*parts, v) by {}
            }
        }
        proof! {
            if nothing_later(*parts) && sources_plain(*parts) && parts.matched@.len() <= 1 {
                lemma_uses_wanted(*parts, Want::Misshapen);
                assert forall|v: Text| #[trigger]
                    lines_cross(parts.events@, parts.events@.len() as int, v) implies !is_table(v) by {
                    lemma_crossed(parts.events@, v);
                }
                assert(all_shaped(had));
                assert(all_shaped(matched));
                assert forall|v: Text, root: Root0| root != Root0::Table implies #[trigger] is_pair(
                    found@,
                    v,
                    Some(root),
                ) == query_wanted(*parts, Want::From(v, root)) by {
                    assert(is_pair(found@, v, Some(root)) == is_pair(matched, v, Some(root)));
                }
                lemma_found_sources(*parts, found@);
            }
        }
        let names = self.sources_of(found.as_slice());
        proof! {
            if no_stages(*old(self)) && nothing_later(*parts) && sources_plain(*parts)
                && parts.matched@.len() <= 1 {
                assert(names_sourced(*parts, names@));
            }
            if self.inputs@.len() == 0 {
                assert(are_added(self.inputs@, names@, true, 0));
            }
        }
        // Events come first, then what they are joined with.
        self.add_inputs(names.as_slice(), true, parts.at);
        proof! {
            if old(self).inputs@.len() == 0 {
                lemma_all_events(self.inputs@, names@);
            }
        }
        self.add_inputs(names.as_slice(), false, parts.at);
        proof_decl! { let ghost had = self.inputs@; }
        if self.inputs.is_empty() {
            self.inputs
                .push(fields::Input::new("", Source::Events, parts.at));
        }
        proof! {
            if old(self).inputs@.len() == 0 && nothing_later(*parts) {
                assert forall|v: Text| #[trigger] names_input(*parts, v) == is_sourced(names@, v) by {
                    assert(is_sourced(names@, v) == is_found(found@, v));
                }
                lemma_are_found(had, self.inputs@, names@, *parts);
                if no_stages(*old(self)) && sources_plain(*parts) && parts.matched@.len() <= 1 {
                    assert(inputs_sourced(*parts, had));
                    if had.len() == 0 {
                        assert(found@.len() == 0) by {
                            if found@.len() > 0 {
                                assert(is_found(found@, found@[0].0@));
                                assert(is_sourced(names@, found@[0].0@));
                                let k = choose|k: int|
                                    0 <= k < names@.len() && (#[trigger] names@[k]).0@ == found@[0].0@;
                                assert(is_taken(names@, false, names@.len() as int, k));
                            }
                        }
                        assert(from_found(found@, ""@) == from_of(*parts, Set::empty(), ""@)) by {
                            reveal_strlit("");
                        }
                        reveal_strlit("");
                        assert(inputs_sourced(*parts, self.inputs@));
                    }
                }
            }
        }
    }

    /// The variables of the sections behind `condition`.
    #[verus_spec(
        ensures
            nothing_later(*parts) ==> final(found)@ == old(found)@,
    )]
    fn variables_later(&self, parts: &Query, found: &mut Vec<(String, Option<Root0>)>) {
        if parts.dedup.is_empty() && parts.select.is_empty() && parts.order.is_empty() {
            return;
        }
        self.variables_shown(parts, found);
    }

    /// The same where there is such a section.
    #[verus_spec(
        ensures
            forall|v: Text| #[trigger]
                is_found(final(found)@, v) == (is_found(old(found)@, v) || shown_reads(
                    *parts,
                    self.staged,
                    v,
                )),
    )]
    fn variables_shown(&self, parts: &Query, found: &mut Vec<(String, Option<Root0>)>) {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.dedup@.len(),
                forall|v: Text| #[trigger]
                    is_found(found@, v) == (is_found(old(found)@, v) || listed_reads(parts.dedup@, n as int, v)),
            decreases parts.dedup@.len() - n,
        ))]
        while n < parts.dedup.len() {
            variables_listed(parts.dedup[n].of.as_slice(), found);
            n += 1;
        }
        // What a stage shows is left out, and `unselect` reads nothing: an event
        // that is named only there is none that the query reads.
        if !self.staged {
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= parts.select@.len(),
                    forall|v: Text| #[trigger]
                        is_found(found@, v) == (is_found(old(found)@, v)
                            || listed_reads(parts.dedup@, parts.dedup@.len() as int, v)
                            || listed_reads(parts.select@, n as int, v)),
                decreases parts.select@.len() - n,
            ))]
            while n < parts.select.len() {
                variables_listed(parts.select[n].of.as_slice(), found);
                n += 1;
            }
        }
        proof_decl! { let ghost listed = found@; }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.order@.len(),
                forall|v: Text| #[trigger]
                    is_found(found@, v) == (is_found(listed, v) || ordered_reads(parts.order@, n as int, v)),
            decreases parts.order@.len() - n,
        ))]
        while n < parts.order.len() {
            let by = &parts.order[n].by;
            proof_decl! { let ghost before = found@; }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n < parts.order@.len(),
                    *by == parts.order@[n as int].by,
                    i <= by@.len(),
                    forall|v: Text| #[trigger]
                        is_found(found@, v) == (is_found(before, v) || exists|k: int|
                            0 <= k < i && reads_name((#[trigger] by@[k]).0, v)),
                decreases by@.len() - i,
            ))]
            while i < by.len() {
                variables_of(&by[i].0, found);
                i += 1;
            }
            n += 1;
        }
    }

    /// Each name that was found once, with where its rows come from.
    #[verus_spec(r =>
        ensures
            all_differ(r@),
            forall|v: Text| #[trigger] is_sourced(r@, v) == is_found(found@, v),
            no_stages(*self) && all_shaped(found@) && one_way(found@) ==> names_found(r@, found@),
    )]
    fn sources_of(&self, found: &[(String, Option<Root0>)]) -> Vec<(String, Source)> {
        let mut names: Vec<(String, Source)> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= found@.len(),
                all_differ(names@),
                forall|v: Text| #[trigger]
                    is_sourced(names@, v) == is_found(found@.take(n as int), v),
                no_stages(*self) && all_shaped(found@) && one_way(found@) ==> names_found(
                    names@,
                    found@.take(n as int),
                ),
            decreases found@.len() - n,
        ))]
        while n < found.len() {
            proof_decl! { let ghost had = names@; }
            let name = &found[n].0;
            let source = self.source_of(name.as_str(), found[n].1);
            proof_decl! { let ghost own = source; }
            proof! {
                if no_stages(*self) && all_shaped(found@) {
                    assert(shaped(found@[n as int].0@, found@[n as int].1));
                    if found@[n as int].1 == Some(Root0::Table) {
                        if let Source::Table(of) = own {
                            lemma_one_sign(name@, of@);
                        }
                    }
                    assert(comes_from(own, from_one(found@[n as int].0@, found@[n as int].1)));
                }
            }
            match place_named(names.as_slice(), name.as_str()) {
                Some(at) => {
                    if matches!(names[at].1, Source::Events) && !matches!(source, Source::Events) {
                        names[at] = (name.clone(), source);
                    }
                    proof! {
                        lemma_same_sourced(had, names@);
                        if no_stages(*self) && all_shaped(found@) && one_way(found@) {
                            assert(is_sourced(had, name@));
                            lemma_name_again(found@, n as int, had, names@, at as int, own);
                        }
                    }
                }
                None => {
                    names.push((name.clone(), source));
                    proof! {
                        lemma_one_sourced(had, names@.last());
                        assert(names@ =~= had.push(names@.last()));
                        if no_stages(*self) && all_shaped(found@) && one_way(found@) {
                            lemma_name_first(found@, n as int, had, names@.last());
                        }
                    }
                }
            }
            proof! {
                assert(found@.take(n + 1).drop_last() =~= found@.take(n as int));
                lemma_one_found(found@.take(n as int), found@.take(n + 1));
            }
            n += 1;
        }
        proof! { assert(found@.take(n as int) =~= found@); }
        names
    }

    /// Where the rows of a variable come from, by how a path of it starts.
    #[verus_spec(r =>
        ensures
            self.stages.at(name@) is Some ==> (r matches Source::Stage(of) && of@ == name@),
            self.stages.at(name@) is None ==> match root {
                Some(Root0::Graph) => r is Graph,
                Some(Root0::Detection) => r is Detections,
                Some(Root0::Table) => (r matches Source::Table(of) && without_signs(name@, of@)),
                None => r is Events,
            },
    )]
    fn source_of(&self, name: &str, root: Option<Root0>) -> Source {
        if self.stages.contains_key(name) {
            return Source::Stage(name.to_owned());
        }
        match root {
            Some(Root0::Graph) => Source::Graph,
            Some(Root0::Detection) => Source::Detections,
            Some(Root0::Table) => {
                let len = name.unicode_len();
                let mut i = 0;
                proof! { assert(name@.take(0) =~= Seq::<char>::empty()); }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= len,
                        len == name@.len(),
                        forall|k: int| 0 <= k < i ==> #[trigger] name@[k] == '%',
                    decreases len - i,
                ))]
                while i < len && name.get_char(i) == '%' {
                    i += 1;
                }
                proof! { assert(name@.subrange(i as int, len as int) =~= name@.skip(i as int)); }
                Source::Table(name.substring_char(i, len).to_owned())
            }
            None => Source::Events,
        }
    }

    /// Makes the inputs of the names that are events, or of those that are not.
    #[verus_spec(
        ensures
            *final(self) == (Lowering { inputs: final(self).inputs, ..*old(self) }),
            all_differ(names@) && are_added(old(self).inputs@, names@, events, 0) ==> are_added(
                final(self).inputs@,
                names@,
                events,
                names@.len() as int,
            ),
            forall|query: Query|
                #![trigger inputs_sourced(query, final(self).inputs@)]
                inputs_sourced(query, old(self).inputs@) && names_sourced(query, names@)
                    ==> inputs_sourced(query, final(self).inputs@),
    )]
    fn add_inputs(&mut self, names: &[(String, Source)], events: bool, at: ByteSpan) {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                *self == (Lowering { inputs: self.inputs, ..*old(self) }),
                all_differ(names@) && are_added(old(self).inputs@, names@, events, 0) ==> are_added(
                    self.inputs@,
                    names@,
                    events,
                    n as int,
                ),
                forall|query: Query|
                    #![trigger inputs_sourced(query, self.inputs@)]
                    inputs_sourced(query, old(self).inputs@) && names_sourced(query, names@)
                        ==> inputs_sourced(query, self.inputs@),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            proof_decl! { let ghost had = self.inputs@; }
            let (name, source) = &names[n];
            let first = matches!(
                source,
                Source::Events | Source::Detections | Source::Stage(_)
            );
            if first == events {
                self.inputs
                    .push(fields::Input::new(name.as_str(), copied(source), at));
            }
            proof! {
                assert forall|query: Query| inputs_sourced(query, old(self).inputs@)
                    && names_sourced(query, names@) implies #[trigger] inputs_sourced(
                    query,
                    self.inputs@,
                ) by {
                    assert(inputs_sourced(query, had));
                    assert(comes_from(names@[n as int].1, from_of(query, Set::empty(), name@)));
                    assert forall|i: int| 0 <= i < self.inputs@.len() implies comes_from(
                        (#[trigger] self.inputs@[i]).source,
                        from_of(query, Set::empty(), self.inputs@[i].var@),
                    ) by {
                        if i < had.len() {
                            assert(self.inputs@[i] == had[i]);
                        }
                    }
                }
                if all_differ(names@) && are_added(old(self).inputs@, names@, events, 0) {
                    assert(first == events ==> self.inputs@.drop_last() =~= had);
                    lemma_one_added(had, self.inputs@, names@, events, n as int);
                }
            }
            n += 1;
        }
    }
}

/// A source once more.
#[verus_spec(r =>
    ensures
        forall|from: From| #[trigger] comes_from(r, from) == comes_from(*source, from),
)]
fn copied(source: &Source) -> Source {
    match source {
        Source::Events => Source::Events,
        Source::Graph => Source::Graph,
        Source::Detections => Source::Detections,
        Source::Table(name) => Source::Table(name.clone()),
        Source::Stage(name) => Source::Stage(name.clone()),
    }
}

/// The place of a name.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < names@.len() && names@[i as int].0@ == name@,
            None => !is_sourced(names@, name@),
        },
)]
fn place_named(names: &[(String, Source)], name: &str) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k]).0@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].0.as_str() == name {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The variables an expression names that are not fields.
#[verus_spec(r =>
    ensures
        part.is is Field ==> r@.len() == 0,
        r@.map_values(|name: String| name@) == names_in(preorder(*part)),
)]
pub(super) fn placeholder_names(part: &Part) -> Vec<String> {
    let mut parts = Vec::new();
    parts_of(part, &mut parts);
    let mut names: Vec<String> = Vec::new();
    let mut n = 0;
    proof! {
        assert(pointed(parts@) =~= preorder(*part));
        lemma_preorder(*part);
        if part.is is Field {
            assert(children(*part) =~= Seq::empty());
            assert(preorder(*part) =~= seq![*part]);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            pointed(parts@) == preorder(*part),
            part.is is Field ==> preorder(*part) == seq![*part] && names@.len() == 0,
            names@.map_values(|name: String| name@) =~= names_in(preorder(*part).take(n as int)),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! {
            let all = preorder(*part);
            assert(all.take(n + 1).drop_last() =~= all.take(n as int));
            assert(all.take(n + 1).last() == all[n as int]);
        }
        proof! { assert(pointed(parts@)[n as int] == *parts@[n as int]); }
        if let Kind::Variable(name) = &parts[n].is {
            names.push(name.clone());
        }
        n += 1;
    }
    proof! { assert(preorder(*part).take(n as int) =~= preorder(*part)); }
    names
}

/// The name of a bare `$x`.
#[verus_spec(r =>
    ensures
        match r {
            Some(name) => part.is matches Kind::Variable(of) && of@ == name@,
            None => !(part.is is Variable),
        },
)]
pub(super) fn bare_variable(part: &Part) -> Option<String> {
    match &part.is {
        Kind::Variable(name) => Some(name.clone()),
        _ => None,
    }
}

/// What later stages have to know of a stage.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Stage {
    /// Its columns' types, by name.
    pub(super) columns: Named<Typed>,
    /// Its window, if it has one.
    pub(super) window: Option<Blocks>,
}

/// What a stage's window leaves of time.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Blocks {
    /// The seconds of a tumbling window, whose rows are each inside one block
    /// of a longer one.
    Apart(i64),
    /// Windows that overlap.
    Over,
}

#[verus_verify]
impl Blocks {
    #[verus_spec(r =>
        ensures
            r == match self {
                Blocks::Apart(seconds) => Some(seconds),
                Blocks::Over => None,
            },
    )]
    pub(super) const fn seconds(self) -> Option<i64> {
        match self {
            Self::Apart(seconds) => Some(seconds),
            Self::Over => None,
        }
    }
}

/// What a query makes of its joined rows, and what it reads them by.
#[verus_verify]
pub(super) struct Read<'p> {
    /// The things that `match` lists.
    pub(super) names: Vec<(String, Option<&'p Part>)>,
    pub(super) events: Events<'p>,
    pub(super) rest: Rest,
    /// Whether the query groups its joined rows.
    pub(super) grouped: bool,
}

verus! {

/// Whether the lines of `events` are read by `Lowering::events`, between the lowering that
/// `named_first` leaves and the one that `grouped_first` is given.
pub(super) open spec fn read_by(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
) -> bool {
    &&& names_first(before, query, first, read.names@)
    &&& are_sorted(first, then, query.events@, query.condition@, read.events)
    &&& groups_first(then, query, after, read.names@, read.rest, read.grouped)
}

/// What `Lowering::read_first` gives of a query, and the lowering that it leaves.
pub(super) open spec fn is_read(
    before: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
) -> bool {
    exists|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, after, read)
}

/// Whether the lowering before `outcome`, the keys, the window and whether the query groups are
/// those that `Lowering::read_first` gave of the query, and
/// the joined rows of the plan are those of the lines of `events` that it gave,
/// where they are joined plainly, and where events may be absent the left joins of those over the
/// joins of the others.
pub(super) open spec fn has_joins(
    before: Lowering,
    of: Whole,
    made: Made,
    query: Query,
    read: Read,
) -> bool {
    &&& is_read(before, query, made.first, read)
    &&& made.grouped == read.grouped
    &&& made.keys == read.rest.keys@
    &&& made.window == read.rest.window
    &&& joins_plainly(made.last, read.events, query, made.window) ==> exists|join: Joining|
     #[trigger]
        is_joined_up(of, join, made.last, read.events, query, made.window, made.grouped)
    &&& stands_up(of, made.last, read.events, query, made.window, made.grouped)
}

/// What `assemble` says that a plan was made of: the lowering before `outcome` and after
/// `condition`, and the lines that `read_first` gave. `end` is the lowering that it leaves.
pub(super) open spec fn assembled_by(
    before: Lowering,
    end: Lowering,
    of: Whole,
    made: Made,
    j: formal::Json,
    query: Query,
    read: Read,
) -> bool {
    &&& is_plan_of(of, made, j, query)
    &&& has_joins(before, of, made, query, read)
    &&& of.then == end
}

/// Whether there is what a plan was made of. That this says something of the plan is
/// `returned::lemma_returned`.
pub(super) open spec fn assembled<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    query: Query,
) -> bool {
    exists|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        assembled_by(before, end, of, made, j, query, read)
}

} // verus!

#[verus_verify]
impl<'a> Lowering<'a, '_> {
    /// Reads all of a query before its `outcome`.
    #[verus_spec(r =>
        ensures
            is_read(*old(self), *parts, *final(self), r),
    )]
    fn read_first(&mut self, parts: &'a Query) -> Read<'a> {
        proof_decl! { let ghost before = *self; }
        let names = self.named_first(parts);
        proof_decl! { let ghost first = *self; }
        let events = self.events(parts);
        proof_decl! { let ghost then = *self; }
        let (rest, grouped) = self.grouped_first(parts, names.as_slice());
        let read = Read {
            names,
            events,
            rest,
            grouped,
        };
        proof! { assert(read_by(before, first, then, *parts, *self, read)); }
        read
    }

    /// Finds the inputs of a query and names what it says, before its lines are read.
    #[verus_spec(r =>
        ensures
            names_first(*old(self), *parts, *final(self), r@),
    )]
    fn named_first(&mut self, parts: &'a Query) -> Vec<(String, Option<&'a Part>)> {
        self.scan(parts);
        self.read_setup(parts);
        let names = self.match_names(parts);
        self.outcome_named(parts.outcome.as_slice());
        proof_decl! { let ghost named = *self; }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                *self == (Lowering { keys: self.keys, ..named }),
                forall|v: Text| #[trigger] self.keys.has(v) == (named.keys.has(v) || exists|k: int|
                    0 <= k < n && (#[trigger] names@[k]).0@ == v),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            proof_decl! { let ghost was = self.keys; }
            self.keys.insert(names[n].0.clone());
            proof! {
                assert forall|v: Text| #[trigger] self.keys.has(v) == (named.keys.has(v) || exists|k: int|
                    0 <= k < n + 1 && (#[trigger] names@[k]).0@ == v) by {
                    assert(self.keys.has(v) == (v == names@[n as int].0@ || was.has(v)));
                }
            }
            n += 1;
        }
        names
    }

    /// Keeps the names of the variables that lines of `outcome` assign.
    #[verus_spec(
        ensures
            *final(self) == (Lowering { outcomes: final(self).outcomes, ..*old(self) }),
            forall|v: Text| #[trigger]
                final(self).outcomes.has(v) ==> old(self).outcomes.has(v) || lines_assign(lines@, v),
            forall|k: int, v: Text|
                0 <= k < lines@.len() && #[trigger] gives_name(lines@[k], v) ==> final(self).outcomes.has(v),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus reads no let chains")
    )]
    fn outcome_named(&mut self, lines: &[Line]) {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= lines@.len(),
                *self == (Lowering { outcomes: self.outcomes, ..*old(self) }),
                forall|v: Text| #[trigger]
                    self.outcomes.has(v) ==> old(self).outcomes.has(v) || lines_assign(lines@, v),
                forall|k: int, v: Text|
                    0 <= k < n && #[trigger] gives_name(lines@[k], v) ==> self.outcomes.has(v),
            decreases lines@.len() - n,
        ))]
        while n < lines.len() {
            if let Some((left, _, _)) = assignment(&lines[n]) {
                if let Some(name) = bare_variable(left) {
                    proof! { assert(line_assigns(lines@[n as int], name@)); }
                    self.outcomes.insert(name);
                }
            }
            n += 1;
        }
    }

    /// Reads `match`, and says whether the query groups.
    #[verus_spec(r =>
        ensures
            groups_first(*old(self), *parts, *final(self), names@, r.0, r.1),
    )]
    fn grouped_first(
        &mut self,
        parts: &'a Query,
        names: &[(String, Option<&'a Part>)],
    ) -> (Rest, bool) {
        let mut rest = Rest {
            keys: Vec::new(),
            window: None,
            at: None,
        };
        self.group_keys(parts, names, &mut rest);
        let grouped = !rest.keys.is_empty() || self.aggregates(parts);
        proof! { super::clauses::lemma_rows_unsplit(*self, !grouped); }
        self.rows = !grouped;
        (rest, grouped)
    }

    /// What a later stage has to know of a query that is read.
    #[verus_spec(
        ensures
            *final(self) == *old(self),
    )]
    fn stage_of(
        &mut self,
        parts: &Query,
        names: &[(String, Option<&Part>)],
        window: Option<&Window>,
    ) -> Stage {
        let window = Self::blocks_of(parts, window);
        let mut columns = self.defined_so_far();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                *self == *old(self),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            let (name, expr) = &names[n];
            let typed = match expr {
                Some(expr) => self.typed(expr),
                None => self.typed_placeholder(name.as_str()),
            };
            columns.insert(name.clone(), typed);
            n += 1;
        }
        Stage { columns, window }
    }

    /// The types of the variables of `outcome`.
    #[verus_spec(r =>
        ensures
            r.entries() == self.defined.entries(),
    )]
    fn defined_so_far(&self) -> Named<Typed> {
        self.defined.copied()
    }

    /// What the window of a stage leaves of time.
    #[verus_spec(r =>
        ensures
            r == match window {
                Some(w) => Some(
                    if w.kind is Tumbling {
                        Blocks::Apart(w.seconds)
                    } else {
                        Blocks::Over
                    },
                ),
                None => if says_a_window(*parts) {
                    Some(Blocks::Over)
                } else {
                    None
                },
            },
    )]
    fn blocks_of(parts: &Query, window: Option<&Window>) -> Option<Blocks> {
        if let Some(w) = window {
            return Some(if matches!(w.kind, WindowKind::Tumbling) {
                Blocks::Apart(w.seconds)
            } else {
                Blocks::Over
            });
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.matched@.len(),
                window is None,
                forall|k: int| 0 <= k < i ==> (#[trigger] parts.matched@[k]).window is None,
            decreases parts.matched@.len() - i,
        ))]
        while i < parts.matched.len() {
            if parts.matched[i].window.is_some() {
                proof! { assert(parts.matched@[i as int].window is Some); }
                return Some(Blocks::Over);
            }
            i += 1;
        }
        None
    }
}

/// The plan of a query, whose parts `session` is told of as they are read, and
/// what a later stage has to know of it.
#[verus_spec(r =>
    ensures
        is_a_box(r.0.formal()) || assembled(*old(l), *final(l), r.0.formal(), *parts),
)]
pub(super) fn assemble<'a>(l: &mut Lowering<'a, '_>, parts: &'a Query) -> (Plan, Stage) {
    let read = l.read_first(parts);
    proof_decl! { let ghost (first, given) = (*l, read); }
    let Read {
        names,
        events,
        rest,
        grouped,
    } = read;
    let outcomes = l.outcome(parts, !rest.keys.is_empty(), grouped);
    proof_decl! { let ghost then = *l; }
    let condition = l.condition(parts, grouped);
    proof_decl! {
        let ghost made = Made {
            first,
            last: *l,
            by: rest.keys@.len() > 0,
            grouped,
            keys: rest.keys@,
            window: rest.window,
            outcomes,
            filters: condition.filters@,
        };
    }
    proof! {
        lemma_made(made, then, *parts);
        assert(is_read(*old(l), *parts, made.first, given));
    }
    let stage = l.stage_of(parts, names.as_slice(), rest.window.as_ref());
    let plan = l.materialize(parts, events, rest, outcomes, condition, grouped);
    proof! {
        if !is_a_box(plan.formal()) {
            let of = choose|of: Whole| #[trigger] is_whole(
                of,
                plan.formal(),
                taken_by(grouped, made.keys),
                made.window,
                made.outcomes,
                made.filters,
            ) && of.then == *l && is_beside(of, made.window, *parts) && (joins_plainly(
                made.last, given.events, *parts, made.window) ==> exists|join: Joining| #[trigger]
                is_joined_up(of, join, made.last, given.events, *parts, made.window, grouped))
                && stands_up(of, made.last, given.events, *parts, made.window, grouped);
            assert(is_plan_of(of, made, plan.formal(), *parts));
            assert(has_joins(*old(l), of, made, *parts, given));
            assert(assembled_by(*old(l), *l, of, made, plan.formal(), *parts, given));
        }
    }
    (plan, stage)
}

/// The inputs' filters, and the order in which they are joined.
#[verus_verify]
pub(super) struct Events<'p> {
    pub(super) filters: Vec<Vec<Predicate>>,
    /// Columns that stand for placeholders, set on an input in this order.
    pub(super) bound: Vec<Vec<(String, Term, ByteSpan)>>,
    pub(super) pairs: Vec<Pair>,
    pub(super) wheres: Vec<Conjunct<'p>>,
}

/// What `match` makes of the joined rows.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Default)]
pub(super) struct Rest {
    pub(super) keys: Vec<(String, Term)>,
    /// The inputs that the window's bins or hops go on.
    pub(super) window: Option<Window>,
    pub(super) at: Option<ByteSpan>,
}

/// The window of `match`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub(super) struct Window {
    pub(super) seconds: i64,
    pub(super) kind: WindowKind,
    pub(super) at: ByteSpan,
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, PartialEq, Eq)]
pub(super) enum WindowKind {
    Tumbling,
    Hop,
    After(usize),
    Before(usize),
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Outcomes {
    pub(super) aggregates: Vec<Aggregate>,
    /// Columns made after the group, in their order.
    pub(super) after: Vec<(String, Term, ByteSpan)>,
    /// Columns made of each row, where nothing is grouped.
    pub(super) rows: Vec<(String, Term, ByteSpan)>,
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Conditions {
    /// The filters above the group or above the joins.
    pub(super) filters: Vec<(Predicate, ByteSpan)>,
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The names `match` groups by, with the expression that reads each: one for each thing
    /// that `match` lists, in its order, where it lists no name twice.
    ///
    /// A field has its path for a name, after its event variable where `match`
    /// has the same path of another one too.
    #[verus_spec(r =>
        ensures
            parts.matched@.len() == 1 && r@.len() == parts.matched@[0].by@.len() ==> names_parts(
                r@,
                parts.matched@[0].by@,
            ),
            forall|i: int, j: int|
                0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0@ != (#[trigger] r@[j]).0@,
            *final(self) == (Lowering { matched: final(self).matched, ..*old(self) }),
            names_told(*parts, r@),
            old(self).matched@.len() == 0 && names_apart(*parts) ==> r@.len() == parts.matched@[0].by@.len(),
            forall|i: int| 0 <= i < r@.len() ==> has_part(*parts, #[trigger] r@[i]),
            old(self).matched@.len() == 0 ==> forall|i: int|
                0 <= i < r@.len() ==> has_named(*parts, #[trigger] r@[i]),
            parts.matched@.len() > 0 && parts.matched@[0].by@.len() > 0
                && parts.matched@[0].by@[0].is is Variable ==> r@.len() > 0,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::collapsible_if,
            clippy::too_many_lines,
            reason = "Verus reads no let chains, and most of the lines are the proof"
        )
    )]
    pub(super) fn match_names<'p>(&mut self, parts: &'p Query) -> Vec<(String, Option<&'p Part>)> {
        let mut fields = Self::match_fields(parts);
        self.matched.append(&mut fields);
        proof_decl! { let ghost apart = old(self).matched@.len() == 0 && names_apart(*parts); }
        proof! {
            assert(old(self).matched@.len() == 0 ==> forall|i: int| 0 <= i < self.matched@.len()
                ==> has_column_of(#[trigger] self.matched@[i]));
        }
        let mut out: Vec<(String, Option<&Part>)> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= parts.matched@.len(),
                *self == (Lowering { matched: self.matched, ..*old(self) }),
                forall|i: int| 0 <= i < out@.len() ==> has_part(*parts, #[trigger] out@[i]),
                old(self).matched@.len() == 0 ==> forall|i: int|
                    0 <= i < out@.len() ==> has_named(*parts, #[trigger] out@[i]),
                old(self).matched@.len() == 0 ==> forall|i: int| 0 <= i < self.matched@.len() ==> has_column_of(#[trigger] self.matched@[i]),
                c > 0 && parts.matched@[0].by@.len() > 0 && parts.matched@[0].by@[0].is is Variable
                    ==> out@.len() > 0,
                c == 0 ==> out@.len() == 0,
                apart == (old(self).matched@.len() == 0 && names_apart(*parts)),
                apart ==> forall|i: int| 0 <= i < self.matched@.len() ==> has_column_of(#[trigger] self.matched@[i]),
                apart && c == 1 ==> out@.len() == parts.matched@[0].by@.len(),
                forall|n: int, k: int, v: Text|
                    0 <= n < c && 0 <= k < parts.matched@[n].by@.len() && #[trigger] is_named_by(
                        parts.matched@[n].by@[k], v) ==> has_name(out@, v),
                c == 1 ==> out@.len() <= parts.matched@[0].by@.len() && (out@.len()
                    == parts.matched@[0].by@.len() ==> names_parts(out@, parts.matched@[0].by@)),
                forall|i: int, j: int|
                    0 <= i < j < out@.len() ==> (#[trigger] out@[i]).0@ != (#[trigger] out@[j]).0@,
            decreases parts.matched@.len() - c,
        ))]
        while c < parts.matched.len() {
            let by = &parts.matched[c].by;
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    c < parts.matched@.len(),
                    *by == parts.matched@[c as int].by,
                    *self == (Lowering { matched: self.matched, ..*old(self) }),
                    forall|i: int| 0 <= i < out@.len() ==> has_part(*parts, #[trigger] out@[i]),
                    old(self).matched@.len() == 0 ==> forall|i: int|
                        0 <= i < out@.len() ==> has_named(*parts, #[trigger] out@[i]),
                    old(self).matched@.len() == 0 ==> forall|i: int| 0 <= i < self.matched@.len() ==> has_column_of(#[trigger] self.matched@[i]),
                    c > 0 && parts.matched@[0].by@.len() > 0 && parts.matched@[0].by@[0].is is Variable
                        ==> out@.len() > 0,
                    c == 0 && i > 0 && by@[0].is is Variable ==> out@.len() > 0,
                    i <= by@.len(),
                    apart == (old(self).matched@.len() == 0 && names_apart(*parts)),
                    apart ==> forall|i: int| 0 <= i < self.matched@.len() ==> has_column_of(#[trigger] self.matched@[i]),
                    apart ==> out@.len() == i && forall|k: int| 0 <= k < i ==> may_name(
                        #[trigger] by@[k], out@[k].0@),
                    forall|n: int, k: int, v: Text|
                        (0 <= n < c && 0 <= k < parts.matched@[n].by@.len() || n == c && 0 <= k < i)
                            && #[trigger] is_named_by(parts.matched@[n].by@[k], v) ==> has_name(out@, v),
                    c == 0 ==> out@.len() <= i && (out@.len() == i ==> forall|k: int|
                        0 <= k < i ==> names_part(#[trigger] out@[k], by@[k])),
                    forall|i: int, j: int|
                        0 <= i < j < out@.len() ==> (#[trigger] out@[i]).0@ != (#[trigger] out@[j]).0@,
                decreases by@.len() - i,
            ))]
            while i < by.len() {
                let field = &by[i];
                let found = match &field.is {
                    Kind::Variable(name) => Some((name.clone(), None)),
                    Kind::Field(path) => match self.grouped_by(path) {
                        Some(column) => Some((column.to_owned(), Some(field))),
                        // `match_fields` has every field, so this is of none.
                        None => Some((written_of(path), Some(field))),
                    },
                    _ => None,
                };
                proof_decl! { let ghost had = out@; }
                proof! {
                    if let Some(one) = &found {
                        let one = *one;
                        assert(names_part(one, parts.matched@[c as int].by@[i as int]));
                        assert(has_part(*parts, one));
                        if old(self).matched@.len() == 0 {
                            assert(may_name(*field, one.0@));
                            assert(has_named(*parts, one));
                        }
                        if apart {
                            assert(may_name(*field, one.0@));
                            assert forall|k: int| 0 <= k < had.len() implies (#[trigger] had[k]).0@ != one.0@ by {
                                assert(may_name(by@[k], had[k].0@));
                                assert(!may_name(by@[i as int], had[k].0@));
                            }
                        }
                    } else if apart {
                        assert(parts.matched@[0].by@[i as int].is is Variable || parts.matched@[0].by@[i as int].is is Field);
                    }
                }
                if let Some(one) = found {
                    if !is_named(&out, one.0.as_str()) {
                        out.push(one);
                    }
                }
                proof! {
                    assert forall|v: Text| has_name(had, v) implies #[trigger] has_name(out@, v) by {
                        let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k]).0@ == v;
                        assert(out@[k] == had[k]);
                    }
                    assert forall|v: Text| #[trigger] is_named_by(*field, v) implies has_name(out@, v) by {
                        if !has_name(had, v) {
                            assert(out@[had.len() as int].0@ == v);
                        }
                    }
                }
                i += 1;
            }
            c += 1;
        }
        out
    }

    /// The fields that `match` groups by, each with the column of the groups that has it: its path,
    /// after its event variable where `match` has the same path of another one too.
    #[verus_spec(r =>
        ensures
            forall|i: int| 0 <= i < r@.len() ==> has_column_of(#[trigger] r@[i]),
    )]
    fn match_fields(parts: &Query) -> Vec<Matched> {
        let fields = Self::field_paths(parts);
        let mut out: Vec<Matched> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= fields@.len(),
                forall|i: int| 0 <= i < out@.len() ==> has_column_of(#[trigger] out@[i]),
            decreases fields@.len() - n,
        ))]
        while n < fields.len() {
            let (of, path) = &fields[n];
            let column = if !of.is_empty() && is_shared(&fields, n) {
                let mut column = of.clone();
                column.push('.');
                column.push_str(path.as_str());
                proof! {
                    reveal_strlit(".");
                    assert("."@ =~= seq!['.']);
                    assert(column@ =~= of@ + "."@ + path@);
                }
                column
            } else {
                path.clone()
            };
            out.push(Matched {
                of: of.clone(),
                path: path.clone(),
                column,
            });
            n += 1;
        }
        out
    }

    /// The fields that `match` lists, each once: its event variable and its path, in their order.
    #[verus_spec(r =>
        ensures
            forall|of: Text, path: Text| #[trigger]
                has_pair(r@, of, path) == match_lists(*parts, of, path),
            pairs_apart(r@),
    )]
    fn field_paths(parts: &Query) -> Vec<(String, String)> {
        let mut out: Vec<(String, String)> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.matched@.len(),
                forall|of: Text, path: Text| #[trigger]
                    has_pair(out@, of, path) == exists|s: int| 0 <= s < n && #[trigger] section_lists(
                        parts.matched@[s].by@,
                        parts.matched@[s].by@.len() as int,
                        of,
                        path,
                    ),
                pairs_apart(out@),
            decreases parts.matched@.len() - n,
        ))]
        while n < parts.matched.len() {
            let by = &parts.matched[n].by;
            proof_decl! { let ghost before = out@; }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n < parts.matched@.len(),
                    *by == parts.matched@[n as int].by,
                    i <= by@.len(),
                    forall|of: Text, path: Text| #[trigger]
                        has_pair(out@, of, path) == (has_pair(before, of, path) || section_lists(
                            by@,
                            i as int,
                            of,
                            path,
                        )),
                    pairs_apart(out@),
                decreases by@.len() - i,
            ))]
            while i < by.len() {
                proof_decl! { let ghost had = out@; }
                if let Kind::Field(field) = &by[i].is {
                    put_pair(&mut out, field.of.clone(), written_of(field));
                }
                proof! {
                    assert forall|of: Text, path: Text|
                        #[trigger] section_lists(by@, i + 1, of, path) == (section_lists(by@, i as int, of, path)
                            || (by@[i as int].is matches Kind::Field(field) && field.of@ == of
                            && written_of_path(field) == path)) by {
                        if section_lists(by@, i + 1, of, path) {
                            let k = choose|k: int| 0 <= k < i + 1 && #[trigger] is_listed(by@[k], of, path);
                            if k < i {
                                assert(is_listed(by@[k], of, path));
                            }
                        }
                        if section_lists(by@, i as int, of, path) {
                            let k = choose|k: int| 0 <= k < i && #[trigger] is_listed(by@[k], of, path);
                            assert(is_listed(by@[k], of, path));
                        }
                        if is_listed(by@[i as int], of, path) {
                            assert(section_lists(by@, i + 1, of, path));
                        }
                    }
                }
                i += 1;
            }
            proof! {
                assert forall|of: Text, path: Text| #[trigger]
                    has_pair(out@, of, path) == exists|s: int| 0 <= s < n + 1 && #[trigger] section_lists(
                        parts.matched@[s].by@,
                        parts.matched@[s].by@.len() as int,
                        of,
                        path,
                    ) by {
                    if section_lists(by@, by@.len() as int, of, path) {
                        assert(section_lists(
                            parts.matched@[n as int].by@,
                            parts.matched@[n as int].by@.len() as int,
                            of,
                            path,
                        ));
                    }
                    if has_pair(before, of, path) {
                        let s = choose|s: int| 0 <= s < n && #[trigger] section_lists(
                            parts.matched@[s].by@,
                            parts.matched@[s].by@.len() as int,
                            of,
                            path,
                        );
                        assert(0 <= s < n + 1);
                    }
                }
            }
            n += 1;
        }
        out
    }
}

/// Puts a pair before the first that is after it, where it is not there.
#[verus_spec(
    ensures
        forall|a: Text, b: Text| #[trigger]
            has_pair(final(out)@, a, b) == (has_pair(old(out)@, a, b) || (a == of@ && b == path@)),
        pairs_apart(old(out)@) ==> pairs_apart(final(out)@),
)]
fn put_pair(out: &mut Vec<(String, String)>, of: String, path: String) {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= out@.len(),
            out@ == old(out)@,
            forall|k: int| 0 <= k < n ==> !((#[trigger] out@[k]).0@ == of@ && out@[k].1@ == path@),
        decreases out@.len() - n,
    ))]
    while n < out.len() {
        if out[n].0.as_str() == of.as_str() && out[n].1.as_str() == path.as_str() {
            proof! {
                assert(has_pair(out@, of@, path@));
            }
            return;
        }
        n += 1;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= out@.len(),
            out@ == old(out)@,
        decreases out@.len() - at,
    ))]
    while at < out.len() && is_before(&out[at], of.as_str(), path.as_str()) {
        at += 1;
    }
    proof_decl! { let ghost (had, added) = (out@, (of, path)); }
    out.insert(at, (of, path));
    proof! {
        assert(out@ =~= had.insert(at as int, added));
        assert forall|a: Text, b: Text| #[trigger]
            has_pair(out@, a, b) == (has_pair(had, a, b) || (a == added.0@ && b == added.1@)) by {
            assert(out@[at as int] == added);
            if has_pair(had, a, b) {
                let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k]).0@ == a && had[k].1@ == b;
                let to = if k < at { k } else { k + 1 };
                assert(out@[to] == had[k]);
            }
            if has_pair(out@, a, b) && !(a == added.0@ && b == added.1@) {
                let k = choose|k: int| 0 <= k < out@.len() && (#[trigger] out@[k]).0@ == a && out@[k].1@ == b;
                let from = if k < at { k } else { k - 1 };
                assert(had[from] == out@[k]);
            }
        }
        if pairs_apart(had) {
            assert forall|x: int, y: int| 0 <= x < y < out@.len() implies !((#[trigger] out@[x]).0@ == (#[trigger] out@[y]).0@ && out@[x].1@ == out@[y].1@) by {
                let from = |k: int| if k < at { k } else { k - 1 };
                if x != at {
                    assert(out@[x] == had[from(x)]);
                }
                if y != at {
                    assert(out@[y] == had[from(y)]);
                }
            }
        }
    }
}

/// Whether a pair is before another, by the first of each, then the second.
// unproved(no-promise): the order of the keys of `match` is that of their columns, and any would do
#[verus_spec]
fn is_before(pair: &(String, String), of: &str, path: &str) -> bool {
    match pair.0.as_str().cmp(of) {
        Ordering::Less => true,
        Ordering::Greater => false,
        Ordering::Equal => matches!(pair.1.as_str().cmp(path), Ordering::Less),
    }
}

verus! {

/// Whether a list has a pair of texts.
pub(super) open spec fn has_pair(pairs: Seq<(String, String)>, of: Text, path: Text) -> bool {
    exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).0@ == of && pairs[k].1@ == path
}

/// Whether no pair is there twice.
pub(super) open spec fn pairs_apart(pairs: Seq<(String, String)>) -> bool {
    forall|x: int, y: int|
        0 <= x < y < pairs.len() ==> !((#[trigger] pairs[x]).0@ == (#[trigger] pairs[y]).0@
            && pairs[x].1@ == pairs[y].1@)
}

/// Whether a thing of `match` is the field of an event variable that is written so.
pub(super) open spec fn is_listed(part: Part, of: Text, path: Text) -> bool {
    part.is matches Kind::Field(field) && field.of@ == of && written_of_path(field) == path
}

/// The same of one of the first things of a section.
pub(super) open spec fn section_lists(by: Seq<Part>, n: int, of: Text, path: Text) -> bool {
    exists|k: int| 0 <= k < n && #[trigger] is_listed(by[k], of, path)
}

/// The same of some section of `match`.
pub(super) open spec fn match_lists(query: Query, of: Text, path: Text) -> bool {
    exists|s: int|
        0 <= s < query.matched@.len() && #[trigger] section_lists(
            query.matched@[s].by@,
            query.matched@[s].by@.len() as int,
            of,
            path,
        )
}

} // verus!
/// Whether another of some fields has the path of this one.
#[verus_spec(
    requires
        at < fields@.len(),
)]
fn is_shared(fields: &[(String, String)], at: usize) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= fields@.len(),
            at < fields@.len(),
        decreases fields@.len() - n,
    ))]
    while n < fields.len() {
        if n != at && fields[n].1.as_str() == fields[at].1.as_str() {
            return true;
        }
        n += 1;
    }
    false
}

verus! {

/// Whether the column of a field is its path, or its variable and its path.
pub(super) open spec fn has_column_of(one: Matched) -> bool {
    one.column@ == one.path@ || one.column@ == one.of@ + "."@ + one.path@
}

} // verus!

/// Whether one of some names is this one.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < names@.len() && (#[trigger] names@[i]).0@ == name@,
)]
fn is_named(names: &[(String, Option<&Part>)], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k]).0@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].0.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The column of the groups that has the value of a field, where `match`
    /// groups by it.
    #[verus_spec(r =>
        ensures
            match r {
                Some(column) => exists|i: int|
                    0 <= i < self.matched@.len() && (#[trigger] self.matched@[i]).of@ == path.of@
                        && self.matched@[i].path@ == written_of_path(*path)
                        && self.matched@[i].column@ == column@,
                None => forall|i: int|
                    0 <= i < self.matched@.len() ==> (#[trigger] self.matched@[i]).of@ != path.of@
                        || self.matched@[i].path@ != written_of_path(*path),
            },
    )]
    pub(super) fn grouped_by(&self, path: &Path) -> Option<&str> {
        let written = written_of(path);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.matched@.len(),
                written@ == written_of_path(*path),
                forall|k: int|
                    0 <= k < i ==> (#[trigger] self.matched@[k]).of@ != path.of@
                        || self.matched@[k].path@ != written_of_path(*path),
            decreases self.matched@.len() - i,
        ))]
        while i < self.matched.len() {
            let field = &self.matched[i];
            if field.of.as_str() == path.of.as_str() && field.path.as_str() == written.as_str() {
                return Some(field.column.as_str());
            }
            i += 1;
        }
        None
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The conditions of `events`, sorted into filters, keys and the rest.
    #[verus_spec(r =>
        ensures
            are_sorted(*old(self), *final(self), parts.events@, parts.condition@, r),
    )]
    pub(super) fn events<'p>(&mut self, parts: &'p Query) -> Events<'p> {
        let mut out = Events {
            filters: Vec::new(),
            bound: Vec::new(),
            pairs: Vec::new(),
            wheres: Vec::new(),
        };
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.inputs@.len(),
                *self == *old(self),
                out.filters@.len() == n,
                out.bound@.len() == n,
                forall|k: int| 0 <= k < n ==> (#[trigger] out.bound@[k])@.len() == 0,
                forall|k: int| 0 <= k < n ==> (#[trigger] out.filters@[k])@.len() == 0,
                out.pairs@.len() == 0,
                out.wheres@.len() == 0,
            decreases self.inputs@.len() - n,
        ))]
        while n < self.inputs.len() {
            out.filters.push(Vec::new());
            out.bound.push(Vec::new());
            n += 1;
        }
        let mut conjuncts: Vec<&'p Part> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.events@.len(),
                only_told(*old(self), *self),
                pointed(conjuncts@) == all_conjuncts(parts.events@, n as int),
            decreases parts.events@.len() - n,
        ))]
        while n < parts.events.len() {
            let statement = &parts.events[n];
            match &statement.says {
                Says::Cross(_) => {
                    self.session.stage(statement.at);
                    self.session.leave_out(
                        statement.at,
                        "a join with no keys is made of the inputs this names",
                    );
                }
                // The whole query is a box: `Lowering::refused`.
                Says::Outer(_) => self.session.stage(statement.at),
                // The lines of a section are one `and`, so an `and` written on
                // one of them is a part of the same chain.
                Says::Part(expr) => add_conjuncts(expr, &mut conjuncts),
            }
            n += 1;
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= conjuncts@.len(),
                only_told(*old(self), *self),
            decreases conjuncts@.len() - n,
        ))]
        while n < conjuncts.len() {
            self.tell(conjuncts[n], 0);
            n += 1;
        }
        proof_decl! { let ghost (from, none) = (*self, out); }
        let used = self.definitions(parts, &conjuncts, &mut out);
        proof_decl! { let ghost (mid, had) = (*self, out); }
        proof! {
            assert forall|c: int, name: Text, input: usize| 0 <= c < conjuncts@.len() && #[trigger] gives_field(
                *old(self), *conjuncts@[c], name, input) implies used@[c] by {
                assert(gives_field(from, *conjuncts@[c], name, input));
            }
            assert(used_told(*old(self), conjuncts@, used@));
        }
        self.sort_lines(&conjuncts, &used, &mut out);
        proof! {
            assert(defined_from(*old(self), from, mid, conjuncts@, parts.condition@, none, had));
            assert(sorted_from(*old(self), mid, *self, parts.events@, parts.condition@, conjuncts@, used@, had, out));
        }
        out
    }
}

verus! {

/// The lines that a part is: those of an `and`, or the part.
pub(super) open spec fn conjuncts(part: Part) -> Seq<Part> {
    match part.is {
        Kind::And(of) => of@,
        _ => seq![part],
    }
}

/// The lines of the first `n` statements of `events`, an `and` as its parts.
pub(super) open spec fn all_conjuncts(events: Seq<Line>, n: int) -> Seq<Part>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        all_conjuncts(events, n - 1) + match events[n - 1].says {
            Says::Part(part) => conjuncts(part),
            _ => Seq::empty(),
        }
    }
}

/// Whether some lines are those of `events`, the ones `used` are its definitions
/// ([`used_told`]), and the others were sorted into what `r` has more than `had`. `said` are the
/// lines of `condition`.
pub(super) open spec fn sorted_from(
    l: Lowering,
    mid: Lowering,
    is: Lowering,
    events: Seq<Line>,
    said: Seq<Line>,
    lines: Seq<&Part>,
    used: Seq<bool>,
    had: Events,
    r: Events,
) -> bool {
    &&& pointed(lines) == all_conjuncts(events, events.len() as int)
    &&& used_told(l, lines, used)
    &&& exists|from: Lowering, none: Events| #[trigger]
        defined_from(l, from, mid, lines, said, none, had)
    &&& is_sorted(mid, is, lines, used, had, r)
}

/// Whether nothing is there but the lists of each input.
pub(super) open spec fn is_bare(l: Lowering, none: Events) -> bool {
    &&& none.filters@.len() == l.inputs@.len() && none.bound@.len() == l.inputs@.len()
    &&& forall|k: int| 0 <= k < none.filters@.len() ==> (#[trigger] none.filters@[k])@.len() == 0
    &&& forall|k: int| 0 <= k < none.bound@.len() ==> (#[trigger] none.bound@[k])@.len() == 0
    &&& none.pairs@.len() == 0 && none.wheres@.len() == 0
}

/// Whether `had` is what `Lowering::definitions` has made of the lines, in the lowering `l` with
/// nothing more than what its session was told, and with nothing there before.
pub(super) open spec fn defined_from(
    l: Lowering,
    from: Lowering,
    mid: Lowering,
    lines: Seq<&Part>,
    said: Seq<Line>,
    none: Events,
    had: Events,
) -> bool {
    &&& only_told(l, from)
    &&& is_bare(l, none)
    &&& definitions_told(from, mid, lines, said, none, had)
}

/// Whether `r` is the lines of `events`, sorted.
pub(super) open spec fn are_sorted(
    l: Lowering,
    is: Lowering,
    events: Seq<Line>,
    said: Seq<Line>,
    r: Events,
) -> bool {
    exists|mid: Lowering, lines: Seq<&Part>, used: Seq<bool>, had: Events| #[trigger]
        sorted_from(l, mid, is, events, said, lines, used, had, r)
}

} // verus!

/// Adds the lines that a part is.
#[verus_spec(
    ensures
        pointed(final(out)@) == pointed(old(out)@) + conjuncts(*part),
)]
fn add_conjuncts<'p>(part: &'p Part, out: &mut Vec<&'p Part>) {
    proof! { broadcast use lemma_pointed_push; }
    proof_decl! { let ghost was = pointed(out@); }
    if let Kind::And(of) = &part.is {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                pointed(out@) =~= was + of@.take(n as int),
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            proof_decl! { let ghost before = out@; }
            out.push(&of[n]);
            proof! { lemma_pointed_push(before, &of@[n as int]); }
            proof! { assert(of@.take(n + 1) =~= of@.take(n as int).push(of@[n as int])); }
            n += 1;
        }
        proof! { assert(of@.take(n as int) =~= of@); }
    } else {
        out.push(part);
        proof! { assert(pointed(out@) =~= was + seq![*part]); }
    }
}

verus! {

/// A name with what is said of it, as texts.
pub(super) open spec fn viewed(r: Option<(String, bool)>) -> Option<(Text, bool)> {
    match r {
        Some(r) => Some((r.0@, r.1)),
        None => None,
    }
}

/// A name as a text.
pub(super) open spec fn name_viewed(r: Option<String>) -> Option<Text> {
    match r {
        Some(name) => Some(name@),
        None => None,
    }
}

/// The name of `#e`.
pub(super) open spec fn count_name(part: Part) -> Option<Text> {
    match part.is {
        Kind::Count(name) => Some(name@),
        _ => None,
    }
}

/// The number of a literal.
pub(super) open spec fn int_of(part: Part) -> Option<i64> {
    match part.is {
        Kind::Int(n) => Some(n),
        _ => None,
    }
}

/// Whether `0 <sign> n` holds.
pub(super) open spec fn holds_of_zero(sign: Sign, n: i64) -> bool {
    match sign {
        Sign::Eq => n == 0,
        Sign::Ne => n != 0,
        Sign::Lt => 0 < n,
        Sign::Le => 0 <= n,
        Sign::Gt => 0 > n,
        Sign::Ge => 0 >= n,
    }
}

/// What [`compared_to_none`] gives where `f` names a side: the number on the left first.
pub(super) open spec fn compared(
    f: spec_fn(Part) -> Option<Text>,
    left: Part,
    sign: Sign,
    right: Part,
) -> Option<(Text, bool)> {
    match (f(left), int_of(right)) {
        (Some(name), Some(n)) => Some((name, holds_of_zero(sign, n))),
        _ => match (f(right), int_of(left)) {
            (Some(name), Some(n)) => Some((name, holds_of_zero(swapped(sign), n))),
            _ => None,
        },
    }
}

/// What [`part_of`] gives.
pub(super) open spec fn of_part(part: Part) -> Option<(Text, bool)> {
    match part.is {
        Kind::Variable(name) | Kind::Count(name) => Some((name@, false)),
        Kind::Compare(left, sign, right, _) => compared(
            |e: Part| count_name(e),
            *left,
            sign,
            *right,
        ),
        _ => None,
    }
}

/// Whether a part is `$e`, `#e`, or a comparison of which a literal is no negative number and
/// that is not `#e < 0` (nor `0 > #e`), which never holds.
pub(super) open spec fn plain_leaf(part: Part) -> bool {
    match part.is {
        Kind::Variable(_) | Kind::Count(_) => true,
        Kind::Compare(left, sign, right, _) => {
            &&& int_of(*left) matches Some(n) ==> n >= 0 && (n == 0 ==> sign != Sign::Gt)
            &&& int_of(*right) matches Some(n) ==> n >= 0 && (n == 0 ==> sign != Sign::Lt)
        },
        _ => false,
    }
}

/// A plain leaf forces a variable, as the meaning says it (`conditions::forces`), just where
/// [`part_of`] gives a name that stands for the variable and says that the part does not hold
/// without an event; it holds without one (`conditions::holds_without`), as `not` of it asks,
/// just where `part_of` says that it does.
pub(super) proof fn lemma_leaf_forces(query: Query, part: Part, var: Text)
    requires
        plain_leaf(part),
    ensures
        forces(query, part, var) <==> (of_part(part) matches Some((name, of_none)) && !of_none
            && stands_for(query, name, var)),
        holds_without(query, part, var) <==> (of_part(part) matches Some((name, of_none)) && of_none
            && stands_for(query, name, var)),
{
}

} // verus!

verus! {

/// Whether a query has no line that reads or says what to read.
pub(super) open spec fn says_nothing(query: Query) -> bool {
    &&& query.events@.len() == 0 && query.matched@.len() == 0 && query.outcome@.len() == 0
    &&& query.condition@.len() == 0 && query.dedup@.len() == 0 && query.limit@.len() == 0
    &&& !query.limit_unsaid && query.select@.len() == 0
}

/// The data source that the first step of a path names.
pub(super) open spec fn source_named(first: Option<Raw>) -> Option<Root0> {
    match first {
        Some(Raw::Name(name)) => if name@ == "graph"@ {
            Some(Root0::Graph)
        } else if name@ == "detection"@ {
            Some(Root0::Detection)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether `rest` is a name without the `%` signs before it.
pub(super) open spec fn without_signs(name: Text, rest: Text) -> bool {
    exists|n: int|
        0 <= n <= name.len() && rest == #[trigger] name.skip(n) && (forall|k: int|
            0 <= k < n ==> name[k] == '%') && (rest.len() > 0 ==> rest[0] != '%')
}

/// Whether some line of `match` says a window.
pub(super) open spec fn says_a_window(query: Query) -> bool {
    exists|i: int| 0 <= i < query.matched@.len() && (#[trigger] query.matched@[i]).window is Some
}

} // verus!
