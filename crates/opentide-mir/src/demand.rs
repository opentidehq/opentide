//! Which columns of a row a part of a module asks for, and which a node asks
//! of each of its inputs when some are asked of it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::{self as wants, Columns, asks_itself, asks_whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::joins_near::right_goes_on;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::{self as formal_need, plan_need};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes_near::{set_names, untagged};
#[cfg(verus_keep_ghost)]
use opentide_semantics::owned::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Parts, some_terms};
use opentide_semantics::words::JoinKind;

use crate::asked::{Asked, append};
#[cfg(verus_keep_ghost)]
use crate::asked::{asked_of, lemma_names, lists};
use crate::going::copied;
use crate::indexed::once;
use crate::module::*;
use crate::part::{Own, Part, parts};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::tall::{lemma_tall, tall};
#[cfg(verus_keep_ghost)]
use crate::view::*;

verus! {

/// The name of a side, to the definition.
pub open spec fn side_of(side: Option<&str>) -> Option<Seq<char>> {
    match side {
        Some(name) => Some(name@),
        None => None,
    }
}

} // verus!

/// Whether a box is given the whole row.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < arguments_of(*args).len() && #[trigger] arguments_of(*args)[i] is Row,
)]
fn takes_row(args: &Vec<Argument>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|k: int| 0 <= k < i ==> !(#[trigger] arguments_of(*args)[k] is Row),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if let Argument::Row = &args[i] {
            proof! { assert(arguments_of(*args)[i as int] is Row); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a field is one of a side, or of the row where there is none.
#[verus_spec(r =>
    ensures
        r == (side_of(side) == match *own {
            Some(own) => Some(own@),
            None => None,
        }),
)]
fn is_of(own: &Option<String>, side: Option<&str>) -> bool {
    match (own, side) {
        (Some(own), Some(side)) => own.as_str() == side,
        (None, None) => true,
        _ => false,
    }
}

verus! {

/// What a term that names no column asks by itself: the whole row, or nothing.
proof fn lemma_itself(of: formal::Part, side: Option<Seq<char>>)
    ensures
        match of {
            formal::Part::Term(
                means::Term::Field(name, own)
                | means::Term::Held(name, own),
            ) => itself_asks(of, side) == if own == side {
                wants::stems(name)
            } else {
                Columns::none()
            },
            _ => itself_asks(of, side) == (Columns {
                whole: asks_whole(of, side),
                ..Columns::none()
            }),
        },
{
    match of {
        formal::Part::Term(means::Term::Field(name, own) | means::Term::Held(name, own)) => {
            assert(itself_asks(of, side).names =~= if own == side {
                wants::stems(name)
            } else {
                Columns::none()
            }.names);
        },
        _ => {
            assert(itself_asks(of, side).names =~= Columns::none().names);
        },
    }
}

} // verus!

/// No column by name; and the whole row, or nothing.
#[verus_spec(r =>
    ensures
        !r.but,
        asked_of(r) == (Columns { whole, ..Columns::none() }),
)]
fn only_whole(whole: bool) -> Asked {
    let mut r = Asked::none();
    r.whole = whole;
    proof! { assert(asked_of(r).names =~= Columns::none().names); }
    r
}

/// What a term asks by itself, apart from what those in it do.
#[verus_spec(r =>
    ensures
        !r.but,
        asked_of(r) == itself_asks(formal::Part::Term(term_of(*of)), side_of(side)),
)]
fn itself(of: &Term, side: Option<&str>) -> Asked {
    proof! { lemma_itself(formal::Part::Term(term_of(*of)), side_of(side)); }
    match of {
        Term::Field(name, own) | Term::Held(name, own) => {
            if is_of(own, side) {
                Asked::stems(name)
            } else {
                Asked::none()
            }
        }
        Term::Row | Term::Columns => only_whole(side.is_none()),
        Term::Opaque(call) => {
            let row = takes_row(&call.args);
            let r = only_whole(side.is_none() && row);
            proof! {
                assert(opaque_of(*call).args == arguments_of(call.args));
                assert(asked_of(r).whole == asks_whole(formal::Part::Term(term_of(*of)), side_of(side)));
            }
            r
        }
        Term::Scalar(..) => {
            let r = only_whole(side.is_some());
            proof! { assert(asked_of(r).whole == asks_whole(formal::Part::Term(term_of(*of)), side_of(side))); }
            r
        }
        _ => {
            proof! { assert(!asks_whole(formal::Part::Term(term_of(*of)), side_of(side))); }
            Asked::none()
        }
    }
}

/// Adds some columns to some others, and keeps a name as often as it is added:
/// a look through the list for each would take longer the longer it grows.
#[verus_spec(
    requires
        !old(all).but,
        !one.but,
    ensures
        !final(all).but,
        asked_of(*final(all)) == asked_of(*old(all)).and(asked_of(*one)),
)]
fn gather(all: &mut Asked, one: &Asked) {
    append(&mut all.names, &one.names);
    all.whole = all.whole || one.whole;
    proof! { assert(asked_of(*all).names =~= asked_of(*old(all)).and(asked_of(*one)).names); }
}

/// Adds what a term or a predicate asks of a row, or of a side.
#[verus_spec(
    requires
        !old(all).but,
    ensures
        !final(all).but,
        asked_of(*final(all)) == asked_of(*old(all)).and(wants::asks(part_of(of), side_of(side))),
    decreases tall(part_of(of)),
)]
fn add_asks(of: Part<'_>, side: Option<&str>, all: &mut Asked) {
    proof_decl! {
        let ghost was = asked_of(*all);
        let ghost first = itself_asks(part_of(of), side_of(side));
        let ghost those = formal::parts(part_of(of));
    }
    proof! {
        lemma_tall(part_of(of));
        lemma_itself(part_of(of), side_of(side));
        lemma_asks_is(part_of(of), side_of(side));
        assert(own_of(those.take(0), side_of(side)).names =~= Columns::none().names);
    }
    if let Part::Term(term) = of {
        let one = itself(term, side);
        gather(all, &one);
    }
    proof! {
        assert(asked_of(*all).names =~= was.and(first).and(own_of(those.take(0), side_of(side))).names);
    }
    let own = parts(of);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            owns(own@) == those,
            forall|j: int| 0 <= j < those.len() ==> tall(#[trigger] those[j].0) < tall(part_of(of)),
            !all.but,
            asked_of(*all) == was.and(first).and(own_of(those.take(i as int), side_of(side))),
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        proof! {
            assert(those[i as int] == owns(own@)[i as int]);
            assert(those.take(i + 1) =~= those.take(i as int).push(those[i as int]));
            lemma_own_push(those.take(i as int), those[i as int], side_of(side));
        }
        match own[i].part {
            Part::Plan(_) => {}
            part => add_asks(part, side, all),
        }
        i += 1;
        proof! {
            assert(asked_of(*all).names =~= was.and(first).and(own_of(those.take(i as int), side_of(side))).names);
        }
    }
    proof! {
        assert(those.take(i as int) =~= those);
        assert(asked_of(*all).names =~= was.and(wants::asks(part_of(of), side_of(side))).names);
    }
}

/// Takes the repeats out of some columns.
#[verus_spec(r =>
    ensures
        asked_of(r) == asked_of(all),
)]
fn without_repeats(all: Asked) -> Asked {
    let r = Asked {
        but: all.but,
        names: once(&all.names),
        whole: all.whole,
    };
    proof! { assert(asked_of(r).names =~= asked_of(all).names); }
    r
}

/// What some parts ask of a row, or of a side; a plan among them asks for
/// nothing.
#[verus_spec(r =>
    ensures
        asked_of(r) == own_of(owns(own@), side_of(side)),
)]
pub(crate) fn asks_of(own: &Vec<Own<'_>>, side: Option<&str>) -> Asked {
    let mut all = Asked::none();
    proof_decl! { let ghost those = owns(own@); }
    proof! { assert(asked_of(all).names =~= own_of(those.take(0), side_of(side)).names); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            owns(own@) == those,
            !all.but,
            asked_of(all) == own_of(those.take(i as int), side_of(side)),
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        proof! {
            assert(those[i as int] == owns(own@)[i as int]);
            assert(those.take(i + 1) =~= those.take(i as int).push(those[i as int]));
            lemma_own_push(those.take(i as int), those[i as int], side_of(side));
        }
        match own[i].part {
            Part::Plan(_) => {}
            part => add_asks(part, side, &mut all),
        }
        i += 1;
        proof! { assert(asked_of(all).names =~= own_of(those.take(i as int), side_of(side)).names); }
    }
    proof! { assert(those.take(i as int) =~= those); }
    without_repeats(all)
}

/// Whether an order may be any.
#[verus_spec(r =>
    ensures
        r == may_be_any(ordering_of(*order)),
)]
pub(crate) fn any_order(order: &Choice<Vec<OrderKey>>) -> bool {
    match order {
        Choice::Open(open) => open.candidates.is_none(),
        Choice::Set(_) => false,
    }
}

/// Whether that of one of some aggregates may.
#[verus_spec(r =>
    ensures
        r == some_agg_any(aggregates_of(*aggs)),
)]
fn some_any(aggs: &Vec<Aggregate>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            forall|k: int| 0 <= k < i ==> !agg_may_be_any(#[trigger] aggregates_of(*aggs)[k]),
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        proof! { assert(aggregates_of(*aggs)[i as int] == aggregate_of(aggs@[i as int])); }
        if let Some(order) = &aggs[i].order {
            if any_order(order) {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// The whole row, or nothing.
#[verus_spec(r =>
    ensures
        asked_of(r) == whole_if(it_is),
)]
pub(crate) fn all_if(it_is: bool) -> Asked {
    if it_is { Asked::all() } else { Asked::none() }
}

/// What a node reads of each row of its input.
#[verus_spec(r =>
    ensures
        asked_of(r) == own_asks(plan_of(*of)),
)]
fn itself_reads(of: &Plan) -> Asked {
    let any = match of {
        Plan::Group { aggs, .. } => some_any(aggs),
        Plan::Window { order, aggs, .. } => any_order(order) || some_any(aggs),
        Plan::Keep { order, .. } => any_order(order),
        _ => false,
    };
    asks_of(&parts(Part::Plan(of)), None).and(&all_if(any))
}

/// What a join reads of each row of a side.
#[verus_spec(r =>
    ensures
        asked_of(r) == own_on_side(
            ends_of(*on),
            match *condition {
                Some(p) => Some(predicate_of(p)),
                None => None,
            },
            first,
        ),
)]
fn reads_of_side(on: &Vec<(Term, Term)>, condition: &Option<Predicate>, first: bool) -> Asked {
    let mut all = Asked::none();
    proof_decl! { let ghost those: Parts = some_terms(terms_on(ends_of(*on), first)); }
    proof! { assert(asked_of(all).names =~= own_of(those.take(0), None).names); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= on@.len(),
            those == some_terms(terms_on(ends_of(*on), first)),
            those.len() == on@.len(),
            !all.but,
            asked_of(all) == own_of(those.take(i as int), None),
        decreases on@.len() - i,
    ))]
    while i < on.len() {
        let term = if first { &on[i].0 } else { &on[i].1 };
        proof! {
            assert(those[i as int].0 == part_of(Part::Term(term)));
            assert(those.take(i + 1) =~= those.take(i as int).push(those[i as int]));
            lemma_own_push(those.take(i as int), those[i as int], None);
        }
        add_asks(Part::Term(term), None, &mut all);
        i += 1;
        proof! { assert(asked_of(all).names =~= own_of(those.take(i as int), None).names); }
    }
    proof! { assert(those.take(i as int) =~= those); }
    proof_decl! { let ghost on_terms = asked_of(all); }
    if let Some(p) = condition {
        add_asks(
            Part::Predicate(p),
            Some(if first { "left" } else { "right" }),
            &mut all,
        );
    }
    proof! {
        assert(on_terms.and(Columns::none()).names =~= on_terms.names);
    }
    without_repeats(all)
}

/// The names that some columns are set by.
#[verus_spec(r =>
    ensures
        forall|c: Seq<char>| #[trigger] lists(r@, c) == set_names(columns_of(*set)).contains(c),
)]
fn names_set(set: &Vec<(String, Term)>) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == set@[k].0@,
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        all.push(set[i].0.clone());
        i += 1;
    }
    proof! {
        let of = columns_of(*set);
        assert forall|c: Seq<char>| #[trigger] lists(all@, c) == set_names(of).contains(c) by {
            if lists(all@, c) {
                let k = choose|k: int| 0 <= k < all@.len() && (#[trigger] all@[k])@ == c;
                assert(of[k].0 == c);
            }
            if set_names(of).contains(c) {
                let k = choose|k: int| 0 <= k < of.len() && (#[trigger] of[k]).0 == c;
                assert(all@[k]@ == c);
            }
        }
    }
    all
}

/// The names of some aggregates.
#[verus_spec(r =>
    ensures
        forall|c: Seq<char>| #[trigger] lists(r@, c) == names_of_aggs(aggregates_of(*aggs)).contains(c),
)]
fn names_made(aggs: &Vec<Aggregate>) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == aggs@[k].name@,
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        all.push(aggs[i].name.clone());
        i += 1;
    }
    proof! {
        let of = aggregates_of(*aggs);
        assert forall|k: int| 0 <= k < of.len() implies (#[trigger] of[k]).name == aggs@[k].name@ by {
            assert(of[k] == aggregate_of(aggs@[k]));
        }
        assert forall|c: Seq<char>| #[trigger] lists(all@, c) == names_of_aggs(of).contains(c) by {
            if lists(all@, c) {
                let k = choose|k: int| 0 <= k < all@.len() && (#[trigger] all@[k])@ == c;
                assert(of[k].name == c);
            }
            if names_of_aggs(of).contains(c) {
                let k = choose|k: int| 0 <= k < of.len() && (#[trigger] of[k]).name == c;
                assert(all@[k]@ == c);
            }
        }
    }
    all
}

/// The same columns.
#[verus_spec(r =>
    ensures
        asked_of(r) == asked_of(*of),
)]
pub(crate) fn same(of: &Asked) -> Asked {
    let r = Asked {
        but: of.but,
        names: copied(&of.names),
        whole: of.whole,
    };
    proof! {
        assert forall|c: Seq<char>| #[trigger] lists(r.names@, c) == lists(of.names@, c) by {
            lemma_names(r.names);
            lemma_names(of.names);
            assert(names_of(r.names).contains(c) == names_of(of.names).contains(c));
        }
        assert(asked_of(r).names =~= asked_of(*of).names);
    }
    r
}

/// Some columns but those with some names, which a set has too.
#[verus_spec(r =>
    with Ghost(set): Ghost<ISet<Seq<char>>>
    requires
        forall|c: Seq<char>| #[trigger] lists(names@, c) == set.contains(c),
    ensures
        asked_of(r) == asked_of(*columns).but(set),
)]
fn without(columns: &Asked, names: &Vec<String>) -> Asked {
    proof! { assert(ISet::new(|c: Seq<char>| lists(names@, c)) =~= set); }
    columns.but(names)
}

/// Some columns but one or two.
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
#[verus_spec(r =>
    ensures
        asked_of(r) == asked_of(*columns).but(iset![a@, b@]),
)]
fn without_two(columns: &Asked, a: &str, b: &str) -> Asked {
    let mut two: Vec<String> = Vec::new();
    two.push(a.to_owned());
    two.push(b.to_owned());
    proof_decl! { let ghost set = iset![a@, b@]; }
    proof! {
        assert(two@[0]@ == a@ && two@[1]@ == b@);
        assert forall|c: Seq<char>| #[trigger] lists(two@, c) == set.contains(c) by {}
    }
    proof_with! { Ghost(set) }
    without(columns, &two)
}

/// Some columns but those that some terms set.
#[verus_spec(r =>
    ensures
        asked_of(r) == asked_of(*columns).but(set_names(columns_of(*set))),
)]
fn without_set(columns: &Asked, set: &Vec<(String, Term)>) -> Asked {
    let names = names_set(set);
    proof_with! { Ghost(set_names(columns_of(*set))) }
    without(columns, &names)
}

/// Some columns but those that some aggregates make.
#[verus_spec(r =>
    ensures
        asked_of(r) == asked_of(*columns).but(names_of_aggs(aggregates_of(*aggs))),
)]
fn without_made(columns: &Asked, aggs: &Vec<Aggregate>) -> Asked {
    let names = names_made(aggs);
    proof_with! { Ghost(names_of_aggs(aggregates_of(*aggs))) }
    without(columns, &names)
}

/// What a join asks of its second input for the columns that go on.
#[verus_spec(r =>
    requires
        apart(named(renames_of(*names))),
    ensures
        asked_of(r) == right_goes_on(kind, named(renames_of(*names)), asked_of(*columns)),
)]
fn goes_on(kind: JoinKind, names: &Vec<(String, String)>, columns: &Asked) -> Asked {
    match kind {
        JoinKind::Semi | JoinKind::Anti => Asked::none(),
        _ => columns.before(names),
    }
}

/// What a plan node asks of its part with a number, when it is asked for some
/// columns.
#[verus_spec(r =>
    requires
        plan_of(*of) matches means::Plan::Join { names, .. } ==> apart(names),
    ensures
        asked_of(r) == plan_need(plan_of(*of), i as int, asked_of(*columns)),
)]
fn of_plan(of: &Plan, i: usize, columns: &Asked) -> Asked {
    proof! { assert(of matches Plan::Union { inputs, .. } ==> plans_of(*inputs).len() == inputs@.len()); }
    match of {
        Plan::Union { inputs, tag } if i < inputs.len() => match tag {
            Some(name) => {
                proof! { assert(iset![name@, name@] =~= iset![name@]); }
                without_two(columns, name, name)
            }
            None => same(columns),
        },
        Plan::Join { on, condition, .. } if i == 0 => {
            columns.and(&reads_of_side(on, condition, true))
        }
        Plan::Join {
            kind,
            on,
            condition,
            names,
            ..
        } if i == 1 => goes_on(*kind, names, columns).and(&reads_of_side(on, condition, false)),
        Plan::Apply { .. } if i == 1 => same(columns),
        _ if i > 0 => Asked::all(),
        Plan::Apply { .. } | Plan::Filter { .. } | Plan::Keep { .. } => {
            columns.and(&itself_reads(of))
        }
        Plan::Map {
            set, keep, drop, ..
        } => without_set(columns, set)
            .staying(keep, drop)
            .and(&itself_reads(of)),
        Plan::Hop { start, end, .. } => without_two(columns, start, end).and(&itself_reads(of)),
        Plan::Group { .. } => itself_reads(of),
        Plan::Window { aggs, .. } => without_made(columns, aggs).and(&itself_reads(of)),
        Plan::Write { .. } => same(columns),
        _ => Asked::all(),
    }
}

/// What a part asks of its own part with a number, when it is asked for some
/// columns.
#[verus_spec(r =>
    requires
        part_of(of) matches formal::Part::Plan(means::Plan::Join { names, .. }) ==> apart(names),
    ensures
        asked_of(r) == formal_need::need(part_of(of), i as int, asked_of(*columns)),
)]
pub(crate) fn need(of: Part<'_>, i: usize, columns: &Asked) -> Asked {
    match of {
        Part::Term(term) => match term {
            Term::Scalar(_, name, _) => Asked::stems(name),
            _ => Asked::all(),
        },
        Part::Plan(plan) => of_plan(plan, i, columns),
        _ => Asked::all(),
    }
}
