//! The three readings of what a module depends on (specs/mir.md, "Three
//! readings"): [`reads`], [`decides`] and [`lineage`].

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{is_named, is_read};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alerts_alike::{
    any_cap, each_column, guards, module_asks, module_asks_for, of_consumed, of_main, rule_parts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::Columns;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{alert_parts, deciding, holds_part, part_holds, well_formed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::owned::{own_of, whole_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, At, Way, at, part_at, some_terms};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sources::{Asks, has_column};
#[cfg(verus_keep_ghost)]
use opentide_semantics::traced::{
    self as sets, Source, Taken, as_sources, has_taken, is_outside, only, traced,
};
use opentide_semantics::words::Depends;

use crate::asked::Asked;
#[cfg(verus_keep_ghost)]
use crate::asked::{asked_of, lists};
#[cfg(verus_keep_ghost)]
use crate::check::named_once;
use crate::checked::Checked;
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::gathered::{
    alert_roots, alert_view, among, gathered, lemma_at, lemma_holds, plan_roots,
};
use crate::gathered::{of_parts, of_plans, roots_of_alert};
use crate::going::*;
use crate::heights::number_of;
use crate::lineage::*;
use crate::module::*;
use crate::part::{Own, Part, parts_deciding, parts_of_alert, parts_of_terms};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
use crate::settled::*;
#[cfg(verus_keep_ghost)]
use crate::steps::*;
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::Found;

verus! {

/// What some lists say is read, as the definition's set.
pub open spec fn sources_of(out: Seq<Read>) -> ISet<Source> {
    ISet::new(
        |s: Source|
            exists|k: int|
                0 <= k < out.len() && opentide_semantics::nodes::named(
                    names_of((#[trigger] out[k]).names),
                    s.source,
                ) && has_taken(asked_of(out[k].columns), s.taken),
    )
}

/// Whether one of some parts names a source.
#[verifier::opaque]
spec fn named_among(all: Seq<Vec<Found<'_>>>, source: Seq<char>) -> bool {
    exists|i: int, k: int|
        0 <= i < all.len() && 0 <= k < all[i]@.len() && is_named(
            part_of((#[trigger] all[i]@[k]).part),
            source,
        )
}

/// Whether one of those before a place does.
#[verifier::opaque]
spec fn named_before(all: Seq<Vec<Found<'_>>>, n: int, l: int, source: Seq<char>) -> bool {
    exists|i: int, k: int|
        0 <= i < all.len() && 0 <= k < all[i]@.len() && (i < n || i == n && k < l) && is_named(
            part_of((#[trigger] all[i]@[k]).part),
            source,
        )
}

/// None is before the first, and all are before the end.
proof fn lemma_named_ends(all: Seq<Vec<Found<'_>>>)
    ensures
        forall|source: Seq<char>| !#[trigger] named_before(all, 0, 0, source),
        forall|source: Seq<char>| #[trigger]
            named_before(all, all.len() as int, 0, source) == named_among(all, source),
{
    reveal(named_among);
    reveal(named_before);
}

/// The next.
proof fn lemma_named_next(all: Seq<Vec<Found<'_>>>, n: int, l: int)
    requires
        0 <= n < all.len(),
        0 <= l,
    ensures
        l < all[n]@.len() ==> forall|source: Seq<char>| #[trigger]
            named_before(all, n, l + 1, source) == (named_before(all, n, l, source) || is_named(
                part_of(all[n]@[l].part),
                source,
            )),
        l == all[n]@.len() ==> forall|source: Seq<char>| #[trigger]
            named_before(all, n + 1, 0, source) == named_before(all, n, l, source),
{
    reveal(named_before);
}

} // verus!

/// Lists each source that some parts name, with no column of it yet.
#[verus_spec(
    ensures
        forall|source: Seq<char>| #[trigger] speaks(final(out)@, source)
            == (speaks(old(out)@, source) || named_among(all@, source)),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] gives(final(out)@, source, column) == gives(old(out)@, source, column),
)]
fn list_all(all: &Vec<Vec<Found<'_>>>, out: &mut Vec<Read>) {
    let none = Asked::none();
    let mut i: usize = 0;
    proof! { lemma_named_ends(all@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            asked_of(none) == Columns::none(),
            forall|source: Seq<char>| #[trigger] speaks(out@, source)
                == (speaks(old(out)@, source) || named_before(all@, i as int, 0, source)),
            forall|source: Seq<char>, column: Option<Seq<char>>|
                #[trigger] gives(out@, source, column) == gives(old(out)@, source, column),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < all@.len(),
                k <= all@[i as int]@.len(),
                asked_of(none) == Columns::none(),
                forall|source: Seq<char>| #[trigger] speaks(out@, source)
                    == (speaks(old(out)@, source) || named_before(all@, i as int, k as int, source)),
                forall|source: Seq<char>, column: Option<Seq<char>>|
                    #[trigger] gives(out@, source, column) == gives(old(out)@, source, column),
            decreases all@[i as int]@.len() - k,
        ))]
        while k < all[i].len() {
            let part = all[i][k].part;
            if let Some(names) = sources_named(part) {
                give(out, names, &none);
            }
            proof! {
                lemma_named_next(all@, i as int, k as int);
                lemma_names_by(part_of(part));
            }
            k += 1;
        }
        proof! { lemma_named_next(all@, i as int, k as int); }
        i += 1;
    }
    proof! { lemma_named_ends(all@); }
}

verus! {

/// Who names a source, in both words.
proof fn lemma_names_by(of: formal::Part)
    ensures
        forall|source: Seq<char>| #[trigger]
            is_named(of, source) == (names_by(of) matches Some(names)
                && opentide_semantics::nodes::named(names, source)),
{
    reveal(names_by);
}

/// Whether some lists have every part of a module, of its plans and of its
/// alert level.
spec fn has_every(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
) -> bool {
    &&& m.plans == named(named_plans_of(plans))
    &&& opentide_semantics::formed::each_once(crate::rules::first_names(named_plans_of(plans)))
    &&& gathered(plan_roots(plans), all)
    &&& match m.alert {
        Some(rule) => gathered(alert_roots(alert_parts(rule)), above),
        None => above.len() == 0,
    }
}

/// A module reads the sources that its parts name.
proof fn lemma_is_read(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
)
    requires
        has_every(m, plans, all, above),
    ensures
        forall|source: Seq<char>| #[trigger]
            is_read(m, source) == (named_among(all, source) || named_among(above, source)),
{
    hide(is_named);
    reveal(named_among);
    assert forall|source: Seq<char>| #[trigger]
        is_read(m, source) == (named_among(all, source) || named_among(above, source)) by {
        if is_read(m, source) {
            let of = lemma_who(m, source);
            lemma_holds(m, plans, all, above, of);
            assert(among(all, of) || among(above, of));
        }
        if named_among(all, source) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < all[i]@.len() && is_named(
                    part_of((#[trigger] all[i]@[k]).part),
                    source,
                );
            let of = part_of(all[i]@[k].part);
            lemma_holds(m, plans, all, above, of);
            assert(among(all, of));
            lemma_reads_it(m, of, source);
        }
        if named_among(above, source) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < above.len() && 0 <= k < above[i]@.len() && is_named(
                    part_of((#[trigger] above[i]@[k]).part),
                    source,
                );
            let of = part_of(above[i]@[k].part);
            lemma_holds(m, plans, all, above, of);
            assert(among(above, of));
            lemma_reads_it(m, of, source);
        }
    }
}

/// The part that names a source it reads.
proof fn lemma_who(m: means::Module, source: Seq<char>) -> (of: formal::Part)
    requires
        is_read(m, source),
    ensures
        holds_part(m, of),
        is_named(of, source),
{
    hide(is_named);
    if exists|place: At|
        #![trigger at(m, place)]
        at(m, place) is Some && is_named(at(m, place)->0, source) {
        let place = choose|place: At|
            #![trigger at(m, place)]
            at(m, place) is Some && is_named(at(m, place)->0, source);
        assert(at(m, place) == Some(at(m, place)->0));
        at(m, place)->0
    } else {
        let of = alert_parts(m.alert->0);
        let (i, way) = choose|i: int, way: Way|
            #![trigger part_at(of[i].0, way)]
            0 <= i < of.len() && part_at(of[i].0, way) is Some && is_named(
                part_at(of[i].0, way)->0,
                source,
            );
        assert(part_at(of[i].0, way) == Some(part_at(of[i].0, way)->0));
        part_at(of[i].0, way)->0
    }
}

/// And that it does.
proof fn lemma_reads_it(m: means::Module, of: formal::Part, source: Seq<char>)
    requires
        holds_part(m, of),
        is_named(of, source),
    ensures
        is_read(m, source),
{
    hide(is_named);
    if exists|place: At| #[trigger] at(m, place) == Some(of) {
        let place = choose|place: At| #[trigger] at(m, place) == Some(of);
        assert(at(m, place)->0 == of);
    }
}

/// All is well with the plans of a well-formed module, and with its rule's
/// terms.
proof fn lemma_well(m: means::Module, plans: Vec<(String, Plan)>)
    requires
        well_formed(m),
        m.plans == named(named_plans_of(plans)),
        opentide_semantics::formed::each_once(crate::rules::first_names(named_plans_of(plans))),
    ensures
        are_its(m, plans),
        m.alert matches Some(rule) ==> forall|i: int|
            0 <= i < alert_parts(rule).len() ==> all_good(m, (#[trigger] alert_parts(rule)[i]).0),
{
    hide(is_named);
    hide(is_read);
    hide(holds_part);
    reveal(are_its);
    reveal(all_good);
    assert forall|of: formal::Part| #[trigger] holds_part(m, of) implies is_good(m, of) by {
        reveal(is_good);
        assert(part_holds(m, of));
        assert forall|source: Seq<char>| #[trigger] is_named(of, source) implies is_read(
            m,
            source,
        ) by {
            lemma_reads_it(m, of, source);
        }
    }
    assert forall|i: int| 0 <= i < plans@.len() implies all_good(
        m,
        #[trigger] plan_roots(plans)[i],
    ) by {
        assert forall|way: Way| #[trigger]
            part_at(plan_roots(plans)[i], way) is Some implies is_good(
            m,
            part_at(plan_roots(plans)[i], way)->0,
        ) by {
            lemma_at(m, plans, i, way);
            lemma_held(m, At { plan: plans@[i].0@, way });
        }
    }
    if let Some(rule) = m.alert {
        assert forall|i: int| 0 <= i < alert_parts(rule).len() implies all_good(
            m,
            (#[trigger] alert_parts(rule)[i]).0,
        ) by {
            assert forall|way: Way| #[trigger]
                part_at(alert_parts(rule)[i].0, way) is Some implies is_good(
                m,
                part_at(alert_parts(rule)[i].0, way)->0,
            ) by {
                lemma_held_above(m, rule, i, way);
            }
        }
    }
}

/// A module holds the part at a place.
proof fn lemma_held(m: means::Module, place: At)
    ensures
        at(m, place) is Some ==> holds_part(m, at(m, place)->0),
{
    if at(m, place) is Some {
        assert(at(m, place) == Some(at(m, place)->0));
    }
}

/// And that at a way in a term of its rule.
proof fn lemma_held_above(m: means::Module, rule: means::Alert, i: int, way: Way)
    requires
        m.alert == Some(rule),
        0 <= i < alert_parts(rule).len(),
    ensures
        part_at(alert_parts(rule)[i].0, way) is Some ==> holds_part(
            m,
            part_at(alert_parts(rule)[i].0, way)->0,
        ),
{
    if part_at(alert_parts(rule)[i].0, way) is Some {
        assert(part_at(alert_parts(rule)[i].0, way) == Some(
            part_at(alert_parts(rule)[i].0, way)->0,
        ));
    }
}

/// Whether one of some parts asks for a column of a source, with every column
/// of its rows asked of it.
#[verifier::opaque]
spec fn parts_ask(
    m: means::Module,
    of: formal::Parts,
    n: int,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    exists|i: int| 0 <= i < n && asks_it(m, (#[trigger] of[i]).0, Columns::all(), source, column)
}

/// Before the first none does; and with the next, that does too.
proof fn lemma_parts_ask(m: means::Module, of: formal::Parts, n: int)
    requires
        0 <= n,
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>|
            !#[trigger] parts_ask(m, of, 0, source, column),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            parts_ask(m, of, n + 1, source, column) == (parts_ask(m, of, n, source, column)
                || asks_it(m, of[n].0, Columns::all(), source, column)),
{
    reveal(parts_ask);
}

/// Whether the plan of one of some guardrails asks for a column of a source,
/// of which only the rows are counted.
#[verifier::opaque]
spec fn guards_ask(
    m: means::Module,
    of: Seq<(means::Choice<nat>, means::Choice<int>, Option<Seq<char>>)>,
    n: int,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    exists|i: int| 0 <= i < n && guard_asks(m, #[trigger] of[i], source, column)
}

/// Whether that of one does.
#[verifier::opaque]
spec fn guard_asks(
    m: means::Module,
    of: (means::Choice<nat>, means::Choice<int>, Option<Seq<char>>),
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    of.2 matches Some(plan) && m.plans.contains_key(plan) && asks_it(
        m,
        formal::Part::Plan(m.plans[plan]),
        Columns::none(),
        source,
        column,
    )
}

/// The same of those.
proof fn lemma_guards_ask(
    m: means::Module,
    of: Seq<(means::Choice<nat>, means::Choice<int>, Option<Seq<char>>)>,
    n: int,
)
    requires
        0 <= n,
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>|
            !#[trigger] guards_ask(m, of, 0, source, column),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            guards_ask(m, of, n + 1, source, column) == (guards_ask(m, of, n, source, column)
                || guard_asks(m, of[n], source, column)),
{
    reveal(guards_ask);
}

/// The guardrails of a module's rule.
spec fn rails(m: means::Module) -> Seq<
    (means::Choice<nat>, means::Choice<int>, Option<Seq<char>>),
> {
    match m.alert {
        Some(rule) => rule.guardrails,
        None => Seq::empty(),
    }
}

/// What a module asks is what `main` is asked for, what the terms of its rule
/// and the plans of its guardrails ask, and what `consumes` does.
proof fn lemma_module_asks(m: means::Module, shown: Columns, paid: bool)
    requires
        m.plans.contains_key(means::entry()),
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            module_asks_for(m, shown, paid, source, column) == (asks_it(
                m,
                formal::Part::Plan(m.plans[means::entry()]),
                of_main(m, shown, paid),
                source,
                column,
            ) || parts_ask(m, rule_parts(m, paid), rule_parts(m, paid).len() as int, source, column)
                || guards_ask(m, rails(m), rails(m).len() as int, source, column) || has_column(
                of_consumed(m),
                column,
            )),
{
    hide(of_main);
    hide(rule_parts);
    hide(of_consumed);
    assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
        module_asks_for(m, shown, paid, source, column) == (asks_it(
            m,
            formal::Part::Plan(m.plans[means::entry()]),
            of_main(m, shown, paid),
            source,
            column,
        ) || parts_ask(m, rule_parts(m, paid), rule_parts(m, paid).len() as int, source, column)
            || guards_ask(m, rails(m), rails(m).len() as int, source, column) || has_column(
            of_consumed(m),
            column,
        )) by {
        reveal(asks_it);
        reveal(parts_ask);
        reveal(guards_ask);
        reveal(guard_asks);
        let asks_none = |plan: Seq<char>|
            opentide_semantics::sources::asks_for(
                m,
                formal::Part::Plan(m.plans[plan]),
                Columns::none(),
                source,
                m.plans.dom().len(),
                column,
            );
        if exists|plan: Seq<char>| #[trigger] guards(m, plan) && asks_none(plan) {
            let plan = choose|plan: Seq<char>| #[trigger] guards(m, plan) && asks_none(plan);
            let i = choose|i: int|
                0 <= i < rails(m).len() && (#[trigger] rails(m)[i]).2 == Some(plan);
            assert(guard_asks(m, rails(m)[i], source, column));
        }
        if guards_ask(m, rails(m), rails(m).len() as int, source, column) {
            let i = choose|i: int|
                0 <= i < rails(m).len() && guard_asks(m, #[trigger] rails(m)[i], source, column);
            let plan = rails(m)[i].2->0;
            assert(guards(m, plan));
            assert(asks_none(plan));
        }
    }
}

/// Lists that say what is asked are the definition's set.
proof fn lemma_sources(m: means::Module, asks: Asks, out: Seq<Read>)
    requires
        forall|source: Seq<char>| #[trigger] speaks(out, source) == is_read(m, source),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            gives(out, source, column) == (is_read(m, source) && has_column(asks(source), column)),
    ensures
        sources_of(out) == as_sources(m, asks),
{
    hide(is_read);
    assert forall|s: Source| #[trigger]
        sources_of(out).contains(s) == as_sources(m, asks).contains(s) by {
        reveal(gives);
        reveal(speaks);
        reveal(reads_it);
        let column = match s.taken {
            Taken::Column(c) => Some(c),
            _ => None,
        };
        assert(speaks(out, s.source) == is_read(m, s.source));
        assert(gives(out, s.source, column) == (is_read(m, s.source) && has_column(
            asks(s.source),
            column,
        )));
        if s.taken is Events {
            if speaks(out, s.source) {
                let k = choose|k: int|
                    0 <= k < out.len() && opentide_semantics::nodes::named(
                        names_of((#[trigger] out[k]).names),
                        s.source,
                    );
                assert(has_taken(asked_of(out[k].columns), s.taken));
            }
        } else if gives(out, s.source, column) {
            let k = choose|k: int|
                0 <= k < out.len() && reads_it(#[trigger] out[k], s.source, column);
            assert(has_taken(asked_of(out[k].columns), s.taken));
        }
        if sources_of(out).contains(s) {
            let k = choose|k: int|
                0 <= k < out.len() && opentide_semantics::nodes::named(
                    names_of((#[trigger] out[k]).names),
                    s.source,
                ) && has_taken(asked_of(out[k].columns), s.taken);
            if !(s.taken is Events) {
                assert(reads_it(out[k], s.source, column));
            }
        }
    }
    assert(sources_of(out) =~= as_sources(m, asks));
}

} // verus!

/// Whether a part is a box whose answer depends on something outside the
/// module.
#[verus_spec(r =>
    ensures
        r == is_outside(part_of(of)),
)]
fn outside(of: Part<'_>) -> bool {
    match of {
        Part::Term(term) => match term {
            Term::Opaque(call) => {
                proof! { assert(opaque_of(*call).reads == call.reads); }
                matches!(call.reads, Depends::Outside)
            }
            _ => false,
        },
        Part::Plan(plan) => match plan {
            Plan::Opaque { call, .. } => {
                proof! { assert(opaque_of(*call).reads == call.reads); }
                matches!(call.reads, Depends::Outside)
            }
            _ => false,
        },
        _ => false,
    }
}

/// Whether one of some parts is.
#[verus_spec(r =>
    ensures
        r == exists|i: int, k: int| 0 <= i < all@.len() && 0 <= k < all@[i]@.len()
            && is_outside(part_of((#[trigger] all@[i]@[k]).part)),
)]
fn any_outside(all: &Vec<Vec<Found<'_>>>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int, k: int| 0 <= j < i && 0 <= k < all@[j]@.len()
                ==> !is_outside(part_of((#[trigger] all@[j]@[k]).part)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < all@.len(),
                k <= all@[i as int]@.len(),
                forall|l: int| 0 <= l < k ==> !is_outside(part_of((#[trigger] all@[i as int]@[l]).part)),
            decreases all@[i as int]@.len() - k,
        ))]
        while k < all[i].len() {
            if outside(all[i][k].part) {
                return true;
            }
            k += 1;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a module reads outside itself, by its parts.
proof fn lemma_outside(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
)
    requires
        has_every(m, plans, all, above),
    ensures
        sets::reads_outside(m) == ((exists|i: int, k: int|
            0 <= i < all.len() && 0 <= k < all[i]@.len() && is_outside(
                part_of((#[trigger] all[i]@[k]).part),
            )) || (exists|i: int, k: int|
            0 <= i < above.len() && 0 <= k < above[i]@.len() && is_outside(
                part_of((#[trigger] above[i]@[k]).part),
            ))),
{
    hide(is_outside);
    if sets::reads_outside(m) {
        let of = lemma_who_outside(m);
        lemma_holds(m, plans, all, above, of);
        assert(among(all, of) || among(above, of));
    }
    if exists|i: int, k: int|
        0 <= i < all.len() && 0 <= k < all[i]@.len() && is_outside(
            part_of((#[trigger] all[i]@[k]).part),
        ) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < all[i]@.len() && is_outside(
                part_of((#[trigger] all[i]@[k]).part),
            );
        let of = part_of(all[i]@[k].part);
        lemma_holds(m, plans, all, above, of);
        assert(among(all, of));
        lemma_is_outside(m, of);
    }
    if exists|i: int, k: int|
        0 <= i < above.len() && 0 <= k < above[i]@.len() && is_outside(
            part_of((#[trigger] above[i]@[k]).part),
        ) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < above.len() && 0 <= k < above[i]@.len() && is_outside(
                part_of((#[trigger] above[i]@[k]).part),
            );
        let of = part_of(above[i]@[k].part);
        lemma_holds(m, plans, all, above, of);
        assert(among(above, of));
        lemma_is_outside(m, of);
    }
}

/// The box that does.
proof fn lemma_who_outside(m: means::Module) -> (of: formal::Part)
    requires
        sets::reads_outside(m),
    ensures
        holds_part(m, of),
        is_outside(of),
{
    hide(is_outside);
    if exists|place: At| #[trigger] at(m, place) is Some && is_outside(at(m, place)->0) {
        let place = choose|place: At| #[trigger]
            at(m, place) is Some && is_outside(at(m, place)->0);
        lemma_held(m, place);
        at(m, place)->0
    } else {
        let of = rule_parts(m, true);
        let (i, way) = choose|i: int, way: Way|
            #![trigger part_at(of[i].0, way)]
            0 <= i < of.len() && part_at(of[i].0, way) is Some && is_outside(
                part_at(of[i].0, way)->0,
            );
        lemma_held_above(m, m.alert->0, i, way);
        part_at(of[i].0, way)->0
    }
}

/// And that one makes it so.
proof fn lemma_is_outside(m: means::Module, of: formal::Part)
    requires
        holds_part(m, of),
        is_outside(of),
    ensures
        sets::reads_outside(m),
{
    hide(is_outside);
    if exists|place: At| #[trigger] at(m, place) == Some(of) {
        let place = choose|place: At| #[trigger] at(m, place) == Some(of);
        assert(at(m, place) is Some);
    } else {
        let rule = m.alert->0;
        let (i, way) = choose|i: int, way: Way|
            0 <= i < alert_parts(rule).len() && #[trigger] part_at(alert_parts(rule)[i].0, way)
                == Some(of);
        assert(part_at(rule_parts(m, true)[i].0, way) is Some);
    }
}

/// Where a walk begins: no plan waits, and every source is there, with no
/// column of it yet.
spec fn is_start(m: means::Module, plans: Vec<(String, Plan)>, of: Going) -> bool {
    &&& of.waiting@.len() == plans@.len()
    &&& forall|source: Seq<char>| #[trigger] speaks(of.out@, source) == is_read(m, source)
    &&& forall|source: Seq<char>, column: Option<Seq<char>>|
        !#[trigger] in_all(m, plan_roots(plans), of, source, column)
}

/// What makes it one.
proof fn lemma_start(m: means::Module, plans: Vec<(String, Plan)>, of: Going)
    requires
        of.waiting@.len() == plans@.len(),
        forall|j: int| 0 <= j < of.waiting@.len() ==> (#[trigger] of.waiting@[j]) is None,
        forall|source: Seq<char>| #[trigger] speaks(of.out@, source) == is_read(m, source),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            !#[trigger] gives(of.out@, source, column),
    ensures
        is_start(m, plans, of),
{
    lemma_none_waits(m, plan_roots(plans), of.waiting@);
    reveal(in_all);
}

/// An empty list gives nothing.
proof fn lemma_nothing(out: Seq<Read>)
    requires
        out.len() == 0,
    ensures
        forall|source: Seq<char>| !#[trigger] speaks(out, source),
        forall|source: Seq<char>, column: Option<Seq<char>>| !#[trigger] gives(out, source, column),
{
    reveal(speaks);
    reveal(gives);
}

/// The parts of the module of a value that has been checked.
proof fn lemma_every(
    m: means::Module,
    of: Module,
    all: Seq<Vec<Found<'_>>>,
    roots: Seq<Own<'_>>,
    above: Seq<Vec<Found<'_>>>,
)
    requires
        m == module_of(of),
        named_once(of),
        gathered(plan_roots(of.plans), all),
        gathered(alert_roots(owns(roots)), above),
        match alert_view(of.alert) {
            Some(rule) => owns(roots) == alert_parts(rule),
            None => roots.len() == 0,
        },
    ensures
        has_every(m, of.plans, all, above),
{
}

} // verus!

/// The start of a walk through a module; `None` when a box in it reads
/// something outside the module.
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    requires
        m == module_of(*it),
        named_once(*it),
    ensures
        match r {
            Some(to) => !sets::reads_outside(m) && is_start(m, it.plans, to),
            None => sets::reads_outside(m),
        },
)]
fn start(it: &Module) -> Option<Going> {
    let all = of_plans(&it.plans);
    let roots = roots_of_alert(&it.alert);
    let above = of_parts(&roots);
    proof! {
        lemma_every(m, *it, all@, roots@, above@);
        lemma_outside(m, it.plans, all@, above@);
        lemma_is_read(m, it.plans, all@, above@);
    }
    if any_outside(&all) || any_outside(&above) {
        return None;
    }
    let mut out: Vec<Read> = Vec::new();
    proof! { lemma_nothing(out@); }
    list_all(&all, &mut out);
    list_all(&above, &mut out);
    let mut waiting: Vec<Option<Asked>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            waiting@.len() <= it.plans@.len(),
            forall|j: int| 0 <= j < waiting@.len() ==> (#[trigger] waiting@[j]) is None,
        decreases it.plans@.len() - waiting@.len(),
    ))]
    while waiting.len() < it.plans.len() {
        waiting.push(None);
    }
    let to = Going { waiting, out };
    proof! { lemma_start(m, it.plans, to); }
    Some(to)
}

/// Adds some columns of every source that is read.
#[verus_spec(
    ensures
        forall|source: Seq<char>| #[trigger] speaks(final(out)@, source) == speaks(old(out)@, source),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] gives(final(out)@, source, column) == (gives(old(out)@, source, column)
                || speaks(old(out)@, source) && has_column(asked_of(*columns), column)),
)]
fn of_each(out: &mut Vec<Read>, columns: &Asked) {
    proof_decl! { let ghost was = out@; }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= out@.len() == was.len(),
            forall|k: int| 0 <= k < i ==> names_of((#[trigger] out@[k]).names) == names_of(was[k].names)
                && asked_of(out@[k].columns) == asked_of(was[k].columns).and(asked_of(*columns)),
            forall|k: int| i <= k < was.len() ==> #[trigger] out@[k] == was[k],
        decreases was.len() - i,
    ))]
    while i < out.len() {
        let one = Read {
            names: copied(&out[i].names),
            columns: out[i].columns.and(columns),
        };
        out.set(i, one);
        i += 1;
    }
    proof! { lemma_of_each(was, out@, asked_of(*columns)); }
}

verus! {

/// What each is with those columns.
proof fn lemma_of_each(was: Seq<Read>, now: Seq<Read>, columns: Columns)
    requires
        now.len() == was.len(),
        forall|k: int|
            0 <= k < was.len() ==> names_of((#[trigger] now[k]).names) == names_of(was[k].names)
                && asked_of(now[k].columns) == asked_of(was[k].columns).and(columns),
    ensures
        forall|source: Seq<char>| #[trigger] speaks(now, source) == speaks(was, source),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            gives(now, source, column) == (gives(was, source, column) || speaks(was, source)
                && has_column(columns, column)),
{
    hide(opentide_semantics::nodes::named);
    hide(asked_of);
    reveal(speaks);
    reveal(gives);
    reveal(reads_it);
    assert forall|source: Seq<char>| #[trigger] speaks(now, source) == speaks(was, source) by {
        if speaks(was, source) {
            let k = choose|k: int|
                0 <= k < was.len() && opentide_semantics::nodes::named(
                    names_of((#[trigger] was[k]).names),
                    source,
                );
            assert(names_of(now[k].names) == names_of(was[k].names));
        }
    }
    assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
        gives(now, source, column) == (gives(was, source, column) || speaks(was, source)
            && has_column(columns, column)) by {
        if gives(was, source, column) {
            let k = choose|k: int|
                0 <= k < was.len() && reads_it(#[trigger] was[k], source, column);
            assert(reads_it(now[k], source, column));
        }
        if speaks(was, source) && has_column(columns, column) {
            let k = choose|k: int|
                0 <= k < was.len() && opentide_semantics::nodes::named(
                    names_of((#[trigger] was[k]).names),
                    source,
                );
            assert(reads_it(now[k], source, column));
        }
    }
}

/// A step more of what is asked.
proof fn lemma_waits_at_main(m: means::Module, plans: Vec<(String, Plan)>, j: int)
    requires
        are_its(m, plans),
        0 <= j < plans@.len(),
    ensures
        m.plans.contains_key(plans@[j].0@),
        plan_roots(plans)[j] == formal::Part::Plan(m.plans[plans@[j].0@]),
{
    reveal(are_its);
    lemma_at(m, plans, j, Seq::empty());
}

} // verus!

/// Has some columns be asked of a plan of the module, where it has one with
/// the name.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        are_its(m, *plans),
        old(to).waiting@.len() == plans@.len(),
    ensures
        final(to).waiting@.len() == plans@.len(),
        final(to).out == old(to).out,
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] in_all(m, plan_roots(*plans), *final(to), source, column)
            == (in_all(m, plan_roots(*plans), *old(to), source, column)
                || m.plans.contains_key(name@)
                    && asks_it(m, formal::Part::Plan(m.plans[name@]), asked_of(*columns), source, column)),
)]
fn ask_plan(plans: &Vec<(String, Plan)>, name: &str, columns: &Asked, to: &mut Going) {
    proof! {
        reveal(are_its);
        if m.plans.contains_key(name@) {
            let _ = crate::gathered::lemma_number(m, *plans, name@);
        }
    }
    if let Some(j) = number_of(plans, name) {
        proof! { lemma_waits_at_main(m, *plans, j as int); }
        proof_with! { Ghost(m), Ghost(plan_roots(*plans)) }
        wait(&mut to.waiting, j, columns);
        proof! { reveal(in_all); }
    }
}

/// Goes through some terms of a rule, with every column of its rows asked of
/// each: what a plan in one reads is read.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        are_its(m, *plans),
        forall|i: int| 0 <= i < owns(own@).len() ==> all_good(m, (#[trigger] owns(own@)[i]).0),
        old(to).waiting@.len() == plans@.len(),
        forall|source: Seq<char>| #[trigger] speaks(old(to).out@, source) == is_read(m, source),
    ensures
        final(to).waiting@.len() == plans@.len(),
        forall|source: Seq<char>| #[trigger] speaks(final(to).out@, source) == is_read(m, source),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] in_all(m, plan_roots(*plans), *final(to), source, column)
            == (in_all(m, plan_roots(*plans), *old(to), source, column)
                || parts_ask(m, owns(own@), owns(own@).len() as int, source, column)),
)]
fn walk_terms(plans: &Vec<(String, Plan)>, own: &Vec<Own<'_>>, to: &mut Going) {
    let all = Asked::all();
    let mut i: usize = 0;
    proof! { lemma_parts_ask(m, owns(own@), 0); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            asked_of(all) == Columns::all(),
            are_its(m, *plans),
            forall|j: int| 0 <= j < owns(own@).len() ==> all_good(m, (#[trigger] owns(own@)[j]).0),
            to.waiting@.len() == plans@.len(),
            forall|source: Seq<char>| #[trigger] speaks(to.out@, source) == is_read(m, source),
            forall|source: Seq<char>, column: Option<Seq<char>>|
                #[trigger] in_all(m, plan_roots(*plans), *to, source, column)
                == (in_all(m, plan_roots(*plans), *old(to), source, column)
                    || parts_ask(m, owns(own@), i as int, source, column)),
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        proof! {
            assert(owns(own@)[i as int].0 == part_of(own@[i as int].part));
            lemma_parts_ask(m, owns(own@), i as int);
        }
        proof_decl! { let ghost was = *to; }
        proof_with! { Ghost(m) }
        walk(plans, own[i].part, &all, to);
        proof! { lemma_still_speaks(m, *plans, owns(own@)[i as int].0, was, *to); }
        i += 1;
    }
}

/// Asks the plans that some guardrails count the rows of, for no column.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        are_its(m, *plans),
        old(to).waiting@.len() == plans@.len(),
    ensures
        final(to).waiting@.len() == plans@.len(),
        final(to).out == old(to).out,
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] in_all(m, plan_roots(*plans), *final(to), source, column)
            == (in_all(m, plan_roots(*plans), *old(to), source, column)
                || guards_ask(m, guardrails_of(*of), guardrails_of(*of).len() as int, source, column)),
)]
fn ask_guards(
    plans: &Vec<(String, Plan)>,
    of: &Vec<(Choice<u64>, Choice<i64>, Option<String>)>,
    to: &mut Going,
) {
    let none = Asked::none();
    let mut i: usize = 0;
    proof! { lemma_guards_ask(m, guardrails_of(*of), 0); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            asked_of(none) == Columns::none(),
            are_its(m, *plans),
            to.waiting@.len() == plans@.len(),
            to.out == old(to).out,
            forall|source: Seq<char>, column: Option<Seq<char>>|
                #[trigger] in_all(m, plan_roots(*plans), *to, source, column)
                == (in_all(m, plan_roots(*plans), *old(to), source, column)
                    || guards_ask(m, guardrails_of(*of), i as int, source, column)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            lemma_guards_ask(m, guardrails_of(*of), i as int);
            reveal(guard_asks);
        }
        if let Some(name) = &of[i].2 {
            proof_with! { Ghost(m) }
            ask_plan(plans, name, &none, to);
        }
        i += 1;
    }
}

/// What a rule reads of the rows of `main`, by its terms and by the order of
/// its cap.
#[verus_spec(r =>
    ensures
        asked_of(r) == asked_of(*shown).and(own_of(owns(own@), None)).and(whole_if(any_cap(alert_of(*rule)))),
)]
fn asked_by_rule(shown: &Asked, own: &Vec<Own<'_>>, rule: &Alert) -> Asked {
    let any = match &rule.cap {
        Some(cap) => match &cap.order {
            Some(order) => any_order(order),
            None => false,
        },
        None => false,
    };
    shown.and(&asks_of(own, None)).and(&all_if(any))
}

/// What a rule's `consumes` reads of an event.
#[verus_spec(r =>
    ensures
        asked_of(r) == match alert_of(*rule).consumes {
            Some(per) => own_of(some_terms(per), None),
            None => Columns::none(),
        },
)]
fn asked_by_consumed(rule: &Alert) -> Asked {
    match &rule.consumes {
        Some(per) => {
            let own = parts_of_terms(per);
            asks_of(&own, None)
        }
        None => Asked::none(),
    }
}

verus! {

/// What a value that has been checked is.
proof fn lemma_formed(j: opentide_semantics::json::Json, m: means::Module)
    requires
        crate::checked::is_form(j, m),
    ensures
        well_formed(m),
        m.plans.contains_key(means::entry()),
{
    reveal(crate::checked::is_form);
}

/// What the terms of a module's rule are, and that all is well with them.
proof fn lemma_rule(m: means::Module, rule: Alert, paid: bool)
    requires
        m.alert == Some(alert_of(rule)),
        forall|i: int|
            0 <= i < alert_parts(alert_of(rule)).len() ==> all_good(
                m,
                (#[trigger] alert_parts(alert_of(rule))[i]).0,
            ),
    ensures
        rule_parts(m, paid) == if paid {
            alert_parts(alert_of(rule))
        } else {
            deciding(alert_of(rule))
        },
        forall|i: int|
            0 <= i < rule_parts(m, paid).len() ==> all_good(
                m,
                (#[trigger] rule_parts(m, paid)[i]).0,
            ),
        rails(m) == guardrails_of(rule.guardrails),
{
    let (all, few) = (alert_parts(alert_of(rule)), deciding(alert_of(rule)));
    assert forall|i: int| 0 <= i < few.len() implies all_good(m, (#[trigger] few[i]).0) by {
        assert(all[i] == few[i]);
    }
}

/// A module with no rule asks `main` for what is shown alone.
proof fn lemma_no_rule(m: means::Module, shown: Columns, paid: bool)
    requires
        m.alert is None,
    ensures
        of_main(m, shown, paid) == shown,
        rule_parts(m, paid).len() == 0,
        rails(m).len() == 0,
        of_consumed(m) == Columns::none(),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            !#[trigger] parts_ask(m, rule_parts(m, paid), 0, source, column),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            !#[trigger] guards_ask(m, rails(m), 0, source, column),
{
    assert(of_main(m, shown, paid).names =~= shown.names);
    lemma_parts_ask(m, rule_parts(m, paid), 0);
    lemma_guards_ask(m, rails(m), 0);
}

/// Lists that give what is asked of a module are the definition's set.
proof fn lemma_all_asked(m: means::Module, shown: Columns, paid: bool, out: Seq<Read>)
    requires
        forall|source: Seq<char>| #[trigger] speaks(out, source) == is_read(m, source),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            gives(out, source, column) == (is_read(m, source) && module_asks_for(
                m,
                shown,
                paid,
                source,
                column,
            )),
    ensures
        sources_of(out) == as_sources(m, module_asks(m, shown, paid)),
{
    hide(is_read);
    hide(module_asks_for);
    let asks = module_asks(m, shown, paid);
    assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
        gives(out, source, column) == (is_read(m, source) && has_column(asks(source), column)) by {
        assert(has_column(asks(source), column) == module_asks_for(m, shown, paid, source, column));
    }
    lemma_sources(m, asks, out);
}

} // verus!

/// What a module reads of its sources, when some columns of the rows of its
/// alerts are asked for, and their payload or not.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Some(out) => !sets::reads_outside(m@)
                && sources_of(out@) == as_sources(m@, module_asks(m@, asked_of(*shown), paid)),
            None => sets::reads_outside(m@),
        },
)]
fn asked_by(m: &Checked, shown: &Asked, paid: bool) -> Option<Vec<Read>> {
    let it = m.module();
    let plans = &it.plans;
    proof_decl! {
        let ghost was = m@;
        let ghost roots = plan_roots(*plans);
    }
    proof! {
        lemma_formed(m.form(), was);
        lemma_well(was, *plans);
    }
    proof_with! { Ghost(was) }
    let begun = start(it);
    let mut to = begun?;
    let mut consumed = Asked::none();
    match &it.alert {
        Some(rule) => {
            let own = if paid {
                parts_of_alert(rule)
            } else {
                parts_deciding(rule)
            };
            proof! { lemma_rule(was, *rule, paid); }
            let main = asked_by_rule(shown, &own, rule);
            proof_with! { Ghost(was) }
            ask_plan(plans, "main", &main, &mut to);
            proof_with! { Ghost(was) }
            walk_terms(plans, &own, &mut to);
            proof_with! { Ghost(was) }
            ask_guards(plans, &rule.guardrails, &mut to);
            consumed = asked_by_consumed(rule);
        }
        None => {
            proof! { lemma_no_rule(was, asked_of(*shown), paid); }
            proof_with! { Ghost(was) }
            ask_plan(plans, "main", shown, &mut to);
        }
    }
    proof_with! { Ghost(was) }
    settle(plans, &mut to);
    proof! { lemma_speaks(to.out@); }
    of_each(&mut to.out, &consumed);
    proof! {
        lemma_module_asks(was, asked_of(*shown), paid);
        assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger] gives(to.out@, source, column)
            == (is_read(was, source) && module_asks_for(was, asked_of(*shown), paid, source, column)) by {
            assert(speaks(to.out@, source) == is_read(was, source));
        }
        lemma_all_asked(was, asked_of(*shown), paid, to.out@);
    }
    Some(to.out)
}

/// What a module reads: each source it names, as its nodes name it, with the
/// columns of its events that the alerts and their payload depend on. `None`
/// when a box in the module reads something outside it, for then no list of
/// columns is all it reads.
///
/// Two traces that agree on what is listed raise the same alerts, with the same
/// values in every column.
#[must_use]
#[verus_spec(r =>
    ensures
        sets::reads(m@) == match r {
            Some(out) => Some(sources_of(out@)),
            None => None,
        },
)]
pub fn reads(m: &Checked) -> Option<Vec<Read>> {
    let shown = Asked {
        but: true,
        names: Vec::new(),
        whole: false,
    };
    proof! { assert(asked_of(shown).names =~= each_column().names); }
    asked_by(m, &shown, true)
}

/// What decides the alerts of a module: the same of their number, their times
/// and the rows they have, whatever those show. `None` as for [`reads`].
#[must_use]
#[verus_spec(r =>
    ensures
        sets::decides(m@) == match r {
            Some(out) => Some(sources_of(out@)),
            None => None,
        },
)]
pub fn decides(m: &Checked) -> Option<Vec<Read>> {
    asked_by(m, &Asked::none(), false)
}

verus! {

/// Lists that give what is asked for one column of `main` are its lineage.
proof fn lemma_traced(m: means::Module, column: Seq<char>, out: Seq<Read>)
    requires
        m.plans.contains_key(means::entry()),
        forall|source: Seq<char>| #[trigger] speaks(out, source) == is_read(m, source),
        forall|source: Seq<char>, c: Option<Seq<char>>| #[trigger]
            gives(out, source, c) == asks_it(
                m,
                formal::Part::Plan(m.plans[means::entry()]),
                only(column),
                source,
                c,
            ),
    ensures
        sources_of(out) == as_sources(m, traced(m, column)),
{
    hide(is_read);
    lemma_speaks(out);
    let asks = traced(m, column);
    assert forall|source: Seq<char>, c: Option<Seq<char>>| #[trigger]
        gives(out, source, c) == (is_read(m, source) && has_column(asks(source), c)) by {
        reveal(asks_it);
        assert(gives(out, source, c) ==> speaks(out, source));
    }
    lemma_sources(m, asks, out);
}

} // verus!

/// Where a column of the rows of `main` comes from: each source the module
/// names, with the columns of its events that it is made from. `None` as for
/// [`reads`].
///
/// Two traces that agree on what is listed give rows with the same values in
/// that column.
#[must_use]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
#[verus_spec(r =>
    ensures
        sets::lineage(m@, column@) == match r {
            Some(out) => Some(sources_of(out@)),
            None => None,
        },
)]
pub fn lineage(m: &Checked, column: &str) -> Option<Vec<Read>> {
    let it = m.module();
    let plans = &it.plans;
    proof_decl! { let ghost was = m@; }
    proof! {
        lemma_formed(m.form(), was);
        lemma_well(was, *plans);
    }
    proof_with! { Ghost(was) }
    let begun = start(it);
    let mut to = begun?;
    let mut names: Vec<String> = Vec::new();
    names.push(column.to_owned());
    let one = Asked {
        but: false,
        names,
        whole: false,
    };
    proof! {
        assert(one.names@[0]@ == column@);
        assert forall|c: Seq<char>| #[trigger] lists(one.names@, c) == (c == column@) by {}
        assert(asked_of(one).names =~= only(column@).names);
    }
    proof_with! { Ghost(was) }
    ask_plan(plans, "main", &one, &mut to);
    proof_with! { Ghost(was) }
    settle(plans, &mut to);
    proof! { lemma_traced(was, column@, to.out@); }
    Some(to.out)
}
