//! A `map` that sets the columns a query names, each to what the stage gives the field,
//! is the stage as far as the query's names go
//! ([`super::super::stages::named::on_named`]). What the columns are set to is not
//! looked at here: `to` is whatever the `map` does.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};

#[cfg(verus_keep_ghost)]
use super::super::stages::named::{agree_on, on_named};
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{each_zero_or_one, kept_of, zero_or_one};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, all_alike, behind, each_by, flows};

verus! {

/// Each event given is the run of them.
pub(in crate::cql) proof fn lemma_kept_all(events: Events)
    ensures
        kept_of(events.map_values(|e: Event| Some(e))) == events,
    decreases events.len(),
{
    let made = events.map_values(|e: Event| Some(e));
    let runs = made.map_values(
        |m: Option<Event>|
            match m {
                Some(e) => seq![e],
                None => Seq::<Event>::empty(),
            },
    );
    assert(kept_of(made) == runs.flatten());
    if events.len() == 0 {
        assert(runs.len() == 0);
        assert(runs.flatten() =~= events);
    } else {
        let rest = events.drop_first();
        lemma_kept_all(rest);
        let less = rest.map_values(|e: Event| Some(e));
        assert(runs.drop_first() =~= less.map_values(
            |m: Option<Event>|
                match m {
                    Some(e) => seq![e],
                    None => Seq::<Event>::empty(),
                },
        ));
        assert(runs.first() == seq![events[0]]);
        assert(runs.flatten() == runs.first() + runs.drop_first().flatten());
        assert(seq![events[0]] + rest =~= events);
    }
}

/// Whether `gives` allows for an event one that has in the named fields what `to` makes
/// of it.
pub open spec fn allows_alike(
    gives: spec_fn(Ground, Event, Option<Event>) -> bool,
    to: spec_fn(Ground, Event) -> Event,
    named: spec_fn(Text) -> bool,
    g: Ground,
    x: Event,
) -> bool {
    exists|y: Event| #[trigger]
        gives(g, x, Some(y)) && forall|name: Text|
            name.len() > 0 && #[trigger] named(name) ==> y(name) == to(g, x)(name)
}

/// A flow behind a `map` that does `to` to each event is one behind the stage that
/// `gives` each event itself or nothing, as far as the named fields go, where `gives`
/// allows for each event one that has in them what `to` makes of it.
pub proof fn lemma_on_named(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    gives: spec_fn(Ground, Event, Option<Event>) -> bool,
    to: spec_fn(Ground, Event) -> Event,
    named: spec_fn(Text) -> bool,
)
    requires
        flows(j, names, s, behind(may, each_by(made_by(to)))),
        forall|g: Ground, x: Event| #[trigger] allows_alike(gives, to, named, g, x),
    ensures
        flows(j, names, s, behind(may, on_named(each_zero_or_one(gives), named))),
{
    let narrow = behind(may, each_by(made_by(to)));
    let wide = behind(may, on_named(each_zero_or_one(gives), named));
    assert forall|g: Ground, out: Events| #[trigger] narrow(g, out) implies wide(g, out) by {
        let (before, made) = choose|before: Events, made: Events| #[trigger]
            may(g, before) && #[trigger] each_by(made_by(to))(g, before, made) && all_alike(
                made,
                out,
            );
        let given = Seq::new(
            before.len(),
            |i: int|
                choose|y: Event| #[trigger]
                    gives(g, before[i], Some(y)) && forall|name: Text|
                        name.len() > 0 && #[trigger] named(name) ==> y(name) == to(g, before[i])(
                            name,
                        ),
        );
        assert forall|i: int| 0 <= i < before.len() implies gives(
            g,
            before[i],
            Some(#[trigger] given[i]),
        ) && (forall|name: Text|
            name.len() > 0 && #[trigger] named(name) ==> given[i](name) == made[i](name)) by {
            let x = before[i];
            assert(allows_alike(gives, to, named, g, x));
            assert(made_by(to)(g, x, made[i]));
        }
        let some = given.map_values(|e: Event| Some(e));
        lemma_kept_all(given);
        let stage = each_zero_or_one(gives);
        assert(stage(g, before, given)) by {
            let of = |x: Event, y: Option<Event>| gives(g, x, y);
            assert(some.len() == before.len());
            assert forall|i: int| 0 <= i < before.len() implies of(
                before[i],
                #[trigger] some[i],
            ) by {
                assert(gives(g, before[i], Some(given[i])));
            }
            assert(zero_or_one(before, of, given));
        }
        assert(agree_on(given, made, named));
        assert(on_named(stage, named)(g, before, made));
    }
    lemma_weaker(j, names, s, narrow, wide);
}

} // verus!
