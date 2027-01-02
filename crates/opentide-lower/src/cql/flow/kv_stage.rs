//! A filter that drops only events that a stage of zero or one event each may drop,
//! and a `map` that sets the named fields of the others to what the stage may give
//! them, are that stage as far as the names go.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout};
#[cfg(verus_keep_ghost)]
use super::super::stages::named::{agree_on, on_named};
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{each_zero_or_one, kept_of, zero_or_one};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{genuine, passing, row_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::named::allows_alike;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, alike, all_alike, asked, behind, each_by, flows};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};

verus! {

/// The run of one event that a stage gave.
spec fn run_of(m: Option<Event>) -> Seq<Event> {
    match m {
        Some(e) => seq![e],
        None => Seq::<Event>::empty(),
    }
}

proof fn lemma_kept_push(made: Seq<Option<Event>>, m: Option<Event>)
    ensures
        kept_of(made.push(m)) == kept_of(made) + run_of(m),
{
    let runs = made.map_values(|m: Option<Event>| run_of(m));
    let more = made.push(m).map_values(|m: Option<Event>| run_of(m));
    assert(more =~= runs.push(run_of(m)));
    assert(kept_of(made) =~= runs.flatten()) by {
        assert(made.map_values(
            |m: Option<Event>|
                match m {
                    Some(e) => seq![e],
                    None => Seq::<Event>::empty(),
                },
        ) =~= runs);
    }
    assert(kept_of(made.push(m)) =~= more.flatten()) by {
        assert(made.push(m).map_values(
            |m: Option<Event>|
                match m {
                    Some(e) => seq![e],
                    None => Seq::<Event>::empty(),
                },
        ) =~= more);
    }
    runs.lemma_flatten_push(run_of(m));
}

/// Those kept, each changed, are the run of what is given for each.
proof fn lemma_kept_filtered(
    before: Events,
    keep: spec_fn(Event) -> bool,
    to: spec_fn(Event) -> Event,
)
    ensures
        kept_of(
            before.map_values(
                |x: Event|
                    if keep(x) {
                        Some(to(x))
                    } else {
                        None
                    },
            ),
        ) == before.filter(keep).map_values(to),
    decreases before.len(),
{
    let give = |x: Event|
        if keep(x) {
            Some(to(x))
        } else {
            None
        };
    reveal(Seq::filter);
    if before.len() == 0 {
        assert(before.map_values(give) =~= Seq::<Option<Event>>::empty());
        assert(before.map_values(give).map_values(|m: Option<Event>| run_of(m)) =~= Seq::<
            Seq<Event>,
        >::empty());
        assert(kept_of(before.map_values(give)) =~= Seq::<Event>::empty());
        assert(before.filter(keep).map_values(to) =~= Seq::<Event>::empty());
    } else {
        let rest = before.drop_last();
        lemma_kept_filtered(rest, keep, to);
        assert(before.map_values(give) =~= rest.map_values(give).push(give(before.last())));
        lemma_kept_push(rest.map_values(give), give(before.last()));
        assert(before.filter(keep).map_values(to) =~= rest.filter(keep).map_values(to) + run_of(
            give(before.last()),
        ));
    }
}

/// The event that the stage may give, which has in the named fields what `to` makes.
spec fn pick(
    gives: spec_fn(Ground, Event, Option<Event>) -> bool,
    to: spec_fn(Ground, Event) -> Event,
    named: spec_fn(Text) -> bool,
    g: Ground,
    x: Event,
) -> Event {
    choose|y: Event| #[trigger]
        gives(g, x, Some(y)) && forall|name: Text|
            name.len() > 0 && #[trigger] named(name) ==> y(name) == to(g, x)(name)
}

/// The events that the `map` gave are, as far as the named fields go, those picked for
/// the events that the filter kept.
proof fn lemma_agree(
    g: Ground,
    kept: Events,
    mid: Events,
    made: Events,
    out: Events,
    to: spec_fn(Ground, Event) -> Event,
    picked: spec_fn(Event) -> Event,
    named: spec_fn(Text) -> bool,
)
    requires
        all_alike(kept, mid),
        each_by(made_by(to))(g, mid, made),
        all_alike(made, out),
        forall|i: int, name: Text|
            0 <= i < kept.len() && name.len() > 0 && #[trigger] named(name) ==> #[trigger] picked(
                kept[i],
            )(name) == to(g, kept[i])(name),
        forall|a: Event, b: Event|
            #![trigger to(g, a), to(g, b)]
            alike(a, b) ==> alike(to(g, a), to(g, b)),
    ensures
        agree_on(kept.map_values(picked), out, named),
{
    let given = kept.map_values(picked);
    assert(given.len() == out.len());
    assert forall|i: int, name: Text|
        0 <= i < given.len() && name.len() > 0 && #[trigger] named(name) implies (
    #[trigger] given[i])(name) == out[i](name) by {
        assert(given[i] == picked(kept[i]));
        assert(picked(kept[i])(name) == to(g, kept[i])(name));
        assert(alike(kept[i], mid[i]));
        assert(alike(to(g, kept[i]), to(g, mid[i])));
        assert(made_by(to)(g, mid[i], made[i]));
        assert(made[i] == to(g, mid[i]));
        assert(alike(made[i], out[i]));
        assert(to(g, kept[i])(name) == to(g, mid[i])(name));
        assert(made[i](name) == out[i](name));
        assert(picked(kept[i])(name) == out[i](name));
        assert(given[i](name) == out[i](name));
    }
}

/// What may be behind the filter and the `map` may be behind the stage.
proof fn lemma_behind_named(
    g: Ground,
    out: Events,
    may: May,
    query: Text,
    cols: Layout,
    says: spec_fn(Asked) -> bool,
    to: spec_fn(Ground, Event) -> Event,
    gives: spec_fn(Ground, Event, Option<Event>) -> bool,
    named: spec_fn(Text) -> bool,
)
    requires
        behind(behind(may, passing(query, cols, says)), each_by(made_by(to)))(g, out),
        forall|g: Ground, x: Event|
            #![trigger genuine(g, query, cols, x)]
            genuine(g, query, cols, x) ==> if says(asked(g, query, cols, row_of(x))) {
                allows_alike(gives, to, named, g, x)
            } else {
                gives(g, x, None)
            },
        forall|g: Ground, a: Event, b: Event|
            #![trigger to(g, a), to(g, b)]
            alike(a, b) ==> alike(to(g, a), to(g, b)),
    ensures
        behind(may, on_named(each_zero_or_one(gives), named))(g, out),
{
    hide(alike);
    hide(genuine);
    hide(allows_alike);
    let passed = behind(may, passing(query, cols, says));
    let (mid, made) = choose|mid: Events, made: Events| #[trigger]
        passed(g, mid) && #[trigger] each_by(made_by(to))(g, mid, made) && all_alike(made, out);
    let (before, kept) = choose|before: Events, kept: Events| #[trigger]
        may(g, before) && #[trigger] passing(query, cols, says)(g, before, kept) && all_alike(
            kept,
            mid,
        );
    let keep = |x: Event| says(asked(g, query, cols, row_of(x)));
    assert(kept =~= before.filter(keep)) by {
        let test = |e: Event| says(asked(g, query, cols, row_of(e)));
        assert(test =~= keep);
    }
    let picked = |x: Event| pick(gives, to, named, g, x);
    let opts = before.map_values(
        |x: Event|
            if keep(x) {
                Some(picked(x))
            } else {
                None
            },
    );
    assert forall|i: int| 0 <= i < before.len() implies gives(g, before[i], #[trigger] opts[i]) && (
    keep(before[i]) ==> forall|name: Text|
        name.len() > 0 && #[trigger] named(name) ==> picked(before[i])(name) == to(g, before[i])(
            name,
        )) by {
        assert(genuine(g, query, cols, before[i]));
        if keep(before[i]) {
            reveal(allows_alike);
        }
    }
    let given = kept_of(opts);
    lemma_kept_filtered(before, keep, picked);
    assert(zero_or_one(before, |x: Event, y: Option<Event>| gives(g, x, y), given));
    assert(each_zero_or_one(gives)(g, before, given));
    assert forall|i: int, name: Text|
        0 <= i < kept.len() && name.len() > 0 && #[trigger] named(name) implies #[trigger] picked(
        kept[i],
    )(name) == to(g, kept[i])(name) by {
        let x = kept[i];
        before.lemma_filter_contains_rev(keep, x);
        assert(before.filter(keep).contains(x));
        let at = choose|k: int| 0 <= k < before.len() && before[k] == x;
        before.lemma_filter_pred(keep, i);
        assert(opts[at] == opts[at]);
    }
    lemma_agree(g, kept, mid, made, out, to, picked, named);
    assert(on_named(each_zero_or_one(gives), named)(g, before, out));
    assert(all_alike(out, out)) by {
        reveal(alike);
    }
    assert(may(g, before));
}

/// The flow behind the filter and the `map` is one behind the stage.
pub proof fn lemma_filtered_named(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    query: Text,
    cols: Layout,
    says: spec_fn(Asked) -> bool,
    to: spec_fn(Ground, Event) -> Event,
    gives: spec_fn(Ground, Event, Option<Event>) -> bool,
    named: spec_fn(Text) -> bool,
)
    requires
        flows(j, names, s, behind(behind(may, passing(query, cols, says)), each_by(made_by(to)))),
        forall|g: Ground, x: Event|
            #![trigger genuine(g, query, cols, x)]
            genuine(g, query, cols, x) ==> if says(asked(g, query, cols, row_of(x))) {
                allows_alike(gives, to, named, g, x)
            } else {
                gives(g, x, None)
            },
        forall|g: Ground, a: Event, b: Event|
            #![trigger to(g, a), to(g, b)]
            alike(a, b) ==> alike(to(g, a), to(g, b)),
    ensures
        flows(j, names, s, behind(may, on_named(each_zero_or_one(gives), named))),
{
    let narrow = behind(behind(may, passing(query, cols, says)), each_by(made_by(to)));
    let wide = behind(may, on_named(each_zero_or_one(gives), named));
    assert forall|g: Ground, out: Events| #[trigger] narrow(g, out) implies wide(g, out) by {
        lemma_behind_named(g, out, may, query, cols, says, to, gives, named);
    }
    lemma_weaker(j, names, s, narrow, wide);
}

} // verus!
