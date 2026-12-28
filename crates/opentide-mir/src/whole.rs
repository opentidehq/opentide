//! A module as a whole, from its JSON.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, deepest, depth, is_plain, readers, width};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_once;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

use crate::alert::{alert, bounds, no_bounds};
use crate::check::Where;
#[cfg(verus_keep_ghost)]
use crate::check::named_once;
use crate::form::{no_names, no_renames, plans_by_name, says};
use crate::indexed::repeated;
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{holds, json, jsons, lemma_holds_places, lemma_json, members, sized, starts_at};
use crate::module::Module;
#[cfg(verus_keep_ghost)]
use crate::placed::_VERUS_VERIFIED_follow;
use crate::placed::{follow, terms_of_alert_json};
#[cfg(verus_keep_ghost)]
use crate::read::DEEPEST;
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
use crate::shape::*;
#[cfg(verus_keep_ghost)]
use crate::view::*;

verus! {

/// What a value holds nests no deeper than it does.
proof fn lemma_shallower(j: Json)
    ensures
        depth(json(j)) == 1 + deepest(json(j), width(json(j))),
{
    lemma_depth(json(j));
}

/// The deepest of the first `n`, from the deepest of those before.
proof fn lemma_deepest(j: formal::Json, n: nat)
    requires
        n < width(j),
    ensures
        deepest(j, 0) == 0,
        deepest(j, n + 1) == if j is List {
            larger(depth(j->List_0[n as int]), deepest(j, n))
        } else {
            larger(depth(j->Object_0[n as int].1), deepest(j, n))
        },
{
    reveal_with_fuel(form::depth, 2);
    reveal_with_fuel(form::deepest, 3);
}

/// An object that names a member twice is none a module can hold.
proof fn lemma_twice(j: formal::Json, a: int, b: int)
    requires
        j matches formal::Json::Object(of) && 0 <= a < b < of.len() && of[a].0 == of[b].0,
    ensures
        !is_plain(j),
{
    reveal(is_plain);
    let of = j->Object_0;
    if is_plain(j) {
        assert(of[a].0 != of[b].0);
    }
}

/// The larger of two.
spec fn larger(a: nat, b: nat) -> nat {
    if a > b {
        a
    } else {
        b
    }
}

/// Values that hold nothing.
proof fn lemma_shallow(j: formal::Json)
    ensures
        deepest(j, 0) == 0,
{
    reveal_with_fuel(form::deepest, 2);
}

} // verus!

verus! {

/// Whether a number is that of the first member whose key an earlier one has,
/// or none has one.
spec fn repeats_first(of: Seq<(Seq<char>, formal::Json)>, twice: Option<usize>) -> bool {
    match twice {
        Some(i) => {
            &&& i < of.len()
            &&& exists|a: int| 0 <= a < i && (#[trigger] of[a]).0 == of[i as int].0
            &&& forall|a: int, b: int|
                0 <= a < b < i ==> (#[trigger] of[a]).0 != (#[trigger] of[b]).0
        },
        None => forall|a: int, b: int|
            0 <= a < b < of.len() ==> (#[trigger] of[a]).0 != (#[trigger] of[b]).0,
    }
}

} // verus!

/// The first member of an object whose key an earlier one has, found by the
/// keys in order.
#[verus_spec(r =>
    ensures
        repeats_first(members(of@), r),
)]
fn repeated_key(of: &Vec<(String, Json)>) -> Option<usize> {
    let mut names: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            names@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == of@[k].0@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        names.push(of[i].0.clone());
        i += 1;
    }
    let r = repeated(&names);
    proof! {
        let all = members(of@);
        assert(all.len() == names@.len());
        assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).0 == names@[k]@ by {
            assert(all[k] == (of@[k].0@, json(of@[k].1)));
        }
        if let Some(second) = r {
            let a = choose|a: int| 0 <= a < second && (#[trigger] names@[a])@ == names@[second as int]@;
            assert(all[a].0 == all[second as int].0);
        }
        assert forall|a: int, b: int| 0 <= a < b < all.len() && (r matches Some(second) ==> b < second)
            implies (#[trigger] all[a]).0 != (#[trigger] all[b]).0 by {
            assert(names@[a]@ != names@[b]@);
        }
    }
    r
}

/// How deep a value nests, when no object in it names a member twice; or
/// where one does.
#[verus_spec(r =>
    requires
        sized(*j),
        depth(json(*j)) <= DEEPEST,
    ensures
        match r {
            Ok(n) => is_plain(json(*j)) && n == depth(json(*j)),
            Err(_) => !is_plain(json(*j)),
        },
    decreases *j,
)]
fn plain_depth(j: &Json) -> Result<usize, Problem> {
    proof! {
        reveal(is_plain);
        lemma_json(*j);
        lemma_shallower(*j);
        lemma_shallow(json(*j));
    }
    let mut most: usize = 0;
    let mut i: usize = 0;
    match &j.kind {
        Kind::List(of) =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::List(*of),
                    sized(*j),
                    json(*j) == formal::Json::List(jsons(of@)),
                    depth(json(*j)) == 1 + deepest(json(*j), of@.len()),
                    depth(json(*j)) <= DEEPEST,
                    most == deepest(json(*j), i as nat),
                    forall|k: int| 0 <= k < i ==> is_plain(#[trigger] jsons(of@)[k]),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! {
                    reveal(is_plain);
                    lemma_part(json(*j), of@.len(), i as int);
                    lemma_deepest(json(*j), i as nat);
                    assert(jsons(of@)[i as int] == json(of@[i as int]));
                }
                let n = plain_depth(&of[i])?;
                if n > most {
                    most = n;
                }
                i += 1;
            }
        }
        Kind::Object(of) => {
            let twice = repeated_key(of);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::Object(*of),
                    sized(*j),
                    json(*j) == formal::Json::Object(members(of@)),
                    depth(json(*j)) == 1 + deepest(json(*j), of@.len()),
                    depth(json(*j)) <= DEEPEST,
                    most == deepest(json(*j), i as nat),
                    repeats_first(members(of@), twice),
                    twice matches Some(second) ==> i <= second,
                    forall|k: int| 0 <= k < i ==> is_plain((#[trigger] members(of@)[k]).1),
                    forall|a: int, b: int|
                        0 <= a < b < i ==> (#[trigger] members(of@)[a]).0 != (#[trigger] members(of@)[b]).0,
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! {
                    reveal(is_plain);
                    lemma_part(json(*j), of@.len(), i as int);
                    lemma_deepest(json(*j), i as nat);
                    assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
                }
                if let Some(second) = twice {
                    if second == i {
                        proof! {
                            let first = choose|a: int|
                                0 <= a < i && (#[trigger] members(of@)[a]).0 == members(of@)[i as int].0;
                            lemma_twice(json(*j), first, i as int);
                        }
                        return Err(wrong(&of[i].1, "this key stands twice"));
                    }
                }
                let n = plain_depth(&of[i].1)?;
                if n > most {
                    most = n;
                }
                i += 1;
            }
        }
        Kind::Huge(..) => return Err(wrong(j, "a whole number of 64 bits is expected")),
        _ => {}
    }
    Ok(most + 1)
}

/// The module that a JSON value writes.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        sized(*j),
        depth(json(*j)) <= DEEPEST,
    ensures
        match r {
            Ok(it) => form::module_of(json(*j)) == Some(module_of(it)) && named_once(it) && sound(*j),
            Err(_) => form::module_of(json(*j)) is None,
        },
)]
pub(crate) fn module(j: &Json) -> Result<Module, Problem> {
    proof! { reveal(form::module_of); }
    let deep = plain_depth(j)?;
    proof! { lemma_sound(*j); }
    let version = must!(j, "mir", v => v);
    if !says(version, "1.0") {
        return Err(wrong(version, "this reads mir 1.0"));
    }
    keys_of!(
        exactly,
        j,
        "mir",
        "language",
        "profile",
        "plans",
        "once",
        "tokenizers",
        "context",
        "bounds",
        "alert"
    );
    let language = needed(j, "language")?;
    let profile = needed(j, "profile")?;
    let plans = must!(j, "plans", v => plans_by_name(v, deep)?);
    let once = or!(j, "once", v => names(v)?, no_names());
    let tokenizers = or!(j, "tokenizers", v => names_by_name(v)?, no_renames());
    let context = or!(j, "context", v => names(v)?, no_names());
    let bounds = or!(j, "bounds", v => bounds(v)?, no_bounds());
    let alert = must!(j, "alert", v => match v.kind {
        Kind::Null => None,
        _ => Some(alert(v, deep)?),
    });
    proof! {
        assert(each_once(first_names(named_plans_of(plans))));
        assert(each_once(first_names(renames_of(tokenizers))));
    }
    Ok(Module {
        language,
        profile,
        plans,
        once,
        tokenizers,
        context,
        bounds,
        alert,
    })
}

/// The value of the plan or the term of the alert level that a way starts at,
/// and the way; none for a fault in neither.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r matches Some((from, _)) ==> sound(*from) && holds(*j, *from),
)]
fn root_of<'a, 'w>(j: &'a Json, place: &'w Where) -> Option<(&'a Json, &'w Vec<usize>)> {
    match place {
        Where::Module => None,
        Where::Plan(i, way) => {
            let plans = find(j, "plans")?;
            proof! {
                lemma_inside(*plans);
                lemma_holds_places(*plans, *i as int);
            }
            match &plans.kind {
                Kind::Object(of) if *i < of.len() => Some((&of[*i].1, way)),
                _ => None,
            }
        }
        Where::Alert(i, way) => {
            let alert = find(j, "alert")?;
            let terms = terms_of_alert_json(alert);
            if *i < terms.len() {
                Some((terms[*i], way))
            } else {
                None
            }
        }
    }
}

/// Where in the text the part is that a fault is in; the start of the module
/// for a fault in no plan and no term of the alert level.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        starts_at(*j, r),
)]
pub(crate) fn place_of(j: &Json, place: &Where) -> usize {
    match root_of(j, place) {
        Some((from, way)) => {
            proof_with! { Ghost(*j) }
            let part = follow(from, way);
            proof! { assert(starts_at(*part, part.at)); }
            part.at
        }
        None => j.at,
    }
}
