//! A module as a whole, from its text.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, deepest, depth, is_plain, readers, width};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{each_once, well_formed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

use crate::alert::{alert, bounds, no_bounds};
#[cfg(verus_keep_ghost)]
use crate::check::named_once;
use crate::check::{Where, check};
use crate::form::{no_names, no_renames, plans_by_name, says};
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, lemma_json, members, sized};
use crate::module::Module;
#[cfg(verus_keep_ghost)]
use crate::read::DEEPEST;
use crate::read::read_text;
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
        Kind::Object(of) =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::Object(*of),
                    sized(*j),
                    json(*j) == formal::Json::Object(members(of@)),
                    depth(json(*j)) == 1 + deepest(json(*j), of@.len()),
                    depth(json(*j)) <= DEEPEST,
                    most == deepest(json(*j), i as nat),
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
                let mut k: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= i < of@.len(),
                        json(*j) == formal::Json::Object(members(of@)),
                        forall|a: int|
                            0 <= a < k ==> (#[trigger] members(of@)[a]).0 != members(of@)[i as int].0,
                    decreases i - k,
                ))]
                while k < i {
                    if of[k].0.as_str() == of[i].0.as_str() {
                        proof! {
                            lemma_twice(json(*j), k as int, i as int);
                        }
                        return Err(wrong(&of[i].1, "this key stands twice"));
                    }
                    k += 1;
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

/// The module that a text writes: the JSON form of a well-formed one, which
/// nests no deeper than [`DEEPEST`](crate::DEEPEST).
///
/// # Errors
///
/// What is wrong, and where in the text: at least one problem.
#[verus_spec(r =>
    ensures
        match r {
            Ok(it) => named_once(it) && writes(text@, module_of(it)),
            Err(all) => all@.len() > 0 && forall|m: means::Module| !#[trigger] writes(text@, m),
        },
)]
pub fn read(text: &str) -> Result<Module, Vec<Problem>> {
    match read_text(text) {
        Ok(j) => match module(&j) {
            Ok(it) => match check(&it) {
                Ok(()) => Ok(it),
                Err(fault) => {
                    let at = place_of(&j, &fault.place);
                    Err(only(Problem {
                        at,
                        says: fault.says,
                        name: fault.name,
                    }))
                }
            },
            Err(problem) => Err(only(problem)),
        },
        Err(at) => Err(only(Problem {
            at,
            says: "this is no JSON",
            name: None,
        })),
    }
}

verus! {

/// Whether a text is the JSON form of a well-formed module that nests no
/// deeper than what is read.
pub open spec fn writes(text: Seq<char>, m: means::Module) -> bool {
    &&& well_formed(m)
    &&& read_json(text) matches Some(j) && depth(j) <= DEEPEST && form::module_of(j) == Some(m)
}

} // verus!

/// One problem, as a list.
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
#[verus_spec(r =>
    ensures
        r@.len() == 1,
)]
fn only(problem: Problem) -> Vec<Problem> {
    let mut all = Vec::new();
    all.push(problem);
    all
}

/// Where in the text the plan or the alert level is that a fault is in; the
/// start of the module for a fault in neither.
#[verus_spec(
    requires
        sound(*j),
)]
fn place_of(j: &Json, place: &Where) -> usize {
    let part = match place {
        Where::Module => None,
        Where::Plan(i, _) => match find(j, "plans") {
            Some(plans) => match &plans.kind {
                Kind::Object(of) if *i < of.len() => Some(&of[*i].1),
                _ => None,
            },
            None => None,
        },
        Where::Alert(..) => find(j, "alert"),
    };
    match part {
        Some(part) => part.at,
        None => j.at,
    }
}
