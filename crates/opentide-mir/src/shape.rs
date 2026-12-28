//! What the parts of a module's JSON are read with: the members of an object,
//! the keys it may have, names, numbers, durations and options.
//!
//! Each function gives what the one of the same purpose in
//! `opentide_semantics::form` gives, or the place where the text is no module.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, deepest, depth, is_plain};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_once;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word;

use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{holds, json, jsons, lemma_holds_places, lemma_json, members, sized};
use crate::module::{Choice, Open};
use crate::moment;
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
use crate::rules::from_nothing;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;
#[cfg(verus_keep_ghost)]
use crate::view::{
    amount_of, amounts_of, chosen, constants_of, counts_of, limit_of, named, names_of, option_of,
    renames_of, span_of,
};
use crate::words::Worded;

/// Something that is wrong with a module's text.
#[verus_verify]
#[derive(Debug)]
pub struct Problem {
    /// The number of the character where it is.
    pub at: usize,
    /// What it is.
    pub says: &'static str,
    /// The key or the name it is about, where it is about one.
    pub name: Option<String>,
}

/// A problem of a value.
#[verus_spec(r =>
    ensures
        r.at == j.at,
)]
pub(crate) fn wrong(j: &Json, says: &'static str) -> Problem {
    Problem {
        at: j.at,
        says,
        name: None,
    }
}

/// A key that an object must have and has not.
#[verus_spec]
pub(crate) fn lacks(j: &Json, key: &'static str) -> Problem {
    Problem {
        at: j.at,
        says: "a key is missing",
        name: Some(key.to_string()),
    }
}

/// What is under a key that must be there.
macro_rules! must {
    ($j:expr, $key:literal, $v:ident => $read:expr) => {
        match find($j, $key) {
            Some($v) => $read,
            None => return Err(lacks($j, $key)),
        }
    };
}
pub(crate) use must;

/// What is under a key that may be there.
macro_rules! may {
    ($j:expr, $key:literal, $v:ident => $read:expr) => {
        match find($j, $key) {
            Some($v) => Some($read),
            None => None,
        }
    };
}
pub(crate) use may;

/// What is under a key, or its default.
macro_rules! or {
    ($j:expr, $key:literal, $v:ident => $read:expr, $default:expr) => {
        match find($j, $key) {
            Some($v) => $read,
            None => $default,
        }
    };
}
pub(crate) use or;

verus! {

/// Whether a value is a part of another, and one that a module can hold.
pub open spec fn inside(part: Json, of: Json) -> bool {
    sound(part) && depth(json(part)) < depth(json(of))
}

/// A part that a text writes, and that nests less deep.
pub open spec fn within(part: Json, of: Json) -> bool {
    sized(part) && depth(json(part)) < depth(json(of))
}

/// Whether a value is one that a module can hold: every whole number fits 64
/// bits, and no object names a member twice.
pub closed spec fn sound(j: Json) -> bool {
    is_plain(json(j)) && sized(j)
}

/// What makes a value one that a module can hold.
pub(crate) proof fn lemma_sound(j: Json)
    ensures
        sound(j) <==> is_plain(json(j)) && sized(j),
{
}

/// What a value holds nests less deep, and is one that a text writes when the
/// value is.
pub(crate) proof fn lemma_within(j: Json)
    requires
        sized(j),
    ensures
        j.kind matches Kind::List(of) ==> json(j) == formal::Json::List(jsons(of@)) && forall|
            i: int,
        |
            0 <= i < of@.len() ==> within(#[trigger] of@[i], j),
        j.kind matches Kind::Object(of) ==> json(j) == formal::Json::Object(members(of@)) && forall|
            i: int,
        |
            0 <= i < of@.len() ==> within((#[trigger] of@[i]).1, j),
{
    lemma_depth(json(j));
    lemma_json(j);
    match j.kind {
        Kind::List(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies within(#[trigger] of@[i], j) by {
                lemma_part(json(j), of@.len(), i);
                assert(jsons(of@)[i] == json(of@[i]));
            }
        },
        Kind::Object(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies within((#[trigger] of@[i]).1, j) by {
                lemma_part(json(j), of@.len(), i);
                assert(members(of@)[i] == (of@[i].0@, json(of@[i].1)));
            }
        },
        _ => {},
    }
}

/// A value nests one level at least.
pub(crate) proof fn lemma_some_depth(j: formal::Json)
    ensures
        depth(j) >= 1,
{
    reveal(form::depth);
}

/// A value nests one level more than the deepest it holds.
pub(crate) proof fn lemma_depth(j: formal::Json)
    ensures
        depth(j) == 1 + deepest(j, form::width(j)),
{
    reveal_with_fuel(form::depth, 2);
    reveal_with_fuel(form::deepest, 2);
}

/// A part nests less deep than the whole.
pub(crate) proof fn lemma_part(j: formal::Json, n: nat, i: int)
    requires
        0 <= i < n <= form::width(j),
    ensures
        j matches formal::Json::List(of) ==> depth(of[i]) <= deepest(j, n),
        j matches formal::Json::Object(of) ==> depth(of[i].1) <= deepest(j, n),
    decreases n,
{
    reveal_with_fuel(form::depth, 2);
    reveal_with_fuel(form::deepest, 3);
    if i < n - 1 {
        lemma_part(j, (n - 1) as nat, i);
    }
}

/// The values of a list and the members of an object are inside it.
pub(crate) proof fn lemma_inside(j: Json)
    requires
        sound(j),
    ensures
        j.kind matches Kind::List(of) ==> json(j) == formal::Json::List(jsons(of@)) && forall|
            i: int,
        |
            0 <= i < of@.len() ==> inside(#[trigger] of@[i], j),
        j.kind matches Kind::Object(of) ==> json(j) == formal::Json::Object(members(of@)) && forall|
            i: int,
        |
            0 <= i < of@.len() ==> inside((#[trigger] of@[i]).1, j),
        !(j.kind is Huge),
{
    reveal(is_plain);
    lemma_depth(json(j));
    lemma_json(j);
    match j.kind {
        Kind::List(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies inside(#[trigger] of@[i], j) by {
                lemma_part(json(j), of@.len(), i);
                assert(jsons(of@)[i] == json(of@[i]));
                assert(is_plain(json(of@[i])));
                assert(sized(of@[i]));
                assert(depth(json(of@[i])) < depth(json(j)));
            }
        },
        Kind::Object(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies inside((#[trigger] of@[i]).1, j) by {
                lemma_part(json(j), of@.len(), i);
                assert(members(of@)[i] == (of@[i].0@, json(of@[i].1)));
            }
        },
        _ => {},
    }
}

/// A name that no member after a place has is not that of a later one.
proof fn lemma_member(of: Seq<(Seq<char>, formal::Json)>, name: Seq<char>, i: int)
    requires
        -1 <= i < of.len(),
        forall|k: int| i < k < of.len() ==> (#[trigger] of[k]).0 != name,
        i >= 0 ==> of[i].0 == name,
    ensures
        member(of, name) == if i >= 0 {
            Some(of[i].1)
        } else {
            None
        },
    decreases of.len(),
{
    if of.len() > 0 && i < of.len() - 1 {
        assert(of.last() == of[of.len() - 1]);
        assert forall|k: int| i < k < of.len() - 1 implies (#[trigger] of.drop_last()[k]).0
            != name by {
            assert(of.drop_last()[k] == of[k]);
        }
        lemma_member(of.drop_last(), name, i);
    }
}

} // verus!

/// The member of an object that has a name.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Some(v) => get(json(*j), name@) == Some(json(*v)) && inside(*v, *j) && holds(*j, *v),
            None => get(json(*j), name@) is None,
        },
)]
pub(crate) fn find<'a>(j: &'a Json, name: &str) -> Option<&'a Json> {
    proof! { lemma_inside(*j); }
    let Kind::Object(of) = &j.kind else {
        return None;
    };
    let mut i = of.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            j.kind == Kind::Object(*of),
            json(*j) == formal::Json::Object(members(of@)),
            forall|k: int| 0 <= k < of@.len() ==> inside((#[trigger] of@[k]).1, *j),
            forall|k: int| i <= k < of@.len() ==> (#[trigger] members(of@)[k]).0 != name@,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        if of[i].0.as_str() == name {
            proof! {
                lemma_member(members(of@), name@, i as int);
                lemma_holds_places(*j, i as int);
            }
            return Some(&of[i].1);
        }
    }
    proof! { lemma_member(members(of@), name@, -1); }
    None
}

verus! {

/// Some names, each as a text.
pub open spec fn keys(of: Seq<&'static str>) -> Seq<Seq<char>> {
    of.map_values(|name: &'static str| name@)
}

} // verus!

/// Whether a text is one of some names.
#[verus_spec(r =>
    ensures
        r == keys(of@).contains(name@),
)]
fn one_of(name: &str, of: &[&'static str]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] keys(of@)[k] != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == name {
            proof! { assert(keys(of@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// A text is one of two lists when it is in one of them.
proof fn lemma_either(a: Seq<Seq<char>>, b: Seq<Seq<char>>, name: Seq<char>)
    ensures
        (a + b).contains(name) <==> a.contains(name) || b.contains(name),
{
    let both = a + b;
    if a.contains(name) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == name;
        assert(both[i] == name);
    }
    if b.contains(name) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == name;
        assert(both[a.len() + i] == name);
    }
}

} // verus!

/// Refuses a value that is no object with only the keys of these lists.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::exactly(json(*j), keys(first@) + keys(second@) + keys(third@)),
)]
pub(crate) fn has_only(
    j: &Json,
    first: &[&'static str],
    second: &[&'static str],
    third: &[&'static str],
) -> Result<(), Problem> {
    proof! {
        lemma_inside(*j);
        reveal(form::exactly);
    }
    proof_decl! { let ghost all_keys = keys(first@) + keys(second@) + keys(third@); }
    let Kind::Object(all) = &j.kind else {
        return Err(wrong(j, "an object is expected"));
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            json(*j) == formal::Json::Object(members(all@)),
            all_keys == keys(first@) + keys(second@) + keys(third@),
            forall|k: int| 0 <= k < i ==> all_keys.contains((#[trigger] members(all@)[k]).0),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let name = all[i].0.as_str();
        proof! {
            lemma_either(keys(first@), keys(second@), name@);
            lemma_either(keys(first@) + keys(second@), keys(third@), name@);
            assert(members(all@)[i as int].0 == name@);
            assert(json(*j)->Object_0[i as int].0 == name@);
        }
        if !one_of(name, first) && !one_of(name, second) && !one_of(name, third) {
            proof! {
                reveal(form::exactly);
                assert(!all_keys.contains(members(all@)[i as int].0));
                assert(!form::exactly(json(*j), all_keys));
            }
            return Err(wrong(&all[i].1, "this key has no place here"));
        }
        i += 1;
    }
    Ok(())
}

/// Refuses a value that is no object with only these keys.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::exactly(json(*j), keys(of@)),
)]
pub(crate) fn exactly(j: &Json, of: &[&'static str]) -> Result<(), Problem> {
    let none: [&'static str; 0] = [];
    proof! { assert(keys(of@) + keys(none@) + keys(none@) =~= keys(of@)); }
    has_only(j, of, &none, &none)
}

verus! {

/// An object with only some keys has no member but under these.
pub(crate) proof fn lemma_key(j: formal::Json, keys: Seq<Seq<char>>, name: Seq<char>)
    ensures
        form::exactly(j, keys) && get(j, name) is Some ==> keys.contains(name),
{
    reveal(form::exactly);
    if let formal::Json::Object(of) = j {
        lemma_among(of, name);
    }
}

/// A member that is found is one of them.
proof fn lemma_among(of: Seq<(Seq<char>, formal::Json)>, name: Seq<char>)
    ensures
        member(of, name) is Some ==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name,
    decreases of.len(),
{
    if of.len() > 0 {
        if of.last().0 == name {
            assert(of[of.len() - 1].0 == name);
        } else {
            lemma_among(of.drop_last(), name);
            if member(of.drop_last(), name) is Some {
                let i = choose|i: int|
                    0 <= i < of.drop_last().len() && (#[trigger] of.drop_last()[i]).0 == name;
                assert(of[i].0 == name);
            }
        }
    }
}

/// The keys that any node, predicate or term may have.
proof fn lemma_anywhere()
    ensures
        keys(["at", "via", "written"]@) == seq!["at"@, "via"@, "written"@],
        keys(["name", "at", "definition"]@) == seq!["name"@, "at"@, "definition"@],
        keys(["call", "args", "lists"]@) == seq!["call"@, "args"@, "lists"@],
{
    assert(keys(["at", "via", "written"]@) =~= seq!["at"@, "via"@, "written"@]);
    assert(keys(["name", "at", "definition"]@) =~= seq!["name"@, "at"@, "definition"@]);
    assert(keys(["call", "args", "lists"]@) =~= seq!["call"@, "args"@, "lists"@]);
}

} // verus!

/// Refuses what is no expansion around a part: `{"name", "at", "definition"}`.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::exactly(json(*j), seq!["name"@, "at"@, "definition"@]) && form::need(json(*j), "name"@, |v: formal::Json| form::a_name(v)) is Some,
)]
fn expansion(j: &Json) -> Result<(), Problem> {
    proof! { lemma_anywhere(); }
    exactly(j, &["name", "at", "definition"])?;
    match find(j, "name") {
        Some(v) => {
            name(v)?;
            Ok(())
        }
        None => Err(wrong(j, "`name` is missing")),
    }
}

/// Refuses what is no list of expansions.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::is_via(json(*j)),
)]
fn via(j: &Json) -> Result<(), Problem> {
    proof! { lemma_inside(*j); }
    let Kind::List(of) = &j.kind else {
        return Err(wrong(j, "a list is expected"));
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            json(*j) == formal::Json::List(jsons(of@)),
            all_inside(of@, *j),
            forall|k: int| 0 <= k < i ==> form::exactly(#[trigger] jsons(of@)[k], seq!["name"@, "at"@, "definition"@])
                && form::need(jsons(of@)[k], "name"@, |v: formal::Json| form::a_name(v)) is Some,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(json(*j)->List_0[i as int] == json(of@[i as int])); }
        expansion(&of[i])?;
        i += 1;
    }
    Ok(())
}

verus! {

/// What `at`, `via` and `written` must be where they stand.
pub open spec fn has_origin(j: formal::Json) -> bool {
    &&& get(j, "at"@) matches Some(at) ==> form::is_span(at)
    &&& get(j, "via"@) matches Some(via) ==> form::is_via(via)
    &&& get(j, "written"@) matches Some(written) ==> written is Str
}

} // verus!

/// Refuses a part whose `at`, `via` or `written` is none.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> has_origin(json(*j)),
)]
fn origin(j: &Json) -> Result<(), Problem> {
    if let Some(at) = find(j, "at") {
        span(at)?;
    }
    if let Some(of) = find(j, "via") {
        via(of)?;
    }
    if let Some(written) = find(j, "written") {
        text(written)?;
    }
    Ok(())
}

/// Refuses a node, predicate or term with any key but these and those of its
/// origin.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::only(json(*j), keys(of@)),
)]
pub(crate) fn only(j: &Json, of: &[&'static str]) -> Result<(), Problem> {
    let none: [&'static str; 0] = [];
    proof! {
        reveal(form::only);
        lemma_anywhere();
        assert(keys(of@) + keys(none@) =~= keys(of@));
    }
    has_only(j, of, &none, &["at", "via", "written"])?;
    origin(j)
}

/// The same for a call with these options.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::only(json(*j), form::call_keys(keys(of@))),
)]
pub(crate) fn called(j: &Json, of: &[&'static str]) -> Result<(), Problem> {
    proof! {
        reveal(form::only);
        lemma_anywhere();
    }
    has_only(j, &["call", "args", "lists"], of, &["at", "via", "written"])?;
    origin(j)
}

/// Some keys as the definition writes them, for `exactly`, `only` and
/// `called`.
macro_rules! keys_of {
    ($check:ident, $j:expr, $($key:literal),*) => {{
        proof! {
            assert(keys([$($key),*]@) == seq![$($key@),*]) by {
                assert(keys([$($key),*]@) =~= seq![$($key@),*]);
            }
        }
        $check($j, &[$($key),*])?;
    }};
}
pub(crate) use keys_of;

/// Refuses what is no span: `[start, end]`.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::is_span(json(*j)),
)]
pub(crate) fn span(j: &Json) -> Result<(), Problem> {
    proof! {
        lemma_inside(*j);
    }
    if let Kind::List(of) = &j.kind {
        if of.len() == 2 {
            natural(&of[0])?;
            natural(&of[1])?;
            return Ok(());
        }
    }
    Err(wrong(j, "a span is [start, end]"))
}

/// A whole number from 0.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(n) => form::natural(json(*j)) == Some(n as nat),
            Err(_) => form::natural(json(*j)) is None,
        },
)]
pub(crate) fn natural(j: &Json) -> Result<u64, Problem> {
    proof! { lemma_inside(*j); }
    if let Kind::Int(n) = j.kind {
        if let Ok(n) = u64::try_from(n) {
            return Ok(n);
        }
    }
    Err(wrong(j, "a whole number from 0 is expected"))
}

/// A whole number.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(n) => form::whole_number(json(*j)) == Some(n as int),
            Err(_) => form::whole_number(json(*j)) is None,
        },
)]
pub(crate) fn whole_number(j: &Json) -> Result<i64, Problem> {
    proof! { lemma_inside(*j); }
    match j.kind {
        Kind::Int(n) => Ok(n),
        _ => Err(wrong(j, "a whole number is expected")),
    }
}

/// A text.
#[verus_spec(r =>
    ensures
        match r {
            Ok(s) => form::a_text(json(*j)) == Some(s@),
            Err(_) => form::a_text(json(*j)) is None,
        },
)]
pub(crate) fn text(j: &Json) -> Result<String, Problem> {
    match &j.kind {
        Kind::Str(s) => Ok(s.clone()),
        _ => Err(wrong(j, "a text is expected")),
    }
}

/// A name: a text that is not empty.
#[verus_spec(r =>
    ensures
        match r {
            Ok(s) => form::a_name(json(*j)) == Some(s@),
            Err(_) => form::a_name(json(*j)) is None,
        },
)]
pub(crate) fn name(j: &Json) -> Result<String, Problem> {
    match &j.kind {
        Kind::Str(s) if !s.is_empty() => Ok(s.clone()),
        _ => Err(wrong(j, "a name is expected, a text that is not empty")),
    }
}

/// A number.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(v) => form::a_number(json(*j)) == Some(value_of(v)),
            Err(_) => form::a_number(json(*j)) is None,
        },
)]
pub(crate) fn number(j: &Json) -> Result<Value, Problem> {
    proof! { lemma_inside(*j); }
    match j.kind {
        Kind::Int(n) => Ok(Value::Int(n)),
        Kind::Real(bits) => Ok(Value::Real(bits)),
        _ => Err(wrong(j, "a number is expected")),
    }
}

/// A duration.
#[verus_spec(r =>
    ensures
        match r {
            Ok(n) => form::a_duration(json(*j)) == Some(n as int),
            Err(_) => form::a_duration(json(*j)) is None,
        },
)]
pub(crate) fn duration(j: &Json) -> Result<i64, Problem> {
    proof! { reveal(form::a_duration); }
    if let Kind::Str(s) = &j.kind {
        if let Some(n) = moment::duration(s.as_str()) {
            return Ok(n);
        }
    }
    Err(wrong(j, "a duration such as 1h30m is expected"))
}

/// A number or a duration.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(v) => form::number_or_duration(json(*j)) == Some(value_of(v)),
            Err(_) => form::number_or_duration(json(*j)) is None,
        },
)]
pub(crate) fn number_or_duration(j: &Json) -> Result<Value, Problem> {
    proof! {
        reveal(form::number_or_duration);
        reveal(form::a_duration);
    }
    match duration(j) {
        Ok(n) => Ok(Value::Duration(n)),
        Err(_) => number(j),
    }
}

/// A duration that is not negative.
#[verus_spec(r =>
    ensures
        match r {
            Ok(n) => form::a_length(json(*j)) == Some(n as int),
            Err(_) => form::a_length(json(*j)) is None,
        },
)]
pub(crate) fn length(j: &Json) -> Result<i64, Problem> {
    proof! { reveal(form::a_length); }
    let n = duration(j)?;
    if let Kind::Str(s) = &j.kind {
        if moment::is_negative(s.as_str()) {
            return Err(wrong(j, "a length is not negative"));
        }
    }
    Ok(n)
}

/// A number or a duration that is not negative.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(v) => form::number_or_length(json(*j)) == Some(value_of(v)),
            Err(_) => form::number_or_length(json(*j)) is None,
        },
)]
pub(crate) fn number_or_length(j: &Json) -> Result<Value, Problem> {
    proof! { reveal(form::number_or_length); }
    match length(j) {
        Ok(n) => Ok(Value::Duration(n)),
        Err(problem) => {
            let Ok(v) = number(j) else {
                return Err(problem);
            };
            if from_nothing(&v) {
                Ok(v)
            } else {
                Err(wrong(j, "a length is not negative"))
            }
        }
    }
}

/// The word of an option.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(w) => form::word_of::<T>(json(*j)) == Some(w),
            Err(_) => form::word_of::<T>(json(*j)) is None,
        },
)]
pub(crate) fn word<T: Worded>(j: &Json) -> Result<T, Problem> {
    match T::read(j) {
        Some(w) => Ok(w),
        None => Err(wrong(j, "this option has no such value")),
    }
}

/// Refuses what does not say who set a limit.
#[verus_spec(r =>
    ensures
        r is Ok <==> form::set_by(json(*j)) is Some,
)]
pub(crate) fn set_by(j: &Json) -> Result<(), Problem> {
    if let Kind::Str(s) = &j.kind {
        let s = s.as_str();
        if s == "rule" || s == "default" || s == "engine" {
            return Ok(());
        }
    }
    Err(wrong(j, "a limit is set by rule, default or engine"))
}

verus! {

/// Two ways to read one thing give one list.
pub(crate) proof fn lemma_same<T>(j: formal::Json, one: spec_fn(formal::Json) -> Option<T>)
    ensures
        forall|other: spec_fn(formal::Json) -> Option<T>|
            (forall|x: formal::Json| #[trigger] other(x) == one(x)) ==> #[trigger] form::all_of(
                j,
                other,
            ) == form::all_of(j, one),
{
    assert forall|other: spec_fn(formal::Json) -> Option<T>|
        (forall|x: formal::Json| #[trigger] other(x) == one(x)) implies #[trigger] form::all_of(
        j,
        other,
    ) == form::all_of(j, one) by {
        if let formal::Json::List(of) = j {
            assert(form::all_of(j, one) is Some ==> form::all_of(j, other) is Some && form::all_of(
                j,
                other,
            )->0 =~= form::all_of(j, one)->0);
            assert(form::all_of(j, other) is Some ==> forall|i: int|
                0 <= i < of.len() ==> one(#[trigger] of[i]) == other(of[i]));
        }
    }
}

/// Whether every value of a list is inside what holds it.
pub open spec fn all_inside(of: Seq<Json>, j: Json) -> bool {
    forall|k: int| 0 <= k < of.len() ==> inside(#[trigger] of[k], j)
}

/// What the first values of a list were read as.
pub open spec fn first_are<T>(
    of: Seq<formal::Json>,
    read: spec_fn(formal::Json) -> Option<T>,
    all: Seq<T>,
) -> bool {
    all.len() <= of.len() && forall|k: int|
        0 <= k < all.len() ==> read(#[trigger] of[k]) == Some(all[k])
}

/// All of them are the list.
pub(crate) proof fn lemma_all_are<T>(
    of: Seq<formal::Json>,
    read: spec_fn(formal::Json) -> Option<T>,
    all: Seq<T>,
)
    requires
        first_are(of, read, all),
        all.len() == of.len(),
    ensures
        form::all_of(formal::Json::List(of), read) == Some(all),
{
    assert(form::all_of(formal::Json::List(of), read)->0 =~= all);
}

/// Whether every member's value is inside what holds it.
pub open spec fn members_inside(of: Seq<(String, Json)>, j: Json) -> bool {
    forall|k: int| 0 <= k < of.len() ==> inside((#[trigger] of[k]).1, j)
}

/// What the first members of an object were read as.
pub open spec fn first_members_are<T>(
    of: Seq<(Seq<char>, formal::Json)>,
    read: spec_fn(formal::Json) -> Option<T>,
    all: Seq<(Seq<char>, T)>,
) -> bool {
    all.len() <= of.len() && forall|k: int|
        0 <= k < all.len() ==> read((#[trigger] of[k]).1) == Some(all[k].1) && of[k].0 == all[k].0
}

/// Members read one by one are the values by their names: a key stands once.
pub(crate) proof fn lemma_named<T>(
    j: formal::Json,
    read: spec_fn(formal::Json) -> Option<T>,
    all: Seq<(Seq<char>, T)>,
)
    requires
        is_plain(j),
        j matches formal::Json::Object(of) && of.len() == all.len() && first_members_are(
            of,
            read,
            all,
        ),
    ensures
        form::by_names(j, read) == Some(named(all)),
{
    reveal(is_plain);
    let of = j->Object_0;
    let names = Seq::new(all.len(), |i: int| all[i].0);
    assert(of.map_values(|m: (Seq<char>, formal::Json)| m.0) =~= names);
    let given = form::by_names(j, read)->0;
    assert forall|name: Seq<char>| #[trigger] names.to_set().contains(name) implies given[name]
        == named(all)[name] by {
        assert(names.contains(name));
        let n = choose|n: int| 0 <= n < names.len() && names[n] == name;
        assert(all[n].0 == name);
        crate::view::lemma_first_at(all, name);
        let i = crate::view::first_at(all, name);
        assert(of[i].0 == name);
        assert forall|k: int| i < k < of.len() implies (#[trigger] of[k]).0 != name by {
            assert(of[i].0 != of[k].0);
        }
        lemma_member(of, name, i);
    }
    assert(given =~= named(all));
}

/// No names, no values.
pub(crate) proof fn lemma_none_named<T>(all: Seq<(Seq<char>, T)>)
    requires
        all.len() == 0,
    ensures
        named(all) == Map::<Seq<char>, T>::empty(),
{
    assert(named(all) =~= Map::<Seq<char>, T>::empty());
}

} // verus!

/// A list of things that one function reads: `$item` reads one, `$read` is
/// what the definition has for it, `$view` what a value is to the definition,
/// and `$views` what a list of them is.
macro_rules! list {
    (
        $(#[$doc:meta])*
        $name:ident[$($g:tt)*]($($deep:ident, $rank:literal)?) -> $of:ty,
        $item:ident, $read:expr, $j:ident => $spec:expr, $v:ident => $view:expr, $all:ident => $views:expr
    ) => {
        $(#[$doc])*
        #[verus_spec(r =>
            requires
                sound(*$j),
                $(depth(json(*$j)) <= $deep + 1,)?
            ensures
                match r {
                    Ok($all) => $spec == Some($views),
                    Err(_) => $spec is None,
                },
            $(decreases $deep, $rank as int,)?
        )]
        pub(crate) fn $name $($g)* ($j: &Json, $($deep: usize)?) -> Result<Vec<$of>, Problem> {
            proof! {
                lemma_inside(*$j);
                lemma_same(json(*$j), $read);
            }
            proof_decl! { let ghost read = $read; }
            let Kind::List(of) = &$j.kind else {
                return Err(wrong($j, "a list is expected"));
            };
            let mut $all: Vec<$of> = Vec::new();
            proof_decl! { let ghost mut before = $views; }
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    $(depth(json(*$j)) <= $deep + 1,)?
                    json(*$j) == formal::Json::List(jsons(of@)),
                    all_inside(of@, *$j),
                    read == $read,
                    $spec == form::all_of(json(*$j), read),
                    before == $views,
                    before.len() == i,
                    first_are(jsons(of@), read, before),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! { assert(read(jsons(of@)[i as int]) == read(json(of@[i as int]))); }
                let one = $item(&of[i], $($deep)?)?;
                proof_decl! {
                    let ghost next = { let $v = one; $view };
                    let ghost read_as = before.push(next);
                }
                $all.push(one);
                i += 1;
                proof! {
                    assert($views =~= read_as);
                    before = read_as;
                }
            }
            proof! { lemma_all_are(jsons(of@), read, before); }
            Ok($all)
        }
    };
}
pub(crate) use list;

list! {
    /// Names.
    names[]() -> String, name, |v: formal::Json| form::a_name(v), j => form::names(json(*j)), v => v.view(), all => names_of(all)
}
list! {
    /// Words of an option.
    word_list[<T: Worded>]() -> T, word, |v: formal::Json| form::word_of::<T>(v), j => form::all_of(json(*j), |v: formal::Json| form::word_of::<T>(v)), v => v, all => all.view()
}

verus! {

/// What the members of an object give has each name once.
pub(crate) proof fn lemma_once<T>(
    j: formal::Json,
    read: spec_fn(formal::Json) -> Option<T>,
    before: Seq<(Seq<char>, T)>,
)
    requires
        is_plain(j),
        j matches formal::Json::Object(of) && before.len() == of.len() && first_members_are(
            of,
            read,
            before,
        ),
    ensures
        each_once(first_names(before)),
{
    reveal(is_plain);
    let of = j->Object_0;
    reveal(each_once);
    assert(first_names(before).len() == before.len());
    assert forall|a: int, b: int| 0 <= a < b < before.len() implies #[trigger] first_names(
        before,
    )[a] != #[trigger] first_names(before)[b] by {
        assert(before[a].0 == of[a].0 && before[b].0 == of[b].0);
        assert(of[a].0 != of[b].0);
    }
}

} // verus!

/// An object whose keys are names: `$item` reads a value, `$read` is what the
/// definition has for it, `$view` what one is to the definition, and `$views`
/// what the pairs of them are.
macro_rules! by_name {
    (
        $(#[$doc:meta])*
        $name:ident($($deep:ident, $rank:literal)?) -> $of:ty,
        $item:ident, $read:expr, $j:ident => $spec:expr, $v:ident => $view:expr, $all:ident => $views:expr
    ) => {
        $(#[$doc])*
        #[verus_spec(r =>
            requires
                sound(*$j),
                $(depth(json(*$j)) <= $deep + 1,)?
            ensures
                match r {
                    Ok($all) => $spec == Some(named($views)) && each_once(first_names($views)),
                    Err(_) => $spec is None,
                },
            $(decreases $deep, $rank as int,)?
        )]
        pub(crate) fn $name($j: &Json, $($deep: usize)?) -> Result<Vec<(String, $of)>, Problem> {
            proof! { lemma_inside(*$j); }
            proof_decl! { let ghost read = $read; }
            let Kind::Object(of) = &$j.kind else {
                return Err(wrong($j, "an object is expected"));
            };
            let mut $all: Vec<(String, $of)> = Vec::new();
            proof_decl! { let ghost mut before = $views; }
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    $(depth(json(*$j)) <= $deep + 1,)?
                    json(*$j) == formal::Json::Object(members(of@)),
                    members_inside(of@, *$j),
                    read == $read,
                    $spec == form::by_names(json(*$j), read),
                    before == $views,
                    before.len() == i,
                    first_members_are(members(of@), read, before),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! { assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1))); }
                let one = $item(&of[i].1, $($deep)?)?;
                proof_decl! {
                    let ghost next = { let $v = one; $view };
                    let ghost read_as = before.push((of@[i as int].0@, next));
                }
                $all.push((of[i].0.clone(), one));
                i += 1;
                proof! {
                    assert($views =~= read_as);
                    before = read_as;
                }
            }
            proof! {
                lemma_sound(*$j);
                lemma_named(json(*$j), read, before);
                lemma_once(json(*$j), read, before);
            }
            Ok($all)
        }
    };
}
pub(crate) use by_name;

by_name! {
    /// Names by names.
    names_by_name() -> String, name, |v: formal::Json| form::a_name(v),
    j => form::names_by_name(json(*j)), v => v.view(), all => renames_of(all)
}

/// A name, or two and more in a list.
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(all) => form::one_or_more_names(json(*j)) == Some(names_of(all)),
            Err(_) => form::one_or_more_names(json(*j)) is None,
        },
)]
pub(crate) fn one_or_more_names(j: &Json) -> Result<Vec<String>, Problem> {
    if let Kind::Str(_) = &j.kind {
        let one = name(j)?;
        let mut all: Vec<String> = Vec::new();
        proof_decl! { let ghost given = seq![one@]; }
        all.push(one);
        proof! { assert(names_of(all) =~= given); }
        return Ok(all);
    }
    let all = names(j)?;
    if all.len() < 2 {
        return Err(wrong(j, "a name is expected, or two and more"));
    }
    Ok(all)
}

/// An option, a limit or an order that is set or open: `$item` reads what it
/// is set to, `$list` the candidates.
macro_rules! choice {
    (
        $(#[$doc:meta])*
        $name:ident[$($g:tt)*]($($deep:ident, $rank:literal)?) -> $of:ty,
        $item:ident, $list:ident, $read:expr, $j:ident => $spec:expr, $c:ident => $view:expr
    ) => {
        $(#[$doc])*
        #[verus_spec(r =>
            requires
                sound(*$j),
                $(depth(json(*$j)) <= $deep + 1,)?
            ensures
                match r {
                    Ok($c) => $spec == Some($view),
                    Err(_) => $spec is None,
                },
            $(decreases $deep, $rank as int,)?
        )]
        pub(crate) fn $name $($g)* ($j: &Json, $($deep: usize)?) -> Result<Choice<$of>, Problem> {
            let Some(of) = find($j, "open") else {
                return Ok(Choice::Set($item($j, $($deep)?)?));
            };
            keys_of!(only, $j, "open", "id", "reason", "example");
            let id = needed($j, "id")?;
            if let Kind::Str(any) = &of.kind {
                if any.as_str() == "any" {
                    return Ok(Choice::Open(Open { id, candidates: None }));
                }
            }
            proof! { lemma_same(json(*of), $read); }
            let all = $list(of, $($deep)?)?;
            if all.len() < 2 {
                return Err(wrong(of, "two candidates at least are expected, or `any`"));
            }
            Ok(Choice::Open(Open { id, candidates: Some(all) }))
        }
    };
}
pub(crate) use choice;

/// A name under a key that must be there.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(s) => form::need(json(*j), key@, |v: formal::Json| form::a_name(v)) == Some(s@),
            Err(_) => form::need(json(*j), key@, |v: formal::Json| form::a_name(v)) is None,
        },
)]
pub(crate) fn needed(j: &Json, key: &str) -> Result<String, Problem> {
    match find(j, key) {
        Some(v) => name(v),
        None => Err(wrong(j, "a name is missing here")),
    }
}

choice! {
    /// An option: a word, or open.
    option[<T: Worded>]() -> T, word, word_list,
    |v: formal::Json| form::word_of::<T>(v), j => form::option::<T>(json(*j)), c => chosen(c)
}
choice! {
    /// An option that is a name.
    name_option[]() -> String, name, names,
    |v: formal::Json| form::a_name(v), j => form::name_option(json(*j)), c => option_of(c)
}
list! {
    /// Texts.
    texts[]() -> String, text, |v: formal::Json| form::a_text(v), j => form::all_of(json(*j), |v: formal::Json| form::a_text(v)), v => v.view(), all => names_of(all)
}
choice! {
    /// An option that is any text.
    text_option[]() -> String, text, texts,
    |v: formal::Json| form::a_text(v), j => form::text_option(json(*j)), c => option_of(c)
}
list! {
    /// Whole numbers from 0.
    naturals[]() -> u64, natural, |v: formal::Json| form::natural(v), j => form::all_of(json(*j), |v: formal::Json| form::natural(v)), v => v as nat, all => counts_of(all)
}
list! {
    /// Durations that are not negative.
    lengths[]() -> i64, length, |v: formal::Json| form::a_length(v), j => form::all_of(json(*j), |v: formal::Json| form::a_length(v)), v => v as int, all => amounts_of(all)
}
list! {
    /// Numbers and durations that are not negative.
    extents[]() -> Value, number_or_length, |v: formal::Json| form::number_or_length(v), j => form::all_of(json(*j), |v: formal::Json| form::number_or_length(v)), v => value_of(v), all => constants_of(all)
}
list! {
    /// Numbers and durations.
    distances[]() -> Value, number_or_duration, |v: formal::Json| form::number_or_duration(v), j => form::all_of(json(*j), |v: formal::Json| form::number_or_duration(v)), v => value_of(v), all => constants_of(all)
}
choice! {
    /// How many, set or open.
    count_choice[]() -> u64, natural, naturals,
    |v: formal::Json| form::natural(v), j => form::choice(json(*j), |v: formal::Json| form::natural(v)), c => limit_of(c)
}
choice! {
    /// How long, set or open.
    lasting_choice[]() -> i64, length, lengths,
    |v: formal::Json| form::a_length(v), j => form::choice(json(*j), |v: formal::Json| form::a_length(v)), c => span_of(c)
}
choice! {
    /// How far and not negative, set or open.
    extent_choice[]() -> Value, number_or_length, extents,
    |v: formal::Json| form::number_or_length(v), j => form::choice(json(*j), |v: formal::Json| form::number_or_length(v)), c => amount_of(c)
}
choice! {
    /// How far, set or open.
    amount_choice[]() -> Value, number_or_duration, distances,
    |v: formal::Json| form::number_or_duration(v), j => form::choice(json(*j), |v: formal::Json| form::number_or_duration(v)), c => amount_of(c)
}

/// A limit: the bare value, or `{"value", "from"}` where the query's text does
/// not state it.
macro_rules! limit {
    (
        $(#[$doc:meta])*
        $name:ident -> $of:ty, $item:ident, $choice:ident, $read:expr, $j:ident => $spec:expr, $c:ident => $view:expr
    ) => {
        $(#[$doc])*
        #[verus_spec(r =>
            requires
                sound(*$j),
            ensures
                match r {
                    Ok($c) => $spec == Some($view),
                    Err(_) => $spec is None,
                },
        )]
        pub(crate) fn $name($j: &Json) -> Result<Choice<$of>, Problem> {
            proof! {
                reveal(form::$name);
                if let formal::Json::Object(_) = json(*$j) {
                    if let Some(of) = get(json(*$j), "open"@) {
                        lemma_same(of, $read);
                    }
                }
            }
            let Some(from) = find($j, "from") else {
                return $choice($j);
            };
            keys_of!(exactly, $j, "value", "from");
            set_by(from)?;
            Ok(Choice::Set(must!($j, "value", v => $item(v)?)))
        }
    };
}

limit! {
    /// A limit that counts.
    count -> u64, natural, count_choice, |v: formal::Json| form::natural(v), j => form::count(json(*j)), c => limit_of(c)
}
limit! {
    /// A limit that is a duration, and not negative.
    lasting -> i64, length, lasting_choice, |v: formal::Json| form::a_length(v), j => form::lasting(json(*j)), c => span_of(c)
}
limit! {
    /// A limit that is a number or a duration, and not negative.
    extent -> Value, number_or_length, extent_choice, |v: formal::Json| form::number_or_length(v), j => form::extent(json(*j)), c => amount_of(c)
}
limit! {
    /// The same where it may be negative, or has to be above 0.
    amount -> Value, number_or_duration, amount_choice, |v: formal::Json| form::number_or_duration(v), j => form::amount(json(*j)), c => amount_of(c)
}
