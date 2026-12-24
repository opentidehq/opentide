//! The canonical form of a module's JSON, as `opentide_semantics::canonical`
//! has it: its members in the order of their names, without what says nothing
//! and without the defaults (specs/mir.md, "JSON form"; theorem M4).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{
    by_name, by_units, canonical, canonical_items, canonical_member, canonical_members, default_of,
    get, has_key, holds_a_constant, is_said, later_default, named_members, ordered_items,
    ordered_json, ordered_members, placed, said, test_default, utf16,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::ordered::{lemma_by_rank, lemma_place, rank};
#[cfg(verus_keep_ghost)]
use opentide_semantics::still::lemma_member_is_plain;

use crate::form::{case_matters, says};
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, lemma_json, members, sized};
use crate::read::characters;
use crate::shape::find;
#[cfg(verus_keep_ghost)]
use crate::shape::{lemma_inside, lemma_sound, sound};

/// Where a character stands in the order of UTF-16 code units: those past
/// 65535 are before the last of the others.
#[verus_spec(r =>
    ensures
        r as int == rank(c),
)]
fn place_of_character(c: char) -> u32 {
    let n = c as u32;
    if n < 0xd800 {
        n
    } else if n < 0x1_0000 {
        n + 0x11_0000
    } else {
        n
    }
}

/// Whether a name comes after another.
#[verus_spec(r =>
    ensures
        r == (by_units(utf16(name@), utf16(other@)) is After),
)]
fn comes_after(name: &str, other: &str) -> bool {
    let (x, y) = (characters(name), characters(other));
    let mut i: usize = 0;
    proof! {
        assert(x@.skip(0) =~= x@);
        assert(y@.skip(0) =~= y@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            x@ == name@,
            y@ == other@,
            i <= x@.len(),
            i <= y@.len(),
            by_units(utf16(x@), utf16(y@)) == by_units(utf16(x@.skip(i as int)), utf16(y@.skip(i as int))),
        ensures
            i <= x@.len(),
            i <= y@.len(),
            i == x@.len() || i == y@.len(),
            by_units(utf16(x@), utf16(y@)) == by_units(utf16(x@.skip(i as int)), utf16(y@.skip(i as int))),
        decreases x@.len() - i,
    ))]
    loop {
        if i >= x.len() || i >= y.len() {
            break;
        }
        proof! {
            let (p, q) = (x@.skip(i as int), y@.skip(i as int));
            lemma_by_rank(p, q);
            assert(p[0] == x@[i as int] && q[0] == y@[i as int]);
            assert(p.skip(1) =~= x@.skip(i + 1));
            assert(q.skip(1) =~= y@.skip(i + 1));
        }
        if x[i] != y[i] {
            return place_of_character(x[i]) > place_of_character(y[i]);
        }
        i += 1;
    }
    proof! { lemma_by_rank(x@.skip(i as int), y@.skip(i as int)); }
    x.len() > y.len()
}

/// Puts a member in its place among those in the order of their names.
#[verus_spec(
    requires
        old(all)@.len() < usize::MAX,
    ensures
        members(final(all)@) == placed(members(old(all)@), (name@, json(v))),
        final(all)@.len() == old(all)@.len() + 1,
        (forall|k: int| 0 <= k < old(all)@.len() ==> sized((#[trigger] old(all)@[k]).1)) && sized(v)
            ==> forall|k: int| 0 <= k < final(all)@.len() ==> sized((#[trigger] final(all)@[k]).1),
)]
fn put(all: &mut Vec<(String, Json)>, name: String, v: Json) {
    proof_decl! { let ghost one = (name@, json(v)); }
    let mut i = all.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            i <= all@.len(),
            all@ == old(all)@,
            one.0 == name@,
            forall|k: int| i <= k < all@.len() ==> by_units(utf16((#[trigger] members(all@)[k]).0), utf16(one.0)) is After,
        ensures
            i <= all@.len(),
            all@ == old(all)@,
            forall|k: int| i <= k < all@.len() ==> by_units(utf16((#[trigger] members(all@)[k]).0), utf16(one.0)) is After,
            i > 0 ==> !(by_units(utf16(members(all@)[i - 1].0), utf16(one.0)) is After),
        decreases i,
    ))]
    loop {
        if i == 0 || !comes_after(all[i - 1].0.as_str(), name.as_str()) {
            break;
        }
        i -= 1;
    }
    proof! { lemma_place(members(all@), one, i as int); }
    all.insert(i, (name, v));
    proof! {
        assert(members(all@) =~= members(old(all)@).insert(i as int, one));
        assert forall|k: int| 0 <= k < all@.len() implies #[trigger] all@[k] == if k < i {
            old(all)@[k]
        } else if k == i {
            (name, v)
        } else {
            old(all)@[k - 1]
        } by {}
    }
}

verus! {

/// One more of some members, in the order of their names.
proof fn lemma_next(of: Seq<(Seq<char>, formal::Json)>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        by_name(of.take(i + 1)) == placed(by_name(of.take(i)), of[i]),
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
}

/// One more of those that the canonical form may have.
proof fn lemma_next_said(j: formal::Json, of: Seq<(Seq<char>, formal::Json)>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        by_name(said(j, of.take(i + 1))) == if is_said(j, of[i]) {
            placed(by_name(said(j, of.take(i))), of[i])
        } else {
            by_name(said(j, of.take(i)))
        },
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
    let had = said(j, of.take(i));
    assert(had.push(of[i]).drop_last() =~= had);
}

/// None of them, and all of them.
proof fn lemma_ends(j: formal::Json, of: Seq<(Seq<char>, formal::Json)>)
    ensures
        of.take(0) == Seq::<(Seq<char>, formal::Json)>::empty(),
        of.take(of.len() as int) == of,
        by_name(of.take(0)) == Seq::<(Seq<char>, formal::Json)>::empty(),
        by_name(said(j, of.take(0))) == Seq::<(Seq<char>, formal::Json)>::empty(),
{
    assert(of.take(0) =~= Seq::empty());
    assert(of.take(of.len() as int) =~= of);
}

} // verus!

/// A value as it is, but for the order of the members of every object.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        json(r) == ordered_json(json(*j)),
        sized(r),
    decreases *j,
)]
fn ordered(j: &Json) -> Json {
    proof! { lemma_inside(*j); }
    let kind = match &j.kind {
        Kind::Null => Kind::Null,
        Kind::Bool(b) => Kind::Bool(*b),
        Kind::Int(n) => Kind::Int(*n),
        Kind::Huge(minus, digits) => Kind::Huge(*minus, digits.clone()),
        Kind::Real(bits) => Kind::Real(*bits),
        Kind::Str(s) => Kind::Str(s.clone()),
        Kind::List(of) => {
            let mut all: Vec<Json> = Vec::new();
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::List(*of),
                    json(*j) == formal::Json::List(jsons(of@)),
                    forall|k: int| 0 <= k < of@.len() ==> sound(#[trigger] of@[k]),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> sized(#[trigger] all@[k]) && json(all@[k]) == ordered_json(json(of@[k])),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                all.push(ordered(&of[i]));
                i += 1;
            }
            proof! { assert(jsons(all@) =~= ordered_items(json(*j))); }
            Kind::List(all)
        }
        Kind::Object(of) => {
            proof_decl! { let ghost whole = ordered_members(json(*j)); }
            proof! { lemma_ends(json(*j), whole); }
            let mut all: Vec<(String, Json)> = Vec::new();
            let mut i: usize = 0;
            proof! { assert(members(all@) =~= by_name(whole.take(0))); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::Object(*of),
                    json(*j) == formal::Json::Object(members(of@)),
                    whole == ordered_members(json(*j)),
                    whole.len() == of@.len(),
                    forall|k: int| 0 <= k < of@.len() ==> sound((#[trigger] of@[k]).1),
                    all@.len() == i,
                    forall|k: int| 0 <= k < all@.len() ==> sized((#[trigger] all@[k]).1),
                    members(all@) == by_name(whole.take(i as int)),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                let v = ordered(&of[i].1);
                proof! {
                    lemma_next(whole, i as int);
                    assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
                }
                put(&mut all, of[i].0.clone(), v);
                i += 1;
            }
            Kind::Object(all)
        }
    };
    let out = Json { at: j.at, kind };
    proof! { lemma_json(out); }
    out
}

/// Whether an object has this word under a key.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r == (get(json(*j), key@) == Some(formal::Json::Str(word@))),
)]
fn tells(j: &Json, key: &str, word: &str) -> bool {
    match find(j, key) {
        Some(v) => says(v, word),
        None => false,
    }
}

/// Whether an object has a key.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r == has_key(json(*j), key@),
)]
pub(crate) fn has(j: &Json, key: &str) -> bool {
    find(j, key).is_some()
}

/// Whether a value is this one of the two truths.
#[verus_spec(r =>
    ensures
        r == (json(*j) == formal::Json::Bool(b)),
)]
fn is_bool(j: &Json, b: bool) -> bool {
    match &j.kind {
        Kind::Bool(it) => *it == b,
        _ => false,
    }
}

/// Whether a value is this number.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r == (json(*j) == formal::Json::Int(n as int)),
)]
fn is_int(j: &Json, n: i64) -> bool {
    proof! { lemma_inside(*j); }
    match &j.kind {
        Kind::Int(it) => *it == n,
        _ => false,
    }
}

/// Whether a value is the list of nothing.
#[verus_spec(r =>
    ensures
        r == (json(*j) == formal::Json::List(Seq::empty())),
)]
fn is_nothing(j: &Json) -> bool {
    proof! { lemma_json(*j); }
    match &j.kind {
        Kind::List(of) => {
            proof! {
                assert(jsons(of@).len() == of@.len());
                assert(of@.len() == 0 ==> jsons(of@) =~= Seq::empty());
            }
            of.is_empty()
        }
        _ => false,
    }
}

/// Whether a value is the trigger of a rule that says none: more rows than 0.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r == (json(*j) == formal::Json::Object(seq![("count"@, formal::Json::Int(0)), ("op"@, formal::Json::Str("gt"@))])),
)]
fn is_any_row(j: &Json) -> bool {
    proof! { lemma_inside(*j); }
    match &j.kind {
        Kind::Object(of) => {
            proof_decl! {
                let ghost usual = seq![("count"@, formal::Json::Int(0)), ("op"@, formal::Json::Str("gt"@))];
            }
            if of.len() != 2 {
                proof! { assert(members(of@).len() != usual.len()); }
                return false;
            }
            proof! {
                assert(members(of@)[0] == (of@[0].0@, json(of@[0].1)));
                assert(members(of@)[1] == (of@[1].0@, json(of@[1].1)));
                assert(usual[0] == ("count"@, formal::Json::Int(0)));
                assert(usual[1] == ("op"@, formal::Json::Str("gt"@)));
            }
            let r = of[0].0.as_str() == "count"
                && is_int(&of[0].1, 0)
                && of[1].0.as_str() == "op"
                && says(&of[1].1, "gt");
            proof! { assert(r ==> members(of@) =~= usual); }
            r
        }
        _ => false,
    }
}

/// Whether a member of a test holds its default.
#[verus_spec(r =>
    requires
        sound(*j),
        sound(*v),
    ensures
        r == (test_default(json(*j), name@) == Some(json(*v))),
)]
fn is_test_default(j: &Json, name: &str, v: &Json) -> bool {
    proof! { reveal_strlit(""); assert(""@ =~= Seq::empty()); }
    if name == "match" || name == "elements" {
        says(v, "any")
    } else if name == "negated" {
        is_bool(v, false)
    } else if name == "case" && !case_matters(j) {
        says(v, "exact")
    } else if name == "flags" {
        says(v, "")
    } else if name == "wildcards" {
        says(v, "*?")
    } else {
        false
    }
}

/// Whether a member of an object holds its default.
#[verus_spec(r =>
    requires
        sound(*j),
        sound(*v),
    ensures
        r == (default_of(json(*j), name@) == Some(json(*v))),
)]
fn is_default(j: &Json, name: &str, v: &Json) -> bool {
    let read = tells(j, "node", "source") || tells(j, "node", "alerts");
    let keep = tells(j, "node", "keep");
    let sequence = tells(j, "node", "sequence");
    let cast = tells(j, "call", "cast");
    if read && name == "clock" {
        says(v, "time")
    } else if read && name == "window" {
        says(v, "run")
    } else if has(j, "node") && name == "list_key" {
        says(v, "whole")
    } else if tells(j, "node", "expand") && name == "maps" {
        says(v, "one")
    } else if tells(j, "node", "hop") && name == "partial" {
        says(v, "keep")
    } else if keep && name == "ties" {
        says(v, "pick")
    } else if keep && name == "past" {
        says(v, "cut")
    } else if keep && name == "per" {
        is_nothing(v)
    } else if tells(j, "node", "join") && name == "clash" {
        says(v, "left")
    } else if sequence && name == "in_order" {
        is_bool(v, true)
    } else if sequence && name == "reuse" {
        is_bool(v, false)
    } else if tells(j, "call", "concat") && name == "missing" {
        says(v, "spread")
    } else if (tells(j, "call", "capture") && name == "no_match") || (cast && name == "on_fail") {
        says(v, "missing")
    } else if cast && name == "fraction" {
        says(v, "cut")
    } else if has(j, "test") {
        is_test_default(j, name, v)
    } else {
        is_later_default(j, name, v)
    }
}

/// The same for the objects that are neither nodes, calls nor tests.
#[verus_spec(r =>
    requires
        sound(*j),
        sound(*v),
    ensures
        r == (later_default(json(*j), name@) == Some(json(*v))),
)]
fn is_later_default(j: &Json, name: &str, v: &Json) -> bool {
    if has(j, "present") && name == "empty_list" {
        is_bool(v, false)
    } else if has(j, "agg") {
        if name == "skip_missing" {
            is_bool(v, true)
        } else if name == "one" {
            says(v, "missing")
        } else if name == "empty" {
            let listed = tells(j, "agg", "list") || tells(j, "agg", "set");
            says(v, if listed { "list" } else { "missing" })
        } else {
            false
        }
    } else if has(j, "box") {
        if name == "reads" {
            says(v, "outside")
        } else if name == "same_answer" {
            says(v, "never")
        } else if name == "rows" {
            says(v, "any")
        } else {
            false
        }
    } else if has(j, "by")
        && has(j, "input")
        && has(j, "name")
        && !has(j, "within")
        && name == "times"
    {
        is_int(v, 1)
    } else if has(j, "schedule") && name == "trigger" {
        is_any_row(v)
    } else if has(j, "stream") && name == "edges" {
        says(v, "[]")
    } else if has(j, "lookback") && name == "edges" {
        says(v, "[)")
    } else {
        false
    }
}

/// Whether what is under a key is a constant, kept whatever it is.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r == holds_a_constant(json(*j), name@),
)]
pub(crate) fn is_constant(j: &Json, name: &str) -> bool {
    name == "const" || (name == "example" && has(j, "open")) || (name == "empty" && has(j, "agg"))
}

/// The members of an object whose keys are names, each value in the canonical
/// form.
#[verus_spec(r =>
    with Ghost(j): Ghost<Json>
    requires
        sound(j),
        j.kind == Kind::Object(*of),
    ensures
        members(r@) == by_name(named_members(json(j))),
        forall|k: int| 0 <= k < r@.len() ==> sized((#[trigger] r@[k]).1),
    decreases j, 0nat,
)]
fn named_in_order(of: &Vec<(String, Json)>) -> Vec<(String, Json)> {
    proof! { lemma_inside(j); }
    proof_decl! { let ghost whole = named_members(json(j)); }
    proof! { lemma_ends(json(j), whole); }
    let mut all: Vec<(String, Json)> = Vec::new();
    let mut i: usize = 0;
    proof! { assert(members(all@) =~= by_name(whole.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            j.kind == Kind::Object(*of),
            json(j) == formal::Json::Object(members(of@)),
            whole == named_members(json(j)),
            whole.len() == of@.len(),
            forall|k: int| 0 <= k < of@.len() ==> sound((#[trigger] of@[k]).1),
            all@.len() == i,
            forall|k: int| 0 <= k < all@.len() ==> sized((#[trigger] all@[k]).1),
            members(all@) == by_name(whole.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let v = in_canonical_form(&of[i].1);
        proof! {
            lemma_next(whole, i as int);
            assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
        }
        put(&mut all, of[i].0.clone(), v);
        i += 1;
    }
    all
}

/// The value of a member in the canonical form.
#[verus_spec(r =>
    with Ghost(i): Ghost<int>, Ghost(of): Ghost<Seq<(String, Json)>>
    requires
        sound(*j),
        j.kind matches Kind::Object(all) && all@ == of,
        0 <= i < of.len(),
        *v == of[i].1,
        name@ == of[i].0@,
    ensures
        json(r) == canonical_member(json(*j), i),
        sized(r),
    decreases *j, 1nat,
)]
fn member_in_canonical_form(j: &Json, name: &str, v: &Json) -> Json {
    proof! {
        lemma_inside(*j);
        assert(members(of)[i] == (of[i].0@, json(of[i].1)));
    }
    if is_constant(j, name) {
        return ordered(v);
    }
    if name == "plans" || name == "tokenizers" || name == "names" {
        if let Kind::Object(named) = &v.kind {
            proof! { lemma_inside(*v); }
            proof_with! { Ghost(*v) }
            let all = named_in_order(named);
            let out = Json {
                at: v.at,
                kind: Kind::Object(all),
            };
            proof! { lemma_json(out); }
            return out;
        }
        proof! { lemma_json(*v); }
    }
    in_canonical_form(v)
}

/// The members of an object in the canonical form.
#[verus_spec(r =>
    requires
        sound(*j),
        j.kind == Kind::Object(*of),
    ensures
        members(r@) == by_name(said(json(*j), canonical_members(json(*j)))),
        forall|k: int| 0 <= k < r@.len() ==> sized((#[trigger] r@[k]).1),
    decreases *j, 2nat,
)]
fn members_in_canonical_form(j: &Json, of: &Vec<(String, Json)>) -> Vec<(String, Json)> {
    proof! { lemma_inside(*j); }
    proof_decl! { let ghost whole = canonical_members(json(*j)); }
    proof! { lemma_ends(json(*j), whole); }
    let mut all: Vec<(String, Json)> = Vec::new();
    let mut i: usize = 0;
    proof! { assert(members(all@) =~= by_name(said(json(*j), whole.take(0)))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            sound(*j),
            j.kind == Kind::Object(*of),
            json(*j) == formal::Json::Object(members(of@)),
            whole == canonical_members(json(*j)),
            whole.len() == of@.len(),
            all@.len() <= i,
            forall|k: int| 0 <= k < all@.len() ==> sized((#[trigger] all@[k]).1),
            members(all@) == by_name(said(json(*j), whole.take(i as int))),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let name = of[i].0.as_str();
        proof! {
            lemma_next_said(json(*j), whole, i as int);
            assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
        }
        if name != "at" && name != "via" && name != "written" && name != "reason" {
            proof_with! { Ghost(i as int), Ghost(of@) }
            let v = member_in_canonical_form(j, name, &of[i].1);
            proof! {
                lemma_sound(*j);
                lemma_member_is_plain(json(*j), i as int);
                lemma_sound(v);
            }
            if !is_default(j, name, &v) {
                put(&mut all, of[i].0.clone(), v);
            }
        }
        i += 1;
    }
    all
}

/// The canonical form of a value.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        json(r) == canonical(json(*j)),
        sized(r),
    decreases *j, 3nat,
)]
pub(crate) fn in_canonical_form(j: &Json) -> Json {
    proof! { lemma_inside(*j); }
    let kind = match &j.kind {
        Kind::Null => Kind::Null,
        Kind::Bool(b) => Kind::Bool(*b),
        Kind::Int(n) => Kind::Int(*n),
        Kind::Huge(minus, digits) => Kind::Huge(*minus, digits.clone()),
        Kind::Real(bits) => Kind::Real(*bits),
        Kind::Str(s) => Kind::Str(s.clone()),
        Kind::List(of) => {
            let mut all: Vec<Json> = Vec::new();
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::List(*of),
                    json(*j) == formal::Json::List(jsons(of@)),
                    forall|k: int| 0 <= k < of@.len() ==> sound(#[trigger] of@[k]),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> sized(#[trigger] all@[k]) && json(all@[k]) == canonical(json(of@[k])),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                all.push(in_canonical_form(&of[i]));
                i += 1;
            }
            proof! { assert(jsons(all@) =~= canonical_items(json(*j))); }
            Kind::List(all)
        }
        Kind::Object(of) => Kind::Object(members_in_canonical_form(j, of)),
    };
    let out = Json { at: j.at, kind };
    proof! { lemma_json(out); }
    out
}
