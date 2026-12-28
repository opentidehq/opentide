//! The canonical form of a module's JSON, as `opentide_semantics::canonical`
//! has it: its members in the order of their names, without what says nothing
//! and without the defaults (specs/mir.md, "JSON form"; theorem M4).

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{
    by_name, by_units, canonical, canonical_items, canonical_member, canonical_members, default_of,
    get, has_key, holds_a_constant, is_said, later_default, named_members, ordered_items,
    ordered_json, ordered_members, placed, said, test_default, utf16,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{self, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::ordered::{
    lemma_by_name, lemma_by_rank, lemma_place, lemma_units, lemma_units_go_on, rank,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::still::lemma_member_is_plain;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, turned};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::form::{case_matters, says};
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, lemma_json, members, sized};
#[cfg(verus_keep_ghost)]
use crate::key_order::chained;
use crate::shape::find;
#[cfg(verus_keep_ghost)]
use crate::shape::{lemma_inside, lemma_sound, sound};
use crate::sorting::{Stands, numbers_in_order};
#[cfg(verus_keep_ghost)]
use crate::sorting::{below, first, ordered as in_turn};
#[cfg(verus_keep_ghost)]
use crate::standing::lemma_sorted;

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

/// How two names stand in the order of their UTF-16 code units.
#[verus_spec(r =>
    ensures
        r == ordering(by_units(utf16(a@), utf16(b@))),
)]
fn compare_units(a: &str, b: &str) -> Ordering {
    // Neither is copied, so this costs no more than the part they share.
    let (mut first, mut second) = (a.chars(), b.chars());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first.obeys_prophetic_iter_laws(),
            second.obeys_prophetic_iter_laws(),
            by_units(utf16(a@), utf16(b@)) == by_units(utf16(first.remaining()), utf16(second.remaining())),
        decreases first.remaining().len(),
    ))]
    loop {
        proof! {
            let (p, q) = (first.remaining(), second.remaining());
            lemma_by_rank(p, q);
            assert(p.len() > 0 ==> p.drop_first() =~= p.skip(1));
            assert(q.len() > 0 ==> q.drop_first() =~= q.skip(1));
        }
        match (first.next(), second.next()) {
            (Some(one), Some(other)) => {
                if one != other {
                    return if place_of_character(one) < place_of_character(other) {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    };
                }
            }
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (None, None) => return Ordering::Equal,
        }
    }
}

/// The members of an object, to stand by their names.
#[verus_verify]
struct Names<'a> {
    of: &'a Vec<(String, Json)>,
}

verus! {

/// How two names stand.
spec fn stand_by_name(a: Seq<char>, b: Seq<char>) -> Order {
    by_units(utf16(a), utf16(b))
}

/// How the names of two members stand, by their numbers.
spec fn by_member(of: Seq<(String, Json)>) -> spec_fn(int, int) -> Order {
    |i: int, j: int| stand_by_name(of[i].0@, of[j].0@)
}

/// The order of names is one.
proof fn lemma_names_chain(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    ensures
        chained(stand_by_name(a, b), stand_by_name(b, c), stand_by_name(a, c)),
        stand_by_name(b, a) == turned(stand_by_name(a, b)),
{
    let (x, y, z) = (utf16(a), utf16(b), utf16(c));
    lemma_units(x, y);
    lemma_units(y, x);
    lemma_units(y, z);
    lemma_units(x, z);
    lemma_units(z, x);
    lemma_units(z, y);
    if by_units(x, y) is Before && by_units(y, z) is Before {
        lemma_units_go_on(x, y, z);
    }
    if by_units(x, y) is After && by_units(y, z) is After {
        lemma_units_go_on(z, y, x);
    }
}

impl Stands for Names<'_> {
    closed spec fn by(&self) -> spec_fn(int, int) -> Order {
        by_member(self.of@)
    }

    closed spec fn many(&self) -> nat {
        self.of@.len()
    }

    closed spec fn whole(&self) -> bool {
        true
    }

    proof fn lemma_order(&self, i: int, j: int, k: int) {
        lemma_names_chain(self.of@[i].0@, self.of@[j].0@, self.of@[k].0@);
    }

    fn stands(&self, i: usize, j: usize) -> (r: Ordering) {
        compare_units(self.of[i].0.as_str(), self.of[j].0.as_str())
    }
}

/// Whether some numbers are those of the members of an object in the order of
/// their names, those with one name as they stood.
spec fn in_name_order(at: Seq<usize>, of: Seq<(String, Json)>) -> bool {
    &&& ints_of(at) == sorted(first(of.len()), by_member(of))
    &&& below(ints_of(at), of.len() as int)
    &&& in_turn(ints_of(at), by_member(of))
}

/// Whether no member stands after a later one.
spec fn names_ordered(of: Seq<(Seq<char>, formal::Json)>) -> bool {
    forall|k: int, l: int|
        0 <= k < l < of.len() ==> !(stand_by_name(
            (#[trigger] of[k]).0,
            (#[trigger] of[l]).0,
        ) is After)
}

/// How two members stand by their names.
spec fn by_first() -> spec_fn((Seq<char>, formal::Json), (Seq<char>, formal::Json)) -> Order {
    |a: (Seq<char>, formal::Json), b: (Seq<char>, formal::Json)| stand_by_name(a.0, b.0)
}

/// The order of the definition's members is that of any items by their names.
proof fn lemma_same_sort(of: Seq<(Seq<char>, formal::Json)>)
    ensures
        by_name(of) == sorted(of, by_first()),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_same_sort(of.drop_last());
        lemma_same_placed(by_name(of.drop_last()), of.last());
    }
}

/// And each goes to the same place.
proof fn lemma_same_placed(of: Seq<(Seq<char>, formal::Json)>, one: (Seq<char>, formal::Json))
    ensures
        placed(of, one) == function::placed(of, one, by_first()),
    decreases of.len(),
{
    if of.len() > 0 && by_units(utf16(of.last().0), utf16(one.0)) is After {
        lemma_same_placed(of.drop_last(), one);
    }
}

/// Items that are named as the members are go to the same places.
proof fn lemma_in_name_order(
    at: Seq<usize>,
    of: Seq<(String, Json)>,
    items: Seq<(Seq<char>, formal::Json)>,
)
    requires
        in_name_order(at, of),
        items.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] items[i]).0 == of[i].0@,
    ensures
        at.len() == of.len(),
        forall|k: int| 0 <= k < at.len() ==> (#[trigger] at[k]) < of.len(),
        by_name(items).len() == at.len(),
        forall|k: int| 0 <= k < at.len() ==> #[trigger] by_name(items)[k] == items[at[k] as int],
        names_ordered(by_name(items)),
{
    let by = by_member(of);
    assert forall|i: int, j: int| 0 <= i < items.len() && 0 <= j < items.len() implies by_first()(
        items[i],
        items[j],
    ) == #[trigger] by(i, j) by {
        assert(items[i].0 == of[i].0@ && items[j].0 == of[j].0@);
    }
    lemma_sorted(items, by_first(), by, of.len());
    assert(items.take(of.len() as int) =~= items);
    lemma_same_sort(items);
    lemma_by_name(items);
    let numbers = sorted(first(of.len()), by);
    assert(by_name(items) == numbers.map_values(|i: int| items[i]));
    assert(numbers.len() == at.len());
    assert forall|k: int| 0 <= k < at.len() implies (#[trigger] at[k]) < of.len() by {
        assert(ints_of(at)[k] == at[k]);
    }
    assert forall|k: int| 0 <= k < at.len() implies #[trigger] by_name(items)[k]
        == items[at[k] as int] by {
        assert(ints_of(at)[k] == at[k]);
    }
    assert forall|k: int, l: int| 0 <= k < l < by_name(items).len() implies !(stand_by_name(
        (#[trigger] by_name(items)[k]).0,
        (#[trigger] by_name(items)[l]).0,
    ) is After) by {
        assert(ints_of(at)[k] == at[k]);
        assert(ints_of(at)[l] == at[l]);
        assert(!(by(ints_of(at)[k], ints_of(at)[l]) is After));
    }
}

} // verus!

/// The numbers of the members of an object in the order of their names: to
/// put each in its place as it comes would take time with the square of their
/// number.
#[verus_spec(r =>
    ensures
        in_name_order(r@, of@),
)]
fn name_order(of: &Vec<(String, Json)>) -> Vec<usize> {
    numbers_in_order(&Names { of }, of.len())
}

verus! {

/// Those of some members in order are those of them all, in order.
proof fn lemma_said_ordered(j: formal::Json, of: Seq<(Seq<char>, formal::Json)>)
    ensures
        said(j, by_name(of)) == by_name(said(j, of)),
    decreases of.len(),
{
    if of.len() > 0 {
        let (init, one) = (of.drop_last(), of.last());
        lemma_said_ordered(j, init);
        lemma_still_ordered(init);
        lemma_said_placed(j, by_name(init), one);
        let had = said(j, init);
        assert(had.push(one).drop_last() =~= had);
    } else {
        assert(said(j, of) =~= of);
    }
}

/// The members by their names are in order.
proof fn lemma_still_ordered(of: Seq<(Seq<char>, formal::Json)>)
    ensures
        names_ordered(by_name(of)),
    decreases of.len(),
{
    if of.len() > 0 {
        let s = by_name(of.drop_last());
        let one = of.last();
        lemma_still_ordered(of.drop_last());
        let at = lemma_splits(s, one);
        let all = s.insert(at, one);
        assert forall|k: int, l: int| 0 <= k < l < all.len() implies !(stand_by_name(
            (#[trigger] all[k]).0,
            (#[trigger] all[l]).0,
        ) is After) by {
            if k == at {
                assert(all[l] == s[l - 1]);
                lemma_names_chain(one.0, s[l - 1].0, one.0);
            } else if l == at {
                assert(all[k] == s[k]);
            } else {
                assert(all[k] == s[if k < at {
                    k
                } else {
                    k - 1
                }]);
                assert(all[l] == s[if l < at {
                    l
                } else {
                    l - 1
                }]);
            }
        }
    }
}

/// Where one more goes among some in order: behind all that do not stand after
/// it, and before all that do.
proof fn lemma_splits(of: Seq<(Seq<char>, formal::Json)>, one: (Seq<char>, formal::Json)) -> (at:
    int)
    requires
        names_ordered(of),
    ensures
        0 <= at <= of.len(),
        placed(of, one) == of.insert(at, one),
        forall|k: int| 0 <= k < at ==> !(stand_by_name((#[trigger] of[k]).0, one.0) is After),
        forall|k: int| at <= k < of.len() ==> stand_by_name((#[trigger] of[k]).0, one.0) is After,
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.insert(0, one) =~= of.push(one));
        0
    } else if stand_by_name(of.last().0, one.0) is After {
        let init = of.drop_last();
        assert(names_ordered(init)) by {
            assert forall|k: int, l: int| 0 <= k < l < init.len() implies !(stand_by_name(
                (#[trigger] init[k]).0,
                (#[trigger] init[l]).0,
            ) is After) by {
                assert(init[k] == of[k] && init[l] == of[l]);
            }
        }
        let at = lemma_splits(init, one);
        assert(init.insert(at, one).push(of.last()) =~= of.insert(at, one));
        assert forall|k: int| 0 <= k < at implies !(stand_by_name(
            (#[trigger] of[k]).0,
            one.0,
        ) is After) by {
            assert(init[k] == of[k]);
        }
        assert forall|k: int| at <= k < of.len() implies stand_by_name(
            (#[trigger] of[k]).0,
            one.0,
        ) is After by {
            if k < init.len() {
                assert(init[k] == of[k]);
            }
        }
        at
    } else {
        assert(of.insert(of.len() as int, one) =~= of.push(one));
        assert forall|k: int| 0 <= k < of.len() implies !(stand_by_name(
            (#[trigger] of[k]).0,
            one.0,
        ) is After) by {
            if k < of.len() - 1 {
                lemma_names_chain(of[k].0, of.last().0, one.0);
                lemma_names_chain(one.0, of.last().0, of[k].0);
                lemma_names_chain(of.last().0, of[k].0, one.0);
            }
        }
        of.len() as int
    }
}

/// Those of two lists, one behind the other, are those of each.
proof fn lemma_said_add(
    j: formal::Json,
    a: Seq<(Seq<char>, formal::Json)>,
    b: Seq<(Seq<char>, formal::Json)>,
)
    ensures
        said(j, a + b) == said(j, a) + said(j, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(said(j, a) + said(j, b) =~= said(j, a));
    } else {
        lemma_said_add(j, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((said(j, a) + said(j, b.drop_last())).push(b.last()) =~= said(j, a) + said(
            j,
            b.drop_last(),
        ).push(b.last()));
    }
}

/// Each of those is one of them.
proof fn lemma_said_from(j: formal::Json, of: Seq<(Seq<char>, formal::Json)>, k: int)
    requires
        0 <= k < said(j, of).len(),
    ensures
        of.contains(said(j, of)[k]),
    decreases of.len(),
{
    let init = of.drop_last();
    if k < said(j, init).len() {
        lemma_said_from(j, init, k);
        let q = choose|q: int| 0 <= q < init.len() && init[q] == said(j, init)[k];
        assert(of[q] == said(j, of)[k]);
    } else {
        assert(of[of.len() - 1] == said(j, of)[k]);
    }
}

/// One more in its place among some in order, and then those that are said:
/// the same as in its place among those, where it is said.
proof fn lemma_said_placed(
    j: formal::Json,
    of: Seq<(Seq<char>, formal::Json)>,
    one: (Seq<char>, formal::Json),
)
    requires
        names_ordered(of),
    ensures
        said(j, placed(of, one)) == if is_said(j, one) {
            placed(said(j, of), one)
        } else {
            said(j, of)
        },
{
    let at = lemma_splits(of, one);
    let (low, high) = (of.take(at), of.skip(at));
    assert(of =~= low + high);
    assert(of.insert(at, one) =~= low + seq![one] + high);
    lemma_said_add(j, low, high);
    lemma_said_add(j, low + seq![one], high);
    lemma_said_add(j, low, seq![one]);
    assert(seq![one].drop_last() =~= Seq::empty());
    assert(said(j, Seq::<(Seq<char>, formal::Json)>::empty()) =~= Seq::empty());
    reveal_with_fuel(said, 2);
    if is_said(j, one) {
        assert(said(j, seq![one]) =~= seq![one]);
        let (a, b) = (said(j, low), said(j, high));
        let all = said(j, of);
        assert(all =~= a + b);
        assert forall|k: int| a.len() <= k < all.len() implies by_units(
            utf16((#[trigger] all[k]).0),
            utf16(one.0),
        ) is After by {
            lemma_said_from(j, high, k - a.len());
            let q = choose|q: int| 0 <= q < high.len() && high[q] == b[k - a.len()];
            assert(high[q] == of[at + q]);
        }
        if a.len() > 0 {
            lemma_said_from(j, low, a.len() - 1);
            let q = choose|q: int| 0 <= q < low.len() && low[q] == a[a.len() - 1];
            assert(low[q] == of[q]);
            assert(all[a.len() - 1] == a[a.len() - 1]);
        }
        lemma_place(all, one, a.len() as int);
        assert(all.insert(a.len() as int, one) =~= a + seq![one] + b);
    } else {
        assert(said(j, seq![one]) =~= Seq::empty());
        assert(said(j, low) + Seq::<(Seq<char>, formal::Json)>::empty() =~= said(j, low));
    }
}

/// None of them, and all of them.
proof fn lemma_ends(of: Seq<(Seq<char>, formal::Json)>)
    ensures
        of.take(0) == Seq::<(Seq<char>, formal::Json)>::empty(),
        of.take(of.len() as int) == of,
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
            let at = name_order(of);
            proof! {
                assert(whole.len() == of@.len());
                assert forall|i: int| 0 <= i < of@.len() implies (#[trigger] whole[i]).0 == of@[i].0@ by {
                    assert(members(of@)[i] == (of@[i].0@, json(of@[i].1)));
                }
                lemma_in_name_order(at@, of@, whole);
                lemma_ends(by_name(whole));
            }
            let mut all: Vec<(String, Json)> = Vec::new();
            let mut k: usize = 0;
            proof! { assert(members(all@) =~= by_name(whole).take(0)); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= at@.len(),
                    j.kind == Kind::Object(*of),
                    json(*j) == formal::Json::Object(members(of@)),
                    whole == ordered_members(json(*j)),
                    whole.len() == of@.len(),
                    forall|i: int| 0 <= i < of@.len() ==> sound((#[trigger] of@[i]).1),
                    at@.len() == of@.len(),
                    forall|i: int| 0 <= i < at@.len() ==> (#[trigger] at@[i]) < of@.len(),
                    by_name(whole).len() == at@.len(),
                    forall|i: int| 0 <= i < at@.len() ==> #[trigger] by_name(whole)[i] == whole[at@[i] as int],
                    forall|i: int| 0 <= i < all@.len() ==> sized((#[trigger] all@[i]).1),
                    members(all@) == by_name(whole).take(k as int),
                decreases at@.len() - k,
            ))]
            while k < at.len() {
                let i = at[k];
                let v = ordered(&of[i].1);
                proof_decl! { let ghost was = all@; }
                all.push((of[i].0.clone(), v));
                proof! {
                    assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
                    assert(by_name(whole)[k as int] == whole[i as int]);
                    assert(members(all@) =~= members(was).push(whole[i as int]));
                    assert(by_name(whole).take(k + 1) =~= by_name(whole).take(k as int).push(by_name(whole)[k as int]));
                }
                k += 1;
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
    let at = name_order(of);
    proof! {
        assert(whole.len() == of@.len());
        assert forall|i: int| 0 <= i < of@.len() implies (#[trigger] whole[i]).0 == of@[i].0@ by {
            assert(members(of@)[i] == (of@[i].0@, json(of@[i].1)));
        }
        lemma_in_name_order(at@, of@, whole);
        lemma_ends(by_name(whole));
    }
    let mut all: Vec<(String, Json)> = Vec::new();
    let mut k: usize = 0;
    proof! { assert(members(all@) =~= by_name(whole).take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= at@.len(),
            j.kind == Kind::Object(*of),
            json(j) == formal::Json::Object(members(of@)),
            whole == named_members(json(j)),
            whole.len() == of@.len(),
            forall|i: int| 0 <= i < of@.len() ==> sound((#[trigger] of@[i]).1),
            at@.len() == of@.len(),
            forall|i: int| 0 <= i < at@.len() ==> (#[trigger] at@[i]) < of@.len(),
            by_name(whole).len() == at@.len(),
            forall|i: int| 0 <= i < at@.len() ==> #[trigger] by_name(whole)[i] == whole[at@[i] as int],
            forall|i: int| 0 <= i < all@.len() ==> sized((#[trigger] all@[i]).1),
            members(all@) == by_name(whole).take(k as int),
        decreases at@.len() - k,
    ))]
    while k < at.len() {
        let i = at[k];
        let v = in_canonical_form(&of[i].1);
        proof_decl! { let ghost was = all@; }
        all.push((of[i].0.clone(), v));
        proof! {
            assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
            assert(by_name(whole)[k as int] == whole[i as int]);
            assert(members(all@) =~= members(was).push(whole[i as int]));
            assert(by_name(whole).take(k + 1) =~= by_name(whole).take(k as int).push(by_name(whole)[k as int]));
        }
        k += 1;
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
    let at = name_order(of);
    proof! {
        assert(whole.len() == of@.len());
        assert forall|i: int| 0 <= i < of@.len() implies (#[trigger] whole[i]).0 == of@[i].0@ by {
            assert(members(of@)[i] == (of@[i].0@, json(of@[i].1)));
        }
        lemma_in_name_order(at@, of@, whole);
        lemma_ends(by_name(whole));
    }
    let mut all: Vec<(String, Json)> = Vec::new();
    let mut k: usize = 0;
    proof! {
        assert(said(json(*j), by_name(whole).take(0)) =~= Seq::empty());
        assert(members(all@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= at@.len(),
            sound(*j),
            j.kind == Kind::Object(*of),
            json(*j) == formal::Json::Object(members(of@)),
            whole == canonical_members(json(*j)),
            whole.len() == of@.len(),
            at@.len() == of@.len(),
            forall|i: int| 0 <= i < at@.len() ==> (#[trigger] at@[i]) < of@.len(),
            by_name(whole).len() == at@.len(),
            forall|i: int| 0 <= i < at@.len() ==> #[trigger] by_name(whole)[i] == whole[at@[i] as int],
            forall|i: int| 0 <= i < all@.len() ==> sized((#[trigger] all@[i]).1),
            members(all@) == said(json(*j), by_name(whole).take(k as int)),
        decreases at@.len() - k,
    ))]
    while k < at.len() {
        let i = at[k];
        let name = of[i].0.as_str();
        proof! {
            assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
            assert(by_name(whole)[k as int] == whole[i as int]);
            let next = by_name(whole).take(k + 1);
            assert(next.drop_last() =~= by_name(whole).take(k as int));
            assert(next.last() == whole[i as int]);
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
                proof_decl! { let ghost was = all@; }
                all.push((of[i].0.clone(), v));
                proof! { assert(members(all@) =~= members(was).push(whole[i as int])); }
            }
        }
        k += 1;
    }
    proof! { lemma_said_ordered(json(*j), whole); }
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
