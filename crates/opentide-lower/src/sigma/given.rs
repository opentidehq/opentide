//! What an entry of a search asks for: what its modifiers say besides what they make of the
//! values, and what each value stands for.
use opentide_semantics::words::DatePart;
use opentide_sigma::rule::Field;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Several, What, all_readable, asks_size, becomes, between, has, made, parts, permuted,
    readable, replaces, same_dashes, stands_for, taken_by, takes,
};
#[cfg(verus_keep_ghost)]
use super::modifier::modifiers;
use super::modifier::{Modifier, Reading, Size, leaves};
#[cfg(verus_keep_ghost)]
use super::size::all_numbers;
#[cfg(verus_keep_ghost)]
use super::sort::all_sound;
use super::what::{Cannot, Made, read, unsupported};
#[cfg(verus_keep_ghost)]
use super::what::{among, are, what};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::Scalar;

/// What the modifiers of an entry say besides what they make of its values.
#[verus_verify]
#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is a modifier that is there or not"
)]
pub(super) struct Said {
    /// `all`.
    pub(super) every: bool,
    /// `neq`.
    pub(super) negated: bool,
    /// `cased`.
    pub(super) cased: bool,
    /// `exists`.
    pub(super) exists: bool,
    /// `windash`.
    pub(super) windash: bool,
    /// `contains`.
    pub(super) contains: bool,
    /// Whether one has no lowering.
    pub(super) other: bool,
    /// Whether every modifier leaves the dashes of a value as they are.
    pub(super) dashes: bool,
    /// The last of `lt` and the others.
    pub(super) size: Option<Size>,
    /// The last of `hour` and the others.
    pub(super) part: Option<DatePart>,
}

verus! {

/// Whether that is what some modifiers say.
pub(super) open spec fn is_said(of: Said, ms: Seq<Modifier>) -> bool {
    &&& of.every == has(ms, Modifier::All)
    &&& of.negated == has(ms, Modifier::Neq)
    &&& of.cased == has(ms, Modifier::Cased)
    &&& of.exists == has(ms, Modifier::Exists)
    &&& of.windash == has(ms, Modifier::Windash)
    &&& of.contains == has(ms, Modifier::Contains)
    &&& of.other == has(ms, Modifier::Other)
    &&& of.dashes == forall|i: int| 0 <= i < ms.len() ==> meaning::leaves_dashes(#[trigger] ms[i])
    &&& of.size == meaning::size_in(ms)
    &&& of.part == meaning::part_in(ms)
}

/// One more modifier is there, or one of those before it.
proof fn lemma_has_more(ms: Seq<Modifier>, m: Modifier, one: Modifier)
    ensures
        has(ms.push(m), one) == (has(ms, one) || one == m),
{
    let more = ms.push(m);
    if has(more, one) {
        let i = choose|i: int| 0 <= i < more.len() && #[trigger] more[i] == one;
        if i < ms.len() {
            assert(ms[i] == one);
        }
    }
    if has(ms, one) {
        let i = choose|i: int| 0 <= i < ms.len() && #[trigger] ms[i] == one;
        assert(more[i] == one);
    }
    if one == m {
        assert(more[ms.len() as int] == one);
    }
}

/// What one more modifier adds.
proof fn lemma_more(before: Said, after: Said, ms: Seq<Modifier>, m: Modifier)
    requires
        is_said(before, ms),
        after.every == (before.every || m is All),
        after.negated == (before.negated || m is Neq),
        after.cased == (before.cased || m is Cased),
        after.exists == (before.exists || m is Exists),
        after.windash == (before.windash || m is Windash),
        after.contains == (before.contains || m is Contains),
        after.other == (before.other || m is Other),
        after.dashes == (before.dashes && meaning::leaves_dashes(m)),
        after.size == match m {
            Modifier::Size(size) => Some(size),
            _ => before.size,
        },
        after.part == match m {
            Modifier::Part(part) => Some(part),
            _ => before.part,
        },
    ensures
        is_said(after, ms.push(m)),
{
    let more = ms.push(m);
    lemma_has_more(ms, m, Modifier::All);
    lemma_has_more(ms, m, Modifier::Neq);
    lemma_has_more(ms, m, Modifier::Cased);
    lemma_has_more(ms, m, Modifier::Exists);
    lemma_has_more(ms, m, Modifier::Windash);
    lemma_has_more(ms, m, Modifier::Contains);
    lemma_has_more(ms, m, Modifier::Other);
    assert(more.drop_last() =~= ms);
    assert(more.last() == m);
    if after.dashes {
        assert forall|i: int| 0 <= i < more.len() implies meaning::leaves_dashes(
            #[trigger] more[i],
        ) by {
            if i < ms.len() {
                assert(more[i] == ms[i]);
            }
        }
    } else if !before.dashes {
        let i = choose|i: int| 0 <= i < ms.len() && !meaning::leaves_dashes(#[trigger] ms[i]);
        assert(more[i] == ms[i]);
    } else {
        assert(more[ms.len() as int] == m);
    }
}

} // verus!

/// What some modifiers say.
#[verus_spec(r =>
    ensures
        is_said(r, ms@),
)]
pub(super) fn said(ms: &[Modifier]) -> Said {
    let mut of = Said {
        every: false,
        negated: false,
        cased: false,
        exists: false,
        windash: false,
        contains: false,
        other: false,
        dashes: true,
        size: None,
        part: None,
    };
    let mut n = 0;
    proof! { assert(ms@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= ms@.len(),
            is_said(of, ms@.take(n as int)),
        decreases ms@.len() - n
    ))]
    while n < ms.len() {
        let m = ms[n];
        proof_decl! { let ghost before = of; }
        of = Said {
            every: of.every || matches!(m, Modifier::All),
            negated: of.negated || matches!(m, Modifier::Neq),
            cased: of.cased || matches!(m, Modifier::Cased),
            exists: of.exists || matches!(m, Modifier::Exists),
            windash: of.windash || matches!(m, Modifier::Windash),
            contains: of.contains || matches!(m, Modifier::Contains),
            other: of.other || matches!(m, Modifier::Other),
            dashes: of.dashes && leaves(m),
            size: match m {
                Modifier::Size(size) => Some(size),
                _ => of.size,
            },
            part: match m {
                Modifier::Part(part) => Some(part),
                _ => of.part,
            },
        };
        proof! {
            lemma_more(before, of, ms@.take(n as int), m);
            assert(ms@.take(n + 1) =~= ms@.take(n as int).push(m));
        }
        n += 1;
    }
    proof! { assert(ms@.take(n as int) =~= ms@); }
    of
}

verus! {

/// What a modifier takes it makes something of.
proof fn lemma_makes(m: Modifier, how: Reading, of: Scalar, from: What)
    requires
        takes(m, how, of, from),
    ensures
        exists|to: What| #[trigger] becomes(m, how, of, from, to),
{
    match m {
        Modifier::Windash => {
            let p = from->Text_0;
            let to = What::Text(
                if how is Alike {
                    meaning::dashed(p)
                } else {
                    p
                },
            );
            assert(p.len() == p.len());
            assert forall|i: int, every: bool|
                0 <= i < p.len() && #[trigger] replaces(p, every, i) implies (
            p[i] matches meaning::Sym::Is(c) && meaning::is_dash(c)) by {}
            assert(permuted(p, false, p) && permuted(p, true, p));
            assert(becomes(m, how, of, from, to));
        },
        Modifier::Contains | Modifier::StartsWith | Modifier::EndsWith => {
            let to = match from {
                What::Text(p) => What::Text(meaning::opened(p, m)),
                What::Encoded(p, meaning::Bytes::Wide(high_first)) => What::Text(
                    meaning::opened(meaning::wide(p, high_first), m),
                ),
                What::Other(name, before, after) => What::Other(
                    name,
                    before || !(m is StartsWith),
                    after || !(m is EndsWith),
                ),
                What::Pattern(r) => What::Pattern(
                    match m {
                        Modifier::StartsWith => meaning::anchored(r, true),
                        Modifier::EndsWith => meaning::anchored(r, false),
                        _ => meaning::Regex { anchored: true, ..r },
                    },
                ),
                _ => from,
            };
            assert(becomes(m, how, of, from, to));
        },
        Modifier::AnyCase => assert(becomes(
            m,
            how,
            of,
            from,
            What::Pattern(meaning::Regex { any_case: true, ..from->Pattern_0 }),
        )),
        Modifier::Lines => assert(becomes(
            m,
            how,
            of,
            from,
            What::Pattern(meaning::Regex { lines: true, ..from->Pattern_0 }),
        )),
        Modifier::Dots => assert(becomes(
            m,
            how,
            of,
            from,
            What::Pattern(meaning::Regex { dots: true, ..from->Pattern_0 }),
        )),
        Modifier::Re => {
            if let Scalar::Text(pattern) = of {
                assert(becomes(
                    m,
                    how,
                    of,
                    from,
                    What::Pattern(meaning::flagged(meaning::bare(pattern@))),
                ));
            }
        },
        Modifier::Wide(high_first) => assert(becomes(
            m,
            how,
            of,
            from,
            What::Encoded(from->Text_0, meaning::Bytes::Wide(high_first)),
        )),
        Modifier::Marked => assert(becomes(
            m,
            how,
            of,
            from,
            What::Encoded(from->Text_0, meaning::Bytes::Marked),
        )),
        Modifier::Base64 => assert(becomes(
            m,
            how,
            of,
            from,
            What::Text(meaning::itself(meaning::base64(meaning::encoded(from)))),
        )),
        Modifier::Base64Offset => assert(becomes(
            m,
            how,
            of,
            from,
            What::Text(meaning::itself(meaning::base64_offset(meaning::encoded(from), 0))),
        )),
        Modifier::Cidr => assert(becomes(
            m,
            how,
            of,
            from,
            What::Network(meaning::text_in(from->Text_0)),
        )),
        Modifier::FieldRef => assert(becomes(
            m,
            how,
            of,
            from,
            What::Other(meaning::text_in(from->Text_0), false, false),
        )),
        _ => assert(becomes(m, how, of, from, from)),
    }
}

/// So a value that has a reading stands for something.
proof fn lemma_something(of: Scalar, ms: Seq<Modifier>, how: Reading)
    requires
        taken_by(of, ms, how),
    ensures
        exists|w: What| #[trigger] made(of, ms, how)(w),
    decreases ms.len(),
{
    if ms.len() == 0 {
        assert(made(of, ms, how)(meaning::first(of)->0));
    } else {
        let before = made(of, ms.drop_last(), how);
        lemma_something(of, ms.drop_last(), how);
        let u = choose|u: What| #[trigger] before(u);
        lemma_makes(ms.last(), how, of, u);
        let w = choose|w: What| #[trigger] becomes(ms.last(), how, of, u, w);
        assert(made(of, ms, how)(w));
    }
}

/// And what is read of it is not nothing.
proof fn lemma_not_empty(of: Scalar, ms: Seq<Modifier>, how: Reading, all: Seq<Made>)
    requires
        readable(of, ms, how),
        are(all, stands_for(of, ms, how)),
    ensures
        all.len() > 0,
{
    lemma_something(of, ms, how);
    let u = choose|u: What| #[trigger] made(of, ms, how)(u);
    let w = meaning::as_read(u);
    assert(stands_for(of, ms, how)(w));
    assert(among(all, w));
}

/// The readings of `windash` part only where it is.
proof fn lemma_parts_windash(of: Scalar, ms: Seq<Modifier>)
    requires
        parts(of, ms),
    ensures
        has(ms, Modifier::Windash),
    decreases ms.len(),
{
    if ms.len() > 0 {
        let is = Modifier::Windash;
        let less = ms.drop_last();
        assert(less.push(ms.last()) =~= ms);
        lemma_has_more(less, ms.last(), is);
        if parts(of, less) {
            lemma_parts_windash(of, less);
        }
    }
}

/// Whether some values are those that the values of an entry stand for, one by one.
pub(super) open spec fn read_as(groups: Seq<Vec<Made>>, f: Field, how: Reading) -> bool {
    &&& groups.len() == f.values@.len()
    &&& forall|i: int| 0 <= i < groups.len() ==> is_group(#[trigger] groups[i], f, how, i)
}

/// Whether some values are what one value of an entry stands for.
pub(super) open spec fn is_group(group: Vec<Made>, f: Field, how: Reading, i: int) -> bool {
    &&& are(group@, stands_for(f.values@[i].of, modifiers(f.modifiers@), how))
    &&& group@.len() > 0
    &&& asks_size(modifiers(f.modifiers@)) ==> all_numbers(group@)
}

/// Whether the readings of `windash` part for one of the first values.
pub(super) open spec fn some_part(f: Field, n: int) -> bool {
    exists|i: int| 0 <= i < n && parts((#[trigger] f.values@[i]).of, modifiers(f.modifiers@))
}

/// A thing that is no number where a size is asked for.
proof fn lemma_no_number(f: Field, how: Reading, i: int, group: Seq<Made>)
    requires
        0 <= i < f.values@.len(),
        are(group, stands_for(f.values@[i].of, modifiers(f.modifiers@), how)),
        asks_size(modifiers(f.modifiers@)),
        !all_numbers(group),
    ensures
        !all_readable(f, how),
{
    let k = choose|k: int| 0 <= k < group.len() && !((#[trigger] group[k]) is Number);
    let w = what(group[k]);
    assert(among(group, w));
    assert(stands_for(f.values@[i].of, modifiers(f.modifiers@), how)(w));
}

/// Where each value has a reading, all have.
proof fn lemma_all_readable(f: Field, how: Reading, groups: Seq<Vec<Made>>)
    requires
        read_as(groups, f, how),
        forall|i: int|
            0 <= i < f.values@.len() ==> readable(
                (#[trigger] f.values@[i]).of,
                modifiers(f.modifiers@),
                how,
            ),
    ensures
        all_readable(f, how),
{
    let ms = modifiers(f.modifiers@);
    if asks_size(ms) {
        assert forall|i: int, w: What|
            0 <= i < f.values@.len() && #[trigger] stands_for(f.values@[i].of, ms, how)(
                w,
            ) implies w is Number by {
            assert(is_group(groups[i], f, how, i));
            let group = groups[i]@;
            assert(among(group, w));
            let k = choose|k: int| 0 <= k < group.len() && what(#[trigger] group[k]) == w;
            assert(group[k] is Number);
        }
    }
}

} // verus!

/// Whether some values are all numbers.
#[verus_spec(r =>
    ensures
        r == all_numbers(all@),
)]
fn are_numbers(all: &[Made]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] all@[i]) is Number,
        decreases all@.len() - n
    ))]
    while n < all.len() {
        if !matches!(all[n], Made::Number(_)) {
            return false;
        }
        n += 1;
    }
    true
}

/// What each value of an entry stands for, and whether the readings of `windash` part for one.
#[verus_spec(r =>
    requires
        ms@ == modifiers(f.modifiers@),
        is_said(*says, ms@),
    ensures
        match r {
            Ok((groups, parted)) => {
                &&& all_readable(*f, how)
                &&& read_as(groups@, *f, how)
                &&& how is Flags ==> parted == some_part(*f, f.values@.len() as int)
            },
            Err(_) => !all_readable(*f, how),
        },
)]
pub(super) fn groups(
    f: &Field,
    ms: &[Modifier],
    says: &Said,
    how: Reading,
) -> Result<(Vec<Vec<Made>>, bool), Cannot> {
    let mut out: Vec<Vec<Made>> = Vec::with_capacity(f.values.len());
    let mut parted = false;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= f.values@.len(),
            out@.len() == n,
            ms@ == modifiers(f.modifiers@),
            is_said(*says, ms@),
            forall|i: int| 0 <= i < n ==> is_group(#[trigger] out@[i], *f, how, i),
            forall|i: int| 0 <= i < n ==> readable((#[trigger] f.values@[i]).of, ms@, how),
            how is Flags ==> parted == some_part(*f, n as int),
        decreases f.values@.len() - n
    ))]
    while n < f.values.len() {
        match read(&f.values[n].of, &f.modifiers, ms, how) {
            Ok((all, parts)) => {
                if (says.size.is_some() || says.part.is_some()) && !are_numbers(&all) {
                    proof! { lemma_no_number(*f, how, n as int, all@); }
                    return Err(unsupported("value"));
                }
                proof! {
                    lemma_not_empty(f.values@[n as int].of, ms@, how, all@);
                    if how is Flags {
                        let was = some_part(*f, n as int);
                        assert(some_part(*f, n + 1) == (was || parts)) by {
                            if was {
                                let i = choose|i: int| 0 <= i < n && meaning::parts((#[trigger] f.values@[i]).of, ms@);
                                assert(meaning::parts(f.values@[i].of, ms@));
                            }
                            if parts {
                                assert(meaning::parts(f.values@[n as int].of, ms@));
                            }
                        }
                    }
                }
                parted = parted || parts;
                out.push(all);
            }
            Err(cannot) => {
                proof! { assert(!readable(f.values@[n as int].of, ms@, how)); }
                return Err(cannot);
            }
        }
        n += 1;
    }
    proof! { lemma_all_readable(*f, how, out@); }
    Ok((out, parted))
}

verus! {

/// Without `windash` there is one reading.
pub(super) proof fn lemma_one_reading(f: Field)
    requires
        !(has(modifiers(f.modifiers@), Modifier::Windash)),
    ensures
        !meaning::two_readings(f),
{
    let ms = modifiers(f.modifiers@);
    if exists|i: int| 0 <= i < f.values@.len() && parts((#[trigger] f.values@[i]).of, ms) {
        let i = choose|i: int| 0 <= i < f.values@.len() && parts((#[trigger] f.values@[i]).of, ms);
        lemma_parts_windash(f.values@[i].of, ms);
    }
}

/// The values of one place in an entry are what stands between it and the next.
pub(super) proof fn lemma_one_group(groups: Seq<Vec<Made>>, f: Field, how: Reading, i: int)
    requires
        read_as(groups, f, how),
        0 <= i < groups.len(),
    ensures
        are(groups[i]@, between(f, how, i, i + 1)),
{
    let ms = modifiers(f.modifiers@);
    let (one, all) = (stands_for(f.values@[i].of, ms, how), between(f, how, i, i + 1));
    assert(is_group(groups[i], f, how, i));
    assert forall|w: What| #[trigger] all(w) <==> among(groups[i]@, w) by {
        if one(w) {
            assert(stands_for(f.values@[i].of, ms, how)(w));
        }
        assert(all(w) <==> one(w));
    }
}

} // verus!

/// The values of all places, one after the other.
#[verus_spec(r =>
    requires
        read_as(groups@, *f, how),
    ensures
        are(r@, between(*f, how, 0, f.values@.len() as int)),
        f.values@.len() > 0 ==> r@.len() > 0,
        asks_size(modifiers(f.modifiers@)) ==> all_numbers(r@),
)]
pub(super) fn joined(
    groups: Vec<Vec<Made>>,
    #[expect(unused_variables, reason = "the proof names it")] f: &Field,
    #[expect(unused_variables, reason = "the proof names it")] how: Reading,
) -> Vec<Made> {
    let mut out: Vec<Made> = Vec::new();
    proof_decl! { let ghost all = groups@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            read_as(all, *f, how),
            are(out@, between(*f, how, 0, iter.index())),
            iter.index() > 0 ==> out@.len() > 0,
            asks_size(modifiers(f.modifiers@)) ==> all_numbers(out@),
    ))]
    for group in groups {
        let mut group = group;
        proof_decl! { let ghost (before, more) = (out@, group@); }
        out.append(&mut group);
        proof! {
            let n = iter.index() as int;
            assert(is_group(all[n], *f, how, n));
            lemma_joined(*f, how, n, before, more);
            assert(out@ =~= before + more);
        }
    }
    out
}

verus! {

/// One more value of an entry: what it stands for, after the others.
proof fn lemma_joined(f: Field, how: Reading, n: int, before: Seq<Made>, more: Seq<Made>)
    requires
        0 <= n < f.values@.len(),
        are(before, between(f, how, 0, n)),
        are(more, stands_for(f.values@[n].of, modifiers(f.modifiers@), how)),
        asks_size(modifiers(f.modifiers@)) ==> all_numbers(before) && all_numbers(more),
    ensures
        are(before + more, between(f, how, 0, n + 1)),
        asks_size(modifiers(f.modifiers@)) ==> all_numbers(before + more),
{
    let ms = modifiers(f.modifiers@);
    let (all, old, new) = (before + more, between(f, how, 0, n), between(f, how, 0, n + 1));
    assert forall|i: int| 0 <= i < all.len() implies super::what::sound(#[trigger] all[i]) by {
        if i < before.len() {
            assert(all[i] == before[i]);
        } else {
            assert(all[i] == more[i - before.len()]);
        }
    }
    assert forall|w: What| #[trigger] new(w) <==> among(all, w) by {
        if new(w) {
            let i = choose|i: int|
                0 <= i < n + 1 && #[trigger] stands_for(f.values@[i].of, ms, how)(w);
            if i < n {
                assert(old(w));
                assert(among(before, w));
                let k = choose|k: int| 0 <= k < before.len() && what(#[trigger] before[k]) == w;
                assert(all[k] == before[k]);
            } else {
                assert(among(more, w));
                let k = choose|k: int| 0 <= k < more.len() && what(#[trigger] more[k]) == w;
                assert(all[before.len() + k] == more[k]);
            }
        }
        if among(all, w) {
            let k = choose|k: int| 0 <= k < all.len() && what(#[trigger] all[k]) == w;
            if k < before.len() {
                assert(all[k] == before[k]);
                assert(among(before, w));
                assert(old(w));
                let i = choose|i: int|
                    0 <= i < n && #[trigger] stands_for(f.values@[i].of, ms, how)(w);
                assert(stands_for(f.values@[i].of, ms, how)(w));
            } else {
                assert(all[k] == more[k - before.len()]);
                assert(among(more, w));
                assert(stands_for(f.values@[n].of, ms, how)(w));
            }
        }
    }
}

} // verus!
