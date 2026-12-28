//! What `replace` and `capture` give for a regular expression (specs/mir.md,
//! "Functions" and "Regular expressions").

use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    self as formal, all_named, at_most, each_named, filled, group_text, named_group,
    numbered_group, rewritten,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl;
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Match, digits_value, find, leading, match_of, no_match_of, read_pattern, regex_matches,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means};
use opentide_semantics::words::{Case, Dialect};

use crate::budget::{Budget, DEFAULT_BUDGET};
use crate::constant::set;
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::is_unanswered;
#[cfg(verus_keep_ghost)]
use crate::groups::names_of;
use crate::groups::number_among;
#[cfg(verus_keep_ghost)]
use crate::leads::groups_of;
use crate::matches::{Found, every, first};
#[cfg(verus_keep_ghost)]
use crate::matches::{found_of, founds, in_line, matched, stands_in};
use crate::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use crate::pattern::pattern_of;
use crate::pattern::{Pattern, needed};
use crate::read::{digits, whole};
use crate::texts::first_of;
#[cfg(verus_keep_ghost)]
use crate::texts::lemma_find_rest;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::capture_group_of;
#[cfg(verus_keep_ghost)]
use crate::wording::read_of;
use crate::wording::{string, text, text_in};

/// A regular expression that a call looks for.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Sought<'a> {
    /// Whose it is.
    pub dialect: Dialect,
    /// As it is written.
    pub pattern: &'a str,
    /// Its flags.
    pub flags: &'a str,
    /// Letter case.
    pub case: Case,
}

verus! {

/// Its matches in a text.
pub open spec fn matches_of(of: Sought<'_>, asks: Asks, s: Text) -> Option<Seq<Match>> {
    regex_matches(of.dialect, of.pattern@, of.flags@, of.case, asks, s)
}

/// A match with the text of its groups.
pub(crate) open(crate) spec fn match_with(x: Found, s: Text, of: Pattern) -> Match {
    match_of(s, found_of(x), names_of(of.names@))
}

/// The text of a part that may not be.
spec fn part_of(of: Option<&[char]>) -> Option<Text> {
    match of {
        Some(of) => Some(of@),
        None => None,
    }
}

} // verus!

/// Where a match and its groups stand, from the first character to the one past
/// the last: the whole match is the first, and a group that holds nothing is
/// `None`.
pub type Spans = Vec<Option<(usize, usize)>>;

verus! {

/// Whether they are those of a match.
pub open spec fn are_spans(of: Spans, m: Match, s: Text) -> bool {
    &&& of@.len() == m.groups.len()
    &&& of@.len() > 0
    &&& of@[0] == Some((m.start as usize, m.end as usize))
    &&& forall|i: int|
        0 <= i < of@.len() ==> m.groups[i] == match #[trigger] of@[i] {
            Some((from, to)) => Some(s.subrange(from as int, to as int)),
            None => None,
        }
}

} // verus!

/// Where a regular expression matches a text. It fails for one that is not
/// read, or that takes more than the steps of one evaluation.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => matches_of(sought, asks, s@) matches Some(m) && r@.len() == m.len()
                && forall|i: int| 0 <= i < r@.len() ==> are_spans(#[trigger] r@[i], m[i], s@),
            Err(why) => is_unanswered(why),
        },
)]
pub fn find_matches(sought: Sought<'_>, asks: Asks, s: &[char]) -> Result<Vec<Spans>, Ended> {
    let Sought {
        dialect,
        pattern,
        flags,
        case,
    } = sought;
    let budget = Budget::new(DEFAULT_BUDGET);
    let of = needed(dialect, pattern, flags, case, asks, &budget)?;
    let all = every(dialect, &of, s, matches!(asks, Asks::Whole), &budget)?;
    let mut out: Vec<Spans> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost m = matched(all@, s@, names_of(of.names@)); }
    proof! {
        reveal(regex_matches);
        assert(matches_of(sought, asks, s@)->0 =~= m);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            out@.len() == i,
            in_line(all@, s@, of.groups),
            m == matched(all@, s@, names_of(of.names@)),
            forall|k: int| 0 <= k < i ==> are_spans(#[trigger] out@[k], m[k], s@),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(stands_in(all@[i as int], s@, of.groups)); }
        let spans = spans(&all[i]);
        proof! {
            assert(m[i as int] == match_with(all@[i as int], s@, of));
            let groups = all@[i as int].end.groups@;
            assert forall|k: int| 0 <= k < spans@.len() implies m[i as int].groups[k] == match #[trigger] spans@[k] {
                Some((from, to)) => Some(s@.subrange(from as int, to as int)),
                None => None,
            } by {
                if k > 0 {
                    assert(groups_of(groups)[k - 1] is Some == groups[k - 1] is Some);
                }
            }
        }
        out.push(spans);
        i += 1;
    }
    Ok(out)
}

/// Where one match and its groups stand.
#[verus_spec(r =>
    ensures
        r@ == seq![Some((x.start, x.end.at))] + x.end.groups@,
)]
fn spans(x: &Found) -> Spans {
    let mut out: Spans = vec![Some((x.start, x.end.at))];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= x.end.groups@.len(),
            out@ =~= seq![Some((x.start, x.end.at))] + x.end.groups@.take(i as int),
        decreases x.end.groups@.len() - i,
    ))]
    while i < x.end.groups.len() {
        out.push(x.end.groups[i]);
        i += 1;
    }
    proof! { assert(x.end.groups@.take(i as int) =~= x.end.groups@); }
    out
}

/// The first match in a text, and the pattern as it is read.
#[verus_spec(r =>
    requires
        !(asks is Whole),
    ensures
        match r {
            Ok((of, x)) => matches_of(sought, asks, s@) matches Some(m) && (match x {
                Some(x) => m.len() > 0 && m[0] == match_with(x, s@, of) && stands_in(x, s@, of.groups),
                None => m.len() == 0,
            }) && read_pattern(sought.dialect, sought.pattern@, sought.flags@, sought.case, asks) == Some(
                pattern_of(of),
            ),
            Err(why) => is_unanswered(why),
        },
)]
fn first_match(
    sought: Sought<'_>,
    asks: Asks,
    s: &[char],
    budget: &Budget,
) -> Result<(Pattern, Option<Found>), Ended> {
    let Sought {
        dialect,
        pattern,
        flags,
        case,
    } = sought;
    let of = needed(dialect, pattern, flags, case, asks, budget)?;
    let found = first(dialect, &of, s, false, budget)?;
    proof! { reveal(regex_matches); }
    Ok((of, found))
}

/// All matches in a text, and the pattern as it is read.
#[verus_spec(r =>
    requires
        !(asks is Whole),
    ensures
        match r {
            Ok((of, all)) => matches_of(sought, asks, s@) == Some(
                matched(all@, s@, names_of(of.names@)),
            ) && in_line(all@, s@, of.groups),
            Err(why) => is_unanswered(why),
        },
)]
fn every_match(
    sought: Sought<'_>,
    asks: Asks,
    s: &[char],
    budget: &Budget,
) -> Result<(Pattern, Vec<Found>), Ended> {
    let Sought {
        dialect,
        pattern,
        flags,
        case,
    } = sought;
    let of = needed(dialect, pattern, flags, case, asks, budget)?;
    let all = every(dialect, &of, s, false, budget)?;
    proof! {
        reveal(regex_matches);
        assert(matches_of(sought, asks, s@)->0 =~= matched(all@, s@, names_of(of.names@)));
    }
    Ok((of, all))
}

/// What a match holds under a number.
#[verus_spec(r =>
    requires
        stands_in(*x, s@, of.groups),
    ensures
        part_of(r) == numbered_group(match_with(*x, s@, *of), n as nat),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
fn numbered<'a>(s: &'a [char], x: &Found, of: &Pattern, n: u64) -> Option<&'a [char]> {
    if n == 0 {
        return Some(slice_subrange(s, x.start, x.end.at));
    }
    let Ok(n) = usize::try_from(n) else {
        return None;
    };
    if n > x.end.groups.len() {
        return None;
    }
    let at = n - 1;
    proof! {
        assert(found_of(*x).end.groups[at as int] == groups_of(x.end.groups@)[at as int]);
        assert(x.end.groups@[at as int] matches Some((a, b)) ==> a <= b <= s@.len());
    }
    match x.end.groups[at] {
        Some((from, to)) => Some(slice_subrange(s, from, to)),
        None => None,
    }
}

/// And under a name.
#[verus_spec(r =>
    requires
        stands_in(*x, s@, of.groups),
    ensures
        part_of(r) == named_group(match_with(*x, s@, *of), name@),
)]
fn called<'a>(s: &'a [char], x: &Found, of: &Pattern, name: &[char]) -> Option<&'a [char]> {
    match number_among(&of.names, name) {
        Some(n) => numbered(s, x, of, n as u64),
        None => None,
    }
}

/// What one part of the text to put in stands for.
#[verus_verify]
enum Piece<'a> {
    /// A character.
    One(char),
    /// What a group holds.
    Held(Option<&'a [char]>),
}

verus! {

/// The text it stands for.
spec fn piece_of(of: Piece<'_>) -> Text {
    match of {
        Piece::One(c) => seq![c],
        Piece::Held(of) => group_text(part_of(of)),
    }
}

} // verus!

/// The part of the text to put in that starts at a place, and where the next
/// one does.
#[verus_spec(r =>
    requires
        at < new@.len(),
        stands_in(*x, s@, of.groups),
    ensures
        match r {
            Ok((piece, next)) => at < next <= new@.len() && filled(
                new@.skip(at as int),
                match_with(*x, s@, *of),
            ) == piece_of(piece) + filled(new@.skip(next as int), match_with(*x, s@, *of)),
            Err(why) => is_unanswered(why),
        },
)]
fn piece<'a>(
    new: &[char],
    at: usize,
    s: &'a [char],
    x: &Found,
    of: &Pattern,
    budget: &Budget,
) -> Result<(Piece<'a>, usize), Ended> {
    proof_decl! {
        let ghost rest = new@.skip(at as int);
        let ghost m = match_with(*x, s@, *of);
    }
    proof! {
        assert(rest.skip(1) =~= new@.skip(at + 1));
        assert(rest.len() >= 2 ==> rest.skip(2) =~= new@.skip(at + 2));
        assert(rest[0] == new@[at as int]);
        assert(rest.len() >= 2 ==> rest[1] == new@[at + 1]);
    }
    if new[at] != '$' || new.len() - at < 2 {
        return Ok((Piece::One(new[at]), at + 1));
    }
    let c = new[at + 1];
    if c == '$' {
        return Ok((Piece::One('$'), at + 2));
    }
    if '0' <= c && c <= '9' {
        return Ok((
            Piece::Held(numbered(s, x, of, u64::from(c as u32 - 48))),
            at + 2,
        ));
    }
    if c != '{' {
        return Ok((Piece::One('$'), at + 1));
    }
    budget.spend((new.len() - at) as u64 / 64)?;
    proof! { lemma_find_rest(new@, seq!['}'], at as int, (at + 2) as nat); }
    let close = ['}'];
    proof! { assert(close@ =~= seq!['}']); }
    match first_of(new, &close, at + 2) {
        Some(end) if at + 2 < end => {
            let name = slice_subrange(new, at + 2, end);
            proof! {
                assert(name@ =~= rest.subrange(2, end - at));
                assert(name@.skip(0) =~= name@);
                assert(name@.subrange(0, name@.len() as int) =~= name@);
                assert(rest.skip(end - at + 1) =~= new@.skip(end + 1));
            }
            let held = if digits(name, 0) == name.len() {
                match whole(name, 0, name.len()) {
                    Some(n) => numbered(s, x, of, n),
                    // No pattern has that many.
                    None => None,
                }
            } else {
                called(s, x, of, name)
            };
            Ok((Piece::Held(held), end + 1))
        }
        _ => Ok((Piece::One('$'), at + 1)),
    }
}

/// Puts a part of a text behind another.
#[verus_spec(r =>
    ensures
        match r {
            Ok(()) => final(out)@ == old(out)@ + more@,
            Err(why) => is_unanswered(why),
        },
)]
fn append(out: &mut Vec<char>, more: &[char], budget: &Budget) -> Result<(), Ended> {
    budget.hold((more.len() as u64).saturating_mul(4))?;
    let mut i: usize = 0;
    proof! { assert(more@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more@.len(),
            out@ =~= old(out)@ + more@.take(i as int),
        decreases more@.len() - i,
    ))]
    while i < more.len() {
        out.push(more[i]);
        i += 1;
    }
    proof! { assert(more@.take(i as int) =~= more@); }
    Ok(())
}

/// Puts what a match is replaced with behind a text.
#[verus_spec(r =>
    requires
        stands_in(*x, s@, of.groups),
    ensures
        match r {
            Ok(()) => final(out)@ == old(out)@ + filled(new@, match_with(*x, s@, *of)),
            Err(why) => is_unanswered(why),
        },
)]
fn fill(
    out: &mut Vec<char>,
    new: &[char],
    s: &[char],
    x: &Found,
    of: &Pattern,
    budget: &Budget,
) -> Result<(), Ended> {
    budget.hold((new.len() as u64).saturating_mul(4))?;
    let mut at: usize = 0;
    proof_decl! {
        let ghost m = match_with(*x, s@, *of);
        let ghost all = old(out)@ + filled(new@, m);
    }
    proof! { assert(new@.skip(0) =~= new@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= new@.len(),
            stands_in(*x, s@, of.groups),
            m == match_with(*x, s@, *of),
            out@ + filled(new@.skip(at as int), m) == all,
        decreases new@.len() - at,
    ))]
    while at < new.len() {
        let (piece, next) = piece(new, at, s, x, of, budget)?;
        proof_decl! {
            let ghost was = out@;
            let ghost more = piece_of(piece);
        }
        match piece {
            Piece::One(c) => out.push(c),
            Piece::Held(Some(held)) => append(out, held, budget)?,
            Piece::Held(None) => {}
        }
        proof! {
            assert(out@ =~= was + more);
            let rest = filled(new@.skip(next as int), m);
            assert((was + more) + rest =~= was + (more + rest));
        }
        at = next;
    }
    proof! {
        assert(new@.skip(at as int) =~= Seq::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    Ok(())
}

/// "The text with a value for each match", or for the first.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => matches_of(
                sought,
                if only_first { Asks::First } else { Asks::Groups },
                read_of(*v),
            ) matches Some(m) && value_of(r) == Means::Str(
                rewritten(read_of(*v), m, read_of(*new), 0, only_first),
            ),
            Err(why) => is_unanswered(why),
        },
)]
pub(crate) fn replace_matches(
    v: &Value,
    sought: Sought<'_>,
    new: &Value,
    only_first: bool,
    budget: &Budget,
) -> Result<Value, Ended> {
    let (s, new) = (text_in(v), text_in(new));
    if only_first {
        let (of, x) = first_match(sought, Asks::First, &s, budget)?;
        proof! { reveal_with_fuel(rewritten, 2); }
        let Some(x) = x else {
            proof! { assert(s@.skip(0) =~= s@); }
            return Ok(text(&s));
        };
        let mut out: Vec<char> = Vec::new();
        append(&mut out, slice_subrange(&s, 0, x.start), budget)?;
        fill(&mut out, &new, &s, &x, &of, budget)?;
        append(&mut out, slice_subrange(&s, x.end.at, s.len()), budget)?;
        proof! {
            assert(s@.subrange(x.end.at as int, s@.len() as int) =~= s@.skip(x.end.at as int));
            assert(out@ =~= s@.subrange(0, x.start as int) + filled(new@, match_with(x, s@, of))
                + s@.skip(x.end.at as int));
        }
        return Ok(text(&out));
    }
    let (of, all) = every_match(sought, Asks::Groups, &s, budget)?;
    let out = replaced(&s, &new, &of, &all, budget)?;
    Ok(text(&out))
}

/// The text with a value for each of its matches.
#[verus_spec(r =>
    requires
        in_line(all@, s@, of.groups),
    ensures
        match r {
            Ok(r) => r@ == rewritten(s@, matched(all@, s@, names_of(of.names@)), new@, 0, false),
            Err(why) => is_unanswered(why),
        },
)]
fn replaced(
    s: &[char],
    new: &[char],
    of: &Pattern,
    all: &Vec<Found>,
    budget: &Budget,
) -> Result<Vec<char>, Ended> {
    proof_decl! {
        let ghost m = matched(all@, s@, names_of(of.names@));
        let ghost whole = rewritten(s@, m, new@, 0, false);
    }
    let mut out: Vec<char> = Vec::new();
    let mut at: usize = 0;
    let mut i: usize = 0;
    proof! {
        assert(m.skip(0) =~= m);
        assert(out@ + whole =~= whole);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            at <= s@.len(),
            in_line(all@, s@, of.groups),
            m == matched(all@, s@, names_of(of.names@)),
            forall|k: int| i <= k < all@.len() ==> at <= (#[trigger] all@[k]).start,
            out@ + rewritten(s@, m.skip(i as int), new@, at as nat, false) == whole,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let x = &all[i];
        proof_decl! { let ghost was = out@; }
        proof! { assert(stands_in(all@[i as int], s@, of.groups)); }
        append(&mut out, slice_subrange(s, at, x.start), budget)?;
        fill(&mut out, new, s, x, of, budget)?;
        proof! {
            let left = m.skip(i as int);
            assert(left[0] == match_with(*x, s@, *of));
            assert(left.skip(1) =~= m.skip(i + 1));
            let rest = rewritten(s@, m.skip(i + 1), new@, x.end.at as nat, false);
            let here = s@.subrange(at as int, x.start as int);
            let put = filled(new@, match_with(*x, s@, *of));
            assert(rewritten(s@, left, new@, at as nat, false) == here + put + rest);
            assert(out@ + rest =~= was + (here + put + rest));
        }
        at = x.end.at;
        i += 1;
    }
    append(&mut out, slice_subrange(s, at, s.len()), budget)?;
    proof! {
        assert(m.skip(i as int).len() == 0);
        assert(s@.subrange(at as int, s@.len() as int) =~= s@.skip(at as int));
    }
    Ok(out)
}

/// What a match holds in a group.
#[verus_spec(r =>
    requires
        stands_in(*x, s@, of.groups),
    ensures
        part_of(r) == formal::group_of(match_with(*x, s@, *of), capture_group_of(*group)),
)]
fn held<'a>(s: &'a [char], x: &Found, of: &Pattern, group: &CaptureGroup) -> Option<&'a [char]> {
    match group {
        CaptureGroup::Number(n) => numbered(s, x, of, *n),
        CaptureGroup::Name(name) => called(s, x, of, &crate::read::characters(name.as_str())),
        CaptureGroup::Named => None,
    }
}

/// A part of a text as a value.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => value_of(r) == Means::Str(of@),
            Err(why) => is_unanswered(why),
        },
)]
fn as_value(of: &[char], budget: &Budget) -> Result<Value, Ended> {
    let mut out: Vec<char> = Vec::new();
    append(&mut out, of, budget)?;
    proof! { assert(out@ =~= of@); }
    // The value itself, beside its characters.
    budget.hold(32)?;
    Ok(text(&out))
}

verus! {

/// What a pattern matched, or what stands for it where it matched nothing.
spec fn match_or_none(x: Option<&Found>, s: Text, of: Pattern) -> Match {
    match x {
        Some(x) => match_with(*x, s, of),
        None => Match { start: 0, end: 0, groups: Seq::empty(), names: names_of(of.names@) },
    }
}

} // verus!

/// "A map of all named groups", of a match or of none.
#[verus_spec(r =>
    requires
        x matches Some(x) ==> stands_in(*x, s@, of.groups),
    ensures
        match r {
            Ok(r) => value_of(r) == Means::Map(
                all_named(match_or_none(x, s@, *of), names_of(of.names@), empty),
            ),
            Err(why) => is_unanswered(why),
        },
)]
fn named_groups(
    s: &[char],
    x: Option<&Found>,
    of: &Pattern,
    empty: bool,
    budget: &Budget,
) -> Result<Value, Ended> {
    // The map itself.
    budget.hold(32)?;
    let mut out: Vec<(String, Value)> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost m = match_or_none(x, s@, *of);
        let ghost names = names_of(of.names@);
    }
    proof! {
        assert(names.take(0) =~= Seq::empty());
        assert(record_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.names@.len(),
            x matches Some(x) ==> stands_in(*x, s@, of.groups),
            m == match_or_none(x, s@, *of),
            names == names_of(of.names@),
            record_of(out) == all_named(m, names.take(i as int), empty),
        decreases of.names@.len() - i,
    ))]
    while i < of.names.len() {
        proof! {
            assert(names.take(i + 1).drop_last() =~= names.take(i as int));
            assert(names.take(i + 1).last() == names[i as int]);
        }
        let held = match x {
            Some(x) => numbered(s, x, of, of.names[i].1 as u64),
            None => None,
        };
        let held = match held {
            Some(held) => Some(as_value(held, budget)?),
            None => {
                if empty {
                    let none: Vec<char> = Vec::new();
                    proof! { assert(none@ =~= Seq::empty()); }
                    Some(as_value(none.as_slice(), budget)?)
                } else {
                    None
                }
            }
        };
        if let Some(held) = held {
            // It is put in its place among those that are there.
            budget.spend(out.len() as u64 / 16 + 1)?;
            budget.hold(of.names[i].0.len() as u64)?;
            set(&mut out, string(&of.names[i].0), held);
        }
        i += 1;
    }
    proof! { assert(names.take(i as int) =~= names); }
    Ok(Value::Map(out))
}

/// "A map of all named groups" of the first match. "With `empty` […], no match
/// is a map of empty texts."
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => matches_of(sought, Asks::First, read_of(*v)) matches Some(m) && value_of(r)
                == if m.len() > 0 {
                    Means::Map(all_named(m[0], m[0].names, empty))
                } else if empty {
                    let none = no_match_of(
                        sought.dialect,
                        sought.pattern@,
                        sought.flags@,
                        sought.case,
                        Asks::First,
                    );
                    Means::Map(all_named(none, none.names, empty))
                } else {
                    Means::Missing
                },
            Err(why) => is_unanswered(why),
        },
)]
pub(crate) fn capture_named(
    v: &Value,
    sought: Sought<'_>,
    empty: bool,
    budget: &Budget,
) -> Result<Value, Ended> {
    let s = text_in(v);
    let (of, x) = first_match(sought, Asks::First, &s, budget)?;
    if x.is_none() && !empty {
        return Ok(Value::Missing);
    }
    named_groups(&s, x.as_ref(), &of, empty, budget)
}

/// "With `"named"` and `all`, one map for each match."
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => matches_of(sought, Asks::Groups, read_of(*v)) matches Some(m) && value_of(r) == {
                let values = at_most(each_named(m, empty), most_of(most));
                if values.len() == 0 && !empty {
                    Means::Missing
                } else {
                    Means::List(values)
                }
            },
            Err(why) => is_unanswered(why),
        },
)]
pub(crate) fn capture_all_named(
    v: &Value,
    sought: Sought<'_>,
    empty: bool,
    most: Option<u64>,
    budget: &Budget,
) -> Result<Value, Ended> {
    let s = text_in(v);
    let (of, all) = every_match(sought, Asks::Groups, &s, budget)?;
    #[expect(
        clippy::cast_possible_truncation,
        reason = "it is below how many there are"
    )]
    let many = match most {
        Some(most) if most < all.len() as u64 => most as usize,
        _ => all.len(),
    };
    let mut out: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost m = matched(all@, s@, names_of(of.names@));
        let ghost maps = each_named(m, empty);
    }
    proof! { assert(values_of(out) =~= maps.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many <= all@.len(),
            in_line(all@, s@, of.groups),
            m == matched(all@, s@, names_of(of.names@)),
            maps == each_named(m, empty),
            maps.len() == all@.len(),
            values_of(out) == maps.take(i as int),
        decreases many - i,
    ))]
    while i < many {
        proof! {
            assert(stands_in(all@[i as int], s@, of.groups));
            assert(m[i as int] == match_with(all@[i as int], s@, of));
        }
        proof_decl! { let ghost was = values_of(out); }
        let made = named_groups(&s, Some(&all[i]), &of, empty, budget)?;
        out.push(made);
        i += 1;
        proof! {
            assert(values_of(out) =~= was.push(value_of(made)));
            assert(values_of(out) =~= maps.take(i as int));
        }
    }
    proof! {
        assert(maps.take(many as int) =~= at_most(maps, most_of(most)));
        assert(values_of(out).len() == out@.len());
    }
    if out.is_empty() && !empty {
        return Ok(Value::Missing);
    }
    Ok(Value::List(out))
}

/// What a group of the first match holds.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => matches_of(sought, Asks::First, read_of(*v)) matches Some(m) && value_of(r)
                == match if m.len() == 0 { None } else { formal::group_of(m[0], capture_group_of(*group)) } {
                Some(s) => Means::Str(s),
                None => if empty { Means::Str(Seq::empty()) } else { Means::Missing },
            },
            Err(why) => is_unanswered(why),
        },
)]
pub(crate) fn capture_one(
    v: &Value,
    sought: Sought<'_>,
    group: &CaptureGroup,
    empty: bool,
    budget: &Budget,
) -> Result<Value, Ended> {
    let s = text_in(v);
    let (of, x) = first_match(sought, Asks::First, &s, budget)?;
    if let Some(x) = x {
        if let Some(held) = held(&s, &x, &of, group) {
            return as_value(held, budget);
        }
    }
    if empty {
        let none: Vec<char> = Vec::new();
        proof! { assert(none@ =~= Seq::empty()); }
        return Ok(text(&none));
    }
    Ok(Value::Missing)
}

verus! {

/// The most matches given, as the definition counts them.
pub(crate) open(crate) spec fn most_of(most: Option<u64>) -> Option<nat> {
    match most {
        Some(most) => Some(most as nat),
        None => None,
    }
}

/// One more, if there is room for it.
proof fn lemma_at_most(of: Seq<Means>, last: Means, most: Option<u64>)
    ensures
        at_most(of.push(last), most_of(most)) == if most matches Some(n) && n <= of.len() {
            at_most(of, most_of(most))
        } else {
            at_most(of, most_of(most)).push(last)
        },
        at_most(of, most_of(most)).len() == match most {
            Some(n) if n <= of.len() => n as nat,
            _ => of.len(),
        },
{
    if let Some(n) = most {
        if n <= of.len() {
            assert(of.push(last).take(n as int) =~= of.take(n as int));
            assert(n == of.len() ==> of.take(n as int) =~= of);
        }
    }
}

} // verus!

/// What a group holds, match by match.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => matches_of(sought, Asks::Groups, read_of(*v)) matches Some(m) && value_of(r) == {
                let values = at_most(formal::captured(m, capture_group_of(*group)), most_of(most));
                if values.len() == 0 && !empty {
                    Means::Missing
                } else {
                    Means::List(values)
                }
            },
            Err(why) => is_unanswered(why),
        },
)]
pub(crate) fn capture_all(
    v: &Value,
    sought: Sought<'_>,
    group: &CaptureGroup,
    empty: bool,
    most: Option<u64>,
    budget: &Budget,
) -> Result<Value, Ended> {
    let s = text_in(v);
    let (of, all) = every_match(sought, Asks::Groups, &s, budget)?;
    let mut out: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost m = matched(all@, s@, names_of(of.names@));
        let ghost which = capture_group_of(*group);
    }
    proof! {
        assert(m.take(0) =~= Seq::empty());
        assert(values_of(out) =~= Seq::empty());
        assert(at_most(Seq::empty(), most_of(most)) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            in_line(all@, s@, of.groups),
            m == matched(all@, s@, names_of(of.names@)),
            which == capture_group_of(*group),
            values_of(out) == at_most(formal::captured(m.take(i as int), which), most_of(most)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = formal::captured(m.take(i as int), which); }
        proof! {
            assert(stands_in(all@[i as int], s@, of.groups));
            assert(m.take(i + 1).drop_last() =~= m.take(i as int));
            assert(m.take(i + 1).last() == match_with(all@[i as int], s@, of));
            assert(values_of(out).len() == out@.len());
        }
        if let Some(held) = held(&s, &all[i], &of, group) {
            proof! { lemma_at_most(before, Means::Str(held@), most); }
            let room = match most {
                Some(most) => (out.len() as u64) < most,
                None => true,
            };
            if room {
                let made = as_value(held, budget)?;
                proof_decl! { let ghost was = values_of(out); }
                out.push(made);
                proof! { assert(values_of(out) =~= was.push(value_of(made))); }
            }
        }
        i += 1;
    }
    proof! {
        assert(m.take(i as int) =~= m);
        assert(values_of(out).len() == out@.len());
    }
    if out.is_empty() && !empty {
        return Ok(Value::Missing);
    }
    Ok(Value::List(out))
}
