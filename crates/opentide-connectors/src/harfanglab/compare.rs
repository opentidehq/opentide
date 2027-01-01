//! Whether the rule a HarfangLab tenant holds is the one a deploy would write
//! (#4208, #4209): the verdict of `opentide drift` and of a deploy's
//! verification, for a Sigma rule and a YARA file alike, parameterised by what
//! each kind compares (its [`Compared`] members, a profile).
//!
//! Proved with Verus, for every profile and every pair of JSON values, over the
//! verified object model of `opentide_core::json` (its members in order, each
//! key once, `index_of`):
//!
//! - [`unchanged`] is `unchanged_spec`: both values are objects, and every
//!   member the profile compares agrees (`agree`) once normalised; a member
//!   missing and a member `null` are the same (`member`);
//! - a member outside the profile never causes a difference
//!   (`theorem_outside_the_profile`), nor does one the body leaves out that the
//!   profile marks kept, whatever the tenant holds there (`theorem_left_out`): a
//!   deploy does not set it; any other member left out is a difference when the
//!   tenant holds a value there (`theorem_left_out_not_kept`);
//! - a rule is unchanged against itself, whenever each member compared is a
//!   value the profile can compare (`theorem_reflexive`);
//! - only final newlines are ignored, and only for a member the profile marks:
//!   two texts that differ anywhere else are a difference
//!   (`theorem_only_final_newlines`).
//!
//! A value the profile cannot compare (a fraction, a list, an object) is a
//! difference: uncertain is changed. Which members HarfangLab rewrites is not
//! provable (vendor behaviour, `.agents/skills/verus/SKILL.md` rule 5); it is the
//! profiles' data, in [`super::SIGMA_PROFILE`] and [`super::YARA_PROFILE`]. A
//! normal build erases the specs and proofs.

use opentide_core::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_core::json::{index_of, whole};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// One member a kind compares, and how.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Compared {
    /// The member's key in the body and in the tenant's answer.
    pub key: &'static str,
    /// Whether the newlines that end its text are ignored: the tenant answers
    /// the text without them (a Sigma rule's `content`, #4208).
    pub final_newlines: bool,
    /// Whether a body that leaves it out (or sends `null`) leaves it as the
    /// tenant has it: a deploy does not set it, so whatever is held is no
    /// difference (an override the rule does not set, #4208). Otherwise a
    /// member left out must be missing or `null` on the tenant too.
    pub kept: bool,
}

/// Whether *held* (what the tenant answers) and *expected* (what the deploy
/// writes) agree on every member *profile* compares: both are objects, and each
/// compared member the body sends is held as the same boolean, whole number (by
/// its value, whichever variant holds it) or text (without its final newlines
/// when the profile says so). A member the body leaves out, or sends `null`, is
/// held missing or `null`, or is one the profile marks kept, whatever is held.
/// Any other value is a difference. Pure:
/// nothing is sent.
#[verus_spec(r => ensures r == unchanged_spec(profile@, *held, *expected))]
pub fn unchanged(profile: &[Compared], held: &Json, expected: &Json) -> bool {
    let Json::Object(held_members) = held else {
        return false;
    };
    let Json::Object(expected_members) = expected else {
        return false;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= profile@.len(),
            *held == Json::Object(*held_members),
            *expected == Json::Object(*expected_members),
            forall|j: int|
                0 <= j < i ==> #[trigger] agree(
                    profile@[j].final_newlines,
                    profile@[j].kept,
                    member_of(held_members@, profile@[j].key@),
                    member_of(expected_members@, profile@[j].key@),
                ),
        decreases profile@.len() - i,
    ))]
    while i < profile.len() {
        let compared = profile[i];
        let held_value = held_members.member(compared.key);
        let expected_value = expected_members.member(compared.key);
        proof! {
            assert(compared.key@ == profile@[i as int].key@);
            assert(compared.kept == profile@[i as int].kept);
            assert(compared.final_newlines == profile@[i as int].final_newlines);
            assert(*held == Json::Object(*held_members));
            assert(*expected == Json::Object(*expected_members));
            match held_value {
                Some(v) => {},
                None => {},
            }
            match expected_value {
                Some(v) => {},
                None => {},
            }
            assert(value_of(held_value) == member_of(held_members@, compared.key@));
            assert(value_of(expected_value) == member_of(expected_members@, compared.key@));
            assert(value_of(held_value) == member(*held, profile@[i as int].key@));
            assert(value_of(expected_value) == member(*expected, profile@[i as int].key@));
        }
        if !agree_values(
            compared.final_newlines,
            compared.kept,
            held_value,
            expected_value,
        ) {
            proof! {
                assert(!agree(
                    profile@[i as int].final_newlines,
                    profile@[i as int].kept,
                    member(*held, profile@[i as int].key@),
                    member(*expected, profile@[i as int].key@),
                ));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the member *held* answers and the one *expected* writes agree
/// (`agree`): `None` is a member missing, the same as `null`.
#[verus_spec(r => ensures r == agree(final_newlines, kept, value_of(held), value_of(expected)))]
#[expect(
    clippy::cast_sign_loss,
    reason = "each cast follows its own check that the value is not negative"
)]
fn agree_values(
    final_newlines: bool,
    kept: bool,
    held: Option<&Json>,
    expected: Option<&Json>,
) -> bool {
    let held_absent = is_absent(held);
    let expected_absent = is_absent(expected);
    if expected_absent {
        // A kept member the body leaves out is not the deploy's to set:
        // whatever the tenant holds there is no difference. Any other must be
        // left out on the tenant too.
        return kept || held_absent;
    }
    if held_absent {
        return false;
    }
    match (expected, held) {
        (Some(Json::Bool(expected)), Some(Json::Bool(held))) => *expected == *held,
        (Some(Json::Str(expected)), Some(Json::Str(held))) => {
            same_text(final_newlines, expected.as_str(), held.as_str())
        }
        (Some(Json::Int(expected)), Some(Json::Int(held))) => *expected == *held,
        (Some(Json::UInt(expected)), Some(Json::UInt(held))) => *expected == *held,
        (Some(Json::Int(expected)), Some(Json::UInt(held))) => {
            *expected >= 0 && *expected as u64 == *held
        }
        (Some(Json::UInt(expected)), Some(Json::Int(held))) => {
            *held >= 0 && *held as u64 == *expected
        }
        _ => false,
    }
}

/// Whether a member is missing or `null`.
#[verus_spec(r => ensures r == (value_of(value) is Null))]
fn is_absent(value: Option<&Json>) -> bool {
    match value {
        None => true,
        Some(Json::Null) => true,
        Some(_) => false,
    }
}

/// Whether two texts are the same, ignoring the newlines that end each when
/// *final_newlines* says so: in one pass, side by side, until they part; then
/// they agree only if what is left of each is newlines.
#[verus_spec(r => ensures r == same_text_spec(final_newlines, a@, b@))]
fn same_text(final_newlines: bool, a: &str, b: &str) -> bool {
    let mut lefts = a.chars();
    let mut rights = b.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= a@.len(),
            i <= b@.len(),
            lefts.remaining() == a@.skip(i),
            rights.remaining() == b@.skip(i),
            a@.take(i) == b@.take(i),
        decreases a@.len() - i,
    ))]
    loop {
        let left = lefts.next();
        let right = rights.next();
        let parted = match (left, right) {
            (None, None) => {
                proof! {
                    assert(a@ =~= a@.take(i));
                    assert(b@ =~= b@.take(i));
                }
                return true;
            }
            (Some(l), Some(r)) => l != r,
            _ => true,
        };
        if parted {
            proof! {
                lemma_parted(a@, b@, i);
            }
            if !final_newlines {
                return false;
            }
            proof! {
                // What is left of each, the character read last first, is the
                // text from where they parted.
                match left {
                    Some(l) => {
                        assert(seq![l] + lefts.remaining() =~= a@.skip(i));
                    },
                    None => {
                        assert(a@.skip(i) =~= Seq::<char>::empty());
                    },
                }
                match right {
                    Some(r) => {
                        assert(seq![r] + rights.remaining() =~= b@.skip(i));
                    },
                    None => {
                        assert(b@.skip(i) =~= Seq::<char>::empty());
                    },
                }
            }
            let left_rest = ends_with_newlines(left, &mut lefts, a);
            let right_rest = ends_with_newlines(right, &mut rights, b);
            return left_rest && right_rest;
        }
        proof! {
            assert(a@.take(i + 1) =~= a@.take(i).push(a@[i]));
            assert(b@.take(i + 1) =~= b@.take(i).push(b@[i]));
            assert(a@.skip(i).skip(1) =~= a@.skip(i + 1));
            assert(b@.skip(i).skip(1) =~= b@.skip(i + 1));
            i = i + 1;
        }
    }
}

/// Whether *first* (the character read last, `None` at the end) and what
/// *rest* has left are all newlines. *text* is the text *rest* reads: it
/// bounds the loop, as what an iterator has left cannot.
#[verus_spec(r =>
    requires
        first is None ==> old(rest).remaining().len() == 0,
        old(rest).remaining().len() <= text@.len(),
    ensures
        r == newlines(match first {
            Some(c) => seq![c] + old(rest).remaining(),
            None => Seq::empty(),
        }),
)]
fn ends_with_newlines(first: Option<char>, rest: &mut std::str::Chars<'_>, text: &str) -> bool {
    let _ = text; // read by the proof alone, as the loop's bound
    match first {
        None => {
            proof! {
                assert(Seq::<char>::empty().len() == 0);
            }
            true
        }
        Some(c) => {
            if c != '\n' {
                proof! {
                    assert((seq![c] + old(rest).remaining())[0] == c);
                }
                return false;
            }
            proof_decl! {
                let ghost start = old(rest).remaining();
                let ghost mut k: int = 0;
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= k <= start.len(),
                    start == old(rest).remaining(),
                    c == '\n',
                    first == Some(c),
                    start.len() <= text@.len(),
                    rest.remaining() == start.skip(k),
                    newlines(start.take(k)),
                decreases text@.len() - k,
            ))]
            loop {
                match rest.next() {
                    None => {
                        proof! {
                            assert(start =~= start.take(k));
                            assert(newlines(seq![c] + start)) by {
                                assert forall|m: int|
                                    0 <= m < (seq![c] + start).len() implies #[trigger] (seq![c]
                                    + start)[m] == '\n' by {
                                    if m == 0 {
                                        assert((seq![c] + start)[0] == c);
                                    } else {
                                        assert((seq![c] + start)[m] == start[m - 1]);
                                        assert(start.take(k)[m - 1] == '\n');
                                    }
                                }
                            }
                        }
                        return true;
                    }
                    Some(d) => {
                        if d != '\n' {
                            proof! {
                                assert(start.skip(k)[0] == start[k]);
                                assert(d == start[k]);
                                assert((seq![c] + start)[k + 1] == start[k]);
                                assert(!newlines(seq![c] + start));
                            }
                            return false;
                        }
                        proof! {
                            assert(start.take(k + 1) =~= start.take(k).push(d));
                            assert(start.skip(k).skip(1) =~= start.skip(k + 1));
                            k = k + 1;
                        }
                    }
                }
            }
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The value of `key` among `members`: `null` when there is none.
pub open spec fn member_of(members: Seq<(String, Json)>, key: Seq<char>) -> Json {
    match index_of(members, key) {
        Some(i) => members[i].1,
        None => Json::Null,
    }
}

/// The value of `key` in `json`: `null` when `json` is no object or has none.
pub open spec fn member(json: Json, key: Seq<char>) -> Json {
    match json {
        Json::Object(members) => member_of(members@, key),
        _ => Json::Null,
    }
}

/// A member as `Object::member` answers it: `null` when missing.
pub open spec fn value_of(value: Option<&Json>) -> Json {
    match value {
        Some(json) => *json,
        None => Json::Null,
    }
}

/// Every character is a newline.
pub open spec fn newlines(s: Seq<char>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == '\n'
}

/// `s` without the newlines that end it.
pub open spec fn without_final_newlines(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && s.last() == '\n' {
        without_final_newlines(s.drop_last())
    } else {
        s
    }
}

/// Two texts are the same: exactly, or without their final newlines.
pub open spec fn same_text_spec(final_newlines: bool, a: Seq<char>, b: Seq<char>) -> bool {
    if final_newlines {
        without_final_newlines(a) == without_final_newlines(b)
    } else {
        a == b
    }
}

/// A member held and the member expected agree: the body leaves it out (or
/// sends `null`) and it is kept, whatever is held, or held missing or `null`
/// too; or the same boolean, the same text (`same_text_spec`), or the same
/// whole number. Anything else (a member sent and not held, a fraction, a list,
/// an object, two kinds of value) is a difference.
pub open spec fn agree(final_newlines: bool, kept: bool, held: Json, expected: Json) -> bool {
    match (expected, held) {
        (Json::Null, Json::Null) => true,
        (Json::Null, _) => kept,
        (Json::Bool(e), Json::Bool(h)) => e == h,
        (Json::Str(e), Json::Str(h)) => same_text_spec(final_newlines, e@, h@),
        _ => whole(expected) is Some && whole(expected) == whole(held),
    }
}

/// The profile compares `key`.
pub open spec fn compares(profile: Seq<Compared>, key: Seq<char>) -> bool {
    exists|i: int| 0 <= i < profile.len() && #[trigger] profile[i].key@ == key
}

/// The verdict: both are objects, and every member the profile compares
/// agrees.
pub open spec fn unchanged_spec(profile: Seq<Compared>, held: Json, expected: Json) -> bool {
    &&& held is Object
    &&& expected is Object
    &&& forall|i: int|
        0 <= i < profile.len() ==> #[trigger] agree(
            profile[i].final_newlines,
            profile[i].kept,
            member(held, profile[i].key@),
            member(expected, profile[i].key@),
        )
}

/// A value the profile can compare with itself: `null`, a boolean, a text or a
/// whole number.
pub open spec fn comparable(value: Json) -> bool {
    value is Null || value is Bool || value is Str || value is Int || value is UInt
}

/// Without its final newlines, a text is a prefix of itself, and keeps every
/// character when it does not end in newlines alone.
proof fn lemma_without_final_newlines(s: Seq<char>)
    ensures
        without_final_newlines(s).len() <= s.len(),
        without_final_newlines(s) =~= s.take(without_final_newlines(s).len() as int),
        newlines(s) <==> without_final_newlines(s).len() == 0,
    decreases s.len(),
{
    if s.len() > 0 && s.last() == '\n' {
        lemma_without_final_newlines(s.drop_last());
        let t = without_final_newlines(s.drop_last());
        assert(t =~= s.take(t.len() as int)) by {
            assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] == s.take(
                t.len() as int,
            )[k] by {
                assert(t[k] == s.drop_last().take(t.len() as int)[k]);
            }
        }
        if newlines(s) {
            assert forall|k: int| 0 <= k < s.drop_last().len() implies #[trigger] s.drop_last()[k]
                == '\n' by {
                assert(s[k] == '\n');
            }
        }
        if newlines(s.drop_last()) {
            assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] == '\n' by {
                if k < s.len() - 1 {
                    assert(s.drop_last()[k] == '\n');
                }
            }
        }
    } else {
        if s.len() > 0 {
            assert(!newlines(s)) by {
                assert(s[s.len() - 1] != '\n');
            }
        } else {
            assert(newlines(s));
        }
        assert(s =~= s.take(s.len() as int));
    }
}

/// A text then `r`, without the final newlines: the text's own when `r` is
/// newlines alone, else the text then `r`'s.
proof fn lemma_without_final_newlines_concat(p: Seq<char>, r: Seq<char>)
    ensures
        newlines(r) ==> without_final_newlines(p + r) == without_final_newlines(p),
        !newlines(r) ==> without_final_newlines(p + r) == p + without_final_newlines(r),
    decreases r.len(),
{
    if r.len() == 0 {
        assert(p + r =~= p);
        assert(newlines(r));
    } else if r.last() == '\n' {
        assert((p + r).drop_last() =~= p + r.drop_last());
        lemma_without_final_newlines_concat(p, r.drop_last());
        if newlines(r) {
            assert(newlines(r.drop_last())) by {
                assert forall|k: int|
                    0 <= k < r.drop_last().len() implies #[trigger] r.drop_last()[k] == '\n' by {
                    assert(r[k] == '\n');
                }
            }
        } else {
            assert(!newlines(r.drop_last())) by {
                if newlines(r.drop_last()) {
                    assert forall|k: int| 0 <= k < r.len() implies #[trigger] r[k] == '\n' by {
                        if k < r.len() - 1 {
                            assert(r.drop_last()[k] == '\n');
                        }
                    }
                }
            }
        }
    } else {
        assert(!newlines(r)) by {
            assert(r[r.len() - 1] != '\n');
        }
        assert((p + r).last() == r.last());
    }
}

/// Two texts alike up to `i` that part there (one ends, or their characters
/// differ) are the same without their final newlines exactly when what is left
/// of each is newlines alone; and they are not the same text.
proof fn lemma_parted(a: Seq<char>, b: Seq<char>, i: int)
    requires
        0 <= i <= a.len(),
        i <= b.len(),
        a.take(i) == b.take(i),
        !(i < a.len() && i < b.len() && a[i] == b[i]),
        !(i == a.len() && i == b.len()),
    ensures
        a != b,
        (without_final_newlines(a) == without_final_newlines(b)) <==> (newlines(a.skip(i))
            && newlines(b.skip(i))),
{
    let p = a.take(i);
    let ra = a.skip(i);
    let rb = b.skip(i);
    assert(a =~= p + ra);
    assert(b =~= p + rb);
    if a == b {
        assert(a.len() == b.len());
        assert(i < a.len());
        assert(a[i] == b[i]);
    }
    lemma_without_final_newlines_concat(p, ra);
    lemma_without_final_newlines_concat(p, rb);
    lemma_without_final_newlines(p);
    lemma_without_final_newlines(ra);
    lemma_without_final_newlines(rb);
    if newlines(ra) && !newlines(rb) {
        assert(without_final_newlines(a).len() <= p.len());
        assert(without_final_newlines(b).len() > p.len());
    } else if !newlines(ra) && newlines(rb) {
        assert(without_final_newlines(b).len() <= p.len());
        assert(without_final_newlines(a).len() > p.len());
    } else if !newlines(ra) && !newlines(rb) {
        // Both go on past `p`, with the characters at which they part.
        let sa = without_final_newlines(ra);
        let sb = without_final_newlines(rb);
        assert(sa[0] == ra[0]);
        assert(sb[0] == rb[0]);
        assert(ra.len() > 0 && rb.len() > 0);
        assert(ra[0] == a[i] && rb[0] == b[i]);
        assert((p + sa)[i] == sa[0]);
        assert((p + sb)[i] == sb[0]);
    }
}

/// A member outside the profile never causes a difference: two answers that
/// agree on every member the profile compares get the same verdict, whatever
/// else either holds.
pub proof fn theorem_outside_the_profile(
    profile: Seq<Compared>,
    held: Json,
    other: Json,
    expected: Json,
)
    requires
        held is Object,
        other is Object,
        forall|k: Seq<char>| compares(profile, k) ==> member(held, k) == member(other, k),
    ensures
        unchanged_spec(profile, held, expected) == unchanged_spec(profile, other, expected),
{
    assert forall|i: int| 0 <= i < profile.len() implies member(held, (#[trigger] profile[i]).key@)
        == member(other, profile[i].key@) by {
        assert(compares(profile, profile[i].key@));
    }
}

/// A rule is unchanged against itself, when each member the profile compares
/// is a value it can compare.
pub proof fn theorem_reflexive(profile: Seq<Compared>, rule: Json)
    requires
        rule is Object,
        forall|k: Seq<char>| compares(profile, k) ==> comparable(#[trigger] member(rule, k)),
    ensures
        unchanged_spec(profile, rule, rule),
{
    assert forall|i: int| 0 <= i < profile.len() implies #[trigger] agree(
        profile[i].final_newlines,
        profile[i].kept,
        member(rule, profile[i].key@),
        member(rule, profile[i].key@),
    ) by {
        assert(compares(profile, profile[i].key@));
        assert(comparable(member(rule, profile[i].key@)));
    }
}

/// Only final newlines are ignored, and only where the profile says so: two
/// texts that differ once their final newlines are dropped are a difference,
/// and so are two that differ at all in a member that keeps them.
pub proof fn theorem_only_final_newlines(final_newlines: bool, kept: bool, a: String, b: String)
    ensures
        without_final_newlines(a@) != without_final_newlines(b@) ==> !agree(
            final_newlines,
            kept,
            Json::Str(a),
            Json::Str(b),
        ),
        !final_newlines && a@ != b@ ==> !agree(final_newlines, kept, Json::Str(a), Json::Str(b)),
        final_newlines && a@ != b@ && agree(final_newlines, kept, Json::Str(a), Json::Str(b)) ==> (
        without_final_newlines(a@) == without_final_newlines(b@)),
{
    if without_final_newlines(a@) != without_final_newlines(b@) {
        assert(a@ != b@);
    }
}

/// A kept member the body leaves out never causes a difference, whatever the
/// tenant holds there (a stale override): a deploy does not set it.
pub proof fn theorem_left_out(final_newlines: bool, held: Json)
    ensures
        agree(final_newlines, true, held, Json::Null),
{
}

/// Any other member the body leaves out (a `source_id` the tenant has and the
/// repository does not) is a difference when the tenant holds a value there.
pub proof fn theorem_left_out_not_kept(final_newlines: bool, held: Json)
    ensures
        agree(final_newlines, false, held, Json::Null) <==> held is Null,
{
}

} // verus!
