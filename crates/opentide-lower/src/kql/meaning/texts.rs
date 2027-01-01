//! KQL's operators on texts, and what `in` and `*` ask.
#[cfg(verus_keep_ghost)]
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::values::{
    anything_said, bool_text, both_of, by_box, by_row, compared_to, converted, either, nonzero,
    test_of, unlike,
};
#[cfg(verus_keep_ghost)]
use super::{Asked, Tabled, kept_as, loose, number_type, read, whole_type};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, all_of, any_of, not_of, only};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just, told_truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop, both};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{cast, is_finite};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, contains, ends, fold, has_word, regex_matches, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{Mapping, one_to_one, unicode_lower};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Fraction, Kind, WordPart};
use vstd::prelude::*;

verus! {

/// What an operator looks for.
pub(in crate::kql) ghost enum Looked {
    /// The whole text.
    Equal,
    /// A part of it.
    Contains,
    /// Its start.
    Starts,
    /// Its end.
    Ends,
    /// Words: a whole one, a start or an end of one.
    Word(WordPart),
}

/// An operator on texts: what it looks for, whether it compares as written, and
/// whether it is negated.
pub(in crate::kql) open spec fn text_operator(op: Text) -> Option<(Looked, bool, bool)> {
    let word = Looked::Word(WordPart::Whole);
    let prefix = Looked::Word(WordPart::Prefix);
    let suffix = Looked::Word(WordPart::Suffix);
    if op == "=~"@ {
        Some((Looked::Equal, false, false))
    } else if op == "!~"@ {
        Some((Looked::Equal, false, true))
    } else if op == "contains"@ || op == "like"@ {
        // As measured, `like` has no wildcard: it is `contains`, so
        // `"abc" like "a%"` is false and `"a%c" like "a%"` true.
        Some((Looked::Contains, false, false))
    } else if op == "!contains"@ || op == "notcontains"@ || op == "notlike"@ {
        Some((Looked::Contains, false, true))
    } else if op == "contains_cs"@ || op == "containscs"@ || op == "likecs"@ {
        Some((Looked::Contains, true, false))
    } else if op == "!contains_cs"@ || op == "notcontainscs"@ || op == "notlikecs"@ {
        Some((Looked::Contains, true, true))
    } else if op == "startswith"@ {
        Some((Looked::Starts, false, false))
    } else if op == "!startswith"@ {
        Some((Looked::Starts, false, true))
    } else if op == "startswith_cs"@ {
        Some((Looked::Starts, true, false))
    } else if op == "!startswith_cs"@ {
        Some((Looked::Starts, true, true))
    } else if op == "endswith"@ {
        Some((Looked::Ends, false, false))
    } else if op == "!endswith"@ {
        Some((Looked::Ends, false, true))
    } else if op == "endswith_cs"@ {
        Some((Looked::Ends, true, false))
    } else if op == "!endswith_cs"@ {
        Some((Looked::Ends, true, true))
    } else if op == "has"@ || op == ":"@ {
        Some((word, false, false))
    } else if op == "!has"@ {
        Some((word, false, true))
    } else if op == "has_cs"@ {
        Some((word, true, false))
    } else if op == "!has_cs"@ {
        Some((word, true, true))
    } else if op == "hasprefix"@ {
        Some((prefix, false, false))
    } else if op == "!hasprefix"@ {
        Some((prefix, false, true))
    } else if op == "hasprefix_cs"@ {
        Some((prefix, true, false))
    } else if op == "!hasprefix_cs"@ {
        Some((prefix, true, true))
    } else if op == "hassuffix"@ {
        Some((suffix, false, false))
    } else if op == "!hassuffix"@ {
        Some((suffix, false, true))
    } else if op == "hassuffix_cs"@ {
        Some((suffix, true, false))
    } else if op == "!hassuffix_cs"@ {
        Some((suffix, true, true))
    } else {
        None
    }
}

// ------------------------------------------------------------------ one text in another
/// Whether `v` is found in `s` under a letter case. "A word of `has` is a run
/// of letters and digits"; every text has the empty one.
pub(in crate::kql) open spec fn held(
    q: Asked,
    looked: Looked,
    case: Case,
    s: Text,
    v: Text,
) -> bool {
    let (t, w) = (fold(case, s), fold(case, v));
    match looked {
        Looked::Equal => t == w,
        Looked::Contains => contains(t, w),
        Looked::Starts => starts(t, w),
        Looked::Ends => ends(t, w),
        Looked::Word(part) => v.len() == 0 || has_word(q.own, "letters_digits"@, part, t, w),
    }
}

/// Whether every character is ASCII.
pub(in crate::kql) open spec fn ascii_text(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as u32) < 128
}

/// Whether `v` is found in `s` with both made small, each letter by Unicode's
/// simple lowercase mapping.
pub(in crate::kql) open spec fn lowered(q: Asked, looked: Looked, s: Text, v: Text) -> bool {
    held(q, looked, Case::Exact, unicode_lower(s, false), unicode_lower(v, false))
}

/// A text made small as .NET's invariant culture makes it: by Unicode's simple
/// lowercase mapping but for "İ" (U+0130), which stays itself, where
/// `UnicodeData.txt` maps it to "i". Measured on .NET 10 with ICU
/// (`"İ".ToLowerInvariant()` is "İ", `ToLower` of `en-US` "i").
pub(in crate::kql) open spec fn invariant_lower(s: Text) -> Text {
    s.map_values(
        |c: char|
            if c == 'İ' {
                c
            } else {
                one_to_one(Mapping::Lower, c)
            },
    )
}

/// Whether `v` is found in `s` with both made small as [`invariant_lower`]
/// does.
pub(in crate::kql) open spec fn lowered_invariant(
    q: Asked,
    looked: Looked,
    s: Text,
    v: Text,
) -> bool {
    held(q, looked, Case::Exact, invariant_lower(s), invariant_lower(v))
}

/// What making both texts small says: by Unicode's mapping ([`lowered`]) or by
/// .NET's invariant one ([`lowered_invariant`]). Which Kusto's engine takes is
/// open: no answer of it with an "İ" in a text that is not ASCII is recorded.
pub(in crate::kql) open spec fn made_small(q: Asked, looked: Looked, s: Text, v: Text) -> May {
    |t: Fate<Truth>|
        t == Ok::<Truth, Stop>(said(lowered(q, looked, s, v))) || t == Ok::<Truth, Stop>(
            said(lowered_invariant(q, looked, s, v)),
        )
}

/// What any of the foldings of letter case says: A to Z, each letter by
/// Unicode's simple folding, or both texts made small ([`made_small`]).
pub(in crate::kql) open spec fn any_folding(q: Asked, looked: Looked, s: Text, v: Text) -> May {
    |t: Fate<Truth>|
        {
            ||| t == Ok::<Truth, Stop>(said(held(q, looked, Case::Ascii, s, v)))
            ||| t == Ok::<Truth, Stop>(said(held(q, looked, Case::Simple, s, v)))
            ||| made_small(q, looked, s, v)(t)
        }
}

/// "Fold A to Z when the text looked for is ASCII, else each letter to its
/// small one." That is so of a needle that the query writes, as measured
/// (#5669, comment 8149406306, item 8; `tests/cases/kql.json`): `"Σ" contains
/// "σ"`, `has`, `startswith` and `=~` are true, and so is `"ẞ" =~ "ß"`, so a
/// needle that is not ASCII is never folded A to Z only; `"ς" =~ "σ"` and
/// `"ς" contains "σ"` are false, so it is made small ([`made_small`]), not
/// folded by Unicode's simple folding, which makes "ς" a "σ"; and the Kelvin
/// sign is not `=~` "k" nor `contains` it, so an ASCII needle folds A to Z
/// only.
pub(in crate::kql) open spec fn cased(q: Asked, looked: Looked, cs: bool, s: Text, v: Text) -> May {
    if cs {
        only(said(held(q, looked, Case::Exact, s, v)))
    } else if ascii_text(v) {
        only(said(held(q, looked, Case::Ascii, s, v)))
    } else {
        made_small(q, looked, s, v)
    }
}

/// The text of a value that was converted to one: "of a string \"\"".
pub(in crate::kql) open spec fn text_of(v: Value) -> Text {
    match one(v) {
        Value::Str(s) => s,
        _ => Seq::empty(),
    }
}

/// The test of two converted values.
pub(in crate::kql) open spec fn of_texts(
    q: Asked,
    looked: Looked,
    cs: bool,
    a: Comes,
    b: Comes,
) -> May {
    both_of(a, b, |x: Value, y: Value| cased(q, looked, cs, text_of(x), text_of(y)))
}

/// [`of_texts`], where the needle may be none that the query writes. As
/// measured (#5669, comment 8149406306, item 8), Kusto is not of one mind
/// about one of a column: the Kelvin sign `contains` and `startswith` a column
/// "k" but is not `=~` it, and "ẞ" `contains` a column "ß" but is not `=~` it.
/// So then any of the foldings is meant, also for an ASCII needle.
pub(in crate::kql) open spec fn of_needle(
    q: Asked,
    looked: Looked,
    cs: bool,
    written: bool,
    a: Comes,
    b: Comes,
) -> May {
    if written || cs {
        of_texts(q, looked, cs, a, b)
    } else {
        both_of(a, b, |x: Value, y: Value| any_folding(q, looked, text_of(x), text_of(y)))
    }
}

/// What an absent `dynamic` answers without being read as a text, as measured:
/// it has no word and no part, while its start and its end are those of "".
pub(in crate::kql) open spec fn absent_dynamic(looked: Looked) -> Option<bool> {
    match looked {
        Looked::Contains | Looked::Word(_) => Some(false),
        Looked::Equal | Looked::Starts | Looked::Ends => None,
    }
}

/// Whether a constant is a word of ASCII letters.
pub(in crate::kql) open spec fn letters_only(c: Option<Value>) -> bool {
    match c {
        Some(Value::Str(s)) => s.len() > 0 && forall|i: int|
            0 <= i < s.len() ==> ('a' <= #[trigger] s[i] && s[i] <= 'z') || ('A' <= s[i] && s[i]
                <= 'Z'),
        _ => false,
    }
}

/// The text that an operator reads of a `dynamic`. As measured, `==`, `=~`,
/// `startswith` and `endswith` read what `tostring` gives. `has…` and
/// `contains` read a text of the leaves: of `{"k":"abc def"}` `contains "c d"`
/// and `has "k"` are true and `contains "\"k\""` false. For `contains` of a
/// word of letters either row of a search may be taken.
pub(in crate::kql) open spec fn read_loose(
    q: Asked,
    x: Comes,
    looked: Looked,
    needle: Option<Value>,
) -> Comes {
    let other = by_row(q, "conversion"@, "dynamic::search::other"@, seq![x]);
    if looked is Equal || looked is Starts || looked is Ends {
        converted(q, x, Type::Dyn, Type::Str)
    } else if looked is Contains && letters_only(needle) {
        either(by_row(q, "conversion"@, "dynamic::search::each"@, seq![x]), other)
    } else {
        other
    }
}

/// An operator on texts that is not negated.
pub(in crate::kql) open spec fn text_test(
    q: Asked,
    looked: Looked,
    cs: bool,
    left: Comes,
    tl: Type,
    right: Comes,
    tr: Type,
    needle: Option<Value>,
) -> May {
    let wanted = converted(q, right, tr, Type::Str);
    if loose(tl) {
        test_of(
            left,
            |x: Value|
                |t: Fate<Truth>|
                    {
                        let read = of_needle(
                            q,
                            looked,
                            cs,
                            needle is Some,
                            read_loose(q, just(x), looked, needle),
                            wanted,
                        );
                        if one(x) is Missing && absent_dynamic(looked) is Some {
                            ||| t == Ok::<Truth, Stop>(
                                said(absent_dynamic(looked)->0),
                            )
                            // Open: `has_cs` and its like may find in it the
                            // empty text of a column. No answer of Kusto to
                            // that is recorded, so both are meant.
                            ||| cs && needle is None && looked is Word && test_of(
                                wanted,
                                |w: Value| only(said(text_of(w).len() == 0)),
                            )(
                                t,
                            )
                            // A column of no known type may be an absent string.
                            ||| tl == Type::Unknown && of_needle(
                                q,
                                looked,
                                cs,
                                needle is Some,
                                just(Value::Str(Seq::empty())),
                                wanted,
                            )(t)
                        } else {
                            read(t)
                        }
                    },
        )
    } else {
        of_needle(q, looked, cs, needle is Some, converted(q, left, tl, Type::Str), wanted)
    }
}

/// `a has b`, `a =~ b` and their like.
pub(in crate::kql) open spec fn on_text(
    q: Asked,
    op: Text,
    left: Comes,
    tl: Type,
    right: Comes,
    tr: Type,
    needle: Option<Value>,
) -> May {
    match text_operator(op) {
        Some((looked, cs, negated)) => {
            let positive = text_test(q, looked, cs, left, tl, right, tr, needle);
            if negated {
                not_of(positive)
            } else {
                positive
            }
        },
        None => anything_said(),
    }
}

/// "`regex` in RE2's grammar, anywhere in the text", as Kusto reads it: its `\w`, `\d` and
/// `\s` are Unicode's, and its `\b` is not. A pattern that is no constant, or is not read,
/// is a box.
pub(in crate::kql) open spec fn matches_regex(
    q: Asked,
    left: Comes,
    tl: Type,
    pattern: Option<Value>,
) -> May {
    match pattern {
        Some(Value::Str(p)) => test_of(
            converted(q, left, tl, Type::Str),
            |s: Value|
                match regex_matches(
                    Dialect::Kusto,
                    p,
                    Seq::empty(),
                    Case::Exact,
                    Asks::Part,
                    text_of(s),
                ) {
                    Some(found) => only(said(found.len() > 0)),
                    None => anything_said(),
                },
        ),
        _ => anything_said(),
    }
}

// ------------------------------------------------------------------ sets
/// A member of a set: its value, its type, and whether the query writes it.
pub(in crate::kql) ghost struct Member {
    /// Its value.
    pub(in crate::kql) value: Value,
    /// Its type.
    pub(in crate::kql) ty: Type,
    /// Whether the query itself settles it, as no row of a table does.
    pub(in crate::kql) written: bool,
    /// Whether a table gave it, as a value of its column or as an element of a
    /// list there.
    pub(in crate::kql) tabled: bool,
}

/// Whether a member is a null of a table that equals nothing, not even a null:
/// `in` it is false. An absent `string` is "", no null.
pub(in crate::kql) open spec fn tabled_null(m: Member) -> bool {
    m.tabled && m.value is Missing && m.ty != Type::Str
}

/// The outcomes of what a set holds.
pub(in crate::kql) type Members = spec_fn(Fate<Seq<Member>>) -> bool;

/// The needle that a member is, for a search: only one the query writes.
pub(in crate::kql) open spec fn needle_of(m: Member) -> Option<Value> {
    if m.written {
        Some(m.value)
    } else {
        None
    }
}

/// What a value holds that is no list, inside the lists in it, in order.
pub(in crate::kql) open spec fn flat(v: Value) -> Seq<Value>
    decreases v, 1nat, 0nat,
{
    match v {
        Value::List(items) => flat_of(items, items.len()),
        _ => seq![v],
    }
}

/// The same of the first `n` of some values.
pub(in crate::kql) open spec fn flat_of(items: Seq<Value>, n: nat) -> Seq<Value>
    decreases items, 0nat, n,
{
    if 0 < n <= items.len() {
        flat_of(items, (n - 1) as nat) + flat(items[n - 1])
    } else {
        Seq::empty()
    }
}

/// The members of some outcomes: "`in` its elements" of a `dynamic` list, any
/// other value itself. As measured, the elements of a list in that list too. The
/// first stop stops them all. `of` has the type of each and whether the query
/// writes it; `tabled` where a table holds them.
pub(in crate::kql) open spec fn spread_all(
    fates: Seq<Fate<Value>>,
    of: Seq<(Type, bool)>,
    tabled: bool,
) -> Fate<Seq<Member>>
    decreases fates.len(),
{
    if fates.len() == 0 || fates.len() != of.len() {
        Ok(Seq::empty())
    } else {
        match both(spread_all(fates.drop_last(), of.drop_last(), tabled), fates.last()) {
            Err(stop) => Err(stop),
            Ok((before, v)) => {
                let (ty, written) = of.last();
                Ok(
                    if loose(ty) && v is List {
                        before + flat(v).map_values(
                            |x: Value| Member { value: x, ty: Type::Dyn, written, tabled },
                        )
                    } else {
                        before.push(Member { value: v, ty, written, tabled })
                    },
                )
            },
        }
    }
}

/// The values of a table's first column.
pub(in crate::kql) open spec fn column_members(t: Tabled) -> Members {
    |m: Fate<Seq<Member>>|
        t.columns.len() == 0 || exists|rows: Fate<Seq<Record>>| #[trigger]
            (t.may)(rows) && m == match rows {
                Err(stop) => Err::<Seq<Member>, Stop>(stop),
                Ok(rows) => spread_all(
                    rows.map_values(
                        |r: Record|
                            Ok::<Value, Stop>(
                                column(Value::Map(r), kept_as(t.stored, t.columns[0].0)),
                            ),
                    ),
                    Seq::new(rows.len(), |i: int| (t.columns[0].1, false)),
                    true,
                ),
            }
}

/// The members of a list the query spells out: for any outcome of each, in
/// order, what they spread to.
pub(in crate::kql) open spec fn listed_members(
    values: Seq<Comes>,
    kinds: Seq<(Type, bool)>,
) -> Members {
    |m: Fate<Seq<Member>>|
        exists|fates: Seq<Fate<Value>>|
            #![trigger spread_all(fates, kinds, false)]
            fates.len() == values.len() && (forall|i: int|
                0 <= i < values.len() ==> (#[trigger] values[i])(fates[i])) && m == spread_all(
                fates,
                kinds,
                false,
            )
}

/// What `make` says of the members, whichever they are.
pub(in crate::kql) open spec fn of_members(
    members: Members,
    make: spec_fn(Seq<Member>) -> May,
) -> May {
    |t: Fate<Truth>|
        exists|m: Fate<Seq<Member>>| #[trigger]
            members(m) && match m {
                Err(stop) => t == Err::<Truth, Stop>(stop),
                Ok(list) => make(list)(t),
            }
}

/// Whether a member is a null beside a `string`, of a `dynamic` or of another
/// type: `==` reads it as "", `in` does not.
pub(in crate::kql) open spec fn null_member(tl: Type, m: Member) -> bool {
    tl == Type::Str && m.ty != Type::Str && m.value is Missing
}

/// Whether a member is a text beside a `guid`.
pub(in crate::kql) open spec fn text_beside_guid(tl: Type, m: Member) -> bool {
    tl == Type::Guid && m.ty != Type::Guid && (m.value is Str || (m.ty == Type::Str
        && m.value is Missing))
}

/// What `in` answers of a [`null_member`]: false, for it is no text.
///
/// Known difference (#5624): of a `""` that the query writes KQL says true,
/// and both are meant.
pub(in crate::kql) open spec fn null_said(left: Option<Value>) -> May {
    if left == Some(Value::Str(Seq::empty())) {
        |t: Fate<Truth>| t == Ok::<Truth, Stop>(Truth::True) || t == Ok::<Truth, Stop>(Truth::False)
    } else {
        only(Truth::False)
    }
}

/// Whether one member of `in` equals the left side, whose constant is `lc`.
/// It is `==` but for four things: a null is no text; a text that reads as no
/// `guid` is dropped beside one, also beside a null `guid`; a `bool` of a
/// `dynamic` beside a `string` is "True" or "False"; and beside a `bool` a
/// number is cut before it is true or false.
pub(in crate::kql) open spec fn equals_member(
    q: Asked,
    left: Comes,
    tl: Type,
    lc: Option<Value>,
    m: Member,
) -> May {
    if tabled_null(m) {
        // A `dynamic(null)` that a row holds as it is does equal a null, which a
        // module does not tell from others. Known difference (#5624).
        |t: Fate<Truth>|
            t == Ok::<Truth, Stop>(Truth::False) || loose(m.ty) && !null_member(tl, m)
                && compared_to(q, "=="@, left, tl, just(m.value), m.ty, None)(t)
    } else if null_member(tl, m) {
        null_said(lc)
    } else if text_beside_guid(tl, m) {
        test_of(
            converted(q, just(m.value), m.ty, Type::Guid),
            |g: Value|
                if one(g) is Missing {
                    only(Truth::False)
                } else {
                    compared_to(q, "=="@, left, tl, just(g), Type::Guid, None)
                },
        )
    } else if tl == Type::Str && loose(m.ty) && m.value is Bool {
        compared_to(
            q,
            "=="@,
            left,
            tl,
            just(Value::Str(bool_text(m.value->Bool_0))),
            Type::Str,
            None,
        )
    } else if tl == Type::Bool && (m.value is Int || m.value is Real) {
        let cut = cast(m.value, Kind::Int, None, Fraction::Cut);
        compared_to(q, "=="@, left, tl, just(Value::Bool(nonzero(Some(cut)))), Type::Bool, None)
    } else {
        compared_to(q, "=="@, left, tl, just(m.value), m.ty, needle_of(m))
    }
}

/// Whether one member of `in~` equals the left side: of a `string` or a
/// `dynamic` as `=~`, of another type as `in` does. A `guid` KQL refuses
/// (Kusto's analyser 12.4.1: KS107 of `g in~ ("a")`).
pub(in crate::kql) open spec fn folded_member(
    q: Asked,
    left: Comes,
    tl: Type,
    lc: Option<Value>,
    m: Member,
) -> May {
    let folded = on_text(q, "=~"@, left, tl, just(m.value), m.ty, needle_of(m));
    if tabled_null(m) {
        equals_member(q, left, tl, lc, m)
    } else if null_member(tl, m) {
        null_said(lc)
    } else if tl == Type::Str || tl == Type::Dyn {
        folded
    } else if tl == Type::Unknown {
        let equal = equals_member(q, left, tl, lc, m);
        |t: Fate<Truth>| folded(t) || equal(t)
    } else if tl == Type::Guid {
        anything_said()
    } else {
        equals_member(q, left, tl, lc, m)
    }
}

/// Whether the left side `has` one member of `has_any` or `has_all`. As measured, a text in a
/// `dynamic` list that the query writes is that text.
pub(in crate::kql) open spec fn has_member(q: Asked, left: Comes, tl: Type, m: Member) -> May {
    let ty = if m.written && m.value is Str {
        Type::Str
    } else {
        m.ty
    };
    on_text(q, "has"@, left, tl, just(m.value), ty, needle_of(m))
}

/// Where a member must be converted to be compared, a module may also answer by
/// a box of the operator's name over the left side and the members.
pub(in crate::kql) open spec fn set_box(
    q: Asked,
    op: Text,
    left: Comes,
    tl: Type,
    members: Members,
) -> May {
    |t: Fate<Truth>|
        exists|list: Seq<Member>| #[trigger]
            members(Ok::<Seq<Member>, Stop>(list)) && (exists|i: int|
                0 <= i < list.len() && unlike(tl, #[trigger] list[i].ty)) && told_truth(
                by_box(q, op, seq![left] + list.map_values(|m: Member| just(m.value))),
            )(t)
}

/// `a in (…)`, `a has_any (…)` and their like: any member, or for `has_all`
/// every one. `lc` is the left side's constant.
pub(in crate::kql) open spec fn among(
    q: Asked,
    op: Text,
    left: Comes,
    tl: Type,
    lc: Option<Value>,
    members: Members,
) -> May {
    let equal = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| equals_member(q, left, tl, lc, m)));
    let folded = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| folded_member(q, left, tl, lc, m)));
    let has = |list: Seq<Member>| list.map_values(|m: Member| has_member(q, left, tl, m));
    let boxed = set_box(q, op, left, tl, members);
    let or_boxed = |may: May| |t: Fate<Truth>| may(t) || boxed(t);
    if op == "in"@ {
        or_boxed(of_members(members, equal))
    } else if op == "!in"@ {
        or_boxed(not_of(of_members(members, equal)))
    } else if op == "in~"@ {
        or_boxed(of_members(members, folded))
    } else if op == "!in~"@ {
        or_boxed(not_of(of_members(members, folded)))
    } else if op == "has_any"@ {
        of_members(members, |list: Seq<Member>| any_of(has(list)))
    } else if op == "has_all"@ {
        of_members(members, |list: Seq<Member>| all_of(has(list)))
    } else {
        anything_said()
    }
}

// ------------------------------------------------------------------ `*`
/// Stands for the number that a `*` search also looks for where the query
/// writes this text, or none where it is no number: what `searched` in
/// `kql/literal.rs` answers, as a module reads its constant. As measured,
/// `4625`, `+4625`, `04625` and `0x1211` are a whole number, `0.5`, `.5` and
/// `5e-1` one with a fraction, and for `4625.0` and `4625e0` it is none, though
/// KQL finds a `real` 4625 by them. Nothing about it is proved.
pub(in crate::kql) uninterp spec fn number_searched(text: Text) -> Option<Value>;

/// Stands for the number that a `*` search finds in a `real` column by this
/// text, or none where it is no number: what `searched_real` in
/// `kql/literal.rs` answers, an infinity and `nan` among them. Nothing about it
/// is proved.
pub(in crate::kql) uninterp spec fn real_searched(text: Text) -> Option<Value>;

/// Whether one column has what a `*` looks for. A number column is found only
/// by its number; a `bool`, a `datetime`, a `timespan` and a `guid` never are,
/// as measured.
///
/// Known difference (#5624): a `real` column may be missed by a searched number
/// that is written with a point or an exponent.
pub(in crate::kql) open spec fn star_column(
    q: Asked,
    looked: Looked,
    cs: bool,
    name: Text,
    ty: Type,
    right: Comes,
    tr: Type,
    needle: Option<Value>,
) -> May {
    if ty == Type::Str || loose(ty) {
        text_test(q, looked, cs, read(q, name, ty), ty, right, tr, needle)
    } else if number_type(ty) {
        let wanted = match needle {
            Some(Value::Str(s)) => number_searched(s),
            Some(Value::Int(n)) => Some(Value::Int(n)),
            Some(Value::Real(x)) => Some(Value::Real(x)),
            _ => None,
        };
        // What a `real` column is found by.
        let written = match needle {
            Some(Value::Str(s)) if ty == Type::Real && wanted is None => real_searched(s),
            _ => None,
        };
        if needle is None {
            anything_said()
        } else {
            let found = test_of(
                read(q, name, ty),
                |x: Value|
                    match wanted {
                        Some(n) => only(said(!(x is Missing) && key(x) == key(n))),
                        // KQL finds `real(+inf)` by `inf`.
                        None => if x matches Value::Real(r) && !is_finite(r) {
                            anything_said()
                        } else {
                            only(Truth::False)
                        },
                    },
            );
            match written {
                Some(n) => {
                    let kql = test_of(
                        read(q, name, ty),
                        |x: Value| only(said(!(x is Missing) && key(x) == key(n))),
                    );
                    |t: Fate<Truth>| found(t) || kql(t)
                },
                None => found,
            }
        }
    } else if never_searched(ty) {
        only(Truth::False)
    } else {
        anything_said()
    }
}

/// The types that a `*` never looks in.
pub(in crate::kql) open spec fn never_searched(ty: Type) -> bool {
    ty == Type::Bool || ty == Type::Time || ty == Type::Span || ty == Type::Guid
}

/// Whether a column can have what a `*` looks for at all: a text or a dynamic
/// value can, a number only where the text looked for reads as one of its type.
pub(in crate::kql) open spec fn can_have(ty: Type, needle: Option<Value>) -> bool {
    ty == Type::Str || loose(ty) || number_type(ty) && match needle {
        Some(Value::Str(s)) if ty == Type::Real => real_searched(s) is Some,
        Some(Value::Str(s)) => number_searched(s) matches Some(Value::Int(_)),
        _ => true,
    }
}

/// `* has b` and its like, of every column; of a row that may have columns
/// nobody knows, anything. A negated one is the negation, but false where no
/// column can have what it looks for, as measured.
pub(in crate::kql) open spec fn star(
    q: Asked,
    op: Text,
    right: Comes,
    tr: Type,
    needle: Option<Value>,
) -> May {
    let how = if op == "=="@ {
        Some((Looked::Equal, true, false))
    } else if op == "!="@ {
        Some((Looked::Equal, true, true))
    } else {
        text_operator(op)
    };
    match how {
        Some((looked, cs, negated)) => if q.open {
            anything_said()
        } else {
            let positive = any_of(
                q.columns.map_values(
                    |c: (Text, Type)| star_column(q, looked, cs, c.0, c.1, right, tr, needle),
                ),
            );
            if !negated {
                positive
            } else if exists|i: int|
                0 <= i < q.columns.len() && can_have((#[trigger] q.columns[i]).1, needle) {
                not_of(positive)
            } else {
                only(Truth::False)
            }
        },
        None => anything_said(),
    }
}

/// `* has_any (…)` and its like.
pub(in crate::kql) open spec fn star_among(q: Asked, op: Text, members: Members) -> May {
    let has = |list: Seq<Member>|
        list.map_values(|m: Member| star(q, "has"@, just(m.value), m.ty, needle_of(m)));
    if op == "has_any"@ {
        of_members(members, |list: Seq<Member>| any_of(has(list)))
    } else if op == "has_all"@ {
        of_members(members, |list: Seq<Member>| all_of(has(list)))
    } else {
        anything_said()
    }
}

} // verus!
