//! KQL's operators on texts, and what `in` and `*` ask.
#[cfg(verus_keep_ghost)]
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::values::{anything_said, both_of, by_row, compared, converted, test_of};
#[cfg(verus_keep_ghost)]
use super::{Asked, Tabled, kept_as, loose, number_type, read};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, all_of, any_of, not_of, only};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, contains, ends, fold, has_word, regex_matches, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, WordPart};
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

/// "Fold A to Z when the text looked for is ASCII, else each letter to its
/// small one; where the two differ, the case is open."
pub(in crate::kql) open spec fn cased(q: Asked, looked: Looked, cs: bool, s: Text, v: Text) -> May {
    if cs {
        only(said(held(q, looked, Case::Exact, s, v)))
    } else if ascii_text(v) {
        only(said(held(q, looked, Case::Ascii, s, v)))
    } else {
        |t: Fate<Truth>|
            t == Ok::<Truth, Stop>(said(held(q, looked, Case::Simple, s, v))) || t == Ok::<
                Truth,
                Stop,
            >(said(held(q, looked, Case::Exact, unicode_lower(s, false), unicode_lower(v, false))))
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

/// The text that an operator reads of a `dynamic`: what it is converted to for
/// an equality; else what a search reads, "the JSON of a list or a bag" for a
/// part that is a word of letters. As measured, `has "k"` and `contains "k"`
/// of `{"k":"v"}` are true and `startswith "{"` too, while
/// `contains "\"k\":\"v\""` is false: what the JSON looks like inside is the
/// row's box.
pub(in crate::kql) open spec fn read_loose(
    q: Asked,
    x: Comes,
    looked: Looked,
    needle: Option<Value>,
) -> Comes {
    let part = !(looked is Equal) && !(looked is Word);
    if looked is Equal {
        converted(q, x, Type::Dyn, Type::Str)
    } else if part && letters_only(needle) {
        by_row(q, "conversion"@, "dynamic::search"@, seq![x])
    } else {
        by_row(q, "conversion"@, "dynamic::search::other"@, seq![x])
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
                        let read = of_texts(
                            q,
                            looked,
                            cs,
                            read_loose(q, just(x), looked, needle),
                            wanted,
                        );
                        if one(x) is Missing && absent_dynamic(looked) is Some {
                            ||| t == Ok::<Truth, Stop>(
                                said(absent_dynamic(looked)->0),
                            )
                            // A column of no known type may be an absent string.
                            ||| tl == Type::Unknown && of_texts(
                                q,
                                looked,
                                cs,
                                just(Value::Str(Seq::empty())),
                                wanted,
                            )(t)
                        } else {
                            read(t)
                        }
                    },
        )
    } else {
        of_texts(q, looked, cs, converted(q, left, tl, Type::Str), wanted)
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

/// "`regex` in RE2's grammar, anywhere in the text". A pattern that is no
/// constant, or is not read, is a box.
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
                    Dialect::Re2,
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
/// other value itself. As measured, the elements of a list in that list too. The first stop stops them all. `of` has the type of each
/// and whether the query writes it.
pub(in crate::kql) open spec fn spread_all(fates: Seq<Fate<Value>>, of: Seq<(Type, bool)>) -> Fate<
    Seq<Member>,
>
    decreases fates.len(),
{
    if fates.len() == 0 || fates.len() != of.len() {
        Ok(Seq::empty())
    } else {
        match spread_all(fates.drop_last(), of.drop_last()) {
            Err(stop) => Err(stop),
            Ok(before) => match fates.last() {
                Err(stop) => Err(stop),
                Ok(v) => {
                    let (ty, written) = of.last();
                    Ok(
                        if loose(ty) && v is List {
                            before + flat(v).map_values(
                                |x: Value| Member { value: x, ty: Type::Dyn, written },
                            )
                        } else {
                            before.push(Member { value: v, ty, written })
                        },
                    )
                },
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
            #![trigger spread_all(fates, kinds)]
            fates.len() == values.len() && (forall|i: int|
                0 <= i < values.len() ==> (#[trigger] values[i])(fates[i])) && m == spread_all(
                fates,
                kinds,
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

/// `a in (…)`, `a has_any (…)` and their like: any member, or for `has_all`
/// every one.
pub(in crate::kql) open spec fn among(
    q: Asked,
    op: Text,
    left: Comes,
    tl: Type,
    members: Members,
) -> May {
    let equal = |list: Seq<Member>|
        any_of(list.map_values(|m: Member| compared(q, "=="@, left, tl, just(m.value), m.ty)));
    let folded = |list: Seq<Member>|
        any_of(
            list.map_values(
                |m: Member| on_text(q, "=~"@, left, tl, just(m.value), m.ty, needle_of(m)),
            ),
        );
    let has = |list: Seq<Member>|
        list.map_values(
            |m: Member| on_text(q, "has"@, left, tl, just(m.value), m.ty, needle_of(m)),
        );
    if op == "in"@ {
        of_members(members, equal)
    } else if op == "!in"@ {
        not_of(of_members(members, equal))
    } else if op == "in~"@ {
        of_members(members, folded)
    } else if op == "!in~"@ {
        not_of(of_members(members, folded))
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
/// `5e-1` one with a fraction, and `4625.0` and `4625e0` none. Nothing about it
/// is proved.
pub(in crate::kql) uninterp spec fn number_searched(text: Text) -> Option<Value>;

/// Whether one column has what a `*` looks for. A number column is found only
/// by its whole number.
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
        if needle is None {
            anything_said()
        } else {
            test_of(
                read(q, name, ty),
                |x: Value|
                    match wanted {
                        Some(n) => only(said(!(x is Missing) && key(x) == key(n))),
                        None => only(Truth::False),
                    },
            )
        }
    } else {
        anything_said()
    }
}

/// `* has b` and its like, of every column; of a row that may have columns
/// nobody knows, anything.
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
            if negated {
                not_of(positive)
            } else {
                positive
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
