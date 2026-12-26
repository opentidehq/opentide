//! The comparisons that match nothing whatever an event has, which a module says as
//! `false`: what is left out of it, and why.
//!
//! What is proved: no event meets a comparison that this gives a reason for.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::{Against, Literal, Part, Says, Sign};
use vstd::prelude::*;

use super::kind::{Kind, kind_of, written};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;

/// Why a null in a list is not in the module.
#[verus_verify]
pub const NO_NULL: &str = "`in` does not match null";

verus! {

/// Nulls stand for no value, so nothing is one of them.
proof fn lemma_nulls(
    q: Asked,
    s: meaning::Subject,
    sign: Sign,
    of: Seq<Literal>,
    digits: bool,
    at: ByteSpan,
)
    requires
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] is Null,
    ensures
        meaning::stand_for(q.env, s, sign, of, digits).len() == 0,
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] is Null by {
            assert(rest[i] == of[i]);
        }
        lemma_nulls(q, s, sign, rest, digits, at);
        assert(of.last() is Null);
    }
}

/// The literals of a comparison with some.
spec fn literals_of(with: Against) -> Option<Seq<Literal>> {
    match with {
        Against::List(values) => Some(values@.map_values(|x: (Literal, ByteSpan)| x.0)),
        Against::Part(with) => match with.says {
            Says::Literal(Literal::Null) => None,
            Says::Literal(one) => Some(seq![one]),
            _ => None,
        },
    }
}

/// Whether each literal is one that a module can write.
spec fn can_be_written(of: Seq<Literal>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> meaning::written(#[trigger] of[i]) is Some
}

/// A comparison that none of its subjects meets is met by no event.
proof fn lemma_misses(q: Asked, of: Part, alone: bool)
    requires
        of.says matches Says::Compare(left, sign, with) && meaning::refused(q, sign, of.at) is None
            && match left.says {
            Says::Each(_, fields) => fields@.len() > 0 && forall|i: int, v: Value|
                0 <= i < fields@.len() ==> !#[trigger] meaning::meets(
                    q,
                    meaning::subject(fields@[i], meaning::kept(q, fields@[i])),
                    sign,
                    with,
                    v,
                    of.at,
                ),
            Says::Star | Says::Shortcut => false,
            _ => forall|v: Value|
                !#[trigger] meaning::meets(
                    q,
                    meaning::subject(*left, meaning::kept(q, *left)),
                    sign,
                    with,
                    v,
                    of.at,
                ),
        },
    ensures
        !meaning::holds(q, of, alone),
{
    hide(meaning::meets);
    hide(meaning::subject);
    reveal_with_fuel(meaning::holds, 1);
    if let Says::Compare(left, sign, with) = of.says {
        let v = match with {
            Against::Part(with) => meaning::kept(q, *with),
            Against::List(_) => Value::Missing,
        };
        if let Says::Each(_, fields) = left.says {
            assert forall|i: int| 0 <= i < fields.len() implies !meaning::meets(
                q,
                meaning::subject(#[trigger] fields[i], meaning::kept(q, fields[i])),
                sign,
                with,
                v,
                of.at,
            ) by {
                assert(fields[i] == fields@[i]);
            }
            let first = fields[0];
            assert(!meaning::meets(
                q,
                meaning::subject(first, meaning::kept(q, first)),
                sign,
                with,
                v,
                of.at,
            ));
        } else {
            let s = meaning::subject(*left, meaning::kept(q, *left));
            assert(!meaning::meets(q, s, sign, with, v, of.at));
            assert(meaning::holds(q, of, alone) == meaning::meets(q, s, sign, with, v, of.at));
        }
    }
}

/// An operator on texts, against literals, is not met by what has no text.
proof fn lemma_no_text(
    q: Asked,
    s: meaning::Subject,
    sign: Sign,
    with: Against,
    v: Value,
    at: ByteSpan,
)
    requires
        meaning::matches_text(sign),
        literals_of(with) matches Some(of) && can_be_written(of) && !meaning::text_meets(
            q,
            s,
            sign,
            of,
            at,
        ),
    ensures
        !meaning::meets(q, s, sign, with, v, at),
{
}

/// No order and no equality is met by nulls.
proof fn lemma_no_null(
    q: Asked,
    s: meaning::Subject,
    sign: Sign,
    with: Against,
    v: Value,
    at: ByteSpan,
)
    requires
        !meaning::matches_text(sign),
        !(sign is Ne),
        with is List,
        literals_of(with) matches Some(of) && forall|i: int|
            0 <= i < of.len() ==> #[trigger] of[i] is Null,
    ensures
        !meaning::meets(q, s, sign, with, v, at),
{
    let of = literals_of(with)->0;
    lemma_nulls(q, s, sign, of, meaning::other(q, "number-against-text"@), at);
    assert(forall|i: int| 0 <= i < of.len() ==> meaning::written(#[trigger] of[i]) is Some);
}

} // verus!

/// Whether an operator on texts matches a field or an expression never: one that is a
/// number.
#[verus_spec(r =>
    ensures
        r ==> forall|q: Asked, sign: Sign, of_literals: Seq<Literal>, at: ByteSpan| !#[trigger] meaning::text_meets(
            q, meaning::subject(*of, meaning::kept(q, *of)), sign, of_literals, at,
        ),
        r ==> !(of.says is Each) && !(of.says is Star) && !(of.says is Shortcut),
)]
fn has_no_text(of: &Part) -> bool {
    match kind_of(of) {
        Some(Kind::Time) => true,
        Some(Kind::Number | Kind::Bool) => matches!(of.says, Says::Field(_)),
        _ => false,
    }
}

/// Whether it matches none of some fields. No field at all is no answer: each of them
/// matches.
#[verus_spec(r =>
    ensures
        r ==> of.len() > 0 && forall|i: int, q: Asked, sign: Sign, literals: Seq<Literal>, at: ByteSpan| 0 <= i < of.len()
            ==> !#[trigger] meaning::text_meets(q, meaning::subject(of[i], meaning::kept(q, of[i])), sign, literals, at),
)]
fn none_has_text(of: &[Part]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= of.len(),
            forall|j: int, q: Asked, sign: Sign, literals: Seq<Literal>, at: ByteSpan| 0 <= j < i
                ==> !#[trigger] meaning::text_meets(q, meaning::subject(of[j], meaning::kept(q, of[j])), sign, literals, at),
        decreases of.len() - i,
    ))]
    while i < of.len() {
        if !has_no_text(&of[i]) {
            return false;
        }
        i += 1;
    }
    i > 0
}

/// Whether each of some literals is one that a module can write, and a null where asked.
#[verus_spec(r =>
    ensures
        r ==> forall|i: int| 0 <= i < of.len() ==> meaning::written((#[trigger] of[i]).0) is Some
            && (nulls ==> of[i].0 is Null),
)]
fn all_written(of: &[(Literal, ByteSpan)], nulls: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= of.len(),
            forall|j: int| 0 <= j < i ==> meaning::written((#[trigger] of[j]).0) is Some && (nulls ==> of[j].0 is Null),
        decreases of.len() - i,
    ))]
    while i < of.len() {
        let known = written(&of[i].0).is_some();
        if !known || nulls && !matches!(of[i].0, Literal::Null) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a comparison is one of what has no text with literals, by an operator on texts.
#[verus_spec(r =>
    ensures
        r ==> forall|q: Asked, alone: bool| !#[trigger] meaning::holds(q, *of, alone),
)]
fn finds_no_text(of: &Part) -> bool {
    let Says::Compare(left, sign, with) = &of.says else {
        return false;
    };
    let on_texts = matches!(
        sign,
        Sign::Contains(_) | Sign::Matches(_) | Sign::Prefix(_) | Sign::Suffix(_)
    );
    let known = match with {
        Against::List(values) => all_written(values.as_slice(), false),
        Against::Part(with) => match &with.says {
            Says::Literal(Literal::Null) => false,
            Says::Literal(one) => written(one).is_some(),
            _ => false,
        },
    };
    let none = match &left.says {
        Says::Each(_, fields) => none_has_text(fields.as_slice()),
        _ => has_no_text(left),
    };
    let r = on_texts && known && none;
    proof! {
        if r {
            assert forall|q: Asked, alone: bool| !#[trigger] meaning::holds(q, *of, alone) by {
                assert forall|s: meaning::Subject, v: Value| (forall|of_literals: Seq<Literal>| !#[trigger] meaning::text_meets(q, s, *sign, of_literals, of.at))
                    implies !#[trigger] meaning::meets(q, s, *sign, *with, v, of.at) by {
                    assert(literals_of(*with) is Some);
                    assert(can_be_written(literals_of(*with)->0));
                    lemma_no_text(q, s, *sign, *with, v, of.at);
                }
                lemma_misses(q, *of, alone);
            }
        }
    }
    r
}

/// Whether a comparison is with nulls alone, which only `!=` is true of.
#[verus_spec(r =>
    ensures
        r ==> forall|q: Asked, alone: bool| !#[trigger] meaning::holds(q, *of, alone),
)]
fn finds_no_null(of: &Part) -> bool {
    let Says::Compare(left, sign, with) = &of.says else {
        return false;
    };
    let reads = matches!(
        sign,
        Sign::Eq | Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge | Sign::In(_)
    );
    let one = match &left.says {
        Says::Each(_, fields) => !fields.is_empty(),
        Says::Star | Says::Shortcut => false,
        _ => true,
    };
    let nulls = match with {
        Against::List(values) => all_written(values.as_slice(), true),
        Against::Part(_) => false,
    };
    let r = reads && one && nulls;
    proof! {
        if r {
            assert forall|q: Asked, alone: bool| !#[trigger] meaning::holds(q, *of, alone) by {
                assert forall|s: meaning::Subject, v: Value| !#[trigger] meaning::meets(q, s, *sign, *with, v, of.at) by {
                    lemma_no_null(q, s, *sign, *with, v, of.at);
                }
                lemma_misses(q, *of, alone);
            }
        }
    }
    r
}

/// Why a comparison matches nothing. `None` where it may match, and for what is no
/// comparison.
#[verus_spec(r =>
    ensures
        r is Some ==> forall|q: Asked, alone: bool| !#[trigger] meaning::holds(q, *of, alone),
)]
pub fn nothing(of: &Part) -> Option<&'static str> {
    if let Says::Compare(_, sign, _) = &of.says {
        match sign {
            Sign::Legacy => return Some("SentinelOne matches nothing with a 1.0 operator"),
            Sign::NotIn => return Some("SentinelOne returns no row for `not in`"),
            _ => {}
        }
    }
    if finds_no_text(of) {
        Some("an operator on texts matches no number")
    } else if finds_no_null(of) {
        Some(NO_NULL)
    } else {
        None
    }
}
