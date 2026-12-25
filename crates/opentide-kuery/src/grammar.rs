//! Kibana KQL's grammar, as the specification the parser is proved equal to:
//! each rule is a reader, from where it starts to where it ends (`None` when
//! the tokens there are not one). It restates Kibana's
//! `kuery/grammar/grammar.peggy` (elastic/kibana@1623175defbc) over the lexer's
//! tokens. That it is Kibana's is not proved: the nightly puts every short
//! query to Kibana's own parser (`scripts/engine/oracles/short.py`).
//!
//! It is read by a proof run alone. The rules read significant tokens:
//! `tokens_in` of the source's `lexemes_of`. `tn` is whether a `not` with no
//! clause after it is text (`TrailingNot`, Kibana 9.6). A rule goes on after
//! another only where that one read a token, which the guards `ahead` say to
//! Verus, so that the rules terminate; every rule reads one, so they refuse
//! nothing.

use crate::syntax::SyntaxKind as K;
use opentide_parse::Tok;
use vstd::prelude::*;

verus! {

/// Whether token `i` is a `kind`: past the last, none is.
pub(crate) open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// Whether the kind of token `i` is one of `set`.
pub(crate) open spec fn on_any(t: Seq<Tok>, i: int, set: ISet<u16>) -> bool {
    0 <= i < t.len() && set.contains(t[i].kind.0)
}

/// Whether a rule from `i` to `end` read a token.
pub(crate) open spec fn ahead(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
}

/// How many tokens are left at `i`.
pub(crate) open spec fn left(t: Seq<Tok>, i: int) -> nat {
    if 0 <= i <= t.len() {
        (t.len() - i) as nat
    } else {
        0
    }
}

/// A rule that ended at `end`, then a `kind`.
pub(crate) open spec fn then(t: Seq<Tok>, end: Option<int>, kind: K) -> Option<int> {
    match end {
        Some(e) => if on(t, e, kind) {
            Some(e + 1)
        } else {
            None
        },
        None => None,
    }
}

/// The kinds no rule sees: white space, and the end's own kind.
pub(crate) open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::Whitespace.code() || k == K::Eof.code())
}

/// What an unquoted literal may start with: any word, a keyword too.
pub(crate) open spec fn wordish() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::Word.code() || k == K::OrKw.code() || k == K::AndKw.code() || k
                == K::NotKw.code(),
    )
}

/// What goes on with an unquoted literal: `and` and `or` end it, `not` does not.
pub(crate) open spec fn wordy() -> ISet<u16> {
    ISet::new(|k: u16| k == K::Word.code() || k == K::NotKw.code())
}

/// The range operators.
pub(crate) open spec fn range_ops() -> ISet<u16> {
    ISet::new(
        |k: u16| k == K::Lt.code() || k == K::Lte.code() || k == K::Gt.code() || k == K::Gte.code(),
    )
}

/// `start: OrQuery?`: whether the grammar accepts `t`.
pub(crate) open spec fn accepts(t: Seq<Tok>, tn: bool) -> bool {
    t.len() == 0 || or_query(t, 0, tn) == Some(t.len() as int)
}

// ---- Queries
/// `OrQuery: AndQuery ("or" AndQuery)*`.
pub(crate) open spec fn or_query(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    match and_query(t, i, tn) {
        Some(e) => if ahead(t, i, e) {
            ors(t, e, tn)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("or" AndQuery)*`.
pub(crate) open spec fn ors(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::OrKw) {
        or_query(t, i + 1, tn)
    } else {
        Some(i)
    }
}

/// `AndQuery: NotQuery ("and" NotQuery)*`.
pub(crate) open spec fn and_query(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 2nat,
{
    match not_query(t, i, tn) {
        Some(e) => if ahead(t, i, e) {
            ands(t, e, tn)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("and" NotQuery)*`.
pub(crate) open spec fn ands(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    if on(t, i, K::AndKw) {
        and_query(t, i + 1, tn)
    } else {
        Some(i)
    }
}

/// `NotQuery: "not"? SubQuery`.
pub(crate) open spec fn not_query(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 1nat,
{
    if negates(t, i, tn) {
        sub_query(t, i + 1, tn)
    } else {
        sub_query(t, i, tn)
    }
}

/// Whether token `i` is a `not` that negates what follows: with `tn`, one before the end, a `)`
/// or a `}` is text.
pub(crate) open spec fn negates(t: Seq<Tok>, i: int, tn: bool) -> bool {
    on(t, i, K::NotKw) && !(tn && trailing(t, i))
}

/// Whether nothing a `not` at `i` could negate follows it.
pub(crate) open spec fn trailing(t: Seq<Tok>, i: int) -> bool {
    i + 1 >= t.len() || on(t, i + 1, K::RParen) || on(t, i + 1, K::RBrace)
}

/// `SubQuery: "(" OrQuery ")" | Expression`.
pub(crate) open spec fn sub_query(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::LParen) {
        then(t, or_query(t, i + 1, tn), K::RParen)
    } else {
        match literal(t, i) {
            Some(e) => if ahead(t, i, e) {
                after_literal(t, e, tn)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// What follows the literal that ends at `i`: it is a field before a `:` or a range operator, and
/// a value otherwise. `(":" "{" OrQuery "}" | ":" ListOfValues | RangeOperator Literal)?`.
pub(crate) open spec fn after_literal(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::Colon) {
        if on(t, i + 1, K::LBrace) {
            then(t, or_query(t, i + 2, tn), K::RBrace)
        } else {
            value(t, i + 1, tn)
        }
    } else if on_any(t, i, range_ops()) {
        literal(t, i + 1)
    } else {
        Some(i)
    }
}

// ---- Values
/// `Literal: QuotedString | UnquotedLiteral`.
pub(crate) open spec fn literal(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::QuotedString) {
        Some(i + 1)
    } else if on_any(t, i, wordish()) {
        Some(words(t, i + 1))
    } else {
        None
    }
}

/// Where the words from token `i` on end.
pub(crate) open spec fn words(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if on_any(t, i, wordy()) {
        words(t, i + 1)
    } else {
        i
    }
}

/// `ListOfValues: "(" OrListOfValues ")" | Literal`.
pub(crate) open spec fn value(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::LParen) {
        then(t, or_list(t, i + 1, tn), K::RParen)
    } else {
        literal(t, i)
    }
}

/// `OrListOfValues: AndListOfValues ("or" AndListOfValues)*`.
pub(crate) open spec fn or_list(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    match and_list(t, i, tn) {
        Some(e) => if ahead(t, i, e) {
            list_ors(t, e, tn)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("or" AndListOfValues)*`.
pub(crate) open spec fn list_ors(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::OrKw) {
        or_list(t, i + 1, tn)
    } else {
        Some(i)
    }
}

/// `AndListOfValues: NotListOfValues ("and" NotListOfValues)*`.
pub(crate) open spec fn and_list(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 2nat,
{
    match not_list(t, i, tn) {
        Some(e) => if ahead(t, i, e) {
            list_ands(t, e, tn)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("and" NotListOfValues)*`.
pub(crate) open spec fn list_ands(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    if on(t, i, K::AndKw) {
        and_list(t, i + 1, tn)
    } else {
        Some(i)
    }
}

/// `NotListOfValues: "not"? ListOfValues`.
pub(crate) open spec fn not_list(t: Seq<Tok>, i: int, tn: bool) -> Option<int>
    decreases left(t, i), 1nat,
{
    if negates(t, i, tn) {
        value(t, i + 1, tn)
    } else {
        value(t, i, tn)
    }
}

} // verus!
