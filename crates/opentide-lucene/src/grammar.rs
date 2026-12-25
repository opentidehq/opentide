//! Lucene's classic query grammar, as the specification the parser is proved
//! equal to: each rule is a reader, from where it starts to where it ends
//! (`None` when the tokens there are not one). It restates Lucene's
//! `QueryParser.jj` over the lexer's tokens. That it is Lucene's is not proved:
//! the nightly puts every short query to Lucene's own parser
//! (`scripts/engine/oracles/short.py`).
//!
//! It is read by a proof run alone. The rules read significant tokens:
//! `tokens_in` of the source's `lexemes_of`. A rule goes on after another only
//! where that one read a token, which the guard `ahead` says to Verus, so that
//! the rules terminate; every rule reads one, so it refuses nothing.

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

/// The kinds no rule sees: white space, and the end's own kind.
pub(crate) open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::Whitespace.code() || k == K::Eof.code())
}

/// A token that is a term where a clause begins: `&&` and `||` are operators only after a clause.
pub(crate) open spec fn terms() -> ISet<u16> {
    ISet::new(|k: u16| k == K::Term.code() || k == K::AmpAmp.code() || k == K::PipePipe.code())
}

/// What names a field before a `:`.
pub(crate) open spec fn field_names() -> ISet<u16> {
    terms().union(ISet::new(|k: u16| k == K::Star.code() || k == K::WildcardTerm.code()))
}

/// What a clause of one term is made of.
pub(crate) open spec fn term_queries() -> ISet<u16> {
    field_names().insert(K::BareOperator.code())
}

/// What a clause's body starts with.
pub(crate) open spec fn bodies() -> ISet<u16> {
    term_queries().union(
        ISet::new(
            |k: u16|
                k == K::Phrase.code() || k == K::Regexp.code() || k == K::LParen.code() || k
                    == K::LBracket.code() || k == K::LBrace.code(),
        ),
    )
}

/// `Modifiers`: `+`, `-`, `NOT` and `!`.
pub(crate) open spec fn modifiers() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::Plus.code() || k == K::Minus.code() || k == K::NotKw.code() || k
                == K::Bang.code(),
    )
}

pub(crate) open spec fn and_ops() -> ISet<u16> {
    ISet::new(|k: u16| k == K::AndKw.code() || k == K::AmpAmp.code())
}

pub(crate) open spec fn or_ops() -> ISet<u16> {
    ISet::new(|k: u16| k == K::OrKw.code() || k == K::PipePipe.code())
}

/// `RANGE_GOOP | RANGE_QUOTED`.
pub(crate) open spec fn bounds() -> ISet<u16> {
    ISet::new(|k: u16| k == K::RangeTerm.code() || k == K::Phrase.code())
}

pub(crate) open spec fn closers() -> ISet<u16> {
    ISet::new(|k: u16| k == K::RBracket.code() || k == K::RBrace.code())
}

/// `TopLevelQuery: Query? <EOF>`: whether the grammar accepts `t`. An empty text is Elasticsearch's
/// to take: Lucene's own parser refuses it.
pub(crate) open spec fn accepts(t: Seq<Tok>) -> bool {
    t.len() == 0 || clauses(t, 0, At::Start) == Some(t.len() as int)
}

/// Where a list of clauses is: at its start, after a clause, or after an operator.
pub(crate) ghost enum At {
    Start,
    Clause,
    Operator,
}

/// `Query: Clause (Conjunction? Clause)*`, from token `i` to the end or to a `)`. An operator
/// follows a clause, and a clause follows an operator. Clauses have no precedence here: which ones
/// an operator binds is the analysis's.
pub(crate) open spec fn clauses(t: Seq<Tok>, i: int, at: At) -> Option<int>
    decreases left(t, i), 3nat,
{
    if !(0 <= i < t.len()) || on(t, i, K::RParen) {
        if at is Clause {
            Some(i)
        } else {
            None
        }
    } else if at is Clause && (on_any(t, i, and_ops()) || on_any(t, i, or_ops())) {
        clauses(t, i + 1, At::Operator)
    } else {
        match clause(t, i) {
            Some(e) => if ahead(t, i, e) {
                clauses(t, e, At::Clause)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// `Modifiers Clause`.
pub(crate) open spec fn clause(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on_any(t, i, modifiers()) {
        field_or_body(t, i + 1)
    } else {
        field_or_body(t, i)
    }
}

/// `Clause: ((<TERM> | <STAR>) <COLON>)? (Term | "(" Query ")" <CARAT>?)`.
pub(crate) open spec fn field_or_body(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    let b = if on_any(t, i, field_names()) && on(t, i + 1, K::Colon) {
        i + 2
    } else {
        i
    };
    body(t, b)
}

/// `Term | "(" Query ")" <CARAT>?`.
pub(crate) open spec fn body(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::LParen) {
        group_end(t, clauses(t, i + 1, At::Start))
    } else {
        simple(t, i)
    }
}

/// A group whose clauses end at `end`: its `)`, and a boost.
pub(crate) open spec fn group_end(t: Seq<Tok>, end: Option<int>) -> Option<int> {
    match end {
        Some(e) => if on(t, e, K::RParen) {
            Some(maybe(t, e + 1, K::Boost))
        } else {
            None
        },
        None => None,
    }
}

/// A `kind`, if one is there.
pub(crate) open spec fn maybe(t: Seq<Tok>, i: int, kind: K) -> int {
    if on(t, i, kind) {
        i + 1
    } else {
        i
    }
}

/// `Term`, but for a group: a range, or a term, a phrase or a regexp with its suffixes.
pub(crate) open spec fn simple(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::LBracket) || on(t, i, K::LBrace) {
        if on_any(t, i + 1, bounds()) && on(t, i + 2, K::ToKw) && on_any(t, i + 3, bounds())
            && on_any(t, i + 4, closers()) {
            Some(maybe(t, i + 5, K::Boost))
        } else {
            None
        }
    } else if on(t, i, K::Regexp) || on(t, i, K::Phrase) || on_any(t, i, term_queries()) {
        Some(suffix(t, i + 1))
    } else {
        None
    }
}

/// A boost and a fuzzy, in either order, once each.
pub(crate) open spec fn suffix(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::Boost) {
        maybe(t, i + 1, K::Fuzzy)
    } else if on(t, i, K::Fuzzy) {
        maybe(t, i + 1, K::Boost)
    } else {
        i
    }
}

/// The parser reads groups on a stack, not by recursion. This is what is left to read when the
/// innermost list of clauses ends at `end` inside `depth` groups: each closes, is a clause of the
/// list around it, and that list goes on.
pub(crate) open spec fn unwind(t: Seq<Tok>, depth: nat, end: Option<int>) -> Option<int>
    decreases depth,
{
    if depth == 0 {
        end
    } else {
        match group_end(t, end) {
            Some(e) => unwind(t, (depth - 1) as nat, clauses(t, e, At::Clause)),
            None => None,
        }
    }
}

/// A list of clauses ends at or after its start, in the text.
pub(crate) proof fn lemma_clauses(t: Seq<Tok>, i: int, at: At)
    requires
        0 <= i <= t.len(),
    ensures
        clauses(t, i, at) matches Some(e) ==> i <= e <= t.len(),
    decreases left(t, i),
{
    if i < t.len() && !on(t, i, K::RParen) {
        if at is Clause && (on_any(t, i, and_ops()) || on_any(t, i, or_ops())) {
            lemma_clauses(t, i + 1, At::Operator);
        } else {
            let c = if on_any(t, i, modifiers()) {
                i + 1
            } else {
                i
            };
            let b = if on_any(t, c, field_names()) && on(t, c + 1, K::Colon) {
                c + 2
            } else {
                c
            };
            if on(t, b, K::LParen) {
                lemma_clauses(t, b + 1, At::Start);
            }
            if let Some(e) = clause(t, i) {
                if ahead(t, i, e) {
                    lemma_clauses(t, e, At::Clause);
                }
            }
        }
    }
}

} // verus!
