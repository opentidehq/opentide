//! A toy grammar proved over [`Parser`]'s contract, in a proof run alone.
//!
//! It holds the contract to its purpose: a call whose `ensures` became too
//! weak to prove a parser equal to its grammar fails here, and not first in a
//! language. It is also the smallest example of how a language is proved: a
//! reader of the grammar as a `spec fn` ([`sum`], [`item`]), and each parser
//! function equal to it ([`reads`]).

use crate::{
    Cursor, Input, Parse, Parser, Tok, build, eof_of, kinds_of, lemma_limited_follows, limited,
    tokens_of,
};
use rowan::SyntaxKind;
use vstd::prelude::*;

#[verus_verify]
const WORD: SyntaxKind = SyntaxKind(1);
#[verus_verify]
const PLUS: SyntaxKind = SyntaxKind(2);
#[verus_verify]
const OPEN: SyntaxKind = SyntaxKind(3);
#[verus_verify]
const CLOSE: SyntaxKind = SyntaxKind(4);
#[verus_verify]
const NODE: SyntaxKind = SyntaxKind(5);

/// Parses `input`: the errors say whether the grammar accepts its tokens.
#[verus_spec(r =>
    requires
        eof_of(*input).0 > NODE.0,
        forall|i: int|
            0 <= i < tokens_of(*input).len() ==> #[trigger] tokens_of(*input)[i].kind != eof_of(
                *input,
            ),
    ensures
        // No error: the grammar accepts, whatever the limits did.
        r.errors@.len() == 0 ==> accepts(kinds(tokens_of(*input))),
        // An error: the grammar refuses, or an error says which limit was hit.
        r.errors@.len() > 0 ==> !accepts(kinds(tokens_of(*input))) || limited(kinds_of(r.errors@)),
)]
fn parse(input: &Input<'_>) -> Parse {
    let mut p = Parser::new(input);
    proof_decl! { let ghost begun = p@; }
    let root = p.start();
    parse_sum(&mut p);
    if !p.at_eof() {
        p.err_until("unexpected", crate::TokenSet::empty());
    }
    root.complete(&mut p, NODE);
    build(input, p.finish())
}

#[verus_spec(
    requires
        old(p).wf(),
        old(p)@.eof.0 > NODE.0,
    ensures
        final(p).wf(),
        reads(final(p)@, old(p)@, sum(kinds(old(p)@.toks), old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn parse_sum(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = kinds(p@.toks);
    }
    let first = p.start();
    parse_item(p);
    let m = first.complete(p, NODE).precede(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p.wf(),
            begun == old(p)@,
            begun.eof.0 > NODE.0,
            t == kinds(begun.toks),
            p@.follows(begun),
            p@.cut() || if p@.errors == begun.errors {
                sum(t, begun.pos) == if is(t, p@.pos, PLUS) {
                    sum(t, p@.pos + 1)
                } else {
                    Some(p@.pos)
                }
            } else {
                p@.errors.len() > begun.errors.len() && sum(t, begun.pos) is None
            },
        decreases p@.left(),
    ))]
    while p.eat(PLUS) {
        parse_item(p);
    }
    m.complete(p, NODE);
}

#[verus_spec(
    requires
        old(p).wf(),
        old(p)@.eof.0 > NODE.0,
    ensures
        final(p).wf(),
        reads(final(p)@, old(p)@, item(kinds(old(p)@.toks), old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
fn parse_item(p: &mut Parser<'_>) {
    if p.at(WORD) {
        p.bump();
    } else if p.at(OPEN) {
        if !p.enter() {
            return;
        }
        p.bump();
        parse_sum(p);
        p.expect(CLOSE, "missing a parenthesis");
        p.exit();
    } else {
        p.err_and_bump("missing a word");
    }
}

verus! {

broadcast use lemma_limited_follows;

/// The kinds of `toks`.
spec fn kinds(toks: Seq<Tok>) -> Seq<SyntaxKind> {
    toks.map_values(|t: Tok| t.kind)
}

/// `new` is what the parser is after reading a rule from `old`: at the end the
/// grammar gives it, with no error, or with an error when the grammar has
/// none. A limit that cuts the parse short leaves both open.
spec fn reads(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.cut() || match end {
        Some(e) => new.pos == e && new.errors == old.errors,
        None => new.errors.len() > old.errors.len(),
    }
}

/// Whether token `i` is a `kind`: past the last, none is.
spec fn is(t: Seq<SyntaxKind>, i: int, kind: SyntaxKind) -> bool {
    0 <= i < t.len() && t[i] == kind
}

/// `sum: item (PLUS item)*`: where it ends, from `i`.
spec fn sum(t: Seq<SyntaxKind>, i: int) -> Option<int>
    decreases t.len() - i, 1nat,
{
    match item(t, i) {
        None => None,
        Some(e) => if i < e && is(t, e, PLUS) {
            sum(t, e + 1)
        } else {
            Some(e)
        },
    }
}

/// `item: WORD | OPEN sum CLOSE`: where it ends, from `i`.
spec fn item(t: Seq<SyntaxKind>, i: int) -> Option<int>
    decreases t.len() - i, 0nat,
{
    if is(t, i, WORD) {
        Some(i + 1)
    } else if is(t, i, OPEN) {
        match sum(t, i + 1) {
            Some(e) => if is(t, e, CLOSE) {
                Some(e + 1)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// The grammar: one sum, and nothing after it.
spec fn accepts(t: Seq<SyntaxKind>) -> bool {
    sum(t, 0) == Some(t.len() as int)
}

} // verus!
