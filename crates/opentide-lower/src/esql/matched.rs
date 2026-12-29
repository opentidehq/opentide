//! The operator `:`, `MATCH` and `MATCH_PHRASE`, and `KQL` and `QSTR`, whose
//! query a string holds.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Says};

use super::compared::{boolean_written, converted, readings};
#[cfg(verus_keep_ghost)]
use super::compared_proof::{held, lemma_ordered_boxed};
use super::expr::{Lower, Stands, ecs_type, is_bare, pure};
#[cfg(verus_keep_ghost)]
use super::fits::{all_proved, gives_call, keeps, truth_match};
#[cfg(verus_keep_ghost)]
use super::matched_proof::{
    lemma_fraction_push, lemma_kql_gives, lemma_qstr_gives, match_box, match_name,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::value::{Ty, Val, address, network, number};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{compares, each};
use crate::texts::time::instant;
#[cfg(verus_keep_ghost)]
use crate::told::filled::stays_truth;
use crate::words::{Case, Truth, WordPart};
use crate::{kuery, lucene};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// The operator `:`, `MATCH` and `MATCH_PHRASE`: whether any value of a field
    /// matches, by the field's mapping.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn matches(
        &mut self,
        field: &Expr,
        query: &Expr,
        phrase: bool,
        stands: Stands,
    ) -> Predicate {
        // `field::type` reads the same field.
        let (field, direct) = match &field.says {
            Says::Cast(of, _) => (&**of, is_bare(of)),
            _ => (field, true),
        };
        let mapped = match &field.says {
            Says::Name(Some(name)) if direct && self.env.open && self.env.ecs => ecs_type(name),
            _ => None,
        };
        let of = self.value(field, stands);
        let query = self.value(query, stands);
        if !query.literal() {
            return boxed_match(&of, &query, phrase);
        }
        let Some(says) = query.text() else {
            return any(&of, Op::Eq(None), vec![query.term.again()]);
        };
        if is_text_mapping(mapped) {
            return words(&of, &query, says, phrase);
        }
        match of.ty {
            Ty::Text => any(&of, Op::Eq(None), vec![query.term.again()]),
            Ty::Ip if network(says) => any(&of, Op::Cidr, vec![query.term.again()]),
            Ty::Ip if address(says).is_some() => {
                any(&of, Op::Eq(None), vec![converted(&query, Ty::Ip).term])
            }
            // The engine finds the whole second, minute or day it names.
            Ty::Time if has_fraction(says) && instant(says).is_some() => {
                any(&of, Op::Eq(None), vec![converted(&query, Ty::Time).term])
            }
            Ty::Int | Ty::Long | Ty::Double => match number(says) {
                Some((n, _)) => any(&of, Op::Eq(None), vec![Term::constant(n)]),
                None => boxed_match(&of, &query, phrase),
            },
            Ty::Unknown if !network(says) && instant(says).is_none() => {
                self.either(&of, &query, says, phrase)
            }
            _ => boxed_match(&of, &query, phrase),
        }
    }

    /// A match of a field whose mapping nobody gave: any of the values the text
    /// may stand for, or its words.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn either(&self, of: &Val, query: &Val, says: &str, phrase: bool) -> Predicate {
        let mut values = readings(query);
        // A boolean field takes `true` and `false` alone, in lower case
        // (`indexedValueForSearch`), and a match is lenient: any other word for
        // a boolean, the last reading, finds nothing.
        if boolean_written(says).is_some() && !matches!(says, "true" | "false") {
            values.pop();
        }
        if let Some((n, _)) = number(says) {
            values.push(Term::constant(n));
        }
        let why = self.unknown("mapping", of.column());
        let equal = any(of, Op::Eq(None), values);
        Predicate::open(&why, equal, words(of, query, says, phrase))
    }

    /// `KQL("…")` and `QSTR("…")`, whose query reads the fields of the index. The
    /// engine takes them only where nothing has changed those yet.
    #[verus_spec(r =>
        requires
            all_proved(args@),
            function@ == "kql"@ || function@ == "qstr"@,
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, function@, args@, stands),
    )]
    pub(super) fn held(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Option<Val> {
        if args.len() != 1 {
            return None;
        }
        let held = &args[0];
        // A string that stands by itself, with nothing around it.
        if !self.env.open || !is_bare(held) {
            return None;
        }
        let Some(says) = self.string(held) else {
            return None;
        };
        let from = held.at.start.saturating_add(quotes(&self.of(held.at)));
        let written = if stands_at(self.text, from, &says) {
            Some(from)
        } else {
            None
        };
        let ecs = self.env.ecs;
        if function == "kql" {
            let Some(of) = kuery::held(&mut self.s, &says, at, written, ecs) else {
                return None;
            };
            proof_decl! { let ghost p = of; }
            let r = Val::one(Term::bool(of), Ty::Bool);
            proof! { lemma_kql_gives(*old(self), r, p, args@, stands, ecs, says@); }
            Some(r)
        } else {
            let Some(of) = lucene::held(&mut self.s, &says, at, written, ecs) else {
                return None;
            };
            proof_decl! { let ghost p = of; }
            let r = Val::one(Term::bool(of), Ty::Bool);
            proof! { lemma_qstr_gives(*old(self), r, p, args@, stands, ecs, says@); }
            Some(r)
        }
    }
}

/// Whether any value of a field passes a test: false where it has none.
#[verus_verify]
#[verus_spec(r =>
    ensures
        compares(r.formal(), of.term.formal(), op, each(values@), Truth::False.formal()),
)]
fn any(of: &Val, op: Op, values: Vec<Term>) -> Predicate {
    Predicate::test(of.term.again(), op, values, Truth::False)
}

/// A match no node says, as a box.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, match_box(w.env, phrase, a, b))]
            admits(w.module, w.env) && held(w, at, *of, a) && held(w, at, *query, b)
                ==> stays_truth(w, r, at, match_box(w.env, phrase, a, b)),
)]
fn boxed_match(of: &Val, query: &Val, phrase: bool) -> Predicate {
    let called = if phrase { "MATCH_PHRASE" } else { "MATCH" };
    let args = vec![of.term.again(), query.term.again()];
    proof_decl! { let ghost written = args@; }
    let asked = pure(called, args);
    proof_decl! { let ghost call_of = asked; }
    let boxed = Term::boxed(asked);
    proof_decl! { let ghost asked_of = boxed; }
    let r = Predicate::truth(boxed);
    proof! {
        reveal_strlit("MATCH");
        reveal_strlit("MATCH_PHRASE");
        assert forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, match_box(w.env, phrase, a, b))]
            admits(w.module, w.env) && held(w, at, *of, a) && held(w, at, *query, b) implies stays_truth(
            w,
            r,
            at,
            match_box(w.env, phrase, a, b),
        ) by {
            assert(called@ =~= match_name(phrase));
            lemma_ordered_boxed(w, r, call_of, asked_of, written, at, called@, a, b);
        }
    }
    r
}

/// Whether a text field holds the words of a query, where those are plain
/// words.
// unproved(pending #5242)
fn words(of: &Val, query: &Val, says: &str, phrase: bool) -> Predicate {
    if !is_plain_words(says) {
        return boxed_match(of, query, phrase);
    }
    let (part, values) = if phrase {
        (WordPart::Phrase, vec![Term::text(says)])
    } else {
        let each = words_of(says);
        let mut values = Vec::new();
        let mut i = 0;
        while i < each.len() {
            values.push(Term::text(&each[i]));
            i += 1;
        }
        (WordPart::Whole, values)
    };
    let op = Op::Word(Choice::of(Case::Simple), Choice::of("uax29"), part);
    any(of, op, values)
}

/// Whether a mapping is one whose values are read as words.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (mapped matches Some(m) && (m@ == "text"@ || m@ == "match_only_text"@)),
)]
fn is_text_mapping(mapped: Option<&str>) -> bool {
    match mapped {
        Some(mapped) => mapped == "text" || mapped == "match_only_text",
        None => false,
    }
}

/// Whether a text is words of ASCII letters and digits, with `_` in them and
/// spaces between.
// unproved(pending #5242)
fn is_plain_words(says: &str) -> bool {
    let plain = says
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b" _".contains(&b));
    plain && !says.trim().is_empty()
}

/// The words of a text, between its spaces.
fn words_of(says: &str) -> Vec<String> {
    says.split_ascii_whitespace().map(str::to_owned).collect()
}

/// Whether a text writes a part of a second.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == meaning::has_fraction(says@),
)]
fn has_fraction(says: &str) -> bool {
    let mut found = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == says@,
            found == meaning::has_fraction(says@.take(iter.index() as int)),
    ))]
    for c in says.chars() {
        if c == '.' || c == ',' {
            found = true;
        }
        proof! {
            let n = iter.index() as int;
            assert(says@.take(n + 1) =~= says@.take(n).push(c));
            lemma_fraction_push(says@.take(n), c);
        }
    }
    proof! { assert(says@.take(says@.len() as int) =~= says@); }
    found
}

/// How many quotes a string opens with. It only places the query's text: it
/// claims nothing.
// unproved(library): `str::starts_with`.
#[verus_verify(external_body)]
fn quotes(raw: &str) -> usize {
    if raw.starts_with("\"\"\"") { 3 } else { 1 }
}

/// Whether the query's text is what a string says from a place on, as it is
/// where the string has no escape.
// unproved(library): `str::get` on a byte range.
#[verus_verify(external_body)]
fn stands_at(text: &str, from: usize, says: &str) -> bool {
    text.get(from..from.saturating_add(says.len())) == Some(says)
}
