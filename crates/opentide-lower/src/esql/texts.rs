//! The functions of texts that have code: `SUBSTRING`, `LOCATE`, `REPLACE`,
//! `HASH` and `FIELD_EXTRACT`.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit as Unit;

use super::expr::{Lower, Stands, joined, lowercase, pure, some_of_it, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{gives_call, keeps, textual};
use super::once::{bound, held, held_one};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{
    algorithm_of, lemma_hash, lemma_hash_made, begins, lemma_add_call, lemma_by_chars, lemma_from_the_end,
    lemma_greatest_call, lemma_held_nothing, lemma_substring,
};
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::made_call;
use crate::form::{Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, worth};
use crate::words::{Case, Dialect, Truth};
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// `SUBSTRING`.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "substring"@, args@, stands),
    )]
    pub(super) fn substring(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.is_empty() || args.len() > 3 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let of = self.value(&args[0], stands);
        if args.len() < 2 {
            return None;
        }
        proof_decl! { let ghost second = *self; }
        let at = self.value(&args[1], stands);
        let start = at.int()?;
        proof_decl! { let ghost first = of; }
        // Counting from the end writes the text twice.
        let (of, held) = if start >= 0 {
            proof_decl! { let ghost same = of; }
            let held: Vec<(String, Term)> = Vec::new();
            proof! { lemma_held_nothing(same); }
            (of, held)
        } else {
            held_one(&of)
        };
        proof_decl! { let ghost cut_from = of; }
        let of = of.term;
        let from = if start >= 0 {
            number_term(if start > 1 { start - 1 } else { 0 })
        } else {
            let same = of.again();
            proof_decl! { let ghost copy = same; }
            let again = vec![same];
            proof_decl! { let ghost given = again@; }
            let end = by_chars("length", again);
            let moved_by = number_term(start);
            let two = vec![end, moved_by];
            proof_decl! { let ghost sides = two@; }
            let moved = Term::call("add", two);
            let zero = number_term(0);
            let two = vec![zero, moved];
            proof_decl! { let ghost ends = two@; }
            let from = Term::call("greatest", two);
            proof! {
                assert forall|w: World, here: Scope, v: Value|
                    #![trigger worth(w, cut_from.term, here, v)]
                    textual(v) && worth(w, cut_from.term, here, v) implies worth(
                    w,
                    from,
                    here,
                    Value::Int(begins(v, start as int)),
                ) by {
                    lemma_add_call(moved, sides);
                    lemma_greatest_call(from, ends);
                    assert(given =~= seq![copy]);
                    assert(sides =~= seq![end, moved_by]);
                    assert(ends =~= seq![zero, moved]);
                    assert(worth(w, of, here, v));
                    assert(worth(w, copy, here, v));
                    lemma_from_the_end(
                        w, here, copy, end, moved, moved_by, zero, from, start as int, v,
                    );
                }
            }
            from
        };
        proof! {
            if start >= 0 {
                assert forall|w: World, here: Scope, v: Value|
                    #![trigger worth(w, cut_from.term, here, v)]
                    textual(v) && worth(w, cut_from.term, here, v) implies worth(
                    w,
                    from,
                    here,
                    Value::Int(begins(v, start as int)),
                ) by {}
            }
        }
        proof_decl! { let ghost place = from; }
        let mut given = vec![of, from];
        proof_decl! {
            let ghost mut count: Option<Val> = None;
            let ghost mut third = *self;
        }
        if args.len() > 2 {
            proof! { third = *self; }
            let n = self.value(&args[2], stands);
            proof! { count = Some(n); }
            given.push(n.term);
        }
        proof_decl! { let ghost all = given@; }
        let inside = by_chars("substring", given);
        proof_decl! {
            let ghost made = inside;
            let ghost kept = held@;
        }
        let term = bound(inside, held);
        let r = Val::one(term, Ty::Text);
        proof! {
            assert(all =~= match count {
                Some(n) => seq![cut_from.term, place, n.term],
                None => seq![cut_from.term, place],
            });
            lemma_substring(
                before, second, third, args@, first, at, count, cut_from, kept, place, start as int, made, r,
                stands,
            );
        }
        Some(r)
    }

    /// `LOCATE` without a start.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "locate"@, args@, stands),
    )]
    pub(super) fn locate(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let of = self.value(&args[0], stands);
        let what = self.value(&args[1], stands);
        let (values, held) = held(vec![of, what]);
        let (of, what) = (&values[0], &values[1]);
        let there = Predicate::all(vec![single(of), single(what)]);
        let found = Term::call("index_of", vec![of.term.again(), what.term.again()]);
        let found = Term::call("add", vec![found, whole(1)]);
        let found = Term::call("coalesce", vec![found, whole(0)]);
        let term = bound(Term::choose(vec![(there, found)], None), held);
        Some(Val::one(term, Ty::Int))
    }

    /// `REPLACE`, whose pattern the query writes.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "replace"@, args@, stands),
    )]
    pub(super) fn replace(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 3 {
            return None;
        }
        let what = self.string(&args[1])?;
        let new = self.value(&args[2], stands);
        match new.text() {
            Some(text) if is_plain_replacement(text) => {}
            _ => return None,
        }
        let (what, case) = flagged(&what);
        let of = self.value(&args[0], stands).term;
        let term = Term::call("replace", vec![of, Term::text(what), new.term])
            .with("dialect", Dialect::Java)
            .with("case", case);
        Some(Val::one(term, Ty::Text))
    }

    /// `HASH` by an algorithm the query writes.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "hash"@, args@, stands),
    )]
    pub(super) fn hash(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let written = self.string(&args[0])?;
        let algorithm = algorithm_named(&written);
        if !is_hash(&algorithm) {
            return None;
        }
        proof_decl! {
            let ghost before = *self;
            let ghost name = written@;
            let ghost word = algorithm@;
            let ghost a = algorithm_of(word)->0;
        }
        let of = self.value(&args[1], stands);
        proof_decl! { let ghost taken = of; }
        let of = of.term;
        let given = vec![of];
        proof_decl! { let ghost all = given@; }
        let call = Term::call("hash", given);
        proof_decl! { let ghost first = call; }
        let term = call.with("algorithm", algorithm.as_str());
        proof_decl! { let ghost made = term; }
        let r = Val::one(term, Ty::Text);
        proof! {
            lemma_hash_made(first, made, all, word, a);
            assert(all =~= seq![taken.term]);
            lemma_hash(before, args@, name, a, taken, made, r, stands);
        }
        Some(r)
    }

    /// `FIELD_EXTRACT`. The index holds each value of a `flattened` field as a
    /// text, whatever the event had, and an object is no value. A fraction keeps
    /// the text of the event (`1.0`, `1.50`, `1e-05`), which its value does not
    /// say.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "field_extract"@, args@, stands),
    )]
    pub(super) fn field_extract(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let key = self.string(&args[1])?;
        let field = self.value(&args[0], stands);
        if field.one {
            return None;
        }
        let column = Term::field(&joined(field.column()?, '.', &key), None);
        let values = Term::call("list_filter", vec![column])
            .with("as", "v")
            .with("where", Predicate::not(element_is("map")));
        let written = pure("FIELD_EXTRACT", vec![Term::element("v")]);
        let odd = vec![(element_is("real"), Term::boxed(written))];
        let text = Term::call("cast", vec![Term::element("v")]).with("to", "string");
        let text = Term::choose(odd, Some(text));
        let all = Term::call("list_map", vec![values])
            .with("as", "v")
            .with("do", text);
        Some(some_of_it(all, Ty::Text))
    }
}

/// A whole number as a term.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(n as int)),
)]
fn number_term(n: i64) -> Term {
    let r = Term::constant(Constant::Int(n));
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(n as int)) by {
            lemma_constant_worth(w, Constant::Int(n), r, at);
        }
    }
    r
}

/// A call that counts in code points.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        name@ == "substring"@ ==> made_call(
            r,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            args@,
        ),
        name@ == "length"@ ==> made_call(
            r,
            means::Function::Length { unit: means::Choice::Set(Unit::Char) },
            args@,
        ),
)]
fn by_chars(name: &str, args: Vec<Term>) -> Term {
    proof_decl! { let ghost given = args@; }
    let call = Term::call(name, args);
    proof_decl! { let ghost first = call; }
    let r = call.with("unit", "char");
    proof! { lemma_by_chars(first, r, name@, given); }
    r
}

/// Whether a value is there and is one: a list has no place in it that a text
/// would have.
// unproved(pending #5242)
fn single(of: &Val) -> Predicate {
    if of.one {
        Predicate::present(of.term.again())
    } else {
        let size = Term::call("size", vec![of.term.again()]);
        Predicate::test(size, Op::Eq(None), vec![whole(1)], Truth::False)
    }
}

/// Whether the element at hand is of a type.
// unproved(pending #5242)
fn element_is(ty: &str) -> Predicate {
    let of = Term::call("type_of", vec![Term::element("v")]);
    Predicate::test(of, Op::Eq(None), vec![Term::text(ty)], Truth::False)
}

/// Whether a new text says its groups and nothing else: `$1` is a group, and any
/// other `$` an error.
// unproved(pending #5242)
fn is_plain_replacement(new: &str) -> bool {
    !new.contains('\\')
        && new
            .split('$')
            .skip(1)
            .all(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
}

/// A pattern without its leading `(?i)`, and how it compares letters.
// unproved(pending #5242)
fn flagged(pattern: &str) -> (&str, Case) {
    match pattern.strip_prefix("(?i)") {
        Some(pattern) => (pattern, Case::Ascii),
        None => (pattern, Case::Exact),
    }
}

/// The name of an algorithm as a module has it, whatever its case and `-`.
#[verus_spec(r =>
    ensures
        r@ == fold(Case::Ascii, written@).filter(|c: char| c != '-'),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a small letter is one byte, which is proved"
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_uppercase` has no specification"
)]
fn algorithm_named(written: &str) -> String {
    let mut name = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == written@,
            name@ == written@.take(iter.index() as int).map_values(|c: char| ascii_lower(c))
                .filter(|c: char| c != '-'),
    ))]
    for c in written.chars() {
        proof! {
            let at = iter.index() as int;
            let lower = |c: char| ascii_lower(c);
            let kept = |c: char| c != '-';
            assert(written@.take(at + 1).map_values(lower).drop_last()
                =~= written@.take(at).map_values(lower));
            assert(written@.take(at + 1).map_values(lower).last() == ascii_lower(c));
            reveal_with_fuel(Seq::filter, 1);
        }
        if c != '-' {
            name.push(if matches!(c, 'A'..='Z') {
                (c as u32 + 32) as u8 as char
            } else {
                c
            });
        }
    }
    proof! {
        assert(written@.take(written@.len() as int) =~= written@);
        assert(fold(Case::Ascii, written@) =~= written@.map_values(|c: char| ascii_lower(c)));
    }
    name
}

/// Whether a module has the algorithm.
#[verus_spec(r =>
    ensures
        r ==> algorithm_of(algorithm@) is Some,
)]
fn is_hash(algorithm: &str) -> bool {
    algorithm == "md5" || algorithm == "sha1" || algorithm == "sha256" || algorithm == "sha512"
}
