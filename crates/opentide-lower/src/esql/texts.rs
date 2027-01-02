//! The functions of texts that have code: `SUBSTRING`, `LOCATE`, `REPLACE`,
//! `HASH` and `FIELD_EXTRACT`.
//!
//! Verus: proved in #5242

#[cfg(verus_keep_ghost)]
use super::fits::text_of;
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
use opentide_semantics::text::{ascii_lower, fold, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit as Unit;

use super::expr::{Lower, Stands, constant, joined, pure, some_of_it, whole};
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_bare_plain;
#[cfg(verus_keep_ghost)]
use super::fits::{all_proved, bare, calls, gives_bare, gives_call, int_of, keeps, textual};
use super::once::{bound, held};
#[cfg(verus_keep_ghost)]
use super::ordered_proof::is_a;
#[cfg(verus_keep_ghost)]
use super::texts_proof::{
    Located, Replaced, algorithm_of, begins, converts, cut_args, flag_of, is_one, lemma_add_call,
    lemma_by_chars, lemma_coalesce_call, lemma_element_is, lemma_from_the_end, lemma_greatest_call,
    lemma_hash, lemma_hash_made, lemma_held_nothing, lemma_index_call, lemma_locate, lemma_replace,
    lemma_replace_made, lemma_sized_one, lemma_substring, lemma_substring_guarded,
    lemma_substring_plain, lemma_substring_refused, located, taken_as, unflagged,
};
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::how_many;
#[cfg(verus_keep_ghost)]
use crate::called::made_call;
use crate::called::size;
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_present_tells, tells};
use crate::words::{Case, Dialect, Kind, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::listed;
use vstd::prelude::*;

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// `SUBSTRING`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "substring"@, args@, stands)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_bare(*old(self), v, "substring"@, args@, stands)),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(super) fn substring(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.is_empty() || args.len() > 3 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let of = self.value(&args[0], stands);
        if args.len() < 2 {
            return None;
        }
        proof_decl! { let ghost first = of; }
        proof_decl! { let ghost second = *self; }
        let at = self.value(&args[1], stands);
        let start = at.int()?;
        proof_decl! { let ghost third = *self; }
        let length = if args.len() > 2 {
            Some(self.value(&args[2], stands))
        } else {
            None
        };
        proof_decl! { let ghost count = length; }
        // A negative length fails, which is null with a warning.
        let written = length.as_ref().and_then(Val::int);
        if matches!(written, Some(n) if n < 0) {
            self.s
                .leave_out(args[0].outer, "the answer is null whatever it says");
            let r = constant(Constant::Missing, Ty::Null);
            proof! {
                if all_proved(args@) { lemma_substring_refused(
                    before, third, args@, count->0, written->0 as int, r, stands,
                ); }
            }
            return Some(r);
        }
        // A length that the text does not give is asked whether it is negative,
        // which writes it twice. Counting from the end writes the text twice.
        let guarded = length.is_some() && written.is_none();
        let mut given = vec![of];
        if let Some(length) = length {
            given.push(length);
        }
        proof_decl! { let ghost all = given@; }
        proof! { assert(all =~= cut_args(of, count)); }
        let (mut given, held) = if start < 0 || guarded {
            held(given)
        } else {
            (given, Vec::new())
        };
        proof_decl! {
            let ghost now = given@;
            let ghost kept = held@;
        }
        proof! {
            if !(start < 0 || guarded) {
                lemma_held_nothing(all);
                assert(kept =~= Seq::empty());
            }
        }
        let length = if given.len() > 1 { given.pop() } else { None };
        let of = given.pop()?.term;
        proof_decl! { let ghost cut_from = of; }
        let from = if start >= 0 {
            whole(if start > 1 { start - 1 } else { 0 })
        } else {
            let same = of.again();
            proof_decl! { let ghost copy = same; }
            let again = vec![same];
            proof_decl! { let ghost given = again@; }
            let end = by_chars("length", again);
            let moved_by = whole(start);
            let two = vec![end, moved_by];
            proof_decl! { let ghost sides = two@; }
            let moved = Term::call("add", two);
            let zero = whole(0);
            let two = vec![zero, moved];
            proof_decl! { let ghost ends = two@; }
            let from = Term::call("greatest", two);
            proof! {
                assert forall|w: World, here: Scope, v: Value|
                    #![trigger worth(w, cut_from, here, v)]
                    textual(v) && worth(w, cut_from, here, v) implies worth(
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
                    assert(worth(w, copy, here, v));
                    lemma_from_the_end(
                        w, here, copy, end, moved, moved_by, zero, from, start as int, v,
                    );
                }
            }
            from
        };
        proof_decl! { let ghost place = from; }
        let mut parts = vec![of, from];
        let mut fits = None;
        proof_decl! {
            let ghost mut tested: Option<Predicate> = None;
            let ghost mut none_of: Option<Term> = None;
        }
        if let Some(length) = length {
            if guarded {
                let zero = whole(0);
                proof_decl! { let ghost least = zero; }
                let none = vec![zero];
                proof! { assert(none@ =~= seq![least]); }
                let test = Predicate::test(length.term.again(), Op::Ge, none, Truth::False);
                proof! {
                    tested = Some(test);
                    none_of = Some(least);
                }
                fits = Some(test);
            }
            parts.push(length.term);
        }
        proof_decl! { let ghost taken = parts@; }
        let term = by_chars("substring", parts);
        proof_decl! { let ghost inside = term; }
        let term = match fits {
            Some(fits) => {
                let cases = vec![(fits, term)];
                proof! { assert(cases@ =~= seq![(tested->0, inside)]); }
                Term::choose(cases, None)
            }
            None => term,
        };
        proof_decl! { let ghost body = term; }
        proof_decl! {
            let ghost length_written: Option<int> = match written {
                Some(n) => Some(n as int),
                None => None,
            };
        }
        proof! {
            assert(taken =~= if count is Some {
                seq![now[0].term, place, now[1].term]
            } else {
                seq![now[0].term, place]
            });
            if guarded {
                lemma_substring_guarded(
                    body, tested->0, inside, now, place, none_of->0, start as int,
                );
            } else {
                lemma_substring_plain(
                    body, now, place, start as int, count is Some, length_written,
                );
            }
        }
        let term = bound(term, held);
        let r = Val::one(term, Ty::Text);
        proof! {
            if all_proved(args@) { lemma_substring(
                before, second, third, args@, first, at, count, length_written, now, kept,
                start as int, body, r, stands,
            ); }
            assert forall|of: Expr| #[trigger] calls(of, "substring"@, args@) implies bare(
                before, r, of, stands,
            ) by {
                lemma_bare_plain(before, r, of, stands);
            }
        }
        Some(r)
    }

    /// `LOCATE` without a start.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "locate"@, args@, stands)),
    )]
    pub(super) fn locate(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let of = self.value(&args[0], stands);
        proof_decl! { let ghost second_state = *self; }
        let what = self.value(&args[1], stands);
        proof_decl! {
            let ghost first_value = of;
            let ghost second_value = what;
        }
        let converted = (is_to_convert(&of), is_to_convert(&what));
        let given = vec![of, what];
        proof_decl! { let ghost both = given@; }
        let (values, held) = held(given);
        let (of, what) = (&values[0], &values[1]);
        let first = single(of);
        let second = single(what);
        proof_decl! {
            let ghost one_first = first;
            let ghost one_second = second;
        }
        let sides = vec![first, second];
        proof_decl! { let ghost parts = sides@; }
        let there = Predicate::all(sides);
        proof_decl! { let ghost asked = there; }
        let a = read_as_text(of, converted.0);
        let b = read_as_text(what, converted.1);
        proof_decl! {
            let ghost left = a;
            let ghost right = b;
        }
        let taken = vec![a, b];
        proof_decl! { let ghost index_of = taken@; }
        let index = Term::call("index_of", taken);
        proof_decl! { let ghost index_term = index; }
        let one_term = whole(1);
        proof_decl! { let ghost by_one = one_term; }
        let taken = vec![index, one_term];
        proof_decl! { let ghost added = taken@; }
        let next = Term::call("add", taken);
        proof_decl! { let ghost next_term = next; }
        let zero_term = whole(0);
        proof_decl! { let ghost by_zero = zero_term; }
        let taken = vec![next, zero_term];
        proof_decl! { let ghost kept_of = taken@; }
        let found = Term::call("coalesce", taken);
        proof_decl! { let ghost found_term = found; }
        let cases = vec![(there, found)];
        proof_decl! { let ghost all_cases = cases@; }
        let made = Term::choose(cases, None);
        proof_decl! { let ghost made_term = made; }
        proof_decl! { let ghost kept = held@; }
        let term = bound(made, held);
        let r = Val::one(term, Ty::Int);
        proof! {
            let t = Located {
                there: asked,
                first: one_first,
                second: one_second,
                index: index_term,
                next: next_term,
                found: found_term,
                made: made_term,
                one_term: by_one,
                zero_term: by_zero,
            };
            assert(both =~= seq![first_value, second_value]);
            assert(parts =~= seq![one_first, one_second]);
            assert(index_of =~= seq![left, right]);
            assert(added =~= seq![index_term, by_one]);
            assert(kept_of =~= seq![next_term, by_zero]);
            assert(all_cases =~= seq![(asked, found_term)]);
            lemma_index_call(index_term, index_of);
            lemma_add_call(next_term, added);
            lemma_coalesce_call(found_term, kept_of);
            assert(located(t, values@[0], values@[1], left, right, converted.0, converted.1));
            if all_proved(args@) { lemma_locate(
                before, second_state, args@, first_value, second_value, values@, kept, t, left,
                right, r, stands,
            ); }
        }
        Some(r)
    }

    /// `REPLACE`, whose pattern the query writes.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "replace"@, args@, stands)),
    )]
    pub(super) fn replace(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 3 {
            return None;
        }
        let what = self.string(&args[1])?;
        proof_decl! { let ghost before = *self; }
        let new = self.value(&args[2], stands);
        match new.text() {
            Some(text) if is_plain_replacement(text) => {}
            _ => return None,
        }
        let (pattern, case) = flagged(&what);
        proof_decl! { let ghost second = *self; }
        let of = self.value(&args[0], stands);
        proof_decl! {
            let ghost written = what@;
            let ghost by = new;
            let ghost first_value = of;
        }
        let of = of.term;
        let pattern = Term::text(pattern);
        proof_decl! { let ghost text_term = pattern; }
        let given = vec![of, pattern, new.term];
        proof_decl! { let ghost all = given@; }
        let call = Term::call("replace", given);
        proof_decl! { let ghost first = call; }
        let call = call.with("dialect", Dialect::Java);
        proof_decl! { let ghost middle = call; }
        let term = call.with("case", case);
        proof_decl! { let ghost made = term; }
        let r = Val::one(term, Ty::Text);
        proof! {
            let t = Replaced {
                written,
                new: text_of(by)->0,
                of: first_value,
                by,
                pattern: text_term,
                made,
            };
            lemma_replace_made(first, middle, made, all, case);
            assert(all =~= seq![first_value.term, text_term, by.term]);
            if all_proved(args@) { lemma_replace(before, second, args@, t, r, stands); }
        }
        Some(r)
    }

    /// `HASH` by an algorithm the query writes.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "hash"@, args@, stands)),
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
            if all_proved(args@) { lemma_hash(before, args@, name, a, taken, made, r, stands); }
        }
        Some(r)
    }

    /// `FIELD_EXTRACT`. The index holds each value of a `flattened` field as a
    /// text, whatever the event had, and an object is no value. A fraction keeps
    /// the text of the event (`1.0`, `1.50`, `1e-05`), which its value does not
    /// say.
    ///
    /// The value of a call is in no theorem: it waits (`fits::unproved_code`). What is proved
    /// is that the call leaves the lowering as it was, and that it gives a text that may be a
    /// list, which the types of what stands around it rest on.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> v.ty == Ty::Text && !v.one && plainly(v.term.formal()),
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

/// A call that counts in code points.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        get(r.formal(), "bool"@) is None,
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
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, p: means::Predicate|
            #![trigger worth(w, of.term, at, v), says(r.formal(), p)]
            worth(w, of.term, at, v) && (of.one ==> !(v is List)) && says(r.formal(), p) ==> tells(
                w,
                p,
                at,
                is_one(of.one, v),
            ),
)]
pub(super) fn single(of: &Val) -> Predicate {
    if of.one {
        let same = of.term.again();
        proof_decl! { let ghost copy = same; }
        let r = Predicate::present(same);
        proof! {
            assert forall|w: World, at: Scope, v: Value, p: means::Predicate|
                #![trigger worth(w, of.term, at, v), says(r.formal(), p)]
                worth(w, of.term, at, v) && (of.one ==> !(v is List)) && says(r.formal(), p)
                implies tells(w, p, at, is_one(of.one, v)) by {
                let x = p->Present_0;
                assert(worth(w, copy, at, v));
                lemma_present_tells(w, x, at, v);
            }
        }
        r
    } else {
        let same = of.term.again();
        proof_decl! { let ghost copy = same; }
        let size = size(same);
        proof_decl! { let ghost counted = size; }
        let one_term = whole(1);
        proof_decl! { let ghost by_one = one_term; }
        let values = vec![one_term];
        proof_decl! { let ghost given = values@; }
        let r = Predicate::test(size, Op::Eq(None), values, Truth::False);
        proof! {
            assert forall|w: World, at: Scope, v: Value, p: means::Predicate|
                #![trigger worth(w, of.term, at, v), says(r.formal(), p)]
                worth(w, of.term, at, v) && says(r.formal(), p) implies tells(w, p, at, !(v is Missing) && listed(v).len() == 1) by {
                assert(worth(w, copy, at, v));
                assert(given =~= seq![by_one]);
                lemma_sized_one(w, at, r, counted, by_one, v, p);
            }
        }
        r
    }
}

/// Whether the element at hand is of a type, by the module's name of it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, p: means::Predicate|
            #![trigger gives(w, means::Term::Element("v"@), at, v), says(r.formal(), p)]
            gives(w, means::Term::Element("v"@), at, v) && says(r.formal(), p) ==> tells(
                w,
                p,
                at,
                is_a(v, ty@),
            ),
)]
fn element_is(ty: &str) -> Predicate {
    let element = Term::element("v");
    proof_decl! { let ghost read = element; }
    let args = vec![element];
    proof_decl! { let ghost given = args@; }
    let of = Term::call("type_of", args);
    proof_decl! { let ghost kind = of; }
    let name = Term::text(ty);
    proof_decl! { let ghost word = name; }
    let values = vec![name];
    proof_decl! { let ghost words = values@; }
    let r = Predicate::test(of, Op::Eq(None), values, Truth::False);
    proof! {
        assert(given =~= seq![read]);
        assert(words =~= seq![word]);
        assert forall|w: World, at: Scope, v: Value, p: means::Predicate|
            #![trigger gives(w, means::Term::Element("v"@), at, v), says(r.formal(), p)]
            gives(w, means::Term::Element("v"@), at, v) && says(r.formal(), p)
            implies tells(w, p, at, is_a(v, ty@)) by {
            assert(worth(w, read, at, v));
            lemma_element_is(w, at, r, kind, read, word, v, ty@, p);
        }
    }
    r
}

/// Whether `index_of` is to read a value as a text. The other functions of
/// texts read a number and a truth value as their text by themselves, where
/// `index_of` would look for a place in a list of them (`LOCATE(c, "5")` where an
/// event has `5`). A text that the query writes is one, and so is what has
/// another type, which Elasticsearch refuses there.
#[verus_spec(r =>
    ensures
        r == converts(*of),
)]
fn is_to_convert(of: &Val) -> bool {
    of.text().is_none() && matches!(of.ty, Ty::Text | Ty::Unknown)
}

/// A value as `index_of` is to read it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) ==> worth(w, r, at, taken_as(convert, v)),
)]
fn read_as_text(of: &Val, convert: bool) -> Term {
    let same = of.term.again();
    proof_decl! { let ghost copy = same; }
    let r = if convert {
        as_a(same, Kind::Str, None)
    } else {
        same
    };
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) implies worth(w, r, at, taken_as(convert, v)) by {
            assert(worth(w, copy, at, v));
        }
    }
    r
}

/// Whether a new text says its groups and nothing else: `$1` is a group, and any
/// other `$` an error.
#[verus_spec(r =>
    ensures
        r ==> !new@.contains('\\'),
)]
fn is_plain_replacement(new: &str) -> bool {
    let mut after_dollar = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == new@,
            forall|i: int| 0 <= i < iter.index() ==> #[trigger] new@[i] != '\\',
    ))]
    for c in new.chars() {
        if c == '\\' || (after_dollar && !is_digit(c)) {
            return false;
        }
        after_dollar = c == '$';
    }
    !after_dollar
}

/// Whether a character is one of `0` to `9`.
#[verus_spec(r =>
    ensures
        r == ('0' <= c <= '9'),
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_digit` has no specification"
)]
fn is_digit(c: char) -> bool {
    matches!(c, '0'..='9')
}

/// A pattern without its leading `(?i)`, and how it compares letters.
#[verus_spec(r =>
    ensures
        r.0@ == unflagged(pattern@),
        r.1 == flag_of(pattern@),
)]
fn flagged(pattern: &str) -> (&str, Case) {
    proof! { reveal_strlit("(?i)"); }
    let len = pattern.unicode_len();
    let folds = len >= 4
        && pattern.get_char(0) == '('
        && pattern.get_char(1) == '?'
        && pattern.get_char(2) == 'i'
        && pattern.get_char(3) == ')';
    proof! {
        if folds {
            assert(pattern@.take(4) =~= "(?i)"@);
            assert(pattern@.subrange(4, len as int) =~= pattern@.skip(4));
        } else if starts(pattern@, "(?i)"@) {
            assert(pattern@.take(4)[0] == '(');
            assert(pattern@.take(4)[1] == '?');
            assert(pattern@.take(4)[2] == 'i');
            assert(pattern@.take(4)[3] == ')');
        }
    }
    if folds {
        (pattern.substring_char(4, len), Case::Ascii)
    } else {
        (pattern, Case::Exact)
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
