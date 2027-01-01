//! The operator `:`, `MATCH` and `MATCH_PHRASE`, and `KQL` and `QSTR`, whose
//! query a string holds.
//!
//! Verus: proved in #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Says};

use super::compared::{boolean_written, converted, readings};
#[cfg(verus_keep_ghost)]
use super::compared_proof::{held, lemma_ordered_boxed};
use super::expr::{Lower, Stands, ecs_type, is_bare, pure};
#[cfg(verus_keep_ghost)]
use super::fits::{column_in, gives_bare, gives_call, keeps, mapping_of, proved, text_of};
#[cfg(verus_keep_ghost)]
use super::matched_proof::{
    direct_made, ecs_text, either_made, lemma_branch_address, lemma_branch_box, lemma_branch_cidr,
    lemma_branch_number, lemma_branch_plain, lemma_branch_text, lemma_branch_time,
    lemma_branch_unknown, lemma_branch_words, lemma_either, lemma_fraction_push, lemma_kql_gives,
    lemma_name_proved, lemma_qstr_gives, match_box, match_name, network_text, past_readings,
    reads_text, truth_matched,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::once::{bound, held_one};
use super::value::{Ty, Val, address, network, number};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
use crate::index::{any_of, during, test as index_test};
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::worded;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says};
use crate::texts::time::{Date, date, dated, instant};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{as_known, comes_to, lemma_settle_exact, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::stays_truth;
#[cfg(verus_keep_ghost)]
use crate::told::{tells, tests, worth};
use crate::{kuery, lucene};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// The operator `:`, `MATCH` and `MATCH_PHRASE`: whether any value of a field
    /// matches, by the field's mapping.
    ///
    /// A field the engine converts (`field::type`) is matched as its value, which
    /// is what the engine does: `title::keyword : "a b"` finds the text whole.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*field) && proved(*query) ==> truth_matched(*old(self), r, *field, *query, phrase, stands),
    )]
    #[expect(
        clippy::let_and_return,
        reason = "a proof stands between the test and the return"
    )]
    #[expect(clippy::too_many_lines, reason = "the proof stands between the lines")]
    pub(super) fn matches(
        &mut self,
        field: &Expr,
        query: &Expr,
        phrase: bool,
        stands: Stands,
    ) -> Predicate {
        proof_decl! { let ghost before = *self; }
        // The field of the index that ECS maps as text, whose values are read as words.
        let analyzed = match &field.says {
            Says::Name(Some(name)) => self.env.open && self.env.ecs && ecs_is_text(name),
            _ => false,
        };
        proof! {
            assert(analyzed == (before.env.open && before.env.ecs && (field.says matches Says::Name(Some(n)) && ecs_text(n@))));
        }
        let of = self.value(field, stands);
        proof_decl! { let ghost between = *self; }
        let asked = self.value(query, stands);
        let r = if !asked.literal() {
            let r = boxed_match(&of, &asked, phrase);
            proof! {
                if proved(*field) && proved(*query) {
                    lemma_branch_box(before, between, r, of, asked, *field, *query, stands, phrase);
                }
            }
            r
        } else if let Some(says) = asked.text() {
            if analyzed && matches!(of.ty, Ty::Text) {
                let r = words(&of, says, phrase);
                proof! {
                    if proved(*field) && proved(*query) {
                        lemma_branch_words(before, between, r, of, asked, *field, *query, stands, phrase, says@);
                    }
                }
                r
            } else {
                match of.ty {
                    Ty::Text => {
                        let vals = vec![asked.term.again()];
                        proof_decl! { let ghost vs = vals@; }
                        let r = any(&of, Op::Eq(None), vals);
                        proof! {
                            if proved(*field) && proved(*query) {
                                lemma_branch_text(before, between, r, of, asked, *field, *query, stands, phrase, vs);
                            }
                        }
                        r
                    }
                    Ty::Int | Ty::Long | Ty::Double => match number(says) {
                        Some((n, ty)) => {
                            // The type is named in the proof alone.
                            let _ = ty;
                            let vals = vec![Term::constant(n)];
                            proof_decl! { let ghost (vs, c, kind) = (vals@, n, ty); }
                            let r = any(&of, Op::Eq(None), vals);
                            proof! {
                                if proved(*field) && proved(*query) {
                                    lemma_branch_number(before, between, r, of, asked, *field, *query, stands, phrase, vs, c, kind, says@);
                                }
                            }
                            r
                        }
                        None => {
                            let r = boxed_match(&of, &asked, phrase);
                            proof! {
                                if proved(*field) && proved(*query) {
                                    lemma_branch_box(before, between, r, of, asked, *field, *query, stands, phrase);
                                }
                            }
                            r
                        }
                    },
                    Ty::Ip => {
                        if is_network(says) {
                            let vals = vec![asked.term.again()];
                            proof_decl! { let ghost vs = vals@; }
                            let r = any(&of, Op::Cidr, vals);
                            proof! {
                                if proved(*field) && proved(*query) {
                                    lemma_branch_cidr(before, between, r, of, asked, *field, *query, stands, phrase, vs);
                                }
                            }
                            r
                        } else if address(says).is_some() {
                            let conv = converted(&asked, Ty::Ip);
                            proof_decl! { let ghost cv = conv; }
                            let vals = vec![conv.term.again()];
                            proof_decl! { let ghost vs = vals@; }
                            let r = any(&of, Op::Eq(None), vals);
                            proof! {
                                if proved(*field) && proved(*query) {
                                    lemma_branch_address(before, between, r, of, asked, cv, *field, *query, stands, phrase, vs);
                                }
                            }
                            r
                        } else {
                            let r = boxed_match(&of, &asked, phrase);
                            proof! {
                                if proved(*field) && proved(*query) {
                                    lemma_branch_box(before, between, r, of, asked, *field, *query, stands, phrase);
                                }
                            }
                            r
                        }
                    }
                    Ty::Time => {
                        // The engine finds the whole second, minute or day it names.
                        if has_fraction(says) && instant(says).is_some() {
                            let conv = converted(&asked, Ty::Time);
                            proof_decl! { let ghost cv = conv; }
                            let vals = vec![conv.term.again()];
                            proof_decl! { let ghost vs = vals@; }
                            let r = any(&of, Op::Eq(None), vals);
                            proof! {
                                if proved(*field) && proved(*query) {
                                    lemma_branch_time(before, between, r, of, asked, cv, *field, *query, stands, phrase, vs);
                                }
                            }
                            r
                        } else {
                            let r = boxed_match(&of, &asked, phrase);
                            proof! {
                                if proved(*field) && proved(*query) {
                                    lemma_branch_box(before, between, r, of, asked, *field, *query, stands, phrase);
                                }
                            }
                            r
                        }
                    }
                    Ty::Unknown => {
                        let r = if let Says::Name(Some(_)) = &field.says {
                            proof! { lemma_name_proved(*field); }
                            self.direct(&of, &asked, says, phrase)
                        } else {
                            self.computed_match(&of, &asked, says, phrase)
                        };
                        proof! {
                            if proved(*field) && proved(*query) {
                                lemma_branch_unknown(before, between, r, of, asked, *field, *query, stands, phrase, says@);
                            }
                        }
                        r
                    }
                    _ => {
                        let r = boxed_match(&of, &asked, phrase);
                        proof! {
                            if proved(*field) && proved(*query) {
                                lemma_branch_box(before, between, r, of, asked, *field, *query, stands, phrase);
                            }
                        }
                        r
                    }
                }
            }
        } else {
            let vals = vec![asked.term.again()];
            proof_decl! { let ghost vs = vals@; }
            let r = any(&of, Op::Eq(None), vals);
            proof! {
                if proved(*field) && proved(*query) {
                    lemma_branch_plain(before, between, r, of, asked, *field, *query, stands, phrase, vs);
                }
            }
            r
        };
        r
    }

    /// A match of a column whose type only the mapping says.
    #[verus_spec(r =>
        requires
            plainly(of.term.formal()),
            text_of(*query) == Some(says@),
        ensures
            direct_made(r, *of, *query, says@, phrase),
    )]
    fn direct(&self, of: &Val, query: &Val, says: &str, phrase: bool) -> Predicate {
        if is_network(says) || instant(says).is_some() || is_far(says) {
            boxed_match(of, query, phrase)
        } else if is_past_readings(says) {
            self.either_past(of, query, says, phrase)
        } else {
            self.either(of, query, says, phrase)
        }
    }

    /// The same of what is no column. Elasticsearch takes a field of the index alone there, and
    /// matches the value of anything else as an expression gives it.
    // unproved(no-promise): `agrees_matched` leaves a match of what is no column out, and the
    // meaning has no rule of one.
    #[verus_verify(external_body)]
    fn computed_match(&self, of: &Val, query: &Val, says: &str, phrase: bool) -> Predicate {
        if is_network(says) || instant(says).is_some() || is_far(says) {
            return boxed_match(of, query, phrase);
        }
        // The value is written once where it is large: a match writes it four times.
        let (of, kept) = held_one(of);
        let r = if is_past_readings(says) {
            self.either_past(&of, query, says, phrase)
        } else {
            self.either(&of, query, says, phrase)
        };
        if kept.is_empty() {
            r
        } else {
            Predicate::truth(bound(Term::bool(r), kept))
        }
    }

    /// A match of a field whose mapping nobody gave: any of the values the text
    /// may stand for, or its words.
    #[verus_spec(r =>
        requires
            plainly(of.term.formal()),
            text_of(*query) == Some(says@),
        ensures
            either_made(r, mapping_of(*of), of.term, *query, says@, phrase),
    )]
    fn either(&self, of: &Val, query: &Val, says: &str, phrase: bool) -> Predicate {
        let mut values = readings(query);
        proof_decl! {
            let ghost read = values@;
            let ghost mut kept: Seq<Term> = read;
            let ghost mut written: Option<Constant> = None;
        }
        // A boolean field takes `true` and `false` alone, in lower case
        // (`indexedValueForSearch`), and a match is lenient: any other word for
        // a boolean, the last reading, finds nothing.
        let exact = says == "true" || says == "false";
        if boolean_written(says).is_some() && !exact {
            values.pop();
            proof! { kept = values@; }
        }
        if let Some((n, _)) = number(says) {
            proof! { written = Some(n); }
            values.push(Term::constant(n));
        }
        proof_decl! { let ghost given = values@; }
        proof! {
            if written is Some {
                assert(given.drop_last() =~= kept);
            }
        }
        let why = self.unknown("mapping", of.column());
        let equal = any(of, Op::Eq(None), values);
        proof_decl! { let ghost first = equal; }
        let other = words(of, says, phrase);
        proof_decl! { let ghost second = other; }
        let r = Predicate::open(&why, equal, other);
        proof! {
            lemma_either(r, why, first, second, *of, *query, says@, phrase, read, kept, written, given);
        }
        r
    }

    /// The same where digits stand for more than their readings (`is_past_readings`): a
    /// millisecond of the epoch beside a date, and the nearest double.
    // unproved(pending #5242): `agrees_direct` leaves these texts out.
    #[verus_verify(external_body)]
    fn either_past(&self, of: &Val, query: &Val, says: &str, phrase: bool) -> Predicate {
        let mut values = readings(query);
        if let Some(n) = number(says).map(|(n, _)| n).or_else(|| large(says)) {
            values.push(Term::constant(n));
        }
        let why = self.unknown("mapping", of.column());
        let mut equal = vec![any(of, Op::Eq(None), values)];
        match milliseconds(says) {
            Some((from, None)) => {
                let to = from.saturating_add(1_000_000);
                equal.push(during(&of.term, from, to));
            }
            // A `date` holds no part of a millisecond, so the engine cuts the fraction. A
            // `date_nanos` is found by that part alone.
            Some((from, Some(part))) => {
                let times = [from, part].map(|at| Term::constant(Constant::Time(at)));
                equal.push(any(of, Op::Eq(None), times.into()));
            }
            None => {}
        }
        let equal = any_of(equal);
        Predicate::open(&why, equal, words(of, says, phrase))
    }

    /// `KQL("…")` and `QSTR("…")`, whose query reads the fields of the index. The
    /// engine takes them only where nothing has changed those yet.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            function@ == "kql"@ || function@ == "qstr"@,
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, function@, args@, stands) && gives_bare(*old(self), v, function@, args@, stands),
            r is None && args@.len() == 1 ==> !reads_text(old(self).env.open, function@, args@[0]),
    )]
    #[expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )]
    pub(super) fn held(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Option<Val> {
        // The contract names the place the call stands in.
        let _ = stands;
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

/// Whether a text is a day or a month that no module can write a time of, `1600-01-01`:
/// only the index knows whether a date is on it. A year alone is far more often a number.
// unproved(pending #5242)
#[verus_verify(external_body)]
fn is_far(says: &str) -> bool {
    dated(says) && matches!(date(says), Some(Date::Beyond(_)))
}

/// Whether digits stand for more than [`readings`] and [`number`] give: a millisecond of the
/// epoch, or a number that no `long` holds.
// unproved(pending #5242)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == past_readings(says@),
)]
fn is_past_readings(says: &str) -> bool {
    milliseconds(says).is_some() || number(says).is_none() && large(says).is_some()
}

/// The number that digits write which no `long` holds, as the nearest double: what an
/// event has of a `double`, and of an `unsigned_long` above 2^63, where no module has a
/// whole number so large. Two numbers that are one double are found by each other there.
// unproved(pending #5242)
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn large(says: &str) -> Option<Constant> {
    let digits = says.strip_prefix(['-', '+']).unwrap_or(says);
    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let of = says.parse::<f64>().ok().filter(|of| of.is_finite())?;
    Some(Constant::Real(of))
}

/// The millisecond of the epoch that a text is beside a date, whose format takes those too
/// (`strict_date_optional_time||epoch_millis`), and the part of it that a fraction names,
/// both in nanoseconds: 19 digits at most, and 6 behind a point. A number before 1973 is
/// far more often a number, which `Literal::beside` says of Lucene's. One after 2262 is a
/// number too: no module can write a time of it.
// unproved(pending #5242)
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn milliseconds(says: &str) -> Option<(i64, Option<i64>)> {
    let (whole, fraction) = match says.split_once('.') {
        Some((whole, fraction)) => (whole, Some(fraction)),
        None => (says, None),
    };
    let is = |digits: &str, most: usize| {
        digits.len() <= most && digits.bytes().all(|c| c.is_ascii_digit())
    };
    if !is(whole, 19) || !is(fraction.unwrap_or(""), 6) {
        return None;
    }
    let ms = whole
        .parse::<i64>()
        .ok()
        .filter(|ms| *ms >= 100_000_000_000)?;
    let from = ms.checked_mul(1_000_000)?;
    let Some(fraction) = fraction else {
        return Some((from, None));
    };
    let part = format!("{fraction:0<6}").parse::<i64>().ok()?;
    Some((from, Some(from.checked_add(part)?)))
}

/// Whether any value of a field passes a test: false where it has none.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(*q, of.term, op, values@)),
)]
fn any(of: &Val, op: Op, values: Vec<Term>) -> Predicate {
    proof_decl! { let ghost given = values@; }
    let r = Predicate::settle(index_test(of.term.again(), op, values));
    proof! {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies (p matches means::Predicate::Settle(q) && tests(*q, of.term, op, given)) by {}
    }
    r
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

/// Whether a text field holds the words of a query: the words Kibana's KQL asks
/// of a text field (`kuery::words::found`), exactly.
#[verus_verify]
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, of.term, at, v) ==> may_be(w, r, at, only(as_known(worded(w.env, w.module.tokenizers, v, text@, phrase)))),
)]
fn words(of: &Val, text: &str, phrase: bool) -> Predicate {
    let found = kuery::words::found(&of.term, text, phrase);
    proof_decl! { let ghost inner = found; }
    let r = Predicate::settle(found);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, of.term, at, v) implies may_be(w, r, at, only(as_known(worded(w.env, w.module.tokenizers, v, text@, phrase)))) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, only(as_known(worded(w.env, w.module.tokenizers, v, text@, phrase)))) by {
                let q = p->Settle_0;
                assert(says(inner.formal(), *q));
                assert(tells(w, *q, at, worded(w.env, w.module.tokenizers, v, text@, phrase)));
                lemma_settle_exact(w, *q, at, worded(w.env, w.module.tokenizers, v, text@, phrase));
            }
        }
    }
    r
}

/// Whether a text is a network, `10.0.0.0/8`. Both tests of an address by a text give the
/// same answer where it is not one. Beside a column whose type only the mapping says,
/// `agrees_matched` takes that the meaning reads no network that this does not
/// (`agrees_direct`). That rests on std's reading of an address, which has no contract here,
/// so it is a premise and `a_network_is_an_address_and_a_prefix` holds samples of it.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == network_text(says@),
)]
fn is_network(says: &str) -> bool {
    network(says)
}

/// Whether ECS maps a field as text, whose values are read as words.
// unproved(vendor): the fields that ECS has.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == ecs_text(name@),
)]
fn ecs_is_text(name: &str) -> bool {
    matches!(ecs_type(name), Some("text" | "match_only_text"))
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
// unproved(library): std's test of the start of a string.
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

#[cfg(test)]
mod tests {
    use super::{ecs_is_text, is_far, is_network, large, milliseconds, quotes, stands_at};
    use crate::form::Constant;

    /// What `quotes` is taken to say of a string's opening.
    #[test]
    fn a_string_opens_with_one_quote_or_three() {
        assert_eq!(quotes("\"s:foo\""), 1);
        assert_eq!(quotes("\"\"\"s:foo\"\"\""), 3);
        assert_eq!(quotes(""), 1);
    }

    /// What `stands_at` is taken to say of the query's text.
    #[test]
    fn a_string_stands_where_the_query_has_its_text() {
        assert!(stands_at("abc def", 4, "def"));
        assert!(!stands_at("abc def", 4, "dex"));
        assert!(!stands_at("abc def", 5, "def"));
        assert!(!stands_at("abc", 4, "d"));
        // Not at the edge of a character, and past the end: no answer, no panic.
        assert!(!stands_at("é", 1, "x"));
        assert!(!stands_at("abc", usize::MAX, "abc"));
    }

    /// What `ecs_is_text` is taken to say of a name: `text` and `match_only_text`
    /// fields of ECS are read as words, the others are not.
    #[test]
    fn ecs_reads_a_text_field_as_words_and_a_keyword_field_as_one_text() {
        assert!(ecs_is_text("message"));
        assert!(!ecs_is_text("event.action"));
        assert!(!ecs_is_text("process.pid"));
        assert!(!ecs_is_text("no.such.field"));
    }

    #[test]
    fn a_network_is_an_address_and_a_prefix() {
        for yes in [
            "10.0.0.0/8",
            "0.0.0.0/0",
            "10.0.0.1/32",
            "::/0",
            "2001:db8::/128",
            "10.0.0.0/008",
        ] {
            assert!(is_network(yes), "{yes}");
        }
        for no in [
            "10.0.0.1",
            "::1",
            "10.0.0.0/",
            "/8",
            "10.0.0.0/129",
            "010.0.0.0/8",
            "a/8",
            "",
        ] {
            assert!(!is_network(no), "{no}");
        }
    }

    /// The milliseconds of the epoch that Elasticsearch 9.5.6 reads beside a date,
    /// and the texts it does not.
    #[test]
    fn digits_are_a_millisecond_of_the_epoch() {
        let at = 1_700_000_000_000_000_000;
        for (says, part) in [
            ("1700000000000", None),
            ("001700000000000", None),
            ("1700000000000.", Some(at)),
            ("1700000000000.5", Some(at + 500_000)),
            ("1700000000000.000001", Some(at + 1)),
        ] {
            assert_eq!(milliseconds(says), Some((at, part)), "{says}");
        }
        assert_eq!(
            milliseconds("100000000000"),
            Some((100_000_000_000_000_000, None))
        );
        assert_eq!(
            milliseconds("9223372036854"),
            Some((9_223_372_036_854_000_000, None))
        );
        for says in [
            "",
            ".",
            "99999999999",
            "+1700000000000",
            "-1700000000000",
            "1700000000000,5",
            "1700000000000.5.5",
            "1700000000000.1234567",
            "00000001700000000000",
            "1.7e12",
            // Past every time of a module.
            "9223372036854.9",
            "9223372036855",
            "9223372036854775808",
        ] {
            assert_eq!(milliseconds(says), None, "{says}");
        }
    }

    #[test]
    fn digits_past_every_long_are_the_nearest_double() {
        for (says, of) in [
            ("9223372036854775808", 9_223_372_036_854_775_808.0),
            ("+9223372036854775808", 9_223_372_036_854_775_808.0),
            ("-10000000000000000000", -1e19),
        ] {
            assert!(
                matches!(large(says), Some(Constant::Real(x)) if x.to_bits() == f64::to_bits(of)),
                "{says}"
            );
        }
        for says in ["", "-", "1e19", "99999999999999999999.0", "--1", "a"] {
            assert!(large(says).is_none(), "{says}");
        }
        assert!(large(&"9".repeat(400)).is_none());
    }

    #[test]
    fn a_day_past_every_time_is_far_and_a_year_alone_is_not() {
        for says in ["1600-01-01", "2500-01-01", "1600-01-01T10:00:00Z"] {
            assert!(is_far(says), "{says}");
        }
        for says in ["1600", "4625", "2023-11-14", "1600-13-01", "now", "a"] {
            assert!(!is_far(says), "{says}");
        }
    }
}
