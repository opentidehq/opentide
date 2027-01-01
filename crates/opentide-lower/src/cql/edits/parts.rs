//! `splitString()` with an `index`: one part of a text between the occurrences of another.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, get, group_text, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{fraction, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth};
use crate::form::{Constant, Op, Term};
use crate::placed::{both, plain_term, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, true_when, worth};

#[cfg(verus_keep_ghost)]
use super::super::compared::{meant, text_is};
use super::super::given::Named;
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::written_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{
    field_value, part_at, plain_text, split_of, split_string_given, written_int,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, field, other};
#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_field_seen, one_string};
use super::super::steps::given;
use super::super::texts::chosen_if;
use super::super::times::field_or;
use super::super::values::leaves::{Written, place_of};
use super::super::values::plain_pattern;
use super::super::{Columns, Lowerer};

verus! {

/// The parts of a value's text, nothing for a missing one.
pub(in crate::cql) open spec fn parts_of(v: Value, by: Text) -> Value {
    match as_text(v) {
        None => Value::Missing,
        Some(s) => Value::List(split(s, by).map_values(|part: Text| Value::Str(part))),
    }
}

/// The part of a value's text at an index, nothing for a missing one.
pub(in crate::cql) open spec fn part_of(v: Value, by: Text, index: int) -> Value {
    match as_text(v) {
        None => Value::Missing,
        Some(s) => part_at(split(s, by), index),
    }
}

/// There is always a part.
proof fn lemma_a_part(s: Text, by: Text)
    ensures
        split(s, by).len() > 0,
{
}

/// `split` of a string by a text.
pub(in crate::cql) proof fn lemma_split_out(e: Env, v: Value, by: Text)
    requires
        one_string(v),
    ensures
        comes_out(e, means::Function::Split, seq![v, Value::Str(by)], parts_of(v, by)),
{
    let args = seq![v, Value::Str(by)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Split, args, false, inner) == Ok::<Value, Stop>(
            parts_of(v, by),
        ) by {
        reveal(call);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        if v is Missing {
            assert(own[0] is Missing);
            assert(some_missing(own));
        } else {
            assert(!some_missing(own));
            assert(!some_list(own, 0));
            reveal(function);
            assert(group_text(as_text(args[0])) == as_text(v)->0);
            assert(group_text(as_text(args[1])) == by);
            assert(split(as_text(v)->0, by).map_values(|s: Text| Value::Str(s)) =~= split(
                as_text(v)->0,
                by,
            ).map_values(|part: Text| Value::Str(part)));
        }
    }
}

/// `get` of two values.
#[verifier::spinoff_prover]
proof fn lemma_get(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Get, args, inner) == Ok::<Value, Stop>(get(args[0], args[1])),
{
    reveal(function);
}

/// `get` of a list by a whole number.
proof fn lemma_picked(parts: Seq<Text>, index: int)
    requires
        fits(index),
    ensures
        get(Value::List(parts.map_values(|part: Text| Value::Str(part))), Value::Int(index))
            == part_at(parts, index),
{
    let all = Value::List(parts.map_values(|part: Text| Value::Str(part)));
    assert(whole(Value::Int(index)) == Some(index)) by {
        assert(fraction(Value::Int(index)) == (index, 1int));
    }
    assert(listed(all).len() == parts.len());
}

/// `get` of the parts by a whole number.
proof fn lemma_get_out(e: Env, v: Value, by: Text, index: int)
    requires
        one_string(v),
        fits(index),
    ensures
        comes_out(
            e,
            means::Function::Get,
            seq![parts_of(v, by), Value::Int(index)],
            part_of(v, by, index),
        ),
{
    let args = seq![parts_of(v, by), Value::Int(index)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(
            part_of(v, by, index),
        ) by {
        if as_text(v) is None {
            reveal(call);
            assert(args[0] is Missing);
        } else {
            lemma_get(e, args, inner);
            lemma_picked(split(as_text(v)->0, by), index);
            reveal(call);
            assert(!(args[0] is Missing) && !(args[1] is Missing));
        }
    }
}

/// The text and the index that a call cuts by, where it writes both.
#[verifier::opaque]
spec fn cut_by(args: Seq<(Text, Arg)>) -> Option<(Text, int)> {
    match (written_int(written_of(args, "index"@)), written_of(args, "by"@)) {
        (Some(index), Some(by)) => match plain_text(by) {
            Some(by) => Some((by, index)),
            None => None,
        },
        _ => None,
    }
}

/// What such a call gives of a value.
#[verifier::opaque]
spec fn cut_of(v: Value, by: Text, index: int) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(t) => split_of(split(t, by), Some(index)),
    }
}

/// The meaning of `splitString()`, in these words.
#[verifier::opaque]
pub(in crate::cql) closed spec fn part_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (cut_by(args), field_value(q, args, "field"@, "@rawstring"@)) {
        (Some((by, index)), Some(v)) => cut_of(v, by, index),
        _ => None,
    }
}

/// It is the meaning.
pub(in crate::cql) proof fn lemma_part_given(q: Asked, args: Seq<(Text, Arg)>)
    ensures
        part_given(q, args) == split_string_given(q, args),
{
    reveal(part_given);
    reveal(cut_by);
    reveal(cut_of);
}

} // verus!

/// The text and the index that a call cuts by.
#[verus_spec(r =>
    ensures
        r matches Some((by, index)) ==> cut_by(args_of(*call)) == Some((by@, index as int)),
        r is None ==> cut_by(args_of(*call)) is None,
)]
fn cuts_by(call: &Call) -> Option<(String, i64)> {
    proof! { reveal(cut_by); }
    let Written::Number(index) = place_of(call, "index") else {
        return None;
    };
    let outcome = given(call, "by");
    proof! {
        if outcome is None {
            assert(written_of(args_of(*call), "by"@) is None);
        }
    }
    let outcome = outcome?.literal();
    proof! {
        if outcome is None {
            assert(written_of(args_of(*call), "by"@) is None);
        }
    }
    let outcome = plain_pattern(outcome?.as_str());
    proof! {
        if outcome is None {
            assert(cut_by(args_of(*call)) is None);
        }
    }
    let by = outcome?;
    Some((by, index))
}

#[verus_verify]
impl Lowerer<'_> {
    /// The part of a value's text at an index.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) ==> worth(w, r, s, part_of(v, by@, index as int)),
    )]
    pub(in crate::cql) fn one_part(&self, read: &Term, by: &str, index: i64, at: ByteSpan) -> Term {
        let copy = read.again();
        let by_text = Term::text(by);
        proof_decl! { let ghost written = by_text; }
        let by_term = plain_term(&self.s, by_text, at);
        proof_decl! { let ghost first = seq![copy, by_term]; }
        proof! { reveal_strlit("split"); reveal_strlit("get"); reveal_strlit("join"); reveal_strlit("size"); reveal_strlit("list"); }
        let parts = plain_call("split", vec![copy, by_term]);
        proof_decl! { let ghost cut = parts; }
        let parts = term(&self.s, parts, at);
        let number = Term::constant(Constant::Int(index));
        proof_decl! { let ghost bare_number = number; }
        let number = term(&self.s, number, at);
        proof_decl! { let ghost second = seq![parts, number]; }
        let picked = plain_call("get", vec![parts, number]);
        proof_decl! { let ghost made = picked; }
        let r = term(&self.s, picked, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) implies worth(w, r, s, part_of(v, by@, index as int)) by {
                let values = seq![v, Value::Str(by@)];
                assert(worth(w, first[0], s, v));
                lemma_text_worth(w, written, s, by@);
                assert(worth(w, first[1], s, Value::Str(by@)));
                assert forall|i: int| 0 <= i < first.len() implies worth(w, #[trigger] first[i], s, values[i]) by {}
                lemma_split_out(w.env, v, by@);
                lemma_call_worth(w, cut, means::Function::Split, first, s, values, parts_of(v, by@));
                lemma_constant_worth(w, Constant::Int(index), bare_number, s);
                let values = seq![parts_of(v, by@), Value::Int(index as int)];
                assert(worth(w, second[0], s, parts_of(v, by@)));
                assert(worth(w, second[1], s, Value::Int(index as int)));
                assert forall|i: int| 0 <= i < second.len() implies worth(w, #[trigger] second[i], s, values[i]) by {}
                lemma_get_out(w.env, v, by@, index as int);
                lemma_call_worth(w, made, means::Function::Get, second, s, values, part_of(v, by@, index as int));
            }
        }
        r
    }

    /// The same where no part at an end of the text is empty; the page does not say
    /// whether such a part stays, so there the call is the vendor's.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, boxed, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match cut_of(v, by@, index as int) { Some(x) => x, None => v0 }),
    )]
    fn kept_part(&self, read: &Term, by: &str, index: i64, boxed: Term, at: ByteSpan) -> Term {
        let first = self.one_part(read, by, 0, at);
        let last = self.one_part(read, by, -1, at);
        proof_decl! { let ghost (a, b) = (first, last); }
        let op = Op::Eq(None);
        let first = self.against_text(first, op, "", true, at);
        let op = Op::Eq(None);
        let last = self.against_text(last, op, "", true, at);
        proof_decl! { let ghost (x, y) = (first, last); }
        let filled = both(&self.s, first, last, at);
        let part = self.one_part(read, by, index, at);
        proof_decl! { let ghost (when, so, no) = (filled, part, boxed); }
        let r = chosen_if(filled, part, boxed);
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert(meant(op) == means::Op::Eq);
            reveal(cut_of);
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, no, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, no, s, v0) implies worth(w, r, s,
                    match cut_of(v, by@, index as int) { Some(x) => x, None => v0 }) by {
                let (p, l) = (part_of(v, by@, 0), part_of(v, by@, -1));
                assert(worth(w, a, s, p) && worth(w, b, s, l));
                assert(true_when(w, x, s, !text_is(p, means::Op::Eq, ""@)));
                assert(true_when(w, y, s, !text_is(l, means::Op::Eq, ""@)));
                assert(true_when(w, when, s, !text_is(p, means::Op::Eq, ""@) && !text_is(l, means::Op::Eq, ""@)));
                assert(worth(w, so, s, part_of(v, by@, index as int)));
                if let Some(t) = as_text(v) {
                    let parts = split(t, by@);
                    lemma_a_part(t, by@);
                    assert(p == Value::Str(parts.first()) && l == Value::Str(parts.last()));
                    assert(parts.first().len() == 0 ==> parts.first() =~= ""@);
                    assert(parts.last().len() == 0 ==> parts.last() =~= ""@);
                }
            }
        }
        r
    }

    /// The part of the field of a name.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, *boxed, s, v0) ==> worth(w, r, s,
                    match cut_of(field(q, name@), by@, index as int) { Some(v) => v, None => v0 }),
    )]
    fn part_of_field(
        &self,
        call: &Call,
        name: &str,
        by: &str,
        index: i64,
        cols: &Columns,
        boxed: &Term,
    ) -> Term {
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(name, cols, written).0;
        let copy = boxed.again();
        proof_decl! { let ghost (tested, second_box) = (read, copy); }
        let r = self.kept_part(&read, by, index, copy, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, *boxed, s, v0) implies worth(w, r, s,
                    match cut_of(field(q, name@), by@, index as int) { Some(v) => v, None => v0 }) by {
                lemma_field_seen(self.place(*cols), q, w, s, name@);
                assert(worth(w, tested, s, field(q, name@)));
                assert(worth(w, second_box, s, v0));
            }
        }
        r
    }

    /// `splitString()` with an `index`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match part_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(in crate::cql) fn split_part(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        proof! { reveal(part_given); }
        let Some((by, index)) = cuts_by(call) else {
            return boxed;
        };
        let (name, hedged) = match field_or(call, "field", "@rawstring") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let built = self.part_of_field(call, name.as_str(), by.as_str(), index, cols, &boxed);
        proof_decl! { let ghost (part, other_box) = (built, boxed); }
        let r = self.hedged(built, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match part_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    let v = match cut_of(field(q, name@), by@, index as int) { Some(v) => v, None => v0 };
                    assert(worth(w, part, s, v));
                }
            }
        }
        r
    }
}
