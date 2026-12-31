//! The functions of texts, lowered and proved (see [`super::meaning::texts`]).
//!
//! What is proved: a function that reads fields is worth what `meaning` says of
//! its arguments, and what `other`, the box of the call, is worth where
//! `meaning` says nothing. The others are proved over terms that have values.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, first_case, pred, term as evaluated};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_choose;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, ascii_upper, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Case as Cased};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_arguments_give, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, each, open_json, says, says_term};
use crate::placed::{present, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_any_tells, tells, there, true_when, worth};
use crate::words::Case;

use super::given::{Named, is_ticked, listed, named, places};
#[cfg(verus_keep_ghost)]
use super::given::{lemma_argument, lemma_items};
#[cfg(verus_keep_ghost)]
use super::meaning::texts::{cased_of, digest_of, hash_given, java_cased, lower_given};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    all_items, begins_name, concat_given, concat_of, field_path, first_of, get_field_given,
    in_name, no_path, path_from, text_or_empty, texts_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, args_of, argument, field, open_name, other};
#[cfg(verus_keep_ghost)]
use super::seen::{lemma_field_seen, lemma_seen, one_string};
use super::{Columns, Lowerer};
use opentide_mir::spelled::characters;

#[cfg(verus_keep_ghost)]
use first::{lemma_coalesce_worth, lemma_first_string};
#[cfg(verus_keep_ghost)]
use made::{
    lemma_cased_worth, lemma_concat_of, lemma_either, lemma_hash_worth, lemma_joined_worth,
    lemma_only_where,
};

mod first;
mod java;
mod made;

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether each of some values is one string.
pub open spec fn strings(values: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < values.len() ==> one_string(#[trigger] values[i])
}

/// The fields of some names.
pub open spec fn fields_of(q: Asked, names: Seq<String>) -> Seq<Value> {
    names.map_values(|n: String| field(q, n@))
}

/// The texts of some values one after another, nothing for one that is missing.
pub open spec fn run(values: Seq<Value>) -> Text {
    joined(values.map_values(|v: Value| text_or_empty(v)), Seq::empty())
}

} // verus!

/// The first term's value where the test is true, else the other's.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, b: bool, x: Value, y: Value|
            #![trigger true_when(w, test, s, b), worth(w, then, s, x), worth(w, otherwise, s, y)]
            true_when(w, test, s, b) && worth(w, then, s, x) && worth(w, otherwise, s, y) ==> worth(w, r, s, if b { x } else { y }),
        // The branch not taken needs no value.
        forall|w: World, s: Scope, x: Value| #![trigger true_when(w, test, s, true), worth(w, then, s, x)]
            true_when(w, test, s, true) && worth(w, then, s, x) ==> worth(w, r, s, x),
        forall|w: World, s: Scope, y: Value| #![trigger true_when(w, test, s, false), worth(w, otherwise, s, y)]
            true_when(w, test, s, false) && worth(w, otherwise, s, y) ==> worth(w, r, s, y),
)]
pub(super) fn chosen_if(test: Predicate, then: Term, otherwise: Term) -> Term {
    proof_decl! { let ghost (when, so, no) = (test, then, otherwise); }
    let cases = vec![(test, then)];
    proof_decl! { let ghost written = cases@; }
    let r = Term::choose(cases, Some(otherwise));
    proof! {
        assert forall|w: World, s: Scope, b: bool, x: Value, y: Value|
            #![trigger true_when(w, when, s, b), worth(w, so, s, x), worth(w, no, s, y)]
            true_when(w, when, s, b) && worth(w, so, s, x) && worth(w, no, s, y) implies worth(w, r, s, if b { x } else { y }) by {
            assert forall|of: means::Term| #[trigger] says_term(r.formal(), of) implies gives(w, of, s, if b { x } else { y }) by {
                let ps = of->Choose_0;
                let last = of->Choose_1->0;
                assert(written[0] == (when, so));
                assert(says(written[0].0.formal(), ps[0].0));
                assert(says_term(written[0].1.formal(), ps[0].1));
                assert(says_term(no.formal(), *last));
                lemma_either(w, ps, *last, s, b, x, y);
            }
        }
        assert forall|w: World, s: Scope, x: Value| #![trigger true_when(w, when, s, true), worth(w, so, s, x)]
            true_when(w, when, s, true) && worth(w, so, s, x) implies worth(w, r, s, x) by {
            assert forall|of: means::Term| #[trigger] says_term(r.formal(), of) implies gives(w, of, s, x) by {
                let ps = of->Choose_0;
                let last = of->Choose_1->0;
                assert(written[0] == (when, so));
                assert(says(written[0].0.formal(), ps[0].0));
                assert(says_term(written[0].1.formal(), ps[0].1));
                lemma_either(w, ps, *last, s, true, x, x);
            }
        }
        assert forall|w: World, s: Scope, y: Value| #![trigger true_when(w, when, s, false), worth(w, no, s, y)]
            true_when(w, when, s, false) && worth(w, no, s, y) implies worth(w, r, s, y) by {
            assert forall|of: means::Term| #[trigger] says_term(r.formal(), of) implies gives(w, of, s, y) by {
                let ps = of->Choose_0;
                let last = of->Choose_1->0;
                assert(written[0] == (when, so));
                assert(says(written[0].0.formal(), ps[0].0));
                assert(says_term(no.formal(), *last));
                lemma_either(w, ps, *last, s, false, y, y);
            }
        }
    }
    r
}

/// The `coalesce` of some terms: the first value that is there and, where
/// `skip`, is not empty.
#[verus_spec(r =>
    requires
        terms@.len() > 0,
    ensures
        forall|w: World, s: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms@, s, values) && strings(values) ==>
            worth(w, r, s, first_of(values, skip)) && one_string(first_of(values, skip)),
)]
pub(super) fn coalesced(terms: Vec<Term>, skip: bool) -> Term {
    proof_decl! { let ghost given = terms@; }
    let first = Term::call("coalesce", terms);
    proof_decl! { let ghost before = first.formal(); }
    let r = if skip {
        first.with("empty", true)
    } else {
        first
    };
    proof! {
        assert forall|w: World, s: Scope, values: Seq<Value>| #[trigger] all_worth(w, given, s, values) && strings(values) implies
            worth(w, r, s, first_of(values, skip)) && one_string(first_of(values, skip)) by {
            lemma_first_string(values, skip);
            lemma_coalesce_worth(before, r, given, skip, w, s, values);
        }
    }
    r
}

/// Whether a character may begin an identifier of a path.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == begins_name(c))]
fn begins(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_' || c == '@' || c == '#'
}

/// Whether a character may follow in an identifier of a path.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == in_name(c))]
fn follows(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_'
}

/// Whether a text is a field's path: identifiers joined by `.` and indices in
/// brackets, as `in.others[1].d` (`field_path` of the meaning).
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == field_path(text@))]
fn is_path(text: &str) -> bool {
    let letters = characters(text);
    let mut i = 0;
    // What has just been read: 0 a `.` or nothing, 1 a character of an identifier, 2 a `[`, 3 a
    // digit of an index, 4 a `]`; 5 is no state, the end of the path.
    let mut state: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == text@,
            state <= 4,
            path_from(text@, 0, 0) == path_from(text@, i as nat, state as nat),
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        let c = letters[i];
        let next: usize = if state == 0 {
            if begins(c) { 1 } else { 5 }
        } else if state == 1 && follows(c) {
            1
        } else if (state == 1 || state == 4) && c == '.' {
            0
        } else if (state == 1 || state == 4) && c == '[' {
            2
        } else if (state == 2 || state == 3) && ('0' <= c && c <= '9') {
            3
        } else if state == 3 && c == ']' {
            4
        } else {
            5
        };
        proof! { reveal_with_fuel(path_from, 2); }
        if next == 5 {
            proof! { reveal(field_path); }
            return false;
        }
        state = next;
        i += 1;
    }
    proof! { reveal(field_path); reveal_with_fuel(path_from, 2); }
    state == 1 || state == 4
}

/// Whether an argument is a quoted text that is no field's path, as `"/"`.
#[verus_spec(r => ensures r == no_path(*arg))]
fn is_no_path(arg: &Arg) -> bool {
    match &arg.is {
        Given::Expr(expr) => match &expr.is {
            Kind::Text(text) => !is_path(text),
            _ => false,
        },
        _ => false,
    }
}

/// Whether an item of the `field` parameter is such a text.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < all_items(args_of(*call), "field"@).len() && no_path(#[trigger] all_items(args_of(*call), "field"@)[i]),
)]
fn has_no_path(call: &Call) -> bool {
    let items = call.every("field");
    proof! { lemma_items(call.args@, "field"@); }
    proof_decl! { let ghost of = all_items(args_of(*call), "field"@); }
    proof! {
        assert(items@.map_values(|a: &Arg| *a) == of);
        assert(items@.len() == of.len());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of == all_items(args_of(*call), "field"@),
            i <= items@.len(),
            items@.map_values(|a: &Arg| *a) == of,
            items@.len() == of.len(),
            forall|j: int| 0 <= j < i ==> !no_path(#[trigger] of[j]),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! { assert(of[i as int] == *items@[i as int]); }
        let hit = is_no_path(items[i]);
        if hit {
            proof! {
                assert(no_path(of[i as int]));
                assert(all_items(args_of(*call), "field"@)[i as int] == of[i as int]);
            }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Lowerer<'_> {
    /// The columns of some names, each read where `places` has it.
    #[verus_spec(r =>
        ensures
            r@.len() == names@.len(),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                all_worth(w, r@, s, fields_of(q, names@)) && strings(fields_of(q, names@)),
    )]
    fn reads(
        &self,
        names: &[String],
        places: &[ByteSpan],
        cols: &Columns,
        at: ByteSpan,
    ) -> Vec<Term> {
        let mut terms: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                terms@.len() == i,
                forall|q: Asked, w: World, s: Scope, j: int| #![trigger self.place(*cols).sees(q, w, s), terms@[j]]
                    self.place(*cols).sees(q, w, s) && 0 <= j < i ==> worth(w, terms@[j], s, field(q, names@[j]@)),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            proof_decl! { let ghost before = terms@; }
            let place = if i < places.len() { places[i] } else { at };
            let read = self.read(&names[i], cols, place).0;
            terms.push(read);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, j: int| #![trigger self.place(*cols).sees(q, w, s), terms@[j]]
                    self.place(*cols).sees(q, w, s) && 0 <= j < i + 1 implies worth(w, terms@[j], s, field(q, names@[j]@)) by {
                    if j < i {
                        assert(terms@[j] == before[j]);
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                all_worth(w, terms@, s, fields_of(q, names@)) && strings(fields_of(q, names@)) by {
                assert forall|j: int| 0 <= j < terms@.len() implies worth(w, #[trigger] terms@[j], s, fields_of(q, names@)[j]) by {}
                assert forall|j: int| 0 <= j < names@.len() implies one_string(#[trigger] fields_of(q, names@)[j]) by {
                    lemma_field_seen(self.place(*cols), q, w, s, names@[j]@);
                }
            }
        }
        terms
    }

    /// What was built from the defaults of parameters holds while the vendor does
    /// not say `*` for them; else the call is its box.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, built, s, v)]
                self.place(*cols).sees(q, w, s) && !(hedged && other(q, "parameter_default"@)) && worth(w, built, s, v) ==> worth(w, r, s, v),
            forall|q: Asked, w: World, s: Scope, u: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, u)]
                self.place(*cols).sees(q, w, s) && hedged && other(q, "parameter_default"@) && worth(w, boxed, s, u) ==> worth(w, r, s, u),
    )]
    pub(super) fn hedged(
        &self,
        built: Term,
        hedged: bool,
        boxed: Term,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        if hedged {
            self.either_term("parameter_default", built, boxed, cols, at)
        } else {
            built
        }
    }

    /// A text in upper case or in lower case, with the mapping left open.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, read, s, v), cased_of(q, up, v)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) ==> worth(w, r, s, cased_of(q, up, v)),
    )]
    fn cased_term(&self, read: Term, up: bool) -> Term {
        let why = self.unknown("unicode_case");
        let case = Choice::open(&why, Case::Simple, Case::Ascii);
        let args = vec![read];
        proof_decl! { let ghost given = args@; }
        let first = Term::call(if up { "upper" } else { "lower" }, args);
        proof_decl! { let ghost before = first.formal(); }
        let r = first.with("case", case);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, read, s, v), cased_of(q, up, v)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) implies worth(w, r, s, cased_of(q, up, v)) by {
                lemma_cased_worth(before, r, why, up, given, w, s, v, q);
            }
        }
        r
    }

    /// `lower()` and `upper()` of a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match lower_given(q, up, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked| #[trigger] lower_given(q, up, args_of(*call)) matches Some(v) ==> v is Str || v is Missing,
    )]
    pub(super) fn lower(&self, call: &Call, up: bool, cols: &Columns, boxed: Term) -> Term {
        proof! {
            lemma_argument(call.args@, "locale"@);
            lemma_argument(call.args@, "type"@);
        }
        if call.get("locale").is_some() || call.get("type").is_some() {
            return boxed;
        }
        let (name, hedged) = match named(call, "field") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost tested = read; }
        // A text that Java cases otherwise is the vendor's.
        let java = self.cased_otherwise(&read, up, call.at);
        let missed = boxed.again();
        let made = self.cased_term(read, up);
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost (when, so, no) = (java, missed, made); }
        let made = chosen_if(java, missed, made);
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost (built, other_box) = (made, boxed); }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match lower_given(q, up, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let f = field(q, name@);
                    let v = cased_of(q, up, f);
                    assert(worth(w, tested, s, f));
                    assert(worth(w, no, s, v));
                    assert(worth(w, so, s, v0));
                    assert(true_when(w, when, s, as_text(f) matches Some(t) && !java_cased(up, t)));
                    assert(worth(w, built, s, if (as_text(f) matches Some(t) && !java_cased(up, t)) { v0 } else { v }));
                }
            }
        }
        r
    }

    /// `getField()`: the column that a quoted text names.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match get_field_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                (get_field_given(q, args_of(*call)) matches Some(v) ==> one_string(v)),
    )]
    pub(super) fn get_field(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        proof! { lemma_argument(call.args@, "source"@); }
        let written = match call.get("source") {
            Some(source) => match &source.is {
                Given::Expr(expr) => match &expr.is {
                    Kind::Text(name) => Some(name),
                    _ => None,
                },
                _ => None,
            },
            None => None,
        };
        let Some(name) = written else {
            return boxed;
        };
        // The page says nothing of backticks: a name in them is the vendor's.
        if is_ticked(name) {
            return boxed;
        }
        let r = self.read(name, cols, call.at).0;
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                (get_field_given(q, args_of(*call)) matches Some(v) ==> one_string(v)) by {
                lemma_field_seen(self.place(*cols), q, w, s, name@);
            }
        }
        r
    }

    /// The fields one after another, nothing for one that is missing.
    #[verus_spec(r =>
        requires
            names@.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, Value::Str(run(fields_of(q, names@)))),
    )]
    fn in_a_row(
        &self,
        names: &[String],
        places: &[ByteSpan],
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let terms = self.reads(names, places, cols, at);
        proof_decl! { let ghost given = terms@; }
        let first = Term::call("concat", terms);
        proof_decl! { let ghost before = first.formal(); }
        let r = first.with("missing", "");
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, Value::Str(run(fields_of(q, names@)))) by {
                lemma_joined_worth(before, r, given, w, s, fields_of(q, names@));
            }
        }
        r
    }

    /// `crypto:md5()`, `crypto:sha1()` and `crypto:sha256()` of fields.
    #[verus_spec(r =>
        requires
            call.name@ == "crypto:md5"@ || call.name@ == "crypto:sha1"@ || call.name@ == "crypto:sha256"@,
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match hash_given(q, call.name@, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked| #[trigger] hash_given(q, call.name@, args_of(*call)) matches Some(v) ==> v is Str,
    )]
    pub(super) fn digest(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        proof! { letters!["crypto:md5" "crypto:sha1" "crypto:sha256"]; }
        let algorithm = if call.name.as_str() == "crypto:md5" {
            "md5"
        } else if call.name.as_str() == "crypto:sha1" {
            "sha1"
        } else {
            "sha256"
        };
        proof_decl! {
            let ghost of = if call.name@ == "crypto:md5"@ {
                Algorithm::Md5
            } else if call.name@ == "crypto:sha1"@ {
                Algorithm::Sha1
            } else {
                Algorithm::Sha256
            };
        }
        let Some((names, hedged)) = listed(call, "field") else {
            return boxed;
        };
        let row = self.in_a_row(&names, &places(call, "field"), cols, call.at);
        let args = vec![row];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("hash", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("algorithm", algorithm);
        proof_decl! { let ghost hashed = made; }
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost digested = made; }
        // The digest of one field that is missing is the vendor's: the pages say what a
        // missing field is only "when providing more than one field".
        proof_decl! { let ghost other_box = boxed; }
        let made = if names.len() == 1 {
            let at_places = places(call, "field");
            let place = if at_places.is_empty() {
                call.at
            } else {
                at_places[0]
            };
            self.one_missing(&names[0], place, cols, made, &boxed, call.at)
        } else {
            made
        };
        proof_decl! { let ghost built = made; }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match hash_given(q, call.name@, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    let text = run(fields_of(q, names@));
                    let v = Value::Str(hash(of, text));
                    lemma_hash_worth(before, hashed, given, algorithm@, of, w, s, text);
                    assert(worth(w, digested, s, v));
                    assert(names@.map_values(|n: String| field(q, n@)) == fields_of(q, names@));
                    if names@.len() == 1 {
                        assert(fields_of(q, names@)[0] == field(q, names@[0]@));
                    }
                    assert(hash_given(q, call.name@, args_of(*call)) == if names@.len() == 1 && !there(fields_of(q, names@)[0]) { None } else { Some(v) });
                }
            }
        }
        r
    }

    /// The digest, or the vendor's value where the one field is missing.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, digest, s, v), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, digest, s, v) && worth(w, *boxed, s, v0) ==> worth(w, r, s,
                    if there(field(q, name@)) { v } else { v0 }),
    )]
    fn one_missing(
        &self,
        name: &str,
        place: ByteSpan,
        cols: &Columns,
        digest: Term,
        boxed: &Term,
        at: ByteSpan,
    ) -> Term {
        let read = self.read(name, cols, place).0;
        proof_decl! { let ghost tested = read; }
        let test = present(&self.s, read, at);
        let missed = boxed.again();
        proof_decl! { let ghost (when, so, no) = (test, digest, missed); }
        let chosen = chosen_if(test, digest, missed);
        let r = term(&self.s, chosen, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, so, s, v), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, so, s, v) && worth(w, *boxed, s, v0) implies worth(w, r, s,
                    if there(field(q, name@)) { v } else { v0 }) by {
                assert(worth(w, tested, s, field(q, name@)));
                assert(true_when(w, when, s, there(field(q, name@))));
                assert(worth(w, no, s, v0));
            }
        }
        r
    }

    /// `concat()`: the fields one after another, and no value where all are
    /// missing.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match concat_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked| #[trigger] concat_given(q, args_of(*call)) matches Some(v) ==> v is Str || v is Missing,
    )]
    pub(super) fn concatenated(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        // `concat([dirname,"/",filename])` "will raise an error": a quoted item that is no
        // field's path is the vendor's.
        if has_no_path(call) {
            return boxed;
        }
        let Some((names, hedged)) = listed(call, "field") else {
            return boxed;
        };
        let made = self.where_one_is(&names, &places(call, "field"), cols, call.at);
        proof_decl! { let ghost (built, other_box) = (made, boxed); }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match concat_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    let v = concat_of(fields_of(q, names@));
                    assert(worth(w, built, s, v));
                    assert(names@.map_values(|n: String| field(q, n@)) == fields_of(q, names@));
                    assert(concat_given(q, args_of(*call)) == Some(v));
                }
            }
        }
        r
    }

    /// The fields in a row where one of them is there.
    #[verus_spec(r =>
        requires
            names@.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, concat_of(fields_of(q, names@))),
    )]
    fn where_one_is(
        &self,
        names: &[String],
        places: &[ByteSpan],
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let terms = self.reads(names, places, cols, at);
        proof_decl! { let ghost given = terms@; }
        let mut there_are: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= terms@.len(),
                terms@ == given,
                there_are@.len() == i,
                forall|w: World, s: Scope, v: Value, j: int| #![trigger worth(w, given[j], s, v), there_are@[j]]
                    0 <= j < i && worth(w, given[j], s, v) ==> true_when(w, there_are@[j], s, there(v)),
            decreases terms@.len() - i,
        ))]
        while i < terms.len() {
            proof_decl! { let ghost before = there_are@; }
            let again = terms[i].again();
            proof_decl! { let ghost copied = again; }
            let one_is = present(&self.s, again, at);
            there_are.push(one_is);
            proof! {
                assert forall|w: World, s: Scope, v: Value, j: int| #![trigger worth(w, given[j], s, v), there_are@[j]]
                    0 <= j < i + 1 && worth(w, given[j], s, v) implies true_when(w, there_are@[j], s, there(v)) by {
                    if j < i {
                        assert(there_are@[j] == before[j]);
                    } else {
                        assert(copied.formal() == given[j].formal());
                        assert(worth(w, copied, s, v));
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost each_one = there_are@; }
        let any = Predicate::some_of(there_are);
        proof_decl! { let ghost any_one = any; }
        let some = put(&self.s, any, at);
        let row = self.in_a_row(names, places, cols, at);
        proof_decl! { let ghost placed = row; }
        let row = term(&self.s, row, at);
        proof_decl! { let ghost (when, all) = (some, row); }
        let cases = vec![(some, row)];
        proof_decl! { let ghost written = cases@; }
        let made = Term::choose(cases, None);
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, concat_of(fields_of(q, names@))) by {
                let values = fields_of(q, names@);
                lemma_concat_of(values);
                let hold = Seq::new(values.len(), |j: int| there(values[j]));
                let so = exists|j: int| 0 <= j < hold.len() && hold[j];
                assert(so == !(texts_of(values).len() == 0)) by {
                    assert forall|j: int| 0 <= j < values.len() implies #[trigger] there(values[j]) == !(values[j] is Missing) by {
                        assert(one_string(values[j]));
                    }
                    if so {
                        let j = choose|j: int| 0 <= j < hold.len() && hold[j];
                        assert(!(values[j] is Missing));
                    }
                    if texts_of(values).len() != 0 {
                        let j = choose|j: int| 0 <= j < values.len() && !((#[trigger] values[j]) is Missing);
                        assert(hold[j]);
                    }
                }
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, concat_of(values)) by {
                    assert(says_term(made.formal(), x));
                    let ps = x->Choose_0;
                    assert(written[0] == (when, all));
                    assert(says(written[0].0.formal(), ps[0].0));
                    assert(says_term(written[0].1.formal(), ps[0].1));
                    assert(says(any_one.formal(), ps[0].0));
                    let parts = ps[0].0->Any_0;
                    assert forall|j: int| 0 <= j < parts.len() implies tells(w, #[trigger] parts[j], s, hold[j]) by {
                        assert(worth(w, given[j], s, values[j]));
                        assert(true_when(w, each_one[j], s, there(values[j])));
                        assert(says(each_one[j].formal(), parts[j]));
                    }
                    lemma_any_tells(w, parts, s, hold);
                    assert(worth(w, placed, s, Value::Str(run(values))));
                    assert(worth(w, all, s, Value::Str(run(values))));
                    lemma_only_where(w, ps, s, so, Value::Str(run(values)));
                }
            }
        }
        r
    }
}
