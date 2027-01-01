//! `concatArray()` (functions-concatarray): the elements of an array from "from" to "to",
//! "up to the first gap", with a separator between them and a prefix and a suffix around
//! them. "If the first index is missing, no field is added to the event."
//!
//! What is proved: it is worth what `concat_array_given` says of the call, and the vendor's
//! answer where that says nothing.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, slice};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, first_case, term as evaluated};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_choose;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, per_text, together};
use crate::called::{concat, join, plain_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::placed::{present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_text_worth, tells, there, true_when, worth};

use super::super::elements::ELEMENTS;
#[cfg(verus_keep_ghost)]
use super::super::elements::{fields_between, gap, holds_elements, lemma_gap};
#[cfg(verus_keep_ghost)]
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{has_value, vendors_worth};
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::written_or;
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{
    concat_array_given, concat_array_of, last_index, run_from, text_or_empty, written_int,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, argument, field, field_of, list_column, other};
#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_field_seen, one_string};
use super::super::steps::given;
#[cfg(verus_keep_ghost)]
use super::super::texts::strings;
use super::super::values::leaves::{Written, place_of};
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::gap::{first, lemma_first_of_list, lemma_part_of_column, lemma_part_of_fields};

verus! {

/// The last index that a run is read to.
spec fn read_to(q: Asked, array: Text, to: Option<int>) -> int {
    match to {
        Some(t) => t,
        None => last_index(q, array),
    }
}

/// What a module holds of a run of elements: the list of them, and nothing where no number
/// of its counts them.
spec fn held(q: Asked, array: Text, from: int, to: Option<int>, v: Value) -> bool {
    let run = run_from(q, array, from, read_to(q, array, to));
    if fits(run.len() as int) {
        &&& v == Value::List(run)
        &&& strings(run)
        &&& forall|i: int| 0 <= i < run.len() ==> !(#[trigger] run[i] is Missing)
    } else {
        v is Missing
    }
}

/// Values that each have a text are joined as their texts are.
proof fn lemma_each_a_text(values: Seq<Value>)
    requires
        strings(values),
        forall|i: int| 0 <= i < values.len() ==> !(#[trigger] values[i] is Missing),
    ensures
        all_texts(values) == Some(values.map_values(|v: Value| text_or_empty(v))),
    decreases values.len(),
{
    let texts = values.map_values(|v: Value| text_or_empty(v));
    if values.len() == 0 {
        assert(texts =~= Seq::empty());
    } else {
        let rest = values.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies one_string(#[trigger] rest[i]) && !(
        rest[i] is Missing) by {
            assert(rest[i] == values[i]);
        }
        lemma_each_a_text(rest);
        let last = values.last();
        assert(one_string(values[values.len() - 1]));
        assert(as_text(last) is Some) by {
            reveal_with_fuel(opentide_semantics::value::one, 1);
        }
        assert(rest.map_values(|v: Value| text_or_empty(v)).push(as_text(last)->0) =~= texts);
    }
}

/// The text that the run is, with what stands around it.
spec fn wrapped(values: Seq<Value>, prefix: Text, separator: Text, suffix: Text) -> Value {
    Value::Str(prefix + joined(values.map_values(|v: Value| text_or_empty(v)), separator) + suffix)
}

/// Three texts with nothing between them stand one after the other.
proof fn lemma_around(a: Text, b: Text, c: Text)
    ensures
        together(seq![Value::Str(a), Value::Str(b), Value::Str(c)], Seq::empty()) == Value::Str(
            a + b + c,
        ),
{
    let values = seq![Value::Str(a), Value::Str(b), Value::Str(c)];
    let none = Seq::<char>::empty();
    assert forall|i: int| 0 <= i < values.len() implies one_string(#[trigger] values[i]) && !(
    values[i] is Missing) by {}
    lemma_each_a_text(values);
    let texts = values.map_values(|v: Value| text_or_empty(v));
    reveal_with_fuel(opentide_semantics::value::one, 1);
    assert(texts =~= seq![a, b, c]);
    assert(joined(seq![a, b, c], none) =~= a + b + c) by {
        reveal_with_fuel(joined, 4);
        assert(seq![a, b, c].drop_last() =~= seq![a, b]);
        assert(seq![a, b].drop_last() =~= seq![a]);
    }
}

/// What the meaning says of the call, in the words of its arguments.
spec fn says_of(
    q: Asked,
    array: Text,
    from: int,
    to: Option<int>,
    prefix: Text,
    separator: Text,
    suffix: Text,
) -> Value {
    concat_array_of(run_from(q, array, from, read_to(q, array, to)), prefix, separator, suffix)
}

} // verus!

/// A text that a parameter writes, nothing when it is left out.
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> written_or(args_of(*call), name@, Seq::empty()) == Some(text@),
        r is None ==> written_or(args_of(*call), name@, Seq::empty()) is None,
)]
fn written_text(call: &Call, name: &str) -> Option<String> {
    match given(call, name) {
        None => Some(String::new()),
        Some(arg) => arg.literal(),
    }
}

/// Whether a name ends as an array's is written: no base name.
#[verus_spec(r => ensures r == (name@.len() > 0 && name@.last() == ']'))]
fn ends_as_an_array(name: &str) -> bool {
    let letters = characters(name);
    let many = letters.len();
    many > 0 && letters[many - 1] == ']'
}

/// The one case of a `choose` where its test holds, else nothing.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, b: bool, x: Value|
            #![trigger true_when(w, test, s, b), worth(w, then, s, x)]
            true_when(w, test, s, b) && worth(w, then, s, x) ==> worth(w, r, s, if b { x } else { Value::Missing }),
)]
fn only_where(test: Predicate, then: Term) -> Term {
    proof_decl! { let ghost (when, so) = (test, then); }
    let cases = vec![(test, then)];
    proof_decl! { let ghost written = cases@; }
    let r = Term::choose(cases, None);
    proof! {
        assert forall|w: World, s: Scope, b: bool, x: Value|
            #![trigger true_when(w, when, s, b), worth(w, so, s, x)]
            true_when(w, when, s, b) && worth(w, so, s, x) implies worth(w, r, s, if b { x } else { Value::Missing }) by {
            let out = if b { x } else { Value::Missing };
            assert forall|of: means::Term| #[trigger] says_term(r.formal(), of) implies gives(w, of, s, out) by {
                let ps = of->Choose_0;
                assert(written[0] == (when, so));
                assert(says(written[0].0.formal(), ps[0].0));
                assert(says_term(written[0].1.formal(), ps[0].1));
                reveal(tells);
                reveal(gives);
                assert forall|here: Scope| #[trigger] alike(here, s) implies (evaluated(w, of, here) matches Ok(got) && got == out) by {
                    lemma_choose(w, ps, None, here);
                    assert(alike(here.part(0), s));
                    reveal_with_fuel(first_case, 3);
                }
            }
        }
    }
    r
}

#[verus_verify]
impl Lowerer<'_> {
    /// The elements of an array from one place on, to another where one is given.
    #[verus_spec(r =>
        requires
            from >= 0,
            to matches Some(t) ==> from <= t,
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                ==> exists|v: Value| #[trigger] worth(w, r, s, v) && held(q, name@, from as int,
                    match to { Some(t) => Some(t as int), None => None }, v),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn run_of_elements(
        &mut self,
        name: &str,
        cols: &Columns,
        from: i64,
        to: Option<i64>,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost last = match to { Some(t) => Some(t as int), None => None }; }
        proof! { super::super::lemma_list_columns_of(cols.lists.of(), name@); }
        if cols.lists.contains(name) {
            let list = self.all_elements(name, cols, at);
            let cut_from = if from == 0 && to.is_none() {
                list
            } else {
                let count = match to {
                    Some(t) => (t - from).checked_add(1),
                    None => None,
                };
                self.part_from(&list, from, count, at)
            };
            proof_decl! { let ghost part = cut_from; }
            let r = self.cut_at_gap(&cut_from, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                    implies exists|v: Value| #[trigger] worth(w, r, s, v) && held(q, name@, from as int, last, v) by {
                    assert(self.place(*cols).sees(q, w, s));
                    let v = choose|v: Value| #[trigger] worth(w, list, s, v) && holds_elements(q, name@, v)
                        && (q.cols.lists.contains(list_column(name@)) || gap(listed(v), 0) == listed(v).len());
                    let items = listed(v);
                    // What the part is, where a number of a module's counts the places.
                    let count = match last {
                        Some(t) => if fits(t - from + 1) { Some(t - from + 1) } else { None },
                        None => None,
                    };
                    lemma_part_of_column(q, name@, v, from as int, last, count);
                    let cut = slice(items, from as int, count);
                    let u = if from == 0 && to is None { v } else { Value::List(cut) };
                    assert(worth(w, part, s, u));
                    assert(from == 0 && to is None ==> items =~= cut);
                    assert(listed(u) == cut);
                    let n = gap(cut, 0);
                    lemma_gap(cut, 0);
                    let out = if fits(n) { Value::List(cut.take(n)) } else { Value::Missing };
                    assert(worth(w, r, s, out));
                    assert(held(q, name@, from as int, last, out));
                }
            }
            return r;
        }
        if !matches!(to, Some(t) if t < i64::from(ELEMENTS)) {
            self.bounded();
        }
        let start = if from < i64::from(ELEMENTS) {
            from
        } else {
            i64::from(ELEMENTS)
        };
        let end = match to {
            Some(t) if t < i64::from(ELEMENTS) => t + 1,
            _ => i64::from(ELEMENTS),
        };
        #[expect(
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "both are from 0 to 16"
        )]
        let range = (start as u32, end as u32);
        let values = self.element_fields(name, cols, range, at);
        proof_decl! { let ghost fields = values@; }
        let r = self.up_to_gap(values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                implies exists|v: Value| #[trigger] worth(w, r, s, v) && held(q, name@, from as int, last, v) by {
                assert(self.place(*cols).sees(q, w, s));
                let of = fields_between(q, name@, start as int, end as int);
                assert forall|other: Text| one_string(#[trigger] field(q, other)) by {
                    lemma_field_seen(self.place(*cols), q, w, s, other);
                }
                assert(strings(of));
                lemma_part_of_fields(q, name@, from as int, last, start as int, end as int, of);
                lemma_gap(of, 0);
                let out = Value::List(of.take(gap(of, 0)));
                assert(worth(w, r, s, out));
                assert(held(q, name@, from as int, last, out));
            }
        }
        r
    }

    /// The text of a run with a separator between its elements and what stands around it,
    /// and nothing for a run of none.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, run, s, v)]
                worth(w, run, s, v) ==> (v is Missing ==> worth(w, r, s, Value::Missing)),
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, run, s, v)]
                worth(w, run, s, v) && v is List && strings(listed(v))
                    && (forall|i: int| 0 <= i < listed(v).len() ==> !(#[trigger] listed(v)[i] is Missing))
                    && fits(listed(v).len() as int)
                    ==> worth(w, r, s, concat_array_of(listed(v), prefix@, by@, suffix@)),
    )]
    fn joined_run(&self, run: Term, prefix: &str, by: &str, suffix: &str, at: ByteSpan) -> Term {
        let copy = run.again();
        proof_decl! { let ghost tested = copy; }
        let number = self.whole(0, at);
        proof_decl! { let ghost zero = number; }
        let args = vec![copy, number];
        proof! { assert(args@ =~= seq![tested, zero]); }
        proof! { reveal_strlit("get"); reveal_strlit("split"); reveal_strlit("join"); reveal_strlit("size"); reveal_strlit("list"); }
        let made = plain_call("get", args);
        proof_decl! { let ghost got = made; }
        let head = term(&self.s, made, at);
        proof_decl! { let ghost head_of = head; }
        let has_first = present(&self.s, head, at);
        proof_decl! { let ghost (joined_of, some) = (run, has_first); }
        let between = Term::text(by);
        proof_decl! { let ghost written = between; }
        let between = term(&self.s, between, at);
        proof_decl! { let ghost separator = between; }
        let text = join(run, between);
        let text = term(&self.s, text, at);
        proof_decl! { let ghost bare_text = text; }
        let text = if prefix.is_empty() && suffix.is_empty() {
            text
        } else {
            self.around(text, prefix, suffix, at)
        };
        proof_decl! { let ghost whole_text = text; }
        let made = only_where(has_first, text);
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, joined_of, s, v)]
                worth(w, joined_of, s, v) implies (v is Missing ==> worth(w, r, s, Value::Missing))
                    && (v is List && strings(listed(v))
                        && (forall|i: int| 0 <= i < listed(v).len() ==> !(#[trigger] listed(v)[i] is Missing))
                        && fits(listed(v).len() as int)
                        ==> worth(w, r, s, concat_array_of(listed(v), prefix@, by@, suffix@))) by {
                assert(worth(w, separator, s, Value::Str(by@))) by {
                    lemma_text_worth(w, written, s, by@);
                }
                let joined_to = per_text(Value::Str(by@), |b: Text| together(listed(v), b));
                assert(worth(w, bare_text, s, joined_to));
                assert(worth(w, tested, s, v));
                assert(worth(w, zero, s, Value::Int(0)));
                if v is Missing || v is List {
                    lemma_first_of_list(w.env, v);
                    lemma_call_worth(w, got, means::Function::Get, seq![tested, zero], s, seq![v, Value::Int(0)], first(v));
                    assert(worth(w, head_of, s, first(v)));
                    assert(true_when(w, some, s, there(first(v))));
                }
                if v is Missing {
                    assert(worth(w, whole_text, s, if prefix@.len() == 0 && suffix@.len() == 0 {
                        joined_to
                    } else {
                        together(seq![Value::Str(prefix@), joined_to, Value::Str(suffix@)], Seq::empty())
                    }));
                } else if v is List && strings(listed(v))
                    && (forall|i: int| 0 <= i < listed(v).len() ==> !(#[trigger] listed(v)[i] is Missing))
                    && fits(listed(v).len() as int) {
                    let items = listed(v);
                    let texts = items.map_values(|u: Value| text_or_empty(u));
                    lemma_each_a_text(items);
                    reveal_with_fuel(opentide_semantics::value::one, 1);
                    assert(as_text(Value::Str(by@)) == Some(by@));
                    let middle = joined(texts, by@);
                    assert(joined_to == Value::Str(middle));
                    let all = prefix@ + middle + suffix@;
                    if prefix@.len() == 0 && suffix@.len() == 0 {
                        assert(all =~= middle);
                    } else {
                        lemma_around(prefix@, middle, suffix@);
                    }
                    assert(worth(w, whole_text, s, Value::Str(all)));
                    if items.len() > 0 {
                        assert(one_string(items[0]) && !(items[0] is Missing));
                        assert(there(first(v)));
                    }
                }
            }
        }
        r
    }

    /// A text with a prefix before it and a suffix behind it.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, text, s, v)]
                worth(w, text, s, v) ==> worth(w, r, s,
                    together(seq![Value::Str(prefix@), v, Value::Str(suffix@)], Seq::empty())),
    )]
    fn around(&self, text: Term, prefix: &str, suffix: &str, at: ByteSpan) -> Term {
        let before = Term::text(prefix);
        proof_decl! { let ghost first_written = before; }
        let before = term(&self.s, before, at);
        let behind = Term::text(suffix);
        proof_decl! { let ghost last_written = behind; }
        let behind = term(&self.s, behind, at);
        proof_decl! { let ghost (a, b, c) = (before, text, behind); }
        let parts = vec![before, text, behind];
        proof! { assert(parts@ =~= seq![a, b, c]); }
        let made = concat(parts);
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, b, s, v)]
                worth(w, b, s, v) implies worth(w, r, s,
                    together(seq![Value::Str(prefix@), v, Value::Str(suffix@)], Seq::empty())) by {
                lemma_text_worth(w, first_written, s, prefix@);
                lemma_text_worth(w, last_written, s, suffix@);
                let values = seq![Value::Str(prefix@), v, Value::Str(suffix@)];
                assert(worth(w, seq![a, b, c][0], s, values[0]));
                assert(worth(w, seq![a, b, c][1], s, values[1]));
                assert(worth(w, seq![a, b, c][2], s, values[2]));
                assert(crate::called::all_worth(w, seq![a, b, c], s, values));
            }
        }
        r
    }

    /// `concatArray()`, and its box where the meaning says nothing.
    #[verus_spec(r =>
        requires
            has_value(old(self).place(*cols), boxed, Ty::Any, vendors_worth(*call, old(self).depth as nat)),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                old(self).place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match concat_array_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(in crate::cql) fn joined_array(
        &mut self,
        call: &Call,
        cols: &Columns,
        boxed: Term,
    ) -> Term {
        let (name, hedged) = match named(call, "field") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        if ends_as_an_array(&name) {
            return boxed;
        }
        let from = match place_of(call, "from") {
            Written::LeftOut => 0,
            Written::Number(n) if n >= 0 => n,
            _ => return boxed,
        };
        let to = match place_of(call, "to") {
            Written::LeftOut => None,
            Written::Number(n) if n >= from => Some(n),
            _ => return boxed,
        };
        let Some(prefix) = written_text(call, "prefix") else {
            return boxed;
        };
        let Some(by) = written_text(call, "separator") else {
            return boxed;
        };
        let Some(suffix) = written_text(call, "suffix") else {
            return boxed;
        };
        proof_decl! { let ghost (from_at, to_at) = (from as int, match to { Some(t) => Some(t as int), None => None }); }
        let run = self.run_of_elements(&name, cols, from, to, call.at);
        proof_decl! { let ghost elements = run; }
        let built = self.joined_run(run, &prefix, &by, &suffix, call.at);
        proof_decl! { let ghost (made, other_box) = (built, boxed); }
        let r = self.hedged(built, hedged, boxed, cols, call.at);
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                old(self).place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match concat_array_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                assert(self.place(*cols).sees(q, w, s));
                if !(hedged && other(q, "parameter_default"@)) {
                    let u = choose|u: Value| #[trigger] worth(w, elements, s, u) && held(q, name@, from_at, to_at, u);
                    let said = says_of(q, name@, from_at, to_at, prefix@, by@, suffix@);
                    assert(worth(w, made, s, said));
                    assert(concat_array_given(q, args_of(*call)) == Some(said));
                }
            }
        }
        r
    }
}
