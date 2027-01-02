//! The elements of a list up to its first gap, and the elements of an array from one
//! place on.
//!
//! "If some index is missing, the concatenation stops with the previous index"
//! (functions-concatarray). A column that holds an array may have a value that is missing,
//! so what reads such a column cuts it there.
//!
//! What is proved: where a list is cut, and that the elements from a place on are those
//! that `meaning`'s `run_from` takes.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, get, position_of, present, slice, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, key, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_mapped_worth, over_each};
use crate::called::{mapped, size};
use crate::form::Term;
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::worth;

use super::super::Lowerer;
use super::super::elements::list_call;
#[cfg(verus_keep_ghost)]
use super::super::elements::{gap, holds_elements, lemma_gap, lemma_present_ahead};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{indexed, run_from};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, element, list_column};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::texts::strings;

verus! {

/// Whether a value is there, as a value.
spec fn flag() -> spec_fn(Value) -> Value {
    |u: Value| Value::Bool(!(u is Missing))
}

/// Where the first `false` of such flags is: where the gap is, and nowhere where there
/// is none.
proof fn lemma_mark_of_gap(values: Seq<Value>, from: nat)
    requires
        from <= values.len(),
    ensures
        position_of(values.map_values(flag()), Value::Bool(false), from) == if gap(
            values,
            from as int,
        ) < values.len() {
            int_value(gap(values, from as int))
        } else {
            Value::Missing
        },
    decreases values.len() - from,
{
    if from < values.len() {
        assert(values.map_values(flag())[from as int] == Value::Bool(
            !(values[from as int] is Missing),
        ));
        assert(key(Value::Bool(true)) != key(Value::Bool(false)));
        if !(values[from as int] is Missing) {
            lemma_mark_of_gap(values, from + 1);
            lemma_gap(values, from + 1int);
        }
    }
}

/// `index_of` of `false` in a list.
proof fn lemma_index_of(e: Env, items: Seq<Value>)
    ensures
        comes_out(
            e,
            means::Function::IndexOf,
            seq![Value::List(items), Value::Bool(false)],
            position_of(items, Value::Bool(false), 0),
        ),
{
    let args = seq![Value::List(items), Value::Bool(false)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::IndexOf, args, false, inner) == Ok::<Value, Stop>(
            position_of(items, Value::Bool(false), 0),
        ) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
    }
}

/// A whole number is its own place.
proof fn lemma_whole_number(n: int)
    requires
        fits(n),
    ensures
        whole(Value::Int(n)) == Some(n),
{
    reveal_with_fuel(one, 2);
}

/// `slice` of a list from a place on.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_slice_from(e: Env, v: Value, from: int)
    requires
        !(v is Missing),
        fits(from),
    ensures
        comes_out(
            e,
            means::Function::Slice,
            seq![v, Value::Int(from)],
            Value::List(slice(listed(v), from, None)),
        ),
{
    hide(slice);
    hide(listed);
    hide(one);
    hide(whole);
    let args = seq![v, Value::Int(from)];
    lemma_whole_number(from);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Slice, args, false, inner) == Ok::<Value, Stop>(
            Value::List(slice(listed(v), from, None)),
        ) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
    }
}

/// `slice` of so many of its values, and nothing where that is no number.
#[verifier::rlimit(60)]
proof fn lemma_slice_of(e: Env, v: Value, from: int, count: Value)
    requires
        !(v is Missing),
        fits(from),
        count is Int || count is Missing,
        count matches Value::Int(n) ==> fits(n),
    ensures
        comes_out(
            e,
            means::Function::Slice,
            seq![v, Value::Int(from), count],
            match count {
                Value::Int(n) => Value::List(slice(listed(v), from, Some(n))),
                _ => Value::Missing,
            },
        ),
{
    hide(slice);
    hide(listed);
    hide(one);
    hide(whole);
    let args = seq![v, Value::Int(from), count];
    let out = match count {
        Value::Int(n) => Value::List(slice(listed(v), from, Some(n))),
        _ => Value::Missing,
    };
    lemma_whole_number(from);
    if let Value::Int(n) = count {
        lemma_whole_number(n);
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Slice, args, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        if count is Missing {
            assert(args[2] is Missing);
            assert(some_missing(args));
        } else {
            reveal(function);
            assert(!some_missing(args));
        }
    }
}

/// What the first element of a list is; nothing where it has none, or is no list.
pub(super) open spec fn first(v: Value) -> Value {
    match v {
        Value::List(items) => if items.len() > 0 {
            items[0]
        } else {
            Value::Missing
        },
        _ => Value::Missing,
    }
}

/// `get` of the first element.
pub(super) proof fn lemma_first_of_list(e: Env, v: Value)
    requires
        v is List || v is Missing,
    ensures
        comes_out(e, means::Function::Get, seq![v, Value::Int(0)], first(v)),
{
    let args = seq![v, Value::Int(0)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(first(v)) by {
        if v is Missing {
            reveal(call);
            assert(args[0] is Missing);
        } else {
            lemma_get(e, args, inner);
            lemma_whole_number(0);
            assert(get(v, Value::Int(0)) == first(v));
            reveal(call);
            assert(!(args[0] is Missing) && !(args[1] is Missing));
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

/// Whether each of these values is the element at its place, from a place on.
spec fn stand_at(q: Asked, array: Seq<char>, at: int, last: int, run: Seq<Value>) -> bool {
    &&& run.len() > 0 ==> at + run.len() - 1 <= last
    &&& forall|i: int| 0 <= i < run.len() ==> indexed(q, array, at + i) == Some(#[trigger] run[i])
}

/// The elements from a place on are a run of values: each is the element at its place, and
/// what comes behind the last is past the end or is none.
proof fn lemma_run(q: Asked, array: Seq<char>, at: int, last: int, run: Seq<Value>)
    requires
        0 <= at,
        stand_at(q, array, at, last, run),
        at + run.len() > last || indexed(q, array, at + run.len() as int) is None,
    ensures
        run_from(q, array, at, last) == run,
    decreases run.len(),
{
    hide(indexed);
    if run.len() == 0 {
        assert(run_from(q, array, at, last) =~= run);
    } else {
        let rest = run.skip(1);
        assert(indexed(q, array, at) == Some(run[0])) by {
            assert(at + 0 == at);
        }
        assert forall|i: int| 0 <= i < rest.len() implies indexed(q, array, (at + 1) + i) == Some(
            #[trigger] rest[i],
        ) by {
            let j = i + 1;
            assert(rest[i] == run[j]);
            assert(indexed(q, array, at + j) == Some(run[j]));
            assert((at + 1) + i == at + j);
        }
        assert(stand_at(q, array, at + 1, last, rest));
        assert(at + 1 + rest.len() == at + run.len());
        lemma_run(q, array, at + 1, last, rest);
        assert(run_from(q, array, at, last) =~= run);
    }
}

/// The elements of an array from its first one on, up to the first gap, are those of a
/// list that holds its elements, up to its gap.
pub(super) proof fn lemma_from_the_first(q: Asked, array: Seq<char>, v: Value)
    requires
        holds_elements(q, array, v),
        forall|i: int|
            0 <= i < listed(v).len() ==> #[trigger] listed(v)[i] != Value::List(Seq::empty()),
    ensures
        run_from(q, array, 0, super::super::meaning::values::last_index(q, array)) == listed(
            v,
        ).take(gap(listed(v), 0)),
{
    let items = listed(v);
    let n = gap(items, 0);
    lemma_gap(items, 0);
    let run = items.take(n);
    let last = super::super::meaning::values::last_index(q, array);
    let column = list_column(array);
    assert(stand_at(q, array, 0, last, run)) by {
        if run.len() > 0 {
            assert(element(q, array, run.len() - 1) == Some(items[run.len() - 1]));
            assert(run.len() - 1 <= last);
        }
        assert forall|i: int| 0 <= i < run.len() implies i <= last && indexed(q, array, 0 + i)
            == Some(#[trigger] run[i]) by {
            assert(run[i] == items[i] && !(items[i] is Missing));
            assert(element(q, array, i) == Some(items[i]));
        }
    }
    if n <= last {
        assert(element(q, array, n) is None);
        if !q.cols.lists.contains(column) {
            assert forall|j: int| 0 <= j < n implies crate::told::there(
                super::super::meaning::field(
                    q,
                    #[trigger] super::super::meaning::element_field(array, j),
                ),
            ) by {
                assert(element(q, array, j) == Some(items[j]));
            }
        }
        assert(indexed(q, array, n) is None);
    }
    lemma_run(q, array, 0, last, run);
}

/// A part of a list: each value is the one at its place behind the start, and it ends
/// with the list or with the count.
proof fn lemma_values_of_a_part(items: Seq<Value>, from: int, count: Option<int>)
    requires
        0 <= from,
        count matches Some(n) ==> n >= 1,
    ensures
        ({
            let part = slice(items, from, count);
            &&& forall|i: int|
                0 <= i < part.len() ==> from + i < items.len() && #[trigger] part[i] == items[from
                    + i] && (count matches Some(c) ==> i < c)
            &&& from >= items.len() ==> part.len() == 0
            &&& count matches Some(c) ==> part.len() <= c
            &&& part.len() + from >= items.len() || (count matches Some(c) && part.len() == c)
        }),
{
}

/// The indices of a list that is one column: a value where the list holds one, and none
/// past its end or at a gap.
proof fn lemma_indices_of_column(q: Asked, array: Seq<char>, v: Value)
    requires
        q.cols.lists.contains(list_column(array)),
        holds_elements(q, array, v),
    ensures
        forall|i: int|
            0 <= i < listed(v).len() && !(listed(v)[i] is Missing) ==> #[trigger] indexed(
                q,
                array,
                i,
            ) == Some(listed(v)[i]) && i <= super::super::meaning::values::last_index(q, array),
        forall|i: int|
            0 <= i && (i >= listed(v).len() || listed(v)[i] is Missing) ==> #[trigger] indexed(
                q,
                array,
                i,
            ) is None,
{
    let items = listed(v);
    assert forall|i: int| 0 <= i < items.len() && !(items[i] is Missing) implies #[trigger] indexed(
        q,
        array,
        i,
    ) == Some(items[i]) && i <= super::super::meaning::values::last_index(q, array) by {
        assert(element(q, array, i) == Some(items[i]));
    }
    assert forall|i: int|
        0 <= i && (i >= items.len() || items[i] is Missing) implies #[trigger] indexed(
        q,
        array,
        i,
    ) is None by {
        assert(element(q, array, i) is None);
    }
}

/// The same from a place on of a list that is one column: a part of it, cut at its gap.
/// The part may be all that is behind the place where no number of a module's counts the
/// places asked for.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_part_of_column(
    q: Asked,
    array: Seq<char>,
    v: Value,
    from: int,
    to: Option<int>,
    count: Option<int>,
)
    requires
        q.cols.lists.contains(list_column(array)),
        holds_elements(q, array, v),
        strings(listed(v)),
        0 <= from,
        to matches Some(t) ==> from <= t,
        count matches Some(n) ==> (to matches Some(t) && n == t - from + 1),
        count is None ==> (to matches Some(t) ==> !fits(t - from + 1)),
    ensures
        ({
            let part = slice(listed(v), from, count);
            let n = gap(part, 0);
            let run = run_from(
                q,
                array,
                from,
                match to {
                    Some(t) => t,
                    None => super::super::meaning::values::last_index(q, array),
                },
            );
            &&& strings(part)
            &&& unbroken(run)
            &&& strings(run)
            &&& fits(run.len() as int) == fits(n)
            &&& fits(n) ==> run == part.take(n)
        }),
{
    hide(element);
    hide(indexed);
    hide(run_from);
    hide(holds_elements);
    hide(super::super::meaning::values::last_index);
    hide(slice);
    hide(gap);
    let items = listed(v);
    let part = slice(items, from, count);
    let last = match to {
        Some(t) => t,
        None => super::super::meaning::values::last_index(q, array),
    };
    lemma_indices_of_column(q, array, v);
    lemma_values_of_a_part(items, from, count);
    assert forall|i: int| 0 <= i < part.len() implies one_string(#[trigger] part[i]) by {
        assert(part[i] == items[from + i]);
    }
    let n = gap(part, 0);
    lemma_gap(part, 0);
    // As far as the last place asked for.
    let m = match to {
        Some(t) => if n > t - from + 1 {
            t - from + 1
        } else {
            n
        },
        None => n,
    };
    let run = part.take(m);
    assert forall|i: int| 0 <= i < run.len() implies from + i <= last && indexed(q, array, from + i)
        == Some(#[trigger] run[i]) by {
        assert(run[i] == part[i] && !(part[i] is Missing));
        assert(part[i] == items[from + i]);
    }
    if run.len() > 0 {
        assert(run[run.len() - 1] == part[run.len() - 1]);
        assert(from + (run.len() - 1) <= last);
    }
    assert(stand_at(q, array, from, last, run));
    if from + m <= last {
        assert(m == n);
        if n < part.len() {
            assert(part[n] == items[from + n] && part[n] is Missing);
        }
        assert(indexed(q, array, from + m) is None);
    }
    lemma_run(q, array, from, last, run);
    assert forall|i: int| 0 <= i < run.len() implies one_string(#[trigger] run[i]) by {
        assert(run[i] == part[i]);
    }
    if m != n {
        assert(!fits(m) && !fits(n));
    } else {
        assert(run =~= part.take(n));
    }
}

/// The same from a place on of the fields of an array of the event, those from the start to
/// the end of what is read, cut at their gap.
pub(super) proof fn lemma_part_of_fields(
    q: Asked,
    array: Seq<char>,
    from: int,
    to: Option<int>,
    start: int,
    end: int,
    values: Seq<Value>,
)
    requires
        !q.cols.lists.contains(list_column(array)),
        forall|name: Seq<char>|
            super::super::seen::one_string(#[trigger] super::super::meaning::field(q, name)),
        0 <= from,
        to matches Some(t) ==> from <= t,
        start == if from < super::super::meaning::ELEMENTS {
            from
        } else {
            super::super::meaning::ELEMENTS as int
        },
        end == match to {
            Some(t) => if t < super::super::meaning::ELEMENTS {
                t + 1
            } else {
                super::super::meaning::ELEMENTS as int
            },
            None => super::super::meaning::ELEMENTS as int,
        },
        values.len() == end - start,
        forall|i: int|
            0 <= i < values.len() ==> #[trigger] values[i] == super::super::meaning::field(
                q,
                super::super::meaning::element_field(array, start + i),
            ),
    ensures
        run_from(
            q,
            array,
            from,
            match to {
                Some(t) => t,
                None => super::super::meaning::values::last_index(q, array),
            },
        ) == values.take(gap(values, 0)),
{
    let last = match to {
        Some(t) => t,
        None => super::super::meaning::values::last_index(q, array),
    };
    let n = gap(values, 0);
    lemma_gap(values, 0);
    let run = values.take(n);
    assert forall|i: int| 0 <= i < run.len() implies from + i <= last && indexed(q, array, from + i)
        == Some(#[trigger] run[i]) by {
        assert(run[i] == values[i] && !(values[i] is Missing));
        assert(start == from);
    }
    if run.len() > 0 {
        assert(run[run.len() - 1] == values[run.len() - 1]);
        assert(from + (run.len() - 1) <= last);
    }
    assert(stand_at(q, array, from, last, run));
    if from + n <= last {
        if n < values.len() {
            assert(values[n] is Missing);
            assert(start == from);
        }
        assert(indexed(q, array, from + n) is None);
    }
    lemma_run(q, array, from, last, run);
}

/// Whether no value of these is missing.
pub(super) open spec fn unbroken(run: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < run.len() ==> !(#[trigger] run[i] is Missing)
}

/// How many values of a list stand before its gap, as a module counts them.
pub(super) open spec fn gap_of_list(v: Value) -> Value {
    int_value(gap(listed(v), 0))
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// How many values of a list stand before the first that is missing.
    #[verus_spec(r =>
        ensures
            final(self).as_before(*old(self)),
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *list, s, v)]
                worth(w, *list, s, v) && !(v is Missing) && strings(listed(v)) ==> worth(w, r, s, gap_of_list(v)),
    )]
    pub(super) fn gap_in(&mut self, list: &Term, at: ByteSpan) -> Term {
        let name = self.name("element");
        let element = self.element_term(&name, at);
        proof_decl! { let ghost each = element; }
        let there = self.is_there(&element, at);
        proof_decl! { let ghost flagged = there; }
        let copy = list.again();
        proof_decl! { let ghost mapped_over = copy; }
        let marks = mapped(copy, &name, there);
        let marks = term(&self.s, marks, at);
        proof_decl! { let ghost all_marks = marks; }
        let no = self.falsehood(at);
        proof_decl! { let ghost (of_marks, wrong) = (marks, no); }
        let args = vec![marks, no];
        proof! { assert(args@ =~= seq![of_marks, wrong]); }
        let found = list_call("index_of", args);
        proof_decl! { let ghost found_call = found; }
        let found = term(&self.s, found, at);
        let copy = list.again();
        proof_decl! { let ghost counted_over = copy; }
        let many = size(copy);
        let many = term(&self.s, many, at);
        proof_decl! { let ghost (index, count) = (found, many); }
        let args = vec![found, many];
        proof! { assert(args@ =~= seq![index, count]); }
        let either = Term::call("coalesce", args);
        proof_decl! { let ghost called = either; }
        let r = term(&self.s, either, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *list, s, v)]
                worth(w, *list, s, v) && !(v is Missing) && strings(listed(v)) implies worth(w, r, s, gap_of_list(v)) by {
                let items = listed(v);
                let flags = items.map_values(flag());
                assert forall|i: int| 0 <= i < items.len() implies worth(w, flagged, s.element(0, name@, #[trigger] items[i]), flag()(items[i])) by {
                    let here = s.element(0, name@, items[i]);
                    assert(super::super::seen::one_string(items[i]));
                    assert(worth(w, each, here, items[i]));
                }
                assert(worth(w, mapped_over, s, v));
                lemma_mapped_worth(w, all_marks, mapped_over, name@, flagged, s, v, flag());
                lemma_present_ahead(flags, flags.len() as int);
                assert(present(flags) =~= flags) by {
                    assert(present(flags).take(flags.len() as int) =~= present(flags));
                    assert(flags.take(flags.len() as int) =~= flags);
                }
                assert(over_each(v, flag()) == Value::List(flags));
                assert(worth(w, of_marks, s, Value::List(flags)));
                lemma_index_of(w.env, flags);
                let position = position_of(flags, Value::Bool(false), 0);
                lemma_call_worth(w, found_call, means::Function::IndexOf, seq![of_marks, wrong], s,
                    seq![Value::List(flags), Value::Bool(false)], position);
                assert(worth(w, index, s, position));
                assert(worth(w, counted_over, s, v));
                assert(worth(w, count, s, int_value(items.len() as int)));
                lemma_first_there(w, called, index, count, s, position, int_value(items.len() as int));
                lemma_mark_of_gap(items, 0);
                lemma_gap(items, 0);
            }
        }
        r
    }

    /// The values of a list up to the first that is missing.
    #[verus_spec(r =>
        ensures
            final(self).as_before(*old(self)),
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *list, s, v)]
                worth(w, *list, s, v) && !(v is Missing) && strings(listed(v)) ==> worth(w, r, s,
                    if fits(gap(listed(v), 0)) {
                        Value::List(listed(v).take(gap(listed(v), 0)))
                    } else {
                        Value::Missing
                    }),
    )]
    pub(super) fn cut_at_gap(&mut self, list: &Term, at: ByteSpan) -> Term {
        let count = self.gap_in(list, at);
        let zero = self.whole(0, at);
        let copy = list.again();
        proof_decl! { let ghost (cut_from, start, many) = (copy, zero, count); }
        let args = vec![copy, zero, count];
        proof! { assert(args@ =~= seq![cut_from, start, many]); }
        let made = list_call("slice", args);
        proof_decl! { let ghost cut = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *list, s, v)]
                worth(w, *list, s, v) && !(v is Missing) && strings(listed(v)) implies worth(w, r, s,
                    if fits(gap(listed(v), 0)) {
                        Value::List(listed(v).take(gap(listed(v), 0)))
                    } else {
                        Value::Missing
                    }) by {
                let n = gap(listed(v), 0);
                lemma_gap(listed(v), 0);
                assert(worth(w, cut_from, s, v));
                assert(worth(w, many, s, gap_of_list(v)));
                lemma_slice_of(w.env, v, 0, gap_of_list(v));
                let out = if fits(n) {
                    Value::List(listed(v).take(n))
                } else {
                    Value::Missing
                };
                assert(slice(listed(v), 0, Some(n)) =~= listed(v).take(n));
                lemma_call_worth(w, cut, means::Function::Slice, seq![cut_from, start, many], s,
                    seq![v, Value::Int(0), gap_of_list(v)], out);
            }
        }
        r
    }

    /// The values of a list from a place on, so many of them where it says how many.
    #[verus_spec(r =>
        requires
            count matches Some(n) ==> n >= 0,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *list, s, v)]
                worth(w, *list, s, v) && !(v is Missing) ==> worth(w, r, s, Value::List(slice(listed(v), from as int,
                    match count { Some(n) => Some(n as int), None => None }))),
    )]
    pub(super) fn part_from(
        &self,
        list: &Term,
        from: i64,
        count: Option<i64>,
        at: ByteSpan,
    ) -> Term {
        let copy = list.again();
        let start = self.whole(from, at);
        proof_decl! { let ghost (cut_from, first) = (copy, start); }
        match count {
            Some(n) => {
                let many = self.whole(n, at);
                proof_decl! { let ghost second = many; }
                let args = vec![copy, start, many];
                proof! { assert(args@ =~= seq![cut_from, first, second]); }
                let made = list_call("slice", args);
                proof_decl! { let ghost cut = made; }
                let r = term(&self.s, made, at);
                proof! {
                    assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *list, s, v)]
                        worth(w, *list, s, v) && !(v is Missing) implies worth(w, r, s, Value::List(slice(listed(v), from as int, Some(n as int)))) by {
                        assert(worth(w, cut_from, s, v));
                        lemma_slice_of(w.env, v, from as int, Value::Int(n as int));
                        lemma_call_worth(w, cut, means::Function::Slice, seq![cut_from, first, second], s,
                            seq![v, Value::Int(from as int), Value::Int(n as int)], Value::List(slice(listed(v), from as int, Some(n as int))));
                    }
                }
                r
            }
            None => {
                let args = vec![copy, start];
                proof! { assert(args@ =~= seq![cut_from, first]); }
                let made = list_call("slice", args);
                proof_decl! { let ghost cut = made; }
                let r = term(&self.s, made, at);
                proof! {
                    assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *list, s, v)]
                        worth(w, *list, s, v) && !(v is Missing) implies worth(w, r, s, Value::List(slice(listed(v), from as int, None))) by {
                        assert(worth(w, cut_from, s, v));
                        lemma_slice_from(w.env, v, from as int);
                        lemma_call_worth(w, cut, means::Function::Slice, seq![cut_from, first], s,
                            seq![v, Value::Int(from as int)], Value::List(slice(listed(v), from as int, None)));
                    }
                }
                r
            }
        }
    }
}
