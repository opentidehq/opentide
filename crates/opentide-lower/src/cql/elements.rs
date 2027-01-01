//! The elements of an array: a list where a stage made the array, and else the fields
//! `name[0]`, `name[1]` and so on, up to the first that is missing.
//!
//! What is proved: the list that is read holds just the elements that `meaning`'s
//! `element` gives, each at its place; and a test of some element holds where `meaning`
//! says that one of them meets it.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::arg_written;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, position_of, present, slice, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term as gives_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_bool, lemma_pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, From, Limit, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, lemma_dressed_term, says, says_function, says_term, terms_say};
use crate::placed::{plain_term, term};
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_constant_worth, lemma_some_tells, tells, there, true_when, worth,
};

#[cfg(verus_keep_ghost)]
use super::columns::{lemma_list_columns, lemma_lists};
#[cfg(verus_keep_ghost)]
use super::lemma_list_columns_of;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, args_of, array_in, array_name, column_of, element, element_field, field,
    has_brackets, list_column, read,
};
use super::names::{bare, chars_of, has_char, listed as list_named, text_of};
#[cfg(verus_keep_ghost)]
use super::seen::{flat as is_flat, lemma_field_seen, lemma_seen, one_string};
use super::steps::given;
#[cfg(verus_keep_ghost)]
use super::texts::strings;
use super::{Columns, Lowerer};

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// How many elements of an event's array the module reads.
pub(super) const ELEMENTS: u32 = 16;

/// Whether a value is the list of an array's elements: each is at its place, and
/// nothing else is there.
pub(super) open spec fn holds_elements(q: Asked, array: Text, v: Value) -> bool {
    &&& !(v is Missing)
    &&& forall|i: int| 0 <= i < listed(v).len() ==> one_string(#[trigger] listed(v)[i])
    &&& forall|i: int| #[trigger]
        element(q, array, i) == if 0 <= i < listed(v).len() && there(listed(v)[i]) {
            Some(listed(v)[i])
        } else {
            None
        }
}

/// Where the first value that is missing stands, from one on: past the last where none is.
pub(super) open spec fn gap(values: Seq<Value>, from: int) -> int
    decreases values.len() - from,
{
    if from >= values.len() {
        values.len() as int
    } else if values[from] is Missing {
        from
    } else {
        gap(values, from + 1)
    }
}

/// Those before the first that is missing.
pub(super) open spec fn before_gap(values: Seq<Value>) -> Value {
    Value::List(values.take(gap(values, 0)))
}

/// The gap is where it says, and nothing before it is missing.
pub(super) proof fn lemma_gap(values: Seq<Value>, from: int)
    requires
        0 <= from <= values.len(),
    ensures
        from <= gap(values, from) <= values.len(),
        gap(values, from) < values.len() ==> values[gap(values, from)] is Missing,
        forall|i: int| from <= i < gap(values, from) ==> !(#[trigger] values[i] is Missing),
    decreases values.len() - from,
{
    if from < values.len() && !(values[from] is Missing) {
        lemma_gap(values, from + 1);
    }
}

/// Values that were cut at their gap have none.
pub(super) proof fn lemma_cut_has_none(values: Seq<Value>)
    ensures
        gap(values.take(gap(values, 0)), 0) == gap(values, 0),
        values.take(gap(values, 0)).len() == gap(values, 0),
{
    lemma_gap(values, 0);
    let cut = values.take(gap(values, 0));
    lemma_gap(cut, 0);
    if gap(cut, 0) < cut.len() {
        assert(cut[gap(cut, 0)] == values[gap(cut, 0)]);
    }
}

/// Whether each value is there, and `false` behind the last.
spec fn flags(values: Seq<Value>) -> Seq<Value> {
    values.map_values(|v: Value| Value::Bool(!(v is Missing))).push(Value::Bool(false))
}

/// The first `false` of them is where the gap is.
proof fn lemma_first_false(values: Seq<Value>, from: nat)
    requires
        from <= values.len() < 0x1_0000_0000,
    ensures
        position_of(flags(values), Value::Bool(false), from) == Value::Int(
            gap(values, from as int),
        ),
    decreases values.len() - from,
{
    let all = flags(values);
    assert(all.len() == values.len() + 1);
    if from == values.len() {
        assert(all[from as int] == Value::Bool(false));
    } else {
        assert(all[from as int] == Value::Bool(!(values[from as int] is Missing)));
        assert(key(Value::Bool(true)) != key(Value::Bool(false)));
        if !(values[from as int] is Missing) {
            lemma_first_false(values, from + 1);
        }
    }
}

/// A list leaves out what is missing: before the first gap nothing is.
pub(super) proof fn lemma_present_ahead(values: Seq<Value>, n: int)
    requires
        0 <= n <= values.len(),
        forall|i: int| 0 <= i < n ==> !(#[trigger] values[i] is Missing),
    ensures
        n <= present(values).len() <= values.len(),
        present(values).take(n) =~= values.take(n),
    decreases values.len(),
{
    let is = |v: Value| !(v is Missing);
    reveal(Seq::filter);
    if values.len() > 0 {
        let rest = values.drop_last();
        assert(values =~= rest.push(values.last()));
        if n == values.len() {
            lemma_present_ahead(rest, n - 1);
            assert(present(rest) =~= rest) by {
                assert(present(rest).take(n - 1) =~= present(rest));
                assert(rest.take(n - 1) =~= rest);
            }
            assert(present(values) =~= values);
        } else {
            lemma_present_ahead(rest, n);
            assert(present(values).take(n) =~= present(rest).take(n));
            assert(values.take(n) =~= rest.take(n));
        }
    }
}

/// A call of `list`, `index_of` or `slice` is one.
proof fn lemma_named(name: Seq<char>, args: Seq<Term>, x: means::Term)
    requires
        name == "list"@ || name == "index_of"@ || name == "slice"@,
        says_term(call_json(name, each(args)), x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(each(args), xs) && f == (if name
            == "list"@ {
            means::Function::List
        } else if name == "index_of"@ {
            means::Function::IndexOf
        } else {
            means::Function::Slice
        }),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice"];
    lemma_calls(name, each(args));
    let deep = lemma_called(call_json(name, each(args)), name, each(args), x);
    reveal(form::function_form);
}

/// `list` of some values.
pub(super) proof fn lemma_list(e: Env, values: Seq<Value>)
    ensures
        comes_out(e, means::Function::List, values, Value::List(present(values))),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::List, values, false, inner) == Ok::<Value, Stop>(
            Value::List(present(values)),
        ) by {
        reveal(call);
    }
}

/// `index_of` of `false` in such flags is where the gap is.
proof fn lemma_index(e: Env, values: Seq<Value>)
    requires
        values.len() < 0x1_0000_0000,
    ensures
        comes_out(
            e,
            means::Function::IndexOf,
            seq![Value::List(flags(values)), Value::Bool(false)],
            Value::Int(gap(values, 0)),
        ),
{
    let args = seq![Value::List(flags(values)), Value::Bool(false)];
    lemma_first_false(values, 0);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::IndexOf, args, false, inner) == Ok::<Value, Stop>(
            Value::Int(gap(values, 0)),
        ) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
    }
}

/// `slice` of a list from its first element on.
proof fn lemma_slice(e: Env, items: Seq<Value>, n: int)
    requires
        0 <= n <= items.len(),
        n < 0x1_0000_0000,
    ensures
        comes_out(
            e,
            means::Function::Slice,
            seq![Value::List(items), Value::Int(0), Value::Int(n)],
            Value::List(items.take(n)),
        ),
{
    let args = seq![Value::List(items), Value::Int(0), Value::Int(n)];
    assert(slice(items, 0, Some(n)) =~= items.take(n));
    assert(opentide_semantics::number::whole(Value::Int(0)) == Some(0int));
    assert(opentide_semantics::number::whole(Value::Int(n)) == Some(n)) by {
        assert(n / 1 == n && n % 1 == 0);
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Slice, args, false, inner) == Ok::<Value, Stop>(
            Value::List(items.take(n)),
        ) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
    }
}

/// What a predicate of `present` is as a value.
proof fn lemma_flag(w: World, r: Term, p: Predicate, of: Term, s: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Bool(q) && says(p.formal(), *q)),
        forall|q: means::Predicate| #[trigger]
            says(p.formal(), q) ==> (q matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        worth(w, of, s, v),
        one_string(v),
    ensures
        worth(w, r, s, Value::Bool(!(v is Missing))),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        Value::Bool(!(v is Missing)),
    ) by {
        let q = *x->Bool_0;
        assert(says(p.formal(), q));
        assert(gives(w, q->Present_0, s, v));
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, s) implies gives_term(w, x, here) == Ok::<
            Value,
            Stop,
        >(Value::Bool(!(v is Missing))) by {
            lemma_bool(w, x->Bool_0, here);
            lemma_pred(w, q, here);
        }
    }
}

/// The fields of the elements of an array of the event from one place to another.
pub(super) open spec fn fields_between(q: Asked, array: Text, from: int, end: int) -> Seq<Value> {
    Seq::new((end - from) as nat, |i: int| field(q, element_field(array, from + i)))
}

/// The fields of the elements that a module reads of an array of the event.
spec fn first_fields(q: Asked, array: Text) -> Seq<Value> {
    Seq::new(ELEMENTS as nat, |i: int| field(q, element_field(array, i)))
}

/// The fields up to the first gap are the elements of such an array.
proof fn lemma_fields_are_elements(q: Asked, array: Text)
    requires
        !q.cols.lists.contains(list_column(array)),
        forall|name: Text| one_string(#[trigger] field(q, name)),
    ensures
        holds_elements(q, array, before_gap(first_fields(q, array))),
{
    let values = first_fields(q, array);
    let n = gap(values, 0);
    lemma_gap(values, 0);
    let items = values.take(n);
    assert forall|i: int| #[trigger]
        element(q, array, i) == if 0 <= i < items.len() && there(items[i]) {
            Some(items[i])
        } else {
            None
        } by {
        if 0 <= i < n {
            assert forall|j: int| 0 <= j <= i implies there(
                field(q, #[trigger] element_field(array, j)),
            ) by {
                assert(!(values[j] is Missing));
            }
        } else if n <= i < ELEMENTS {
            assert(values[n] is Missing);
            assert(!there(field(q, element_field(array, n))));
        }
    }
}

/// What the column of an array is read as, or the empty list, holds its elements.
proof fn lemma_column_is_elements(q: Asked, array: Text, v: Value)
    requires
        q.cols.lists.contains(list_column(array)),
        forall|c: Text|
            !opentide_semantics::value::own(c) ==> is_flat(
                #[trigger] opentide_semantics::value::value_at(q.row, c),
            ),
        v == (if read(q, list_column(array)) is Missing {
            Value::List(Seq::empty())
        } else {
            read(q, list_column(array))
        }),
    ensures
        holds_elements(q, array, v),
{
    lemma_list_columns(array, array);
    lemma_lists(q, array);
    let held = opentide_semantics::value::column(Value::Map(q.row), list_column(array));
    assert(is_flat(held));
    if let Value::List(items) = held {
        if items.len() == 1 {
            assert(one(items[0]) == items[0]);
            assert(one(held) == items[0]);
        }
        assert forall|i: int| 0 <= i < items.len() implies one(#[trigger] items[i])
            == items[i] by {}
    }
}

/// A test of some element of such a list holds where one of them meets it.
pub(super) proof fn lemma_some_element(
    q: Asked,
    w: World,
    s: Scope,
    r: Predicate,
    list: Term,
    name: Text,
    meets: Predicate,
    array: Text,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Some(x, called, q) && says_term(
                list.formal(),
                x,
            ) && called == name && says(meets.formal(), *q)),
        worth(w, list, s, v),
        holds_elements(q, array, v),
        !hold(Value::Missing),
        forall|here: Scope, i: nat, u: Value|
            alike(here, s) && one_string(u) ==> true_when(
                w,
                meets,
                #[trigger] here.element(i, name, u),
                hold(u),
            ),
    ensures
        true_when(
            w,
            r,
            s,
            exists|i: int| (#[trigger] element(q, array, i)) matches Some(u) && hold(u),
        ),
{
    let holds = exists|i: int| (#[trigger] element(q, array, i)) matches Some(u) && hold(u);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        holds,
    ) by {
        let (x, inner) = (p->Some_0, *p->Some_2);
        assert(gives(w, x, s, v));
        assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies tells(
            w,
            inner,
            #[trigger] here.element(i as nat, name, listed(v)[i]),
            hold(listed(v)[i]),
        ) by {
            assert(true_when(
                w,
                meets,
                here.element(i as nat, name, listed(v)[i]),
                hold(listed(v)[i]),
            ));
        }
        lemma_some_tells(w, x, name, inner, s, v, hold);
        let some = exists|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
        if some {
            let i = choose|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
            assert(there(listed(v)[i]));
            assert(element(q, array, i) == Some(listed(v)[i]));
        }
        if holds {
            let i = choose|i: int| (#[trigger] element(q, array, i)) matches Some(u) && hold(u);
            assert(hold(listed(v)[i]));
        }
    }
}

} // verus!
/// Whether a text has `[]` in it.
#[verus_spec(r => ensures r == has_brackets(of@))]
fn has_pair(of: &str) -> bool {
    let all = chars_of(of);
    let mut at = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= at,
            all@ == of@,
            forall|i: int| 0 < i < at && i < all@.len() ==> !(all@[i - 1] == '[' && #[trigger] all@[i] == ']'),
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        if all[at - 1] == '[' && all[at] == ']' {
            proof! { assert(of@[at as int] == ']'); }
            return true;
        }
        at += 1;
    }
    false
}

/// The name of an array written `name[]`: a flat one.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> array_in(written@) == Some(name@),
        r is None ==> array_in(written@) is None,
)]
pub(super) fn flat(written: &str) -> Option<String> {
    let all = chars_of(written);
    let n = all.len();
    if n < 2 || all[n - 2] != '[' || all[n - 1] != ']' {
        return None;
    }
    let base = text_of(&all, 0, n - 2);
    proof! { assert(base@ =~= written@.take(written@.len() - 2)); }
    let name = bare(&base);
    if name.is_empty() || has_pair(&name) || has_char(&name, '`') {
        return None;
    }
    Some(name)
}

/// Writes the digits of a number behind a text.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + decimal(n as nat),
    decreases n,
)]
fn push_decimal(out: &mut String, n: u32) {
    proof! { reveal_with_fuel(decimal, 2); }
    if n >= 10 {
        push_decimal(out, n / 10);
    }
    let digit = match n % 10 {
        0 => '0',
        1 => '1',
        2 => '2',
        3 => '3',
        4 => '4',
        5 => '5',
        6 => '6',
        7 => '7',
        8 => '8',
        _ => '9',
    };
    proof_decl! { let ghost was = out@; }
    out.push(digit);
    proof! {
        assert(digit == opentide_semantics::text::digit((n % 10) as int));
        assert(out@ =~= old(out)@ + decimal(n as nat));
    }
}

/// The field of an array's element.
#[verus_spec(r => ensures r@ == element_field(array@, index as int))]
pub(super) fn field_at(array: &str, index: u32) -> String {
    let mut out = array.to_owned();
    out.push('[');
    push_decimal(&mut out, index);
    out.push(']');
    proof! { assert(out@ =~= element_field(array@, index as int)); }
    out
}

/// A call of `list`, `index_of` or `slice`.
#[verus_spec(r =>
    requires
        name@ == "list"@ || name@ == "index_of"@ || name@ == "slice"@,
    ensures
        made_call(r, if name@ == "list"@ {
            means::Function::List
        } else if name@ == "index_of"@ {
            means::Function::IndexOf
        } else {
            means::Function::Slice
        }, args@),
)]
pub(super) fn list_call(name: &str, args: Vec<Term>) -> Term {
    proof_decl! { let ghost given = args@; }
    let r = Term::call(name, args);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies
            says_term(call_json(name@, each(given)), x) by {}
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false)
            && g == (if name@ == "list"@ {
                means::Function::List
            } else if name@ == "index_of"@ {
                means::Function::IndexOf
            } else {
                means::Function::Slice
            }) && terms_say(each(given), xs)) by {
            lemma_named(name@, given, x);
        }
    }
    r
}

#[verus_verify]
impl Lowerer<'_> {
    /// The array a parameter names.
    #[verus_spec(r =>
        ensures
            parameter@ == "array"@ ==> (r matches Some(name) ==> forall|q: Asked| #[trigger] array_name(q, args_of(*call)) == Some(name@)),
            parameter@ == "array"@ && r is None ==> forall|q: Asked| (#[trigger] array_name(q, args_of(*call))) is None,
    )]
    pub(super) fn array(&self, call: &Call, parameter: &str) -> Option<String> {
        let arg = given(call, parameter)?;
        let written = arg.literal()?;
        proof! {
            assert(arg_written(*arg) == Some(written@));
            assert forall|q: Asked| parameter@ == "array"@ implies #[trigger] meaning::literal_of(q, args_of(*call), "array"@) == Some(written@) by {}
        }
        flat(&written)
    }

    /// The elements of an array, all that the module reads of it.
    #[verus_spec(r =>
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                ==> exists|v: Value| #[trigger] worth(w, r, s, v) && holds_elements(q, name@, v)
                    && (q.cols.lists.contains(list_column(name@)) || gap(listed(v), 0) == listed(v).len()),
    )]
    pub(super) fn all_elements(&mut self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        proof! { lemma_list_columns_of(cols.lists.of(), name@); }
        if cols.lists.contains(name) {
            return self.elements_of_column(name, cols, at);
        }
        self.bounded();
        let values = self.element_fields(name, cols, (0, ELEMENTS), at);
        proof_decl! { let ghost fields = values@; }
        let r = self.up_to_gap(values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                implies exists|v: Value| #[trigger] worth(w, r, s, v) && holds_elements(q, name@, v)
                    && (q.cols.lists.contains(list_column(name@)) || gap(listed(v), 0) == listed(v).len()) by {
                let of = first_fields(q, name@);
                assert(self.place(*cols).sees(q, w, s));
                assert(fields_between(q, name@, 0, ELEMENTS as int) =~= of);
                assert(all_worth(w, fields, s, of));
                assert forall|other: Text| one_string(#[trigger] field(q, other)) by {
                    lemma_field_seen(self.place(*cols), q, w, s, other);
                }
                assert(strings(of));
                lemma_fields_are_elements(q, name@);
                lemma_cut_has_none(of);
                assert(worth(w, r, s, before_gap(of)));
            }
        }
        r
    }

    /// Says once how many elements of an array the module reads.
    #[verus_spec(
        ensures
            final(self).as_before(*old(self)),
    )]
    pub(super) fn bounded(&mut self) {
        if !self.arrays {
            self.arrays = true;
            self.s.bound(
                "array elements",
                Limit::by(From::Default, ELEMENTS),
                "An array of an event is a field for each element. The module reads this many of them, and an array may have more.",
            );
        }
    }

    /// The elements of an array that is one column: none where it is not there.
    #[verus_spec(r =>
        requires
            _cols.layout().lists.contains(list_column(name@)),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*_cols).sees(q, w, s)
                ==> exists|v: Value| #[trigger] worth(w, r, s, v) && holds_elements(q, name@, v),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*_cols).sees(q, w, s)
                ==> worth(w, r, s, if read(q, list_column(name@)) is Missing {
                    Value::List(Seq::empty())
                } else {
                    read(q, list_column(name@))
                }),
    )]
    pub(super) fn elements_of_column(&self, name: &str, _cols: &Columns, at: ByteSpan) -> Term {
        let list = self.column_of_row(&list_named(name), at);
        let made = list_call("list", Vec::new());
        proof_decl! { let ghost first = made; }
        let none = term(&self.s, made, at);
        proof_decl! { let ghost (column, empty) = (list, none); }
        let args = vec![list, none];
        proof! { assert(args@ =~= seq![column, empty]); }
        let made = Term::call("coalesce", args);
        proof_decl! { let ghost called = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*_cols).sees(q, w, s)
                implies exists|v: Value| #[trigger] worth(w, r, s, v) && holds_elements(q, name@, v) by {
                lemma_seen(self.place(*_cols), q, w, s);
                let v = read(q, list_column(name@));
                let nothing = Value::List(Seq::empty());
                assert(worth(w, column, s, v));
                lemma_list(w.env, Seq::empty());
                assert(present(Seq::<Value>::empty()) =~= Seq::empty()) by { reveal(Seq::filter); }
                lemma_call_worth(w, first, means::Function::List, Seq::empty(), s, Seq::empty(), nothing);
                assert(worth(w, empty, s, nothing));
                lemma_first_there(w, called, column, empty, s, v, nothing);
                let is = if v is Missing { nothing } else { v };
                lemma_column_is_elements(q, name@, is);
                assert(worth(w, r, s, is));
            }
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*_cols).sees(q, w, s)
                implies worth(w, r, s, if read(q, list_column(name@)) is Missing {
                    Value::List(Seq::empty())
                } else {
                    read(q, list_column(name@))
                }) by {
                lemma_seen(self.place(*_cols), q, w, s);
                let v = read(q, list_column(name@));
                let nothing = Value::List(Seq::empty());
                assert(worth(w, column, s, v));
                lemma_list(w.env, Seq::empty());
                assert(present(Seq::<Value>::empty()) =~= Seq::empty()) by { reveal(Seq::filter); }
                lemma_call_worth(w, first, means::Function::List, Seq::empty(), s, Seq::empty(), nothing);
                assert(worth(w, empty, s, nothing));
                lemma_first_there(w, called, column, empty, s, v, nothing);
            }
        }
        r
    }

    /// The fields of the elements from one place to another.
    #[verus_spec(r =>
        requires
            from <= end <= ELEMENTS,
        ensures
            r@.len() == end - from,
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                ==> all_worth(w, r@, s, fields_between(q, name@, from as int, end as int)),
    )]
    pub(super) fn element_fields(
        &self,
        name: &str,
        cols: &Columns,
        (from, end): (u32, u32),
        at: ByteSpan,
    ) -> Vec<Term> {
        let mut values: Vec<Term> = Vec::new();
        let mut index = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= index <= end,
                values@.len() == index - from,
                forall|j: int, q: Asked, w: World, s: Scope|
                    #![trigger values@[j], self.place(*cols).sees(q, w, s)]
                    0 <= j < index - from && self.place(*cols).sees(q, w, s) ==> worth(w, values@[j], s, field(q, element_field(name@, from + j))),
            decreases end - index,
        ))]
        while index < end {
            let of = self.read(&field_at(name, index), cols, at).0;
            values.push(of);
            index += 1;
        }
        values
    }

    /// The values up to the first that is missing, as a list.
    #[verus_spec(r =>
        requires
            values@.len() < 0x1_0000_0000,
        ensures
            forall|w: World, s: Scope, of: Seq<Value>| #[trigger] all_worth(w, values@, s, of) && strings(of)
                ==> worth(w, r, s, before_gap(of)),
    )]
    pub(super) fn up_to_gap(&self, values: Vec<Term>, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = values@; }
        let there = self.all_there(&values, at);
        let no = self.falsehood(at);
        proof_decl! { let ghost (marks, wrong) = (there@, no); }
        let made = list_call("list", there);
        proof_decl! { let ghost all_marks = made; }
        let there = term(&self.s, made, at);
        proof_decl! { let ghost of_marks = there; }
        let args = vec![there, no];
        proof! { assert(args@ =~= seq![of_marks, wrong]); }
        let made = list_call("index_of", args);
        proof_decl! { let ghost found = made; }
        let gap_at = term(&self.s, made, at);
        proof_decl! { let ghost ends = gap_at; }
        let made = list_call("list", values);
        proof_decl! { let ghost all_values = made; }
        let list = term(&self.s, made, at);
        proof_decl! { let ghost of_values = list; }
        let first = self.whole(0, at);
        proof_decl! { let ghost start = first; }
        let args = vec![list, first, gap_at];
        proof! { assert(args@ =~= seq![of_values, start, ends]); }
        let made = list_call("slice", args);
        proof_decl! { let ghost cut = made; }
        let r = term(&self.s, made, at);
        proof! {
            letters!["list" "index_of" "slice"];
            assert("list"@.len() == 4 && "index_of"@.len() == 8 && "slice"@.len() == 5);
            assert forall|w: World, s: Scope, of: Seq<Value>| #[trigger] all_worth(w, given, s, of) && strings(of)
                implies worth(w, r, s, before_gap(of)) by {
                let n = gap(of, 0);
                lemma_gap(of, 0);
                lemma_list(w.env, flags(of));
                lemma_present_ahead(flags(of), flags(of).len() as int);
                assert(present(flags(of)) =~= flags(of)) by {
                    let kept = present(flags(of));
                    assert(kept.take(kept.len() as int) =~= kept);
                    assert(flags(of).take(flags(of).len() as int) =~= flags(of));
                }
                lemma_call_worth(w, all_marks, means::Function::List, marks, s, flags(of), Value::List(flags(of)));
                assert(worth(w, of_marks, s, Value::List(flags(of))));
                lemma_index(w.env, of);
                lemma_call_worth(w, found, means::Function::IndexOf, seq![of_marks, wrong], s,
                    seq![Value::List(flags(of)), Value::Bool(false)], Value::Int(n));
                assert(worth(w, ends, s, Value::Int(n)));
                lemma_list(w.env, of);
                lemma_present_ahead(of, n);
                lemma_call_worth(w, all_values, means::Function::List, given, s, of, Value::List(present(of)));
                assert(worth(w, of_values, s, Value::List(present(of))));
                lemma_slice(w.env, present(of), n);
                lemma_call_worth(w, cut, means::Function::Slice, seq![of_values, start, ends], s,
                    seq![Value::List(present(of)), Value::Int(0), Value::Int(n)], Value::List(present(of).take(n)));
            }
        }
        r
    }

    /// `false`, as a value.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Bool(false)),
    )]
    pub(super) fn falsehood(&self, at: ByteSpan) -> Term {
        let made = Term::constant(Constant::Bool(false));
        proof_decl! { let ghost constant = made; }
        let r = plain_term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Bool(false)) by {
                lemma_constant_worth(w, Constant::Bool(false), constant, s);
            }
        }
        r
    }

    /// Whether each of some values is there, and `false` behind the last.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, of: Seq<Value>| #[trigger] all_worth(w, values@, s, of) && strings(of)
                ==> all_worth(w, r@, s, flags(of)),
    )]
    fn all_there(&self, values: &[Term], at: ByteSpan) -> Vec<Term> {
        let mut there: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                there@.len() == i,
                forall|j: int, w: World, s: Scope, v: Value|
                    #![trigger there@[j], worth(w, values@[j], s, v)]
                    0 <= j < i && worth(w, values@[j], s, v) && one_string(v) ==> worth(w, there@[j], s, Value::Bool(!(v is Missing))),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            let flag = self.is_there(&values[i], at);
            there.push(flag);
            i += 1;
        }
        let last = self.falsehood(at);
        there.push(last);
        proof! {
            assert forall|w: World, s: Scope, of: Seq<Value>| #[trigger] all_worth(w, values@, s, of) && strings(of)
                implies all_worth(w, there@, s, flags(of)) by {
                assert forall|j: int| 0 <= j < there@.len() implies worth(w, #[trigger] there@[j], s, flags(of)[j]) by {
                    if j < values@.len() {
                        assert(worth(w, values@[j], s, of[j]) && one_string(of[j]));
                    }
                }
            }
        }
        there
    }

    /// Whether a value is there, as a value.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, *of, s, v) && one_string(v)
                ==> worth(w, r, s, Value::Bool(!(v is Missing))),
    )]
    pub(super) fn is_there(&self, of: &Term, at: ByteSpan) -> Term {
        let made = Predicate::present(of.again());
        let present = crate::placed::put(&self.s, made, at);
        proof_decl! { let ghost test = present; }
        let made = Term::bool(present);
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, *of, s, v) && one_string(v)
                implies worth(w, r, s, Value::Bool(!(v is Missing))) by {
                lemma_flag(w, r, test, *of, s, v);
            }
        }
        r
    }
}
