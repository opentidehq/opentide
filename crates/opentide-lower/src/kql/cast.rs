//! What `mv-expand … to typeof(T)` does with each element (#5243): the terms that make an
//! element the type it is asked as, and the rows once a `map` has set them. The rest of the
//! stage is in `kql::spread`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Fate, Scope, Stop, as_map, both, each, each_row};
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{
    Record, Text, Value, column, in_order as names_in_order, one, over, with,
};
use vstd::prelude::*;

use super::extended::lemma_set_fits;
use super::meaning::tables::expanded::{
    cells_at, expanded_row, listed_row, rows_expanded, typed_element,
};
use super::meaning::values::{as_written, asks, by_row, converted, type_name};
use super::meaning::{Asked, Tabled, loose};
use super::own::constant_in;
use super::rows::all_given;
use super::spread::{asked_as, name_of};
use super::tree::{Expand, Item};
use super::types::Type;
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::says_term;
use crate::profile::{Given, RowsSay};
use crate::told::applied::{
    lemma_column_there, lemma_same_columns, lemma_with_in_order, lemma_with_map,
};
use crate::told::outcomes::{Comes, comes, in_order, just, worth_any};

verus! {

// ------------------------------------------------------------------ the terms
/// Whether the elements of a list are asked as a type that is not any.
pub(in crate::kql) open spec fn is_cast(of: (Item, Option<Type>)) -> bool {
    !loose(asked_as(of.1))
}

/// How many of the first `k` lists are.
pub(in crate::kql) open spec fn casts_in(x: Expand, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        casts_in(x, (k - 1) as nat) + if is_cast(x.lists@[k - 1]) {
            1nat
        } else {
            0nat
        }
    }
}

/// That is said of the lists alone.
pub(in crate::kql) proof fn lemma_casts_in_alone(x: Expand, y: Expand, k: nat)
    requires
        x.lists == y.lists,
    ensures
        casts_in(x, k) == casts_in(y, k),
    decreases k,
{
    if k > 0 {
        lemma_casts_in_alone(x, y, (k - 1) as nat);
    }
}

/// Whether a term makes the element that stands under a name what the type asks of it. It reads
/// the column as it stands, so a list of one is a list to it.
pub(in crate::kql) open spec fn casts(rows: RowsSay, of: Term, name: Text, to: Type) -> bool {
    forall|q: Asked, w: World, at: Scope, el: Value|
        #![trigger asks(q, w, at), typed_element(q, to, el)]
        q.rows == rows && asks(q, w, at) && column(Value::Map(at.row), name) == el ==> worth_any(
            w,
            of,
            at,
            typed_element(q, to, el),
        )
}

/// Whether these are the terms of those of the first `n` lists whose elements are asked as a
/// type.
pub(in crate::kql) open spec fn are_casts(
    then: Seq<(String, Term)>,
    x: Expand,
    rows: RowsSay,
    n: nat,
) -> bool {
    &&& then.len() == casts_in(x, n)
    &&& forall|k: int|
        0 <= k < n && is_cast(#[trigger] x.lists@[k]) ==> is_cast_of(
            then[casts_in(x, k as nat) as int],
            x.lists@[k],
            rows,
        )
}

/// The same of one list.
pub(in crate::kql) open spec fn is_cast_of(
    one: (String, Term),
    of: (Item, Option<Type>),
    rows: RowsSay,
) -> bool {
    &&& one.0@ == name_of(of.0)
    &&& casts(rows, one.1, name_of(of.0), asked_as(of.1))
}

/// A column by its name comes to the element that it holds.
pub(in crate::kql) proof fn lemma_held(field: Term, name: Text, w: World, at: Scope, el: Value)
    requires
        forall|x: means_as::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means_as::Term::Field(name, None),
        one(column(Value::Map(at.row), name)) == el,
    ensures
        worth_any(w, field, at, just(el)),
{
    assert forall|x: means_as::Term| #[trigger] says_term(field.formal(), x) implies comes(
        w,
        x,
        at,
        just(el),
    ) by {
        super::distinct::lemma_field_here(w, name, at);
        reveal(comes);
        reveal(crate::told::gives);
    }
}

/// The same of a column as it stands.
proof fn lemma_as_held(field: Term, name: Text, w: World, at: Scope, el: Value)
    requires
        forall|x: means_as::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means_as::Term::Held(name, None),
        column(Value::Map(at.row), name) == el,
    ensures
        worth_any(w, field, at, just(el)),
{
    assert forall|x: means_as::Term| #[trigger] says_term(field.formal(), x) implies comes(
        w,
        x,
        at,
        just(el),
    ) by {
        super::distinct::lemma_held_here(w, name, at);
        reveal(comes);
        reveal(crate::told::gives);
    }
}

/// The term of the profile's row makes the element what the type asks.
pub(in crate::kql) proof fn lemma_cast_row(
    rows: RowsSay,
    field: Term,
    all: Seq<Given>,
    r: Term,
    name: Text,
    to: Type,
)
    requires
        !loose(to),
        to != Type::Str,
        all.len() == 1,
        all[0].term == field,
        all[0].test is None,
        forall|x: means_as::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means_as::Term::Held(name, None),
        forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, all, args)
                ==> worth_any(
                w,
                r,
                at,
                by_row(q, "conversion"@, "typeof::"@ + type_name(to), args),
            ),
    ensures
        casts(rows, r, name, to),
{
    assert forall|q: Asked, w: World, at: Scope, el: Value|
        #![trigger asks(q, w, at), typed_element(q, to, el)]
        q.rows == rows && asks(q, w, at) && column(Value::Map(at.row), name)
            == el implies worth_any(w, r, at, typed_element(q, to, el)) by {
        lemma_as_held(field, name, w, at, el);
        let args = seq![just(el)];
        assert(all_given(w, at, all, args));
    }
}

/// The term of `tostring` makes the element a text.
pub(in crate::kql) proof fn lemma_cast_text(rows: RowsSay, field: Term, r: Term, name: Text)
    requires
        constant_in(field) is None,
        forall|x: means_as::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means_as::Term::Held(name, None),
        forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, field, at, may)
                ==> worth_any(
                w,
                r,
                at,
                as_written(
                    converted(q, may, Type::Dyn, Type::Str),
                    Type::Dyn,
                    Type::Str,
                    constant_in(field),
                ),
            ),
    ensures
        casts(rows, r, name, Type::Str),
{
    assert forall|q: Asked, w: World, at: Scope, el: Value|
        #![trigger asks(q, w, at), typed_element(q, Type::Str, el)]
        q.rows == rows && asks(q, w, at) && column(Value::Map(at.row), name)
            == el implies worth_any(w, r, at, typed_element(q, Type::Str, el)) by {
        lemma_as_held(field, name, w, at, el);
    }
}

/// There are no more of them than there are lists before.
proof fn lemma_fewer(x: Expand, j: nat, k: nat)
    requires
        j <= k,
    ensures
        casts_in(x, j) <= casts_in(x, k),
    decreases k,
{
    if j < k {
        lemma_fewer(x, j, (k - 1) as nat);
    }
}

/// One before another has its place before it.
proof fn lemma_before(x: Expand, j: nat, k: nat)
    requires
        j < k,
        is_cast(x.lists@[j as int]),
    ensures
        casts_in(x, j) < casts_in(x, k),
{
    lemma_fewer(x, j + 1, k);
}

/// The term of one list more.
pub(in crate::kql) proof fn lemma_one_cast_more(
    before: Seq<(String, Term)>,
    then: Seq<(String, Term)>,
    x: Expand,
    rows: RowsSay,
    k: nat,
)
    requires
        k < x.lists@.len(),
        are_casts(before, x, rows, k),
        is_cast(x.lists@[k as int]),
        then.len() == before.len() + 1,
        then.drop_last() == before,
        is_cast_of(then.last(), x.lists@[k as int], rows),
    ensures
        are_casts(then, x, rows, k + 1),
{
    assert forall|i: int| 0 <= i < k + 1 && is_cast(#[trigger] x.lists@[i]) implies is_cast_of(
        then[casts_in(x, i as nat) as int],
        x.lists@[i],
        rows,
    ) by {
        if i < k {
            lemma_before(x, i as nat, k);
            assert(then[casts_in(x, i as nat) as int] == before[casts_in(x, i as nat) as int]);
        }
    }
}

/// A list whose elements are asked as no type adds none.
pub(in crate::kql) proof fn lemma_no_cast_more(
    then: Seq<(String, Term)>,
    x: Expand,
    rows: RowsSay,
    k: nat,
)
    requires
        k < x.lists@.len(),
        are_casts(then, x, rows, k),
        !is_cast(x.lists@[k as int]),
    ensures
        are_casts(then, x, rows, k + 1),
{
}

// ------------------------------------------------------------------ rows in turn
/// A function from a number on.
pub(in crate::kql) open spec fn from<T>(f: spec_fn(int) -> Fate<Seq<T>>, a: nat) -> spec_fn(
    int,
) -> Fate<Seq<T>> {
    |j: int| f(a + j)
}

/// Rows in turn do not stop for a row that goes.
pub(in crate::kql) proof fn lemma_never_a_row<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>)
    ensures
        each_row(n, f) != Err::<Seq<T>, Stop>(Stop::Row),
    decreases n,
{
    if n > 0 {
        lemma_never_a_row((n - 1) as nat, f);
    }
}

/// Some rows in turn are the first of them and then the others.
pub(in crate::kql) proof fn lemma_in_two<T>(a: nat, b: nat, f: spec_fn(int) -> Fate<Seq<T>>)
    ensures
        each_row(a + b, f) == match each_row(a, f) {
            Err(stop) => Err(stop),
            Ok(some) => match each_row(b, from(f, a)) {
                Err(stop) => Err(stop),
                Ok(more) => Ok(some + more),
            },
        },
    decreases b,
{
    if b == 0 {
        if let Ok(some) = each_row(a, f) {
            assert(some + Seq::<T>::empty() =~= some);
        }
    } else {
        let c = (b - 1) as nat;
        lemma_in_two(a, c, f);
        assert(from(f, a)(b - 1) == f(a + b - 1));
        assert((a + b - 1) as nat == a + c);
        if let (Ok(some), Ok(more), Ok(last)) = (
            each_row(a, f),
            each_row(c, from(f, a)),
            f(a + b - 1),
        ) {
            assert((some + more) + last =~= some + (more + last));
        }
    }
}

// ------------------------------------------------------------------ one row
/// The names of the lists among the first `k` whose elements are asked as a type.
pub(in crate::kql) open spec fn cast_names(x: Expand, k: nat) -> Seq<Text>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        let before = cast_names(x, (k - 1) as nat);
        if is_cast(x.lists@[k - 1]) {
            before.push(name_of(x.lists@[k - 1].0))
        } else {
            before
        }
    }
}

/// The names of terms with their values.
pub(in crate::kql) open spec fn named(names: Seq<Text>, values: Seq<Value>) -> Record {
    Seq::new(names.len(), |m: int| (names[m], values[m]))
}

/// What a row is once the elements that are asked as a type are: what the terms make of them,
/// or what stops one.
pub(in crate::kql) open spec fn cast_row(x: Expand, row: Record, fates: Seq<Fate<Value>>) -> Fate<
    Seq<Record>,
> {
    match in_order(fates) {
        Err(stop) => Err(stop),
        Ok(values) => Ok(seq![over(row, named(cast_names(x, x.lists@.len()), values))]),
    }
}

/// The elements of the lists at each place, those asked as a type as their terms make them.
pub(in crate::kql) open spec fn cells_cast(
    x: Expand,
    raw: Seq<Seq<Fate<Value>>>,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
) -> Seq<Seq<Fate<Value>>> {
    Seq::new(raw.len(), |k: int| column_cast(x, raw, fates, k))
}

pub(in crate::kql) open spec fn column_cast(
    x: Expand,
    raw: Seq<Seq<Fate<Value>>>,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    k: int,
) -> Seq<Fate<Value>> {
    Seq::new(
        raw[k].len(),
        |j: int|
            if is_cast(x.lists@[k]) {
                fates(j)[casts_in(x, k as nat) as int]
            } else {
                raw[k][j]
            },
    )
}

pub(in crate::kql) proof fn lemma_as_many_names(x: Expand, k: nat)
    ensures
        cast_names(x, k).len() == casts_in(x, k),
    decreases k,
{
    if k > 0 {
        lemma_as_many_names(x, (k - 1) as nat);
    }
}

/// The name of each at its place.
pub(in crate::kql) proof fn lemma_name_at(x: Expand, i: nat, k: nat)
    requires
        i < k,
        is_cast(x.lists@[i as int]),
    ensures
        casts_in(x, i) < cast_names(x, k).len(),
        cast_names(x, k)[casts_in(x, i) as int] == name_of(x.lists@[i as int].0),
    decreases k,
{
    lemma_as_many_names(x, k);
    lemma_as_many_names(x, (k - 1) as nat);
    if i < k - 1 {
        lemma_name_at(x, i, (k - 1) as nat);
    }
}

/// What stops the elements of all lists is what stops those that are asked as a type.
proof fn lemma_same_stop(
    x: Expand,
    k: nat,
    g: spec_fn(int) -> Fate<Value>,
    h: spec_fn(int) -> Fate<Value>,
)
    requires
        forall|i: int|
            0 <= i < k ==> if is_cast(x.lists@[i]) {
                #[trigger] g(i) == h(casts_in(x, i as nat) as int)
            } else {
                g(i) is Ok
            },
    ensures
        each(k, g) is Ok == each(casts_in(x, k), h) is Ok,
        each(k, g) is Err ==> each(k, g)->Err_0 == each(casts_in(x, k), h)->Err_0,
    decreases k,
{
    if k > 0 {
        lemma_same_stop(x, (k - 1) as nat, g, h);
        assert(g(k - 1) is Ok || is_cast(x.lists@[k - 1]));
    }
}

/// The last of the first `k` lists of a name.
pub(in crate::kql) open spec fn which(x: Expand, k: nat, c: Text) -> Option<int>
    decreases k,
{
    if k == 0 {
        None
    } else if name_of(x.lists@[k - 1].0) == c {
        Some(k - 1)
    } else {
        which(x, (k - 1) as nat, c)
    }
}

pub(in crate::kql) proof fn lemma_which(x: Expand, k: nat, c: Text)
    ensures
        match which(x, k, c) {
            Some(i) => 0 <= i < k && name_of(x.lists@[i].0) == c,
            None => forall|i: int| 0 <= i < k ==> name_of((#[trigger] x.lists@[i]).0) != c,
        },
    decreases k,
{
    if k > 0 {
        lemma_which(x, (k - 1) as nat, c);
    }
}

/// Whether the names of the lists are as a module has them, no two the same.
pub(in crate::kql) open spec fn names_apart(t: Tabled, x: Expand) -> bool {
    &&& t.stored == Map::<Text, Text>::empty()
    &&& forall|k: int|
        0 <= k < x.lists@.len() ==> super::meaning::tables::expanded::list_name(
            t,
            (#[trigger] x.lists@[k]).0,
        ) == Some(name_of(x.lists@[k].0)) && doubled(name_of(x.lists@[k].0)) == name_of(
            x.lists@[k].0,
        )
    &&& forall|i: int, k: int|
        0 <= i < k < x.lists@.len() ==> name_of((#[trigger] x.lists@[i]).0) != name_of(
            (#[trigger] x.lists@[k]).0,
        )
}

/// Whether the column of the numbers has a name that no list has.
pub(in crate::kql) open spec fn index_apart(x: Expand) -> bool {
    x.index matches Some(index) ==> doubled(index@) == index@ && forall|k: int|
        0 <= k < x.lists@.len() ==> name_of((#[trigger] x.lists@[k]).0) != index@
}

/// What a row with its first `k` lists set has under each name.
pub(in crate::kql) proof fn lemma_listed_map(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
)
    requires
        names_apart(t, x),
        k <= x.lists@.len(),
        names_in_order(row),
    ensures
        names_in_order(listed_row(t, x, row, cs, j, k)),
        forall|c: Text|
            #![trigger as_map(listed_row(t, x, row, cs, j, k)).contains_key(c)]
            {
                let made = as_map(listed_row(t, x, row, cs, j, k));
                &&& made.contains_key(c) == (which(x, k, c) is Some || as_map(row).contains_key(c))
                &&& made.contains_key(c) ==> made[c] == match which(x, k, c) {
                    Some(i) => cs[i][j]->Ok_0,
                    None => as_map(row)[c],
                }
            },
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_listed_map(t, x, row, cs, j, m);
        let before = listed_row(t, x, row, cs, j, m);
        let name = name_of(x.lists@[m as int].0);
        let v = cs[m as int][j]->Ok_0;
        assert(listed_row(t, x, row, cs, j, k) == with(before, name, v));
        lemma_with_in_order(before, name, v);
        lemma_with_map(before, name, v);
    }
}

/// What a row with the elements of the first `k` lists set that are asked as a type has under
/// each name.
proof fn lemma_cast_map(x: Expand, row: Record, values: Seq<Value>, k: nat)
    requires
        names_in_order(row),
        k <= x.lists@.len(),
        values.len() >= casts_in(x, k),
    ensures
        ({
            let r = over(row, named(cast_names(x, k), values));
            &&& names_in_order(r)
            &&& forall|c: Text|
                #![trigger as_map(r).contains_key(c)]
                {
                    let made = as_map(r);
                    let there = cast_at(x, k, c);
                    &&& made.contains_key(c) == (there is Some || as_map(row).contains_key(c))
                    &&& made.contains_key(c) ==> made[c] == match there {
                        Some(i) => values[casts_in(x, i as nat) as int],
                        None => as_map(row)[c],
                    }
                }
        }),
    decreases k,
{
    lemma_as_many_names(x, k);
    if k == 0 {
        assert(named(cast_names(x, 0), values) =~= Seq::empty());
    } else {
        let m = (k - 1) as nat;
        lemma_as_many_names(x, m);
        lemma_cast_map(x, row, values, m);
        let (now, was) = (named(cast_names(x, k), values), named(cast_names(x, m), values));
        if is_cast(x.lists@[m as int]) {
            let name = name_of(x.lists@[m as int].0);
            let v = values[casts_in(x, m) as int];
            assert(now.drop_last() =~= was);
            assert(now.last() == (name, v));
            lemma_with_in_order(over(row, was), name, v);
            lemma_with_map(over(row, was), name, v);
        } else {
            assert(now =~= was);
        }
    }
}

/// The last of the first `k` lists of a name whose elements are asked as a type.
spec fn cast_at(x: Expand, k: nat, c: Text) -> Option<int>
    decreases k,
{
    if k == 0 {
        None
    } else if is_cast(x.lists@[k - 1]) && name_of(x.lists@[k - 1].0) == c {
        Some(k - 1)
    } else {
        cast_at(x, (k - 1) as nat, c)
    }
}

/// Where no two lists have one name, it is the list of the name.
proof fn lemma_cast_at(t: Tabled, x: Expand, k: nat, c: Text)
    requires
        names_apart(t, x),
        k <= x.lists@.len(),
    ensures
        cast_at(x, k, c) == match which(x, k, c) {
            Some(i) => if is_cast(x.lists@[i]) {
                Some(i)
            } else {
                None
            },
            None => None,
        },
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_cast_at(t, x, m, c);
        lemma_which(x, m, c);
        if name_of(x.lists@[m as int].0) == c {
            if let Some(i) = which(x, m, c) {
                assert(name_of(x.lists@[i].0) != name_of(x.lists@[m as int].0));
            }
        }
    }
}

/// A row that a row expands to has each element under the name of its list.
pub(in crate::kql) proof fn lemma_element_there(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: int,
)
    requires
        names_apart(t, x),
        names_in_order(row),
        index_apart(x),
        0 <= k < x.lists@.len(),
    ensures
        ({
            let made = expanded_row(t, x, row, cs, j, x.lists@.len());
            column(Value::Map(made), name_of(x.lists@[k].0)) == cs[k][j]->Ok_0
        }),
{
    let n = x.lists@.len();
    let c = name_of(x.lists@[k].0);
    let listed = listed_row(t, x, row, cs, j, n);
    lemma_listed_map(t, x, row, cs, j, n);
    lemma_which(x, n, c);
    if let Some(i) = which(x, n, c) {
        if i != k {
            assert(name_of(x.lists@[i].0) != name_of(x.lists@[k].0));
        }
    }
    assert(as_map(listed).contains_key(c));
    if let Some(index) = x.index {
        lemma_with_in_order(listed, index@, Value::Int(j));
        lemma_with_map(listed, index@, Value::Int(j));
    }
    lemma_column_there(expanded_row(t, x, row, cs, j, n), c);
}

/// Setting the elements that are asked as a type over those as they are is setting them at once.
proof fn lemma_cast_over(
    t: Tabled,
    x: Expand,
    row: Record,
    raw: Seq<Seq<Fate<Value>>>,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    values: Seq<Value>,
)
    requires
        names_apart(t, x),
        names_in_order(row),
        index_apart(x),
        values.len() == casts_in(x, x.lists@.len()),
        forall|k: int|
            0 <= k < x.lists@.len() ==> (#[trigger] cs[k])[j]->Ok_0 == if is_cast(x.lists@[k]) {
                values[casts_in(x, k as nat) as int]
            } else {
                raw[k][j]->Ok_0
            },
    ensures
        ({
            let n = x.lists@.len();
            over(expanded_row(t, x, row, raw, j, n), named(cast_names(x, n), values))
                == expanded_row(t, x, row, cs, j, n)
        }),
{
    let n = x.lists@.len();
    let (a, b) = (listed_row(t, x, row, raw, j, n), listed_row(t, x, row, cs, j, n));
    lemma_listed_map(t, x, row, raw, j, n);
    lemma_listed_map(t, x, row, cs, j, n);
    let (one, two) = (expanded_row(t, x, row, raw, j, n), expanded_row(t, x, row, cs, j, n));
    if let Some(index) = x.index {
        lemma_with_in_order(a, index@, Value::Int(j));
        lemma_with_map(a, index@, Value::Int(j));
        lemma_with_in_order(b, index@, Value::Int(j));
        lemma_with_map(b, index@, Value::Int(j));
    }
    lemma_cast_map(x, one, values, n);
    let made = over(one, named(cast_names(x, n), values));
    assert forall|c: Text| #[trigger]
        as_map(made).contains_key(c) == as_map(two).contains_key(c) && (as_map(made).contains_key(c)
            ==> as_map(made)[c] == as_map(two)[c]) by {
        lemma_cast_at(t, x, n, c);
        lemma_which(x, n, c);
        assert(as_map(a).contains_key(c) == as_map(b).contains_key(c));
        if let Some(i) = which(x, n, c) {
            assert(cs[i][j]->Ok_0 == if is_cast(x.lists@[i]) {
                values[casts_in(x, i as nat) as int]
            } else {
                raw[i][j]->Ok_0
            });
        }
    }
    assert(as_map(made) =~= as_map(two));
    lemma_same_columns(made, two);
}

/// What a row is once its elements are asked as their types is the row that the meaning has at
/// the place, or its stop.
pub(in crate::kql) proof fn lemma_cast_row_is(
    t: Tabled,
    x: Expand,
    row: Record,
    raw: Seq<Seq<Fate<Value>>>,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    j: int,
)
    requires
        names_apart(t, x),
        names_in_order(row),
        index_apart(x),
        raw.len() == x.lists@.len(),
        forall|k: int| 0 <= k < raw.len() ==> 0 <= j < (#[trigger] raw[k]).len() && raw[k][j] is Ok,
        fates(j).len() == casts_in(x, x.lists@.len()),
    ensures
        cast_row(x, expanded_row(t, x, row, raw, j, x.lists@.len()), fates(j)) == rows_expanded(
            t,
            x,
            row,
            cells_cast(x, raw, fates),
            x.lists@.len(),
        )(j),
{
    let n = x.lists@.len();
    let cs = cells_cast(x, raw, fates);
    let all = cells_at(cs, j, n);
    let (g, h) = (|i: int| all[i], |i: int| fates(j)[i]);
    assert forall|i: int| 0 <= i < n implies if is_cast(x.lists@[i]) {
        #[trigger] g(i) == h(casts_in(x, i as nat) as int)
    } else {
        g(i) is Ok
    } by {
        assert(cs[i] == column_cast(x, raw, fates, i));
        assert(raw[i][j] is Ok);
    }
    lemma_same_stop(x, n, g, h);
    assert(in_order(all) == each(n, g));
    assert(in_order(fates(j)) == each(casts_in(x, n), h));
    if let Ok(values) = in_order(fates(j)) {
        lemma_values(fates(j));
        assert forall|k: int| 0 <= k < n implies (#[trigger] cs[k])[j]->Ok_0 == if is_cast(
            x.lists@[k],
        ) {
            values[casts_in(x, k as nat) as int]
        } else {
            raw[k][j]->Ok_0
        } by {
            assert(cs[k] == column_cast(x, raw, fates, k));
            assert(raw[k][j] is Ok);
            if is_cast(x.lists@[k]) {
                lemma_before(x, k as nat, n);
            }
        }
        lemma_cast_over(t, x, row, raw, cs, j, values);
    }
}

/// The values in order are those of each.
pub(in crate::kql) proof fn lemma_values(fates: Seq<Fate<Value>>)
    ensures
        in_order(fates) matches Ok(values) ==> values.len() == fates.len() && forall|i: int|
            0 <= i < fates.len() ==> #[trigger] fates[i] == Ok::<Value, Stop>(values[i]),
{
    lemma_each_value(fates, fates.len());
}

proof fn lemma_each_value(fates: Seq<Fate<Value>>, n: nat)
    requires
        n <= fates.len(),
    ensures
        each(n, |i: int| fates[i]) matches Ok(values) ==> values.len() == n && forall|i: int|
            0 <= i < n ==> #[trigger] fates[i] == Ok::<Value, Stop>(values[i]),
    decreases n,
{
    if n > 0 {
        lemma_each_value(fates, (n - 1) as nat);
    }
}

} // verus!
