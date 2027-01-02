//! `mv-expand … to typeof(T)` of `dynamic` columns by their names (#5243): the elements of a
//! list that is asked as a type are made that, each as it stands in the list.
//!
//! The expansion gives a list of one as its element, and KQL gives null for one where a number
//! is asked (#6022). So the lowering keeps each such list in a column of its own beside the
//! elements, takes each element out of it by its number, and then casts it. Where the query
//! gives the number no column, it has one of its own until the end.
//!
//! What a row gives so is what the meaning says of it, with no word on lists of one
//! ([`covers_kept`]). The rest of the stage is in `kql::spread` and `kql::cast`.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::member;
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, as_map, each_row};
use opentide_semantics::function::{call, function, some_missing, type_name as kind_of};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::test::{compare, compared_with, stands_for, test, tested_as};
use opentide_semantics::text::fits;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{
    Record, Text, Value, column, holds, in_order as names_in_order, key, one, over, with,
};
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

use super::Kql;
use super::cast::{
    are_casts, cast_names, cast_row, casts_in, index_apart, is_cast, lemma_listed_map,
    lemma_values, lemma_which, named as with_names, names_apart, which,
};
use super::computed::covers_computed;
use super::computed::{as_list, hides_as};
use super::frame::known;
use super::hidden::{dropped_all, hidden, lemma_dropped, lemma_dropped_each, lemma_hidden_plain};
use super::limited::{asks_before, lemma_limit_tells};
use super::meaning::tables::expanded::{elements, expanded_columns};
use super::meaning::tables::expanded::{expanded, placed};
use super::meaning::tables::rows::has_column;
use super::meaning::{Asked, Tabled, found};
use super::spread::{
    are_lists, casts_here, cells_held, column_held, column_stands, held, held_table, index_of,
    is_filter, is_list, lemma_apart, lemma_casts_here, lemma_cells, lemma_columns,
    lemma_each_alone, lemma_fit_alike, lemma_held_meant, lemma_is, lemma_one_list, lemma_read_node,
    lemma_stand_rows, limit_of, list_of, made_at, meant_element, meant_lists, members, name_of,
    names_well, none_cast, opening, sets_casts, spread_columns, stand_row, standing, texts_there,
    with_number,
};
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, runs, sees, stands, stood, walks_stage,
};
use super::tree::Expand;
use super::tree::{Does, Gives, Says, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::{lemma_replaces, lemma_sets, says_map};
use crate::esql::value::doubled;
use crate::form::{Predicate, Term, Value as _};
use crate::made::nodes::{is_node, lemma_adds_one, lemma_map_says};
use crate::made::{each, each_pair, put_in, says, says_plan, says_term};
use crate::profile::RowsSay;
use crate::told::alike;
use crate::told::applied::{
    lemma_column_there, lemma_keys, lemma_less_map, lemma_over_in_order, lemma_over_union,
    lemma_same_columns, lemma_staying_dropped, lemma_with_in_order, lemma_with_map,
};
use crate::told::exact::{comes_to, lemma_test_comes};
use crate::told::expanded::{
    self as node, Opening, cell, count, count_all, element_at, limited, lists_of, row_at, set_at,
    spread,
};
use crate::told::many::lemma_call_gives;
use crate::told::rows::{lemma_each_row_alike, lemma_map_each, mapped, set_fates, set_on};
use crate::told::{gives as term_gives, tells};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether the lowering reads each list as the column that it is, some asked as a type, and may
/// keep each in a column of its own: one whose name no column and no list has.
pub(in crate::kql) open spec fn are_kept(columns: Seq<(Text, Type)>, x: Expand) -> bool {
    &&& are_lists(columns, x)
    &&& !none_cast(x)
    &&& forall|k: int| 0 <= k < x.lists@.len() ==> !has_column(columns, #[trigger] hides_as(x, k))
    &&& forall|j: int, k: int|
        0 <= j < x.lists@.len() && 0 <= k < x.lists@.len() ==> name_of((#[trigger] x.lists@[j]).0)
            != #[trigger] hides_as(
            x,
            k,
        )
    // An element that a later stage makes rows of has its list kept too, which is no part of
    // this plan.
    &&& forall|k: int|
        0 <= k < x.lists@.len() && !is_cast(#[trigger] x.lists@[k]) ==> !x.later@.map_values(
            |n: String| n@,
        ).contains(name_of(x.lists@[k].0))
}

/// Whether a name is not one that a hidden column's name starts.
pub(in crate::kql) open spec fn no_hidden_prefix(name: Text) -> bool {
    !(name.len() >= "list::"@.len() && name.take("list::"@.len() as int) == "list::"@)
}

/// Whether the proof covers such an `mv-expand` of a table. No row holds a value under the name
/// of a hidden column, and none is asked about lists of one.
pub(in crate::kql) open spec fn covers_kept(q: Asked, t: Tabled, x: Expand) -> bool {
    &&& are_kept(t.columns, x)
    &&& names_well(t, x)
    &&& texts_there(q, t, x)
    &&& forall|k: int|
        0 <= k < x.lists@.len() ==> no_hidden_prefix(list_of((#[trigger] x.lists@[k]).0)->0)
    &&& forall|rows: Seq<Record>, i: int, k: int|
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() && 0 <= k < x.lists@.len()
            ==> fits((#[trigger] elements(held(x, rows[i], k), false)).len() as int)
    &&& x.index matches Some(index) ==> forall|k: int|
        0 <= k < x.lists@.len() ==> index@ != #[trigger] hides_as(x, k)
    &&& x.index is None ==> {
        &&& !has_column(t.columns, hidden())
        &&& forall|k: int|
            0 <= k < x.lists@.len() ==> name_of((#[trigger] x.lists@[k]).0) != hidden()
        &&& forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() ==> !holds(
                #[trigger] rows[i],
                hidden(),
            )
    }
    &&& forall|rows: Seq<Record>, i: int, k: int|
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() && 0 <= k < x.lists@.len()
            ==> !#[trigger] holds(rows[i], hides_as(x, k))
}

// ------------------------------------------------------------------ the names
/// What `f` says of each of the first `k` lists whose elements are asked as a type.
pub(in crate::kql) open spec fn of_casts<A>(x: Expand, k: nat, f: spec_fn(int) -> A) -> Seq<A>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        let before = of_casts(x, (k - 1) as nat, f);
        if is_cast(x.lists@[k - 1]) {
            before.push(f(k - 1))
        } else {
            before
        }
    }
}

/// There is one for each such list, at its place.
pub(in crate::kql) proof fn lemma_of_casts<A>(x: Expand, k: nat, f: spec_fn(int) -> A)
    ensures
        of_casts(x, k, f).len() == casts_in(x, k),
        forall|i: int|
            0 <= i < k && is_cast(#[trigger] x.lists@[i]) ==> casts_in(x, i as nat) < casts_in(x, k)
                && of_casts(x, k, f)[casts_in(x, i as nat) as int] == f(i),
    decreases k,
{
    if k > 0 {
        let b = (k - 1) as nat;
        lemma_of_casts(x, b, f);
    }
}

/// The list that has a place among the casts.
proof fn lemma_nth_cast(x: Expand, k: nat, m: int) -> (i: int)
    requires
        0 <= m < casts_in(x, k),
    ensures
        0 <= i < k,
        is_cast(x.lists@[i]),
        casts_in(x, i as nat) == m,
    decreases k,
{
    let b = (k - 1) as nat;
    if m < casts_in(x, b) {
        lemma_nth_cast(x, b, m)
    } else {
        b as int
    }
}

/// The names of the hidden columns.
pub(in crate::kql) open spec fn hidden_texts(x: Expand) -> Seq<Text> {
    of_casts(x, x.lists@.len(), |i: int| hides_as(x, i))
}

/// A module has such a name as it is, and it is not that of the number's hidden column.
proof fn lemma_plain_hidden(name: Text)
    ensures
        doubled(as_list(name)) == as_list(name),
        as_list(name) != hidden(),
{
    reveal_strlit("list::");
    reveal_strlit("index::1");
    assert(as_list(name)[0] == 'l');
    assert(hidden()[0] == 'i');
}

/// Two lists of two names have two hidden names.
proof fn lemma_hidden_apart(x: Expand, i: int, k: int)
    requires
        name_of(x.lists@[i].0) != name_of(x.lists@[k].0),
    ensures
        hides_as(x, i) != hides_as(x, k),
{
    reveal_strlit("list::");
    let (a, b) = (name_of(x.lists@[i].0), name_of(x.lists@[k].0));
    if as_list(a) == as_list(b) {
        assert(a =~= as_list(a).skip("list::"@.len() as int));
        assert(b =~= as_list(b).skip("list::"@.len() as int));
    }
}

// ------------------------------------------------------------------ the terms
/// Whether a test asks if a column holds a list, as it stands.
pub(crate) open spec fn asks_list(p: means_as::Test, list: Text) -> bool {
    &&& p.test matches means_as::Term::Call(f, args, false) && f == means_as::Function::TypeOf
        && args.len() == 1 && args[0] == means_as::Term::Held(list, None)
    &&& p.values.len() == 1 && p.values[0] == means_as::Term::Const(Value::Str("list"@))
    &&& p.op is Eq && p.case == means_as::Choice::Set(opentide_semantics::words::Case::Exact)
    &&& p.convert is None
    &&& p.elements == means_as::Choice::Set(opentide_semantics::words::Elements::Any)
    &&& p.matches == means_as::Choice::Set(opentide_semantics::words::Quantor::Any)
    &&& p.negated == means_as::Choice::Set(false)
    &&& p.missing == means_as::Choice::Set(Truth::False)
    &&& p.both_missing == p.missing
}

/// Whether a term is the element of a kept list at the place that `index` has, and where no list
/// is kept, what stands under `name`.
pub(crate) open spec fn is_element_term(
    t: means_as::Term,
    list: Text,
    index: Text,
    name: Text,
) -> bool {
    t matches means_as::Term::Choose(cases, Some(other)) && *other == means_as::Term::Held(
        name,
        None,
    ) && cases.len() == 1 && (cases[0].1 matches means_as::Term::Call(f, args, false) && f
        == means_as::Function::Get && args.len() == 2 && args[0] == means_as::Term::Held(list, None)
        && args[1] == means_as::Term::Field(index, None)) && (
    cases[0].0 matches means_as::Predicate::Test(p) && asks_list(p, list))
}

/// What that term gives of a row.
pub(in crate::kql) open spec fn element_of(
    row: Record,
    list: Text,
    index: Text,
    name: Text,
) -> Value {
    let kept = column(Value::Map(row), list);
    if kept is List {
        opentide_semantics::function::get(kept, one(column(Value::Map(row), index)))
    } else {
        column(Value::Map(row), name)
    }
}

/// The test for a list is true of the type of one, and of nothing else.
proof fn lemma_list_type(w: World, p: means_as::Test, list: Text, v: Value)
    requires
        asks_list(p, list),
    ensures
        test(
            w.env,
            w.module.tokenizers,
            p,
            if v is Missing {
                v
            } else {
                Value::Str(kind_of(v))
            },
            seq![Value::Str("list"@)],
        ) == (if v is List {
            Truth::True
        } else {
            Truth::False
        }),
{
    reveal_strlit("list");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("map");
    assert("list"@.len() == 4 && "bool"@.len() == 4 && "int"@.len() == 3 && "real"@.len() == 4
        && "string"@.len() == 6 && "time"@.len() == 4 && "duration"@.len() == 8 && "ip"@.len() == 2
        && "map"@.len() == 3);
    assert("list"@[0] == 'l' && "bool"@[0] == 'b' && "real"@[0] == 'r' && "time"@[0] == 't');
    let word = Value::Str("list"@);
    let values = seq![word];
    let tested = if v is Missing {
        v
    } else {
        Value::Str(kind_of(v))
    };
    reveal(opentide_semantics::test::test);
    reveal(opentide_semantics::test::compare);
    reveal_with_fuel(key, 2);
    let how = opentide_semantics::words::Elements::Any;
    assert(values.map_values(|x: Value| stands_for(x)) =~= seq![seq![word]]) by {
        assert(stands_for(word) =~= seq![word]);
    }
    seq![seq![word]].lemma_flatten_one_element();
    let against = compared_with(values, how);
    assert(against =~= seq![word]);
    assert(tested_as(tested, how) == tested);
    let all = against.map_values(|x: Value| compare(w.env, w.module.tokenizers, p, tested, x));
    let said = compare(w.env, w.module.tokenizers, p, tested, word);
    assert(said == if v is Missing {
        Truth::Unknown
    } else if v is List {
        Truth::True
    } else {
        Truth::False
    });
    assert(all =~= seq![said]);
    assert(seq![said][0] == said);
}

/// The term of an element gives it.
proof fn lemma_element_gives(
    w: World,
    t: means_as::Term,
    list: Text,
    index: Text,
    name: Text,
    at: Scope,
)
    requires
        is_element_term(t, list, index, name),
    ensures
        term_gives(w, t, at, element_of(at.row, list, index, name)),
{
    let v = column(Value::Map(at.row), list);
    if let means_as::Term::Choose(cases, Some(other)) = t {
        if let means_as::Predicate::Test(p) = cases[0].0 {
            let type_said = if v is Missing {
                v
            } else {
                Value::Str(kind_of(v))
            };
            super::distinct::lemma_held_here(w, list, at);
            if let means_as::Term::Call(g, looked, e) = p.test {
                assert(looked =~= seq![means_as::Term::Held(list, None)]);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                    call(w.env, g, seq![v], e, inner) == Ok::<Value, Stop>(type_said) by {
                    reveal(call);
                    reveal(function);
                    let one_of = seq![v];
                    assert(one_of[0] == v);
                    assert(v is Missing == some_missing(one_of));
                }
                lemma_call_gives(w, g, looked, e, at, seq![v], type_said);
            }
            let word = Value::Str("list"@);
            lemma_constant_gives(w, word, at);
            lemma_test_comes(w, p, at, type_said, seq![word]);
            lemma_list_type(w, p, list, v);
            reveal(comes_to);
            reveal(tells);
            assert(tells(w, cases[0].0, at, v is List));
        }
        let i = one(column(Value::Map(at.row), index));
        if v is List {
            super::distinct::lemma_field_here(w, index, at);
            if let means_as::Term::Call(f, args, e) = cases[0].1 {
                let got = opentide_semantics::function::get(v, i);
                let two = seq![v, i];
                assert(args =~= seq![args[0], args[1]]);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                    call(w.env, f, two, e, inner) == Ok::<Value, Stop>(got) by {
                    reveal(call);
                    reveal(function);
                    assert(two[0] == v && two[1] == i);
                    if some_missing(two) {
                        let m = choose|m: int| 0 <= m < two.len() && (#[trigger] two[m]) is Missing;
                        assert(m == 1);
                        assert(got is Missing);
                    }
                }
                lemma_call_gives(w, f, args, e, at, two, got);
            }
        } else {
            super::distinct::lemma_held_here(w, name, at);
        }
        crate::told::algebra::lemma_choose_gives(
            w,
            cases,
            Some(other),
            at,
            if v is List {
                0int
            } else {
                1int
            },
            seq![v is List],
            element_of(at.row, list, index, name),
        );
    }
}

/// A constant gives what it is.
proof fn lemma_constant_gives(w: World, v: Value, at: Scope)
    ensures
        term_gives(w, means_as::Term::Const(v), at, v),
{
    reveal(term_gives);
    reveal(term);
}

// ------------------------------------------------------------------ what the lowering makes
/// Whether these terms set each kept list, in a column of its own.
pub(in crate::kql) open spec fn are_held(set: Seq<(String, Term)>, x: Expand, k: nat) -> bool {
    &&& set.len() == casts_in(x, k)
    &&& forall|i: int|
        0 <= i < k && is_cast(#[trigger] x.lists@[i]) ==> {
            let of = set[casts_in(x, i as nat) as int];
            &&& of.0@ == hides_as(x, i)
            &&& forall|y: means_as::Term| #[trigger]
                says_term(of.1.formal(), y) ==> y == means_as::Term::Held(
                    list_of(x.lists@[i].0)->0,
                    None,
                )
        }
}

/// The column that the elements of a list come out of: of a kept one the hidden one.
pub(in crate::kql) open spec fn source_of(x: Expand, k: int) -> Text {
    if is_cast(x.lists@[k]) {
        hides_as(x, k)
    } else {
        list_of(x.lists@[k].0)->0
    }
}

/// Whether these are the pairs of all lists.
pub(in crate::kql) open spec fn are_kept_pairs(pairs: Seq<(String, String)>, x: Expand) -> bool {
    &&& pairs.len() == x.lists@.len()
    &&& forall|k: int|
        0 <= k < pairs.len() ==> (#[trigger] pairs[k]).0@ == source_of(x, k) && pairs[k].1@
            == name_of(x.lists@[k].0)
}

/// Whether these terms set each element of a kept list as it stands in that list.
pub(in crate::kql) open spec fn are_elements(
    made: Seq<(String, Term)>,
    x: Expand,
    place: Text,
    k: nat,
) -> bool {
    &&& made.len() == casts_in(x, k)
    &&& forall|i: int|
        0 <= i < k && is_cast(#[trigger] x.lists@[i]) ==> {
            let of = made[casts_in(x, i as nat) as int];
            &&& of.0@ == name_of(x.lists@[i].0)
            &&& forall|y: means_as::Term| #[trigger]
                says_term(of.1.formal(), y) ==> is_element_term(
                    y,
                    hides_as(x, i),
                    place,
                    name_of(x.lists@[i].0),
                )
        }
}

/// Whether `y` is the stage with its number in a column: the one of the query, or a hidden one.
pub(in crate::kql) open spec fn numbered_as(x: Expand, y: Expand) -> bool {
    &&& y == (Expand { index: y.index, ..x })
    &&& y.index is Some
    &&& x.index is Some ==> y == x
    &&& x.index is None ==> y.index->0@ == hidden()
}

/// The columns that are taken away at the end.
pub(in crate::kql) open spec fn gone_of(x: Expand) -> Seq<Text> {
    match x.index {
        Some(_) => hidden_texts(x),
        None => hidden_texts(x).push(hidden()),
    }
}

/// Whether the plans are the stage's, one over the other.
pub(in crate::kql) open spec fn kept_by(
    from: formal::Json,
    to: formal::Json,
    x: Expand,
    y: Expand,
    rows: RowsSay,
    set: Seq<(String, Term)>,
    pairs: Seq<(String, String)>,
    made: Seq<(String, Term)>,
    then: Seq<(String, Term)>,
    gone: Seq<String>,
    a: formal::Json,
    b: formal::Json,
    c: formal::Json,
    d: formal::Json,
) -> bool {
    let n = y.lists@.len();
    &&& are_held(set, y, n)
    &&& are_kept_pairs(pairs, y)
    &&& are_elements(made, y, y.index->0@, n)
    &&& are_casts(then, y, rows, n)
    &&& gone.map_values(|s: String| s@) == gone_of(x)
    &&& is_node(a, "map"@, seq![("input"@, from), ("set"@, each_pair(set))])
    &&& is_node(b, "expand"@, members(a, pairs, index_of(y)))
    &&& match limit_of(y) {
        None => c == b,
        Some(m) => exists|of: Predicate| #[trigger]
            is_filter(c, b, of) && asks_before(of, y.index->0@, m as i64),
    }
    &&& is_node(d, "map"@, seq![("input"@, c), ("set"@, each_pair(made))])
    &&& is_node(to, "map"@, seq![("input"@, d), ("set"@, each_pair(then)), ("drop"@, each(gone))])
}

/// Whether a plan is the lowering of the stage over another.
pub(in crate::kql) open spec fn is_kept_plan(
    from: formal::Json,
    to: formal::Json,
    x: Expand,
    rows: RowsSay,
) -> bool {
    exists|
        y: Expand,
        set: Seq<(String, Term)>,
        pairs: Seq<(String, String)>,
        made: Seq<(String, Term)>,
        then: Seq<(String, Term)>,
        gone: Seq<String>,
        a: formal::Json,
        b: formal::Json,
        c: formal::Json,
        d: formal::Json,
    |
        numbered_as(x, y) && #[trigger] kept_by(
            from,
            to,
            x,
            y,
            rows,
            set,
            pairs,
            made,
            then,
            gone,
            a,
            b,
            c,
            d,
        )
}

/// Whether a table has a row for each element of the lists of another, made so.
pub(in crate::kql) open spec fn is_kept(from: Table, to: Table, x: Expand, rows: RowsSay) -> bool {
    &&& super::frame::known(to.columns@) == match x.index {
        Some(index) => super::meaning::tables::rows::set_column(
            spread_columns(super::frame::known(from.columns@), x, x.lists@.len()),
            index@,
            Type::Long,
        ),
        None => spread_columns(super::frame::known(from.columns@), x, x.lists@.len()),
    }
    &&& to.open == from.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& to.split == from.split
    &&& is_kept_plan(from.plan.formal(), to.plan.formal(), x, rows)
}

// ------------------------------------------------------------------ one row
/// What the node is told.
spec fn kept_opening(x: Expand) -> Opening {
    Opening {
        columns: Seq::new(x.lists@.len(), |k: int| (source_of(x, k), name_of(x.lists@[k].0))),
        index: index_of(x),
        missing: DropKeep::Keep,
        empty: DropKeep::Drop,
        maps: Maps::Entries,
        most: limit_of(x),
    }
}

/// What the kept lists of a row hold.
spec fn held_values(x: Expand, row: Record) -> Seq<Value> {
    of_casts(x, x.lists@.len(), |i: int| held(x, row, i))
}

/// A row with its lists kept.
spec fn lifted(x: Expand, t: Tuple) -> Tuple {
    Tuple { row: over(t.row, with_names(hidden_texts(x), held_values(x, t.row))), ..t }
}

/// What the terms of the elements give of a row of the node.
spec fn element_values(x: Expand, row: Record) -> Seq<Value> {
    of_casts(
        x,
        x.lists@.len(),
        |i: int| element_of(row, hides_as(x, i), x.index->0@, name_of(x.lists@[i].0)),
    )
}

/// A row with each element as it stands in its list.
spec fn taken_out(x: Expand, row: Record) -> Record {
    over(row, with_names(cast_names(x, x.lists@.len()), element_values(x, row)))
}

/// The names of the casts are those of the lists.
proof fn lemma_cast_names_of(x: Expand, k: nat)
    ensures
        cast_names(x, k) == of_casts(x, k, |i: int| name_of(x.lists@[i].0)),
    decreases k,
{
    if k > 0 {
        lemma_cast_names_of(x, (k - 1) as nat);
    }
}

/// A record whose names are each there once has each name with its value.
proof fn lemma_named_map(r: Record)
    requires
        forall|i: int, j: int| 0 <= i < j < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[j]).0,
    ensures
        forall|i: int|
            0 <= i < r.len() ==> as_map(r).contains_key((#[trigger] r[i]).0) && as_map(r)[r[i].0]
                == r[i].1,
        forall|c: Text| #[trigger]
            as_map(r).contains_key(c) ==> exists|i: int|
                0 <= i < r.len() && (#[trigger] r[i]).0 == c,
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[j]).0 by {
            assert(rest[i] == r[i] && rest[j] == r[j]);
        }
        lemma_named_map(rest);
        assert forall|i: int| 0 <= i < r.len() implies as_map(r).contains_key((#[trigger] r[i]).0)
            && as_map(r)[r[i].0] == r[i].1 by {
            if i < rest.len() {
                assert(rest[i] == r[i]);
                assert(r[i].0 != r[r.len() - 1].0);
            }
        }
        assert forall|c: Text| #[trigger] as_map(r).contains_key(c) implies exists|i: int|
            0 <= i < r.len() && (#[trigger] r[i]).0 == c by {
            if c == r.last().0 {
                assert(r[r.len() - 1].0 == c);
            } else {
                assert(as_map(rest).contains_key(c));
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == c;
                assert(r[i].0 == c);
            }
        }
    }
}

/// A row with the values of the casts over it, each under a name of its own.
proof fn lemma_over_casts(
    row: Record,
    x: Expand,
    name: spec_fn(int) -> Text,
    value: spec_fn(int) -> Value,
)
    requires
        names_in_order(row),
        forall|i: int, j: int|
            0 <= i < j < x.lists@.len() ==> #[trigger] name(i) != #[trigger] name(j),
    ensures
        ({
            let n = x.lists@.len();
            let r = over(row, with_names(of_casts(x, n, name), of_casts(x, n, value)));
            &&& names_in_order(r)
            &&& forall|i: int|
                0 <= i < n && is_cast(#[trigger] x.lists@[i]) ==> as_map(r).contains_key(name(i))
                    && as_map(r)[name(i)] == value(i)
            &&& forall|c: Text|
                (forall|i: int| 0 <= i < n && is_cast(#[trigger] x.lists@[i]) ==> name(i) != c)
                    ==> (#[trigger] as_map(r).contains_key(c)) == as_map(row).contains_key(c) && (
                as_map(r).contains_key(c) ==> as_map(r)[c] == as_map(row)[c])
        }),
{
    let n = x.lists@.len();
    let (names, values) = (of_casts(x, n, name), of_casts(x, n, value));
    let set = with_names(names, values);
    lemma_of_casts(x, n, name);
    lemma_of_casts(x, n, value);
    assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
    #[trigger] set[b]).0 by {
        let i = lemma_nth_cast(x, n, a);
        let j = lemma_nth_cast(x, n, b);
        if j < i {
            lemma_fewer(x, j as nat, i as nat);
        }
        assert(i < j);
        assert(name(i) != name(j));
    }
    lemma_named_map(set);
    lemma_over_union(row, set);
    lemma_over_in_order(row, set);
    assert forall|i: int| 0 <= i < n && is_cast(#[trigger] x.lists@[i]) implies as_map(
        over(row, set),
    ).contains_key(name(i)) && as_map(over(row, set))[name(i)] == value(i) by {
        let m = casts_in(x, i as nat) as int;
        assert(set[m] == (name(i), value(i)));
    }
    assert forall|c: Text|
        (forall|i: int| 0 <= i < n && is_cast(#[trigger] x.lists@[i]) ==> name(i) != c) implies !(
    #[trigger] as_map(set).contains_key(c)) by {
        if as_map(set).contains_key(c) {
            let m = choose|m: int| 0 <= m < set.len() && (#[trigger] set[m]).0 == c;
            let i = lemma_nth_cast(x, n, m);
            assert(name(i) == c);
        }
    }
}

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

/// What is asked of the stage with its number.
spec fn is_kept_stage(t: Tabled, y: Expand) -> bool {
    &&& are_lists(t.columns, y)
    &&& names_apart(t, y)
    &&& index_apart(y)
    &&& y.index matches Some(index) && (forall|k: int|
        0 <= k < y.lists@.len() ==> index@ != #[trigger] hides_as(y, k))
    &&& forall|j: int, k: int|
        0 <= j < y.lists@.len() && 0 <= k < y.lists@.len() ==> name_of((#[trigger] y.lists@[j]).0)
            != #[trigger] hides_as(y, k)
    &&& forall|k: int| 0 <= k < y.lists@.len() ==> !has_column(t.columns, #[trigger] hides_as(y, k))
    &&& forall|k: int|
        0 <= k < y.lists@.len() ==> no_hidden_prefix(list_of((#[trigger] y.lists@[k]).0)->0)
}

/// The column that a list is is no hidden one and no list's name.
proof fn lemma_column_plain(t: Tabled, y: Expand, i: int)
    requires
        is_kept_stage(t, y),
        0 <= i < y.lists@.len(),
    ensures
        forall|k: int|
            0 <= k < y.lists@.len() ==> list_of(y.lists@[i].0)->0 != #[trigger] hides_as(y, k),
{
    assert(super::spread::is_list(t.columns, y.lists@[i]));
    let c = list_of(y.lists@[i].0)->0;
    super::beside::lemma_found_has(t.columns, c);
    assert(has_column(t.columns, c));
}

/// A row with its lists kept has each under its hidden name, and is else as it was.
proof fn lemma_lifted(t: Tabled, y: Expand, tuple: Tuple)
    requires
        is_kept_stage(t, y),
        names_in_order(tuple.row),
    ensures
        names_in_order(lifted(y, tuple).row),
        forall|i: int|
            0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) ==> as_map(
                lifted(y, tuple).row,
            ).contains_key(hides_as(y, i)) && as_map(lifted(y, tuple).row)[hides_as(y, i)] == held(
                y,
                tuple.row,
                i,
            ),
        forall|c: Text|
            (forall|i: int|
                0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) ==> hides_as(y, i) != c)
                ==> (#[trigger] as_map(lifted(y, tuple).row).contains_key(c)) == as_map(
                tuple.row,
            ).contains_key(c) && (as_map(lifted(y, tuple).row).contains_key(c) ==> as_map(
                lifted(y, tuple).row,
            )[c] == as_map(tuple.row)[c]),
{
    let name = |i: int| hides_as(y, i);
    let value = |i: int| held(y, tuple.row, i);
    assert forall|i: int, j: int| 0 <= i < j < y.lists@.len() implies #[trigger] name(i)
        != #[trigger] name(j) by {
        assert(name_of(y.lists@[i].0) != name_of(y.lists@[j].0));
        lemma_hidden_apart(y, i, j);
    }
    lemma_over_casts(tuple.row, y, name, value);
    assert forall|i: int| 0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) implies as_map(
        lifted(y, tuple).row,
    ).contains_key(hides_as(y, i)) && as_map(lifted(y, tuple).row)[hides_as(y, i)] == held(
        y,
        tuple.row,
        i,
    ) by {
        assert(name(i) == hides_as(y, i) && value(i) == held(y, tuple.row, i));
    }
    assert forall|c: Text|
        (forall|i: int|
            0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) ==> hides_as(y, i)
                != c) implies (#[trigger] as_map(lifted(y, tuple).row).contains_key(c)) == as_map(
        tuple.row,
    ).contains_key(c) && (as_map(lifted(y, tuple).row).contains_key(c) ==> as_map(
        lifted(y, tuple).row,
    )[c] == as_map(tuple.row)[c]) by {
        assert forall|i: int|
            0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) implies name(i) != c by {
            assert(hides_as(y, i) != c);
        }
    }
}

/// Two records that have the same under a name read the same there.
proof fn lemma_column_same(a: Record, b: Record, c: Text, d: Text)
    requires
        names_in_order(a),
        names_in_order(b),
        as_map(a).contains_key(c),
        as_map(b).contains_key(d),
        as_map(a)[c] == as_map(b)[d],
    ensures
        column(Value::Map(a), c) == column(Value::Map(b), d),
{
    lemma_column_there(a, c);
    lemma_column_there(b, d);
}

/// Records that agree on a name and on each start of it have the same below it.
proof fn lemma_below_same(a: Record, b: Record, name: Text, most: nat)
    requires
        names_in_order(a),
        names_in_order(b),
        forall|at: int|
            0 <= at <= name.len() ==> (as_map(a).contains_key(#[trigger] name.take(at)) == as_map(
                b,
            ).contains_key(name.take(at)) && (as_map(a).contains_key(name.take(at)) ==> as_map(
                a,
            )[name.take(at)] == as_map(b)[name.take(at)])),
    ensures
        opentide_semantics::value::below(Value::Map(a), name, most)
            == opentide_semantics::value::below(Value::Map(b), name, most),
    decreases most,
{
    if !(most <= 1 || most > name.len()) {
        let at = most - 1;
        let start = name.take(at);
        assert(as_map(a).contains_key(start) == as_map(b).contains_key(start));
        lemma_keys(a, start);
        lemma_keys(b, start);
        opentide_semantics::demand::lemma_place(a, start);
        opentide_semantics::demand::lemma_place(b, start);
        lemma_below_same(a, b, name, at as nat);
    }
}

/// So a column is read the same from both.
proof fn lemma_column_agrees(a: Record, b: Record, name: Text)
    requires
        names_in_order(a),
        names_in_order(b),
        forall|at: int|
            0 <= at <= name.len() ==> (as_map(a).contains_key(#[trigger] name.take(at)) == as_map(
                b,
            ).contains_key(name.take(at)) && (as_map(a).contains_key(name.take(at)) ==> as_map(
                a,
            )[name.take(at)] == as_map(b)[name.take(at)])),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    reveal(column);
    assert(name.take(name.len() as int) =~= name);
    lemma_keys(a, name);
    lemma_keys(b, name);
    lemma_below_same(a, b, name, name.len());
}

/// The node reads of the row with its lists kept what the stage says of the row.
proof fn lemma_kept_count(t: Tabled, y: Expand, tuple: Tuple)
    requires
        is_kept_stage(t, y),
        names_in_order(tuple.row),
    ensures
        lists_of(lifted(y, tuple), kept_opening(y)) == lists_of(tuple, opening(y)),
        count(lifted(y, tuple), kept_opening(y)) == count(tuple, opening(y)),
        forall|j: int| #[trigger]
            set_at(lifted(y, tuple), kept_opening(y), j) == set_at(tuple, opening(y), j),
{
    let (ko, o, up) = (kept_opening(y), opening(y), lifted(y, tuple));
    let n = y.lists@.len();
    lemma_lifted(t, y, tuple);
    assert forall|k: int| 0 <= k < n implies #[trigger] cell(up, ko.columns[k].0) == cell(
        tuple,
        o.columns[k].0,
    ) by {
        let c = list_of(y.lists@[k].0)->0;
        assert(ko.columns[k].0 == source_of(y, k));
        assert(o.columns[k].0 == c);
        lemma_column_plain(t, y, k);
        if is_cast(y.lists@[k]) {
            lemma_column_same_held(up.row, y, tuple, k);
        } else {
            assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies hides_as(
                y,
                i,
            ) != c by {}
            assert(no_hidden_prefix(c));
            assert forall|at: int| 0 <= at <= c.len() implies (as_map(up.row).contains_key(
                #[trigger] c.take(at),
            ) == as_map(tuple.row).contains_key(c.take(at)) && (as_map(up.row).contains_key(
                c.take(at),
            ) ==> as_map(up.row)[c.take(at)] == as_map(tuple.row)[c.take(at)])) by {
                let start = c.take(at);
                assert forall|i: int|
                    0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies hides_as(y, i)
                    != start by {
                    if hides_as(y, i) == start {
                        reveal_strlit("list::");
                        assert(start.take(6) =~= "list::"@);
                        assert(c.take(6) =~= start.take(6));
                    }
                }
            }
            lemma_column_agrees(up.row, tuple.row, c);
        }
    }
    assert(lists_of(up, ko) =~= lists_of(tuple, o)) by {
        assert forall|k: int| 0 <= k < n implies #[trigger] lists_of(up, ko)[k] == lists_of(
            tuple,
            o,
        )[k] by {
            assert(cell(up, ko.columns[k].0) == cell(tuple, o.columns[k].0));
        }
    }
    assert(node::some_missing(up, ko) == node::some_missing(tuple, o)) by {
        if node::some_missing(up, ko) {
            let k = choose|k: int|
                0 <= k < ko.columns.len() && (#[trigger] cell(up, ko.columns[k].0)) is Missing;
            assert(cell(up, ko.columns[k].0) == cell(tuple, o.columns[k].0));
        }
        if node::some_missing(tuple, o) {
            let k = choose|k: int|
                0 <= k < o.columns.len() && (#[trigger] cell(tuple, o.columns[k].0)) is Missing;
            assert(cell(up, ko.columns[k].0) == cell(tuple, o.columns[k].0));
        }
    }
    assert forall|j: int| #[trigger] set_at(up, ko, j) == set_at(tuple, o, j) by {
        assert(set_at(up, ko, j) =~= set_at(tuple, o, j));
    }
}

/// A kept list is read as the column that it is.
proof fn lemma_column_same_held(up: Record, y: Expand, tuple: Tuple, k: int)
    requires
        0 <= k < y.lists@.len(),
        is_cast(y.lists@[k]),
        names_in_order(up),
        as_map(up).contains_key(hides_as(y, k)),
        as_map(up)[hides_as(y, k)] == held(y, tuple.row, k),
    ensures
        column(Value::Map(up), hides_as(y, k)) == held(y, tuple.row, k),
{
    lemma_column_there(up, hides_as(y, k));
}

/// The row of the node at a place, by its names.
proof fn lemma_node_row(t: Tabled, y: Expand, tuple: Tuple, j: int)
    requires
        is_kept_stage(t, y),
        names_in_order(tuple.row),
        0 <= j < count(tuple, opening(y)),
    ensures
        ({
            let s = row_at(lifted(y, tuple), kept_opening(y), j).row;
            let (p, n) = (y.index->0@, y.lists@.len());
            let set = set_at(tuple, opening(y), j);
            &&& names_in_order(s)
            &&& as_map(s) == as_map(lifted(y, tuple).row).union_prefer_right(as_map(set)).insert(
                p,
                Value::Int(j),
            )
            &&& forall|i: int|
                0 <= i < n ==> as_map(set).contains_key(name_of((#[trigger] y.lists@[i]).0))
                    && as_map(set)[name_of(y.lists@[i].0)] == element_at(
                    lists_of(tuple, opening(y))[i],
                    j,
                )
            &&& forall|c: Text| #[trigger] as_map(set).contains_key(c) ==> which(y, n, c) is Some
        }),
{
    let (ko, o, up) = (kept_opening(y), opening(y), lifted(y, tuple));
    let n = y.lists@.len();
    let p = y.index->0@;
    lemma_kept_count(t, y, tuple);
    lemma_lifted(t, y, tuple);
    let set = set_at(tuple, o, j);
    assert(set_at(up, ko, j) == set);
    assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
    #[trigger] set[b]).0 by {
        assert(set[a].0 == name_of(y.lists@[a].0) && set[b].0 == name_of(y.lists@[b].0));
    }
    lemma_named_map(set);
    lemma_over_union(up.row, set);
    lemma_over_in_order(up.row, set);
    lemma_with_in_order(over(up.row, set), p, Value::Int(j));
    lemma_with_map(over(up.row, set), p, Value::Int(j));
    assert forall|i: int| 0 <= i < n implies as_map(set).contains_key(
        name_of((#[trigger] y.lists@[i]).0),
    ) && as_map(set)[name_of(y.lists@[i].0)] == element_at(lists_of(tuple, o)[i], j) by {
        assert(set[i].0 == name_of(y.lists@[i].0));
    }
    assert forall|c: Text| #[trigger] as_map(set).contains_key(c) implies which(
        y,
        n,
        c,
    ) is Some by {
        let i = choose|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == c;
        lemma_which(y, n, c);
        assert(set[i].0 == name_of(y.lists@[i].0));
    }
}

/// A row's place among its elements is a number that a module has.
proof fn lemma_place_fits(y: Expand, tuple: Tuple, j: int)
    requires
        !y.as_arrays,
        0 <= j < count(tuple, opening(y)),
        forall|k: int|
            0 <= k < y.lists@.len() ==> fits(
                (#[trigger] elements(held(y, tuple.row, k), false)).len() as int,
            ),
    ensures
        fits(j),
{
    let o = opening(y);
    let lists = lists_of(tuple, o);
    crate::told::expanded::lemma_longest(lists);
    if j > 0 {
        let k = choose|k: int|
            0 <= k < lists.len() && (#[trigger] lists[k]).len()
                == opentide_semantics::nodes::longest(lists);
        assert(lists[k].len() == opentide_semantics::nodes::longest(lists));
        lemma_one_list(y, tuple, k);
        assert(fits(elements(held(y, tuple.row, k), false).len() as int));
    }
}

/// The term of an element finds in the node's row the element as it stands in its list.
proof fn lemma_taken(t: Tabled, y: Expand, tuple: Tuple, j: int, k: int)
    requires
        is_kept_stage(t, y),
        !y.as_arrays,
        names_in_order(tuple.row),
        0 <= j < count(tuple, opening(y)),
        0 <= k < y.lists@.len(),
        is_cast(y.lists@[k]),
        fits(j),
    ensures
        element_of(
            row_at(lifted(y, tuple), kept_opening(y), j).row,
            hides_as(y, k),
            y.index->0@,
            name_of(y.lists@[k].0),
        ) == meant_element(y, tuple.row, k, j),
{
    let (o, up) = (opening(y), lifted(y, tuple));
    let s = row_at(up, kept_opening(y), j).row;
    let p = y.index->0@;
    let (list, name) = (hides_as(y, k), name_of(y.lists@[k].0));
    lemma_node_row(t, y, tuple, j);
    lemma_lifted(t, y, tuple);
    let set = set_at(tuple, o, j);
    assert(!as_map(set).contains_key(list)) by {
        if as_map(set).contains_key(list) {
            lemma_which(y, y.lists@.len(), list);
            let i = which(y, y.lists@.len(), list)->0;
            assert(name_of(y.lists@[i].0) != hides_as(y, k));
        }
    }
    assert(p != list);
    lemma_column_there(s, list);
    assert(column(Value::Map(s), list) == held(y, tuple.row, k));
    lemma_column_there(s, p);
    assert(name != p);
    lemma_column_there(s, name);
    assert(column(Value::Map(s), name) == element_at(lists_of(tuple, o)[k], j));
    lemma_one_list(y, tuple, k);
    let v = held(y, tuple.row, k);
    assert(meant_lists(y, tuple.row)[k] == elements(v, false));
    assert(column(Value::Map(s), p) == Value::Int(j));
    assert(one(column(Value::Map(s), p)) == Value::Int(j));
    if v is List {
        let items = v->List_0;
        assert(meant_element(y, tuple.row, k, j) == if j < items.len() {
            items[j]
        } else {
            Value::Missing
        });
        assert(opentide_semantics::function::get(v, Value::Int(j)) == meant_element(
            y,
            tuple.row,
            k,
            j,
        ));
    }
    if !(v is List) && !(v is Missing) {
        assert(lists_of(tuple, o)[k] == elements(v, false));
        if j < elements(v, false).len() {
            let e = elements(v, false)[j];
            assert(!(e is List));
            assert(one(e) == e);
        }
    }
    if v is Missing {
        assert(lists_of(tuple, o)[k].len() == 0);
        assert(elements(v, false) == seq![Value::Missing]);
    }
}

/// The row of the node at a place.
spec fn node_row(y: Expand, tuple: Tuple, j: int) -> Record {
    row_at(lifted(y, tuple), kept_opening(y), j).row
}

/// No hidden name is that of a list, and its place among them is that of its list.
proof fn lemma_gone_names(y: Expand, c: Text)
    ensures
        hidden_texts(y).contains(c) ==> exists|i: int|
            0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) && c == hides_as(y, i),
        (forall|i: int|
            0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) ==> hides_as(y, i) != c)
            ==> !hidden_texts(y).contains(c),
        forall|i: int|
            0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) && hides_as(y, i) == c
                ==> hidden_texts(y).contains(c),
{
    let n = y.lists@.len();
    let f = |i: int| hides_as(y, i);
    let gone = hidden_texts(y);
    lemma_of_casts(y, n, f);
    if gone.contains(c) {
        let m = choose|m: int| 0 <= m < gone.len() && gone[m] == c;
        let i = lemma_nth_cast(y, n, m);
        assert(is_cast(y.lists@[i]) && c == hides_as(y, i));
    }
    assert forall|i: int|
        0 <= i < n && is_cast(#[trigger] y.lists@[i]) && hides_as(y, i) == c implies gone.contains(
        c,
    ) by {
        let m = casts_in(y, i as nat) as int;
        assert(gone[m] == hides_as(y, i));
    }
}

/// The row with the elements taken out has each element of a kept list under its name, and is
/// else as the node's row.
proof fn lemma_taken_map(t: Tabled, y: Expand, tuple: Tuple, j: int)
    requires
        is_kept_stage(t, y),
        !y.as_arrays,
        names_in_order(tuple.row),
        0 <= j < count(tuple, opening(y)),
        fits(j),
    ensures
        ({
            let s = node_row(y, tuple, j);
            let s2 = taken_out(y, s);
            let n = y.lists@.len();
            &&& names_in_order(s2)
            &&& forall|i: int|
                0 <= i < n && is_cast(#[trigger] y.lists@[i]) ==> as_map(s2).contains_key(
                    name_of(y.lists@[i].0),
                ) && as_map(s2)[name_of(y.lists@[i].0)] == meant_element(y, tuple.row, i, j)
            &&& forall|c: Text|
                (forall|i: int|
                    0 <= i < n && is_cast(#[trigger] y.lists@[i]) ==> name_of(y.lists@[i].0) != c)
                    ==> (#[trigger] as_map(s2).contains_key(c)) == as_map(s).contains_key(c) && (
                as_map(s2).contains_key(c) ==> as_map(s2)[c] == as_map(s)[c])
        }),
{
    let s = node_row(y, tuple, j);
    let p = y.index->0@;
    let n = y.lists@.len();
    lemma_node_row(t, y, tuple, j);
    let name = |i: int| name_of(y.lists@[i].0);
    let value = |i: int| element_of(s, hides_as(y, i), p, name_of(y.lists@[i].0));
    lemma_cast_names_of(y, n);
    assert(cast_names(y, n) == of_casts(y, n, name));
    assert(element_values(y, s) == of_casts(y, n, value));
    assert forall|a: int, b: int| 0 <= a < b < n implies #[trigger] name(a) != #[trigger] name(
        b,
    ) by {
        assert(name_of(y.lists@[a].0) != name_of(y.lists@[b].0));
    }
    lemma_over_casts(s, y, name, value);
    let s2 = taken_out(y, s);
    assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies as_map(
        s2,
    ).contains_key(name_of(y.lists@[i].0)) && as_map(s2)[name_of(y.lists@[i].0)] == meant_element(
        y,
        tuple.row,
        i,
        j,
    ) by {
        assert(name(i) == name_of(y.lists@[i].0));
        lemma_taken(t, y, tuple, j, i);
        assert(value(i) == meant_element(y, tuple.row, i, j));
    }
    assert forall|c: Text|
        (forall|i: int|
            0 <= i < n && is_cast(#[trigger] y.lists@[i]) ==> name_of(y.lists@[i].0) != c) implies (
    #[trigger] as_map(s2).contains_key(c)) == as_map(s).contains_key(c) && (as_map(s2).contains_key(
        c,
    ) ==> as_map(s2)[c] == as_map(s)[c]) by {
        assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies name(i)
            != c by {
            assert(name_of(y.lists@[i].0) != c);
        }
    }
}

/// Under one name the row without the hidden columns has what the meaning's row has.
#[verifier::spinoff_prover]
proof fn lemma_kept_name(t: Tabled, y: Expand, tuple: Tuple, j: int, c: Text)
    requires
        is_kept_stage(t, y),
        !y.as_arrays,
        names_in_order(tuple.row),
        forall|k: int| 0 <= k < y.lists@.len() ==> !holds(tuple.row, #[trigger] hides_as(y, k)),
        0 <= j < count(tuple, opening(y)),
        !hidden_texts(y).contains(c),
        fits(j),
    ensures
        ({
            let s2 = taken_out(y, node_row(y, tuple, j));
            let made = stand_row(t, y, tuple, j);
            &&& as_map(s2).contains_key(c) == as_map(made).contains_key(c)
            &&& as_map(s2).contains_key(c) ==> as_map(s2)[c] == as_map(made)[c]
        }),
{
    let o = opening(y);
    let s = node_row(y, tuple, j);
    let s2 = taken_out(y, s);
    let p = y.index->0@;
    let n = y.lists@.len();
    let many = count(tuple, o);
    let raw = super::spread::cells_stand(y, tuple.row, many);
    lemma_node_row(t, y, tuple, j);
    lemma_lifted(t, y, tuple);
    lemma_taken_map(t, y, tuple, j);
    let set = set_at(tuple, o, j);
    let listed = super::meaning::tables::expanded::listed_row(t, y, tuple.row, raw, j, n);
    lemma_listed_map(t, y, tuple.row, raw, j, n);
    lemma_with_map(listed, p, Value::Int(j));
    assert(stand_row(t, y, tuple, j) == with(listed, p, Value::Int(j)));
    lemma_which(y, n, c);
    assert(as_map(listed).contains_key(c) == (which(y, n, c) is Some || as_map(
        tuple.row,
    ).contains_key(c)));
    lemma_gone_names(y, c);
    if let Some(k) = which(y, n, c) {
        assert(c == name_of(y.lists@[k].0));
        assert(c != p);
        assert(raw[k] == column_stands(y, tuple.row, many, k));
        assert(raw[k][j]->Ok_0 == standing(y, tuple.row, k, j));
        if !is_cast(y.lists@[k]) {
            assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies name_of(
                y.lists@[i].0,
            ) != c by {
                if i < k {
                    assert(name_of(y.lists@[i].0) != name_of(y.lists@[k].0));
                } else {
                    assert(k < i);
                    assert(name_of(y.lists@[k].0) != name_of(y.lists@[i].0));
                }
            }
            assert(as_map(set).contains_key(c));
            lemma_cells(y, tuple, k, j);
            assert(cells_held(y, tuple)[k] == column_held(y, tuple, k));
            assert(element_at(lists_of(tuple, o)[k], j) == one(meant_element(y, tuple.row, k, j)));
        }
    } else {
        assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies name_of(
            y.lists@[i].0,
        ) != c by {}
        assert(!as_map(set).contains_key(c));
        assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies hides_as(y, i)
            != c by {}
    }
}

/// Without the hidden columns the node's row with its elements taken out is the row that has
/// them as they stand.
#[verifier::spinoff_prover]
proof fn lemma_kept_row(t: Tabled, y: Expand, tuple: Tuple, j: int)
    requires
        is_kept_stage(t, y),
        !y.as_arrays,
        names_in_order(tuple.row),
        forall|k: int| 0 <= k < y.lists@.len() ==> !holds(tuple.row, #[trigger] hides_as(y, k)),
        0 <= j < count(tuple, opening(y)),
        fits(j),
    ensures
        ({
            let s2 = taken_out(y, node_row(y, tuple, j));
            let made = stand_row(t, y, tuple, j);
            &&& names_in_order(s2)
            &&& names_in_order(made)
            &&& opentide_semantics::value::in_order(s2)
            &&& crate::kql::beside::without(s2, hidden_texts(y)) == made
            &&& forall|k: int|
                0 <= k < y.lists@.len() ==> column(
                    Value::Map(s2),
                    name_of((#[trigger] y.lists@[k]).0),
                ) == column(Value::Map(made), name_of(y.lists@[k].0))
        }),
{
    let s2 = taken_out(y, node_row(y, tuple, j));
    let p = y.index->0@;
    let n = y.lists@.len();
    let raw = super::spread::cells_stand(y, tuple.row, count(tuple, opening(y)));
    lemma_taken_map(t, y, tuple, j);
    let listed = super::meaning::tables::expanded::listed_row(t, y, tuple.row, raw, j, n);
    lemma_listed_map(t, y, tuple.row, raw, j, n);
    let made = stand_row(t, y, tuple, j);
    lemma_with_in_order(listed, p, Value::Int(j));
    assert(made == with(listed, p, Value::Int(j)));
    let gone = hidden_texts(y);
    let less = crate::kql::beside::without(s2, gone);
    super::beside::lemma_without(s2, gone);
    lemma_less_map(s2, |c: Text| gone.contains(c));
    assert forall|c: Text|
        #![trigger as_map(less).contains_key(c)]
        #![trigger as_map(made).contains_key(c)]
        as_map(less).contains_key(c) == as_map(made).contains_key(c) && (as_map(less).contains_key(
            c,
        ) ==> as_map(less)[c] == as_map(made)[c]) by {
        if gone.contains(c) {
            lemma_gone_not_made(t, y, tuple, j, c);
        } else {
            lemma_kept_name(t, y, tuple, j, c);
        }
    }
    assert(as_map(less) =~= as_map(made));
    lemma_same_columns(less, made);
    assert forall|k: int| 0 <= k < n implies column(
        Value::Map(s2),
        name_of((#[trigger] y.lists@[k]).0),
    ) == column(Value::Map(made), name_of(y.lists@[k].0)) by {
        let c = name_of(y.lists@[k].0);
        lemma_gone_names(y, c);
        assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies hides_as(y, i)
            != c by {
            assert(name_of(y.lists@[k].0) != hides_as(y, i));
        }
        assert(as_map(less).contains_key(c) == as_map(s2).contains_key(c));
        assert(as_map(s2).contains_key(c)) by {
            if is_cast(y.lists@[k]) {
            } else {
                lemma_node_row(t, y, tuple, j);
                assert(as_map(set_at(tuple, opening(y), j)).contains_key(c));
                assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies name_of(
                    y.lists@[i].0,
                ) != c by {
                    if i < k {
                        assert(name_of(y.lists@[i].0) != name_of(y.lists@[k].0));
                    } else {
                        assert(k < i);
                        assert(name_of(y.lists@[k].0) != name_of(y.lists@[i].0));
                    }
                }
            }
        }
        lemma_column_same(s2, made, c, c);
    }
}

/// The meaning's row has no hidden column.
proof fn lemma_gone_not_made(t: Tabled, y: Expand, tuple: Tuple, j: int, c: Text)
    requires
        is_kept_stage(t, y),
        names_in_order(tuple.row),
        forall|k: int| 0 <= k < y.lists@.len() ==> !holds(tuple.row, #[trigger] hides_as(y, k)),
        hidden_texts(y).contains(c),
    ensures
        !as_map(stand_row(t, y, tuple, j)).contains_key(c),
{
    let n = y.lists@.len();
    let p = y.index->0@;
    let raw = super::spread::cells_stand(y, tuple.row, count(tuple, opening(y)));
    let listed = super::meaning::tables::expanded::listed_row(t, y, tuple.row, raw, j, n);
    lemma_listed_map(t, y, tuple.row, raw, j, n);
    lemma_with_map(listed, p, Value::Int(j));
    assert(stand_row(t, y, tuple, j) == with(listed, p, Value::Int(j)));
    lemma_gone_names(y, c);
    let i = choose|i: int|
        0 <= i < y.lists@.len() && is_cast(#[trigger] y.lists@[i]) && c == hides_as(y, i);
    assert(is_cast(y.lists@[i]));
    assert(p != c);
    assert(!holds(tuple.row, hides_as(y, i)));
    lemma_keys(tuple.row, c);
    lemma_which(y, n, c);
    if let Some(k) = which(y, n, c) {
        assert(name_of(y.lists@[k].0) != hides_as(y, i));
    }
}

// ------------------------------------------------------------------ all rows
/// Rows that each become one are those.
proof fn lemma_each_one(n: nat, f: spec_fn(int) -> Fate<Tuples>, made: Tuples)
    requires
        made.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Ok::<Tuples, Stop>(seq![made[i]]),
    ensures
        each_row(n, f) == Ok::<Tuples, Stop>(made),
{
    let g = |i: int| Ok::<Tuples, Stop>(seq![made[i]]);
    lemma_each_row_alike(n, f, g);
    lemma_each_alone(made, n);
    assert(made.take(n as int) =~= made);
}

/// A `map` that sets values and drops nothing makes of each row one.
proof fn lemma_map_gives(
    w: World,
    p: means_as::Plan,
    at: Scope,
    rows: Tuples,
    made: Tuples,
    values: spec_fn(int) -> Seq<Value>,
)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && keep is None && drop.names.len()
            == 0 && drop.like.len() == 0 && table(w, *input, at.part(0)) == Ok::<Tuples, Stop>(rows)
            && made.len() == rows.len() && forall|i: int, m: int|
            #![trigger values(i)[m]]
            0 <= i < rows.len() && 0 <= m < set.len() ==> term_gives(
                w,
                set[m].1,
                at.part(9).on(i as nat, rows[i].row),
                values(i)[m],
            ),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] values(i)).len() == p->Map_set.len(),
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] made[i]) == (Tuple {
                row: over(
                    rows[i].row,
                    Seq::new(p->Map_set.len(), |m: int| (p->Map_set[m].0, values(i)[m])),
                ),
                ..rows[i]
            }),
    ensures
        table(w, p, at) == Ok::<Tuples, Stop>(made),
{
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let f = |i: int| mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Tuples, Stop>(
            seq![made[i]],
        ) by {
            let here = at.part(9).on(i as nat, rows[i].row);
            let fates = set_fates(w, set, here);
            assert forall|m: int| 0 <= m < set.len() implies #[trigger] fates[m] == Ok::<
                Value,
                Stop,
            >(values(i)[m]) by {
                let v = values(i)[m];
                assert(term_gives(w, set[m].1, here, v));
                reveal(term_gives);
                assert(alike(here.part(m as nat), here));
            }
            assert(values(i).len() == set.len());
            let all = |m: int| fates[m];
            crate::told::lemma_each(set.len(), all);
            let read = crate::told::outcomes::in_order(fates);
            assert(read is Ok) by {
                assert forall|m: int| 0 <= m < set.len() implies (#[trigger] all(m)) is Ok by {
                    assert(fates[m] == Ok::<Value, Stop>(values(i)[m]));
                }
            }
            lemma_values(fates);
            assert(read->Ok_0 =~= values(i)) by {
                assert forall|m: int| 0 <= m < set.len() implies read->Ok_0[m] == values(i)[m] by {
                    assert(fates[m] == Ok::<Value, Stop>(values(i)[m]));
                }
            }
            super::extended::lemma_stays(rows[i].row, keep, drop);
            assert(set_on(rows[i].row, set, keep, drop, values(i)) =~= made[i].row);
        }
        lemma_each_one(rows.len(), f, made);
    }
}

/// The rows of the node, or the stop of the rows before it, under the test on the number.
#[verifier::spinoff_prover]
proof fn lemma_kept_opened(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    from: formal::Json,
    named: Seq<(Text, formal::Json)>,
    set: Seq<(String, Term)>,
    pairs: Seq<(String, String)>,
    a: formal::Json,
    b: formal::Json,
    c: formal::Json,
    w: World,
    p: means_as::Plan,
    at: Scope,
) -> (rows: Tuples)
    requires
        covers_kept(q, t, x),
        numbered_as(x, y),
        is_kept_stage(t, y),
        gives(from, named, q, t),
        runs(q, w, named),
        bare(at),
        says_plan(c, p),
        are_held(set, y, y.lists@.len()),
        are_kept_pairs(pairs, y),
        is_node(a, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
        is_node(b, "expand"@, members(a, pairs, index_of(y))),
        match limit_of(y) {
            None => c == b,
            Some(m) => exists|of: Predicate| #[trigger]
                is_filter(c, b, of) && asks_before(of, y.index->0@, m as i64),
        },
    ensures
        match table(w, p, at) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(made) => (t.may)(Ok(bare_rows(rows))) && all_fit(q, t, bare_rows(rows)) && made
                == spread(Seq::new(rows.len(), |i: int| lifted(y, rows[i])), kept_opening(y)),
        },
{
    let told = Opening { most: None, ..kept_opening(y) };
    // The node, and the `map` under it.
    let (pb, here) = match limit_of(y) {
        None => (p, at),
        Some(_) => (*p->Filter_input, at.part(0)),
    };
    assert(says_plan(b, pb)) by {
        if let Some(m) = limit_of(y) {
            let of = choose|of: Predicate| #[trigger]
                is_filter(c, b, of) && asks_before(of, y.index->0@, m as i64);
            assert(p matches means_as::Plan::Filter { .. });
        }
    }
    lemma_read_node(b, a, pairs, index_of(y), pb);
    let pa = *pb->Expand_input;
    let there = here.part(0);
    lemma_sets(a, from, set, pa);
    let source = *pa->Map_input;
    let bottom = there.part(0);
    assert(bare(bottom));
    reveal(gives);
    assert(gives_so(q, t, w, source, bottom));
    match table(w, source, bottom) {
        Err(stop) => {
            lemma_map_each(w, pa, there);
            node::lemma_expand_stops(w, pb, here, stop);
            if limit_of(y) is Some {
                opentide_semantics::equation::filter_is(w, p, at);
            }
            Seq::empty()
        },
        Ok(rows) => {
            let up = Seq::new(rows.len(), |i: int| lifted(y, rows[i]));
            lemma_lifted_under(w, y, from, set, pa, there, rows, up);
            node::lemma_expand_tells(w, pb, here, up);
            assert(told.columns =~= Seq::new(pairs.len(), |k: int| (pairs[k].0@, pairs[k].1@))) by {
                assert forall|k: int| 0 <= k < pairs.len() implies #[trigger] told.columns[k] == (
                    pairs[k].0@,
                    pairs[k].1@,
                ) by {}
            }
            assert(table(w, pb, here) == Ok::<Tuples, Stop>(spread(up, told)));
            match limit_of(y) {
                None => {
                    assert(told == kept_opening(y));
                },
                Some(m) => {
                    let of = choose|of: Predicate| #[trigger]
                        is_filter(c, b, of) && asks_before(of, y.index->0@, m as i64);
                    assert(says(of.formal(), p->Filter_condition));
                    lemma_limit_tells(w, p, at, of, told, up, y.index->0@, m as i64);
                    assert(limited(told, m) == kept_opening(y));
                },
            }
            assert(up =~= Seq::new(rows.len(), |i: int| lifted(y, rows[i])));
            rows
        },
    }
}

/// The `map` under the node gives the rows with their lists kept.
proof fn lemma_lifted_under(
    w: World,
    y: Expand,
    from: formal::Json,
    set: Seq<(String, Term)>,
    pa: means_as::Plan,
    at: Scope,
    rows: Tuples,
    up: Tuples,
)
    requires
        are_held(set, y, y.lists@.len()),
        says_map(pa, from, set, None, Seq::empty()),
        table(w, *pa->Map_input, at.part(0)) == Ok::<Tuples, Stop>(rows),
        up == Seq::new(rows.len(), |i: int| lifted(y, rows[i])),
    ensures
        table(w, pa, at) == Ok::<Tuples, Stop>(up),
{
    let values = |i: int| held_values(y, rows[i].row);
    let n = y.lists@.len();
    lemma_of_casts(y, n, |k: int| hides_as(y, k));
    lemma_columns_set(y, from, set, pa);
    assert forall|i: int, m: int|
        #![trigger values(i)[m]]
        0 <= i < rows.len() && 0 <= m < pa->Map_set.len() implies term_gives(
        w,
        pa->Map_set[m].1,
        at.part(9).on(i as nat, rows[i].row),
        values(i)[m],
    ) by {
        let value = |k: int| held(y, rows[i].row, k);
        lemma_of_casts(y, n, value);
        let k = lemma_nth_cast(y, n, m);
        assert(is_cast(y.lists@[k]));
        let here = at.part(9).on(i as nat, rows[i].row);
        let column_of = list_of(y.lists@[k].0)->0;
        assert(pa->Map_set[m].1 == means_as::Term::Held(column_of, None));
        super::distinct::lemma_held_here(w, column_of, here);
    }
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] values(i)).len()
        == pa->Map_set.len() by {
        lemma_of_casts(y, n, |k: int| held(y, rows[i].row, k));
    }
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] up[i]) == (Tuple {
        row: over(
            rows[i].row,
            Seq::new(pa->Map_set.len(), |m: int| (pa->Map_set[m].0, values(i)[m])),
        ),
        ..rows[i]
    }) by {
        lemma_of_casts(y, n, |k: int| held(y, rows[i].row, k));
        lemma_of_casts(y, n, |k: int| hides_as(y, k));
        assert forall|m: int| 0 <= m < pa->Map_set.len() implies hidden_texts(y)[m] == (
        #[trigger] pa->Map_set[m]).0 by {
            let k = lemma_nth_cast(y, n, m);
            assert(is_cast(y.lists@[k]));
        }
        assert(with_names(hidden_texts(y), held_values(y, rows[i].row)) =~= Seq::new(
            pa->Map_set.len(),
            |m: int| (pa->Map_set[m].0, values(i)[m]),
        ));
    }
    lemma_map_gives(w, pa, at, rows, up, values);
}

/// The names that the `map` under the node sets are the hidden ones.
proof fn lemma_columns_set(
    y: Expand,
    from: formal::Json,
    set: Seq<(String, Term)>,
    pa: means_as::Plan,
)
    requires
        are_held(set, y, y.lists@.len()),
        says_map(pa, from, set, None, Seq::empty()),
    ensures
        pa matches means_as::Plan::Map { set: s, .. } && s.len() == casts_in(y, y.lists@.len())
            && forall|k: int|
            0 <= k < y.lists@.len() && is_cast(#[trigger] y.lists@[k]) ==> s[casts_in(
                y,
                k as nat,
            ) as int] == (hides_as(y, k), means_as::Term::Held(list_of(y.lists@[k].0)->0, None)),
{
    let n = y.lists@.len();
    if let means_as::Plan::Map { set: s, .. } = pa {
        assert forall|k: int| 0 <= k < n && is_cast(#[trigger] y.lists@[k]) implies s[casts_in(
            y,
            k as nat,
        ) as int] == (hides_as(y, k), means_as::Term::Held(list_of(y.lists@[k].0)->0, None)) by {
            let m = casts_in(y, k as nat) as int;
            lemma_of_casts(y, n, |i: int| hides_as(y, i));
            assert(s[m].0 == set[m].0@);
            assert(says_term(set[m].1.formal(), s[m].1));
        }
    }
}

/// The plan of such a table gives what the stage allows of the stage with its number, without
/// that where it is hidden.
#[verifier::spinoff_prover]
proof fn lemma_kept_here(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    from: formal::Json,
    to: formal::Json,
    named: Seq<(Text, formal::Json)>,
    set: Seq<(String, Term)>,
    pairs: Seq<(String, String)>,
    made: Seq<(String, Term)>,
    then: Seq<(String, Term)>,
    gone: Seq<String>,
    a: formal::Json,
    b: formal::Json,
    c: formal::Json,
    d: formal::Json,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_kept(q, t, x),
        numbered_as(x, y),
        is_kept_stage(t, y),
        names_well(t, y),
        texts_there(q, t, y),
        t.stored == Map::<Text, Text>::empty(),
        gives(from, named, q, t),
        runs(q, w, named),
        stood(t, at),
        says_plan(to, p),
        kept_by(from, to, x, y, q.rows, set, pairs, made, then, gone, a, b, c, d),
    ensures
        gives_so(q, held_table(q, t, x), w, p, at),
{
    let names = gone.map_values(|s: String| s@);
    lemma_replaces(to, d, then, gone, p);
    let pd = *p->Map_input;
    let below = at.part(0);
    lemma_sets(d, c, made, pd);
    let pc = *pd->Map_input;
    let lower = below.part(0);
    assert(stood(t, lower));
    let rows = lemma_kept_opened(q, t, x, y, from, named, set, pairs, a, b, c, w, pc, lower);
    match table(w, pc, lower) {
        Err(stop) => {
            lemma_map_each(w, pd, below);
            lemma_map_each(w, p, at);
            lemma_stops(q, t, x, stop);
        },
        Ok(spread_rows) => {
            let ko = kept_opening(y);
            let o = opening(y);
            let n = y.lists@.len();
            let up = Seq::new(rows.len(), |i: int| lifted(y, rows[i]));
            let second = Seq::new(
                spread_rows.len(),
                |i: int| Tuple { row: taken_out(y, spread_rows[i].row), ..spread_rows[i] },
            );
            let values = |i: int| element_values(y, spread_rows[i].row);
            lemma_taken_out(w, y, made, pd, below, spread_rows, second, values);
            let pm = p;
            if let means_as::Plan::Map { input, set: last, keep, drop } = pm {
                lemma_map_each(w, p, at);
                let f = |i: int|
                    mapped(w, last, keep, drop, second[i], at.part(9).on(i as nat, second[i].row));
                let g = |i: int|
                    bared(
                        mapped(
                            w,
                            last,
                            keep,
                            drop,
                            second[i],
                            at.part(9).on(i as nat, second[i].row),
                        ),
                    );
                let fates = |i: int| set_fates(w, last, at.part(9).on(i as nat, second[i].row));
                let g2 = |i: int|
                    cast_row(
                        y,
                        crate::kql::beside::without(second[i].row, hidden_texts(y)),
                        fates(i),
                    );
                assert(sets_casts(last, then, y, q.rows));
                lemma_kept_ends(
                    q,
                    t,
                    x,
                    y,
                    w,
                    at,
                    rows,
                    spread_rows,
                    second,
                    last,
                    then,
                    drop,
                    keep,
                    g,
                    g2,
                    fates,
                );
                lemma_finish(q, t, x, y, spread_rows.len(), rows, f, g, g2);
            }
        },
    }
}

/// The rows of a plan, without what stands behind each.
spec fn bared(of: Fate<Tuples>) -> Fate<Seq<Record>> {
    super::extended::bared(of)
}

/// A stop of the rows before the stage is one of the stage.
proof fn lemma_stops(q: Asked, t: Tabled, x: Expand, stop: Stop)
    requires
        (t.may)(Err(stop)),
    ensures
        (held_table(q, t, x).may)(Err(stop)),
{
    let f = Err::<Seq<Record>, Stop>(stop);
    assert((t.may)(f));
    assert(super::meaning::tables::rows::then(t.may, super::spread::held_rows(q, t, x))(f));
}

/// The `map` that takes the elements out gives the rows with them so.
proof fn lemma_taken_out(
    w: World,
    y: Expand,
    made: Seq<(String, Term)>,
    pd: means_as::Plan,
    at: Scope,
    rows: Tuples,
    second: Tuples,
    values: spec_fn(int) -> Seq<Value>,
)
    requires
        y.index is Some,
        are_elements(made, y, y.index->0@, y.lists@.len()),
        pd matches means_as::Plan::Map { input, set, keep, drop } && keep is None
            && drop.names.len() == 0 && drop.like.len() == 0 && table(w, *input, at.part(0))
            == Ok::<Tuples, Stop>(rows) && set.len() == made.len() && forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0 == made[i].0@ && says_term(
                made[i].1.formal(),
                set[i].1,
            ),
        second == Seq::new(
            rows.len(),
            |i: int| Tuple { row: taken_out(y, rows[i].row), ..rows[i] },
        ),
        values == (|i: int| element_values(y, rows[i].row)),
    ensures
        table(w, pd, at) == Ok::<Tuples, Stop>(second),
{
    let n = y.lists@.len();
    let p = y.index->0@;
    let set = pd->Map_set;
    lemma_of_casts(y, n, |k: int| name_of(y.lists@[k].0));
    lemma_cast_names_of(y, n);
    assert forall|i: int, m: int|
        #![trigger values(i)[m]]
        0 <= i < rows.len() && 0 <= m < set.len() implies term_gives(
        w,
        set[m].1,
        at.part(9).on(i as nat, rows[i].row),
        values(i)[m],
    ) by {
        let value = |k: int| element_of(rows[i].row, hides_as(y, k), p, name_of(y.lists@[k].0));
        lemma_of_casts(y, n, value);
        let k = lemma_nth_cast(y, n, m);
        let here = at.part(9).on(i as nat, rows[i].row);
        assert(set[m].0 == made[m].0@);
        assert(says_term(made[m].1.formal(), set[m].1));
        lemma_element_gives(w, set[m].1, hides_as(y, k), p, name_of(y.lists@[k].0), here);
        assert(values(i) == of_casts(y, n, value));
    }
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] values(i)).len() == set.len() by {
        lemma_of_casts(
            y,
            n,
            |k: int| element_of(rows[i].row, hides_as(y, k), p, name_of(y.lists@[k].0)),
        );
    }
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] second[i]) == (Tuple {
        row: over(rows[i].row, Seq::new(set.len(), |m: int| (set[m].0, values(i)[m]))),
        ..rows[i]
    }) by {
        let value = |k: int| element_of(rows[i].row, hides_as(y, k), p, name_of(y.lists@[k].0));
        lemma_of_casts(y, n, value);
        assert forall|m: int| 0 <= m < set.len() implies (#[trigger] set[m]).0 == cast_names(
            y,
            n,
        )[m] by {
            let k = lemma_nth_cast(y, n, m);
            assert(made[m].0@ == name_of(y.lists@[k].0));
        }
        super::cast::lemma_as_many_names(y, n);
        assert(with_names(cast_names(y, n), element_values(y, rows[i].row)) =~= Seq::new(
            set.len(),
            |m: int| (set[m].0, values(i)[m]),
        ));
    }
    lemma_map_gives(w, pd, at, rows, second, values);
}

/// The last `map` makes of each row what the types ask of the row that has the elements, without
/// the hidden columns.
#[verifier::spinoff_prover]
proof fn lemma_kept_ends(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    w: World,
    at: Scope,
    rows: Tuples,
    spread_rows: Tuples,
    second: Tuples,
    last: Seq<(Text, means_as::Term)>,
    then: Seq<(String, Term)>,
    drop: means_as::Naming,
    keep: Option<means_as::Naming>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    g2: spec_fn(int) -> Fate<Seq<Record>>,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
)
    requires
        covers_kept(q, t, x),
        numbered_as(x, y),
        is_kept_stage(t, y),
        names_well(t, y),
        texts_there(q, t, y),
        t.stored == Map::<Text, Text>::empty(),
        sees(q, w),
        bare(at),
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
        spread_rows == spread(Seq::new(rows.len(), |i: int| lifted(y, rows[i])), kept_opening(y)),
        second == Seq::new(
            spread_rows.len(),
            |i: int| Tuple { row: taken_out(y, spread_rows[i].row), ..spread_rows[i] },
        ),
        sets_casts(last, then, y, q.rows),
        keep is None,
        drop == (means_as::Naming { names: gone_of(x), like: Seq::empty() }),
        fates == (|i: int| set_fates(w, last, at.part(9).on(i as nat, second[i].row))),
        g == (|i: int|
            bared(mapped(w, last, keep, drop, second[i], at.part(9).on(i as nat, second[i].row)))),
        g2 == (|i: int|
            cast_row(y, crate::kql::beside::without(second[i].row, hidden_texts(y)), fates(i))),
    ensures
        spread_rows.len() == spread(rows, opening(y)).len(),
        (held_table(q, t, y).may)(each_row(spread_rows.len(), g2)),
        forall|i: int|
            0 <= i < spread_rows.len() ==> (#[trigger] g2(i) matches Ok(more) ==> all_fit(
                q,
                held_table(q, t, y),
                more,
            )),
        forall|i: int|
            0 <= i < spread_rows.len() ==> #[trigger] g(i) == dropped_all(
                if x.index is Some {
                    Seq::empty()
                } else {
                    seq![hidden()]
                },
                g2(i),
            ),
{
    let (o, ko) = (opening(y), kept_opening(y));
    let n = y.lists@.len();
    let up = Seq::new(rows.len(), |i: int| lifted(y, rows[i]));
    let more = if x.index is Some {
        Seq::<Text>::empty()
    } else {
        seq![hidden()]
    };
    node::lemma_spread_at(up, ko);
    node::lemma_spread_at(rows, o);
    assert forall|i: int| 0 <= i < rows.len() implies names_in_order((#[trigger] rows[i]).row)
        && count(up[i], ko) == count(rows[i], o) && forall|k: int|
        0 <= k < n ==> !holds(rows[i].row, #[trigger] hides_as(y, k)) by {
        assert(bare_rows(rows)[i] == rows[i].row);
        assert(fits_row(q, t, bare_rows(rows)[i]));
        lemma_kept_count(t, y, rows[i]);
        assert forall|k: int| 0 <= k < n implies !holds(rows[i].row, #[trigger] hides_as(y, k)) by {
            assert(hides_as(y, k) == hides_as(x, k));
            assert(!holds(bare_rows(rows)[i], hides_as(x, k)));
        }
    }
    assert forall|i: int, k: int| 0 <= i < rows.len() && 0 <= k < n implies fits(
        (#[trigger] elements(held(y, rows[i].row, k), false)).len() as int,
    ) by {
        assert(bare_rows(rows)[i] == rows[i].row);
        assert(x.lists@[k] == y.lists@[k]);
        assert(held(y, rows[i].row, k) == held(x, bare_rows(rows)[i], k));
    }
    lemma_same_before(up, ko, rows, o, rows.len() as int);
    assert(spread_rows.len() == spread(rows, o).len());
    assert forall|i: int, j: int|
        #![trigger made_at(q, t, y, rows, fates, g2, i, j)]
        0 <= i < rows.len() && 0 <= j < count(rows[i], o) implies made_at(
        q,
        t,
        y,
        rows,
        fates,
        g2,
        i,
        j,
    ) by {
        lemma_same_before(up, ko, rows, o, i);
        let a = node::before(rows, o, i);
        assert(node::placed_at(up, ko, i, j));
        assert(node::placed_at(rows, o, i, j));
        let s = row_at(up[i], ko, j).row;
        assert(s == node_row(y, rows[i], j));
        assert(spread_rows[a + j].row == s);
        assert(second[a + j].row == taken_out(y, s));
        lemma_place_fits(y, rows[i], j);
        lemma_kept_row(t, y, rows[i], j);
        assert(crate::kql::beside::without(second[a + j].row, hidden_texts(y)) == stand_row(
            t,
            y,
            rows[i],
            j,
        ));
        assert(a + j < spread_rows.len());
        assert(g2(a + j) == cast_row(y, stand_row(t, y, rows[i], j), fates(a + j)));
        let here = at.part(9).on((a + j) as nat, second[a + j].row);
        lemma_casts_here(q, t, y, w, last, then, second[a + j].row, here);
        lemma_casts_there(q, t, y, second[a + j].row, stand_row(t, y, rows[i], j), fates(a + j));
        assert(made_at(q, t, y, rows, fates, g2, i, j));
    }
    lemma_stand_rows(q, t, y, rows, fates, g2);
    assert forall|i: int| 0 <= i < spread_rows.len() implies #[trigger] g(i) == dropped_all(
        more,
        g2(i),
    ) by {
        let here = at.part(9).on(i as nat, second[i].row);
        assert(node::from_one(up, ko, i)) by {
            node::lemma_spread_whence(up, ko);
        }
        let (r, j) = choose|r: int, j: int| #[trigger]
            node::comes_from(up, ko, up.len() as int, i, r, j) && spread(up, ko)[i] == row_at(
                up[r],
                ko,
                j,
            );
        assert(second[i].row == taken_out(y, row_at(up[r], ko, j).row));
        lemma_place_fits(y, rows[r], j);
        lemma_kept_row(t, y, rows[r], j);
        lemma_dropped_end(x, y, w, last, then, q.rows, second[i], here, drop, keep);
    }
}

/// Whether the casts come to what the types ask is asked of the elements' columns alone.
proof fn lemma_casts_there(
    q: Asked,
    t: Tabled,
    y: Expand,
    a: Record,
    b: Record,
    fates: Seq<Fate<Value>>,
)
    requires
        casts_here(q, t, y, a, fates),
        forall|k: int|
            0 <= k < y.lists@.len() ==> column(Value::Map(a), name_of((#[trigger] y.lists@[k]).0))
                == column(Value::Map(b), name_of(y.lists@[k].0)),
    ensures
        casts_here(q, t, y, b, fates),
{
}

/// Rows of which each gives as many stand at the same places.
proof fn lemma_same_before(a: Tuples, ao: Opening, b: Tuples, bo: Opening, m: int)
    requires
        a.len() == b.len(),
        0 <= m <= a.len(),
        forall|i: int| 0 <= i < a.len() ==> count(#[trigger] a[i], ao) == count(b[i], bo),
    ensures
        node::before(a, ao, m) == node::before(b, bo, m),
    decreases m,
{
    if m > 0 {
        lemma_same_before(a, ao, b, bo, m - 1);
        assert(count(a[m - 1], ao) == count(b[m - 1], bo));
        node::lemma_spread_at(a, ao);
        node::lemma_spread_at(b, bo);
    }
}

/// What the last `map` makes of a row is the casts of the row without the hidden columns.
proof fn lemma_dropped_end(
    x: Expand,
    y: Expand,
    w: World,
    last: Seq<(Text, means_as::Term)>,
    then: Seq<(String, Term)>,
    rows: RowsSay,
    t: Tuple,
    here: Scope,
    drop: means_as::Naming,
    keep: Option<means_as::Naming>,
)
    requires
        numbered_as(x, y),
        sets_casts(last, then, y, rows),
        names_in_order(t.row),
        keep is None,
        drop == (means_as::Naming { names: gone_of(x), like: Seq::empty() }),
        x.index is None ==> forall|k: int|
            0 <= k < y.lists@.len() ==> name_of((#[trigger] y.lists@[k]).0) != hidden(),
    ensures
        bared(mapped(w, last, keep, drop, t, here)) == dropped_all(
            if x.index is Some {
                Seq::empty()
            } else {
                seq![hidden()]
            },
            cast_row(
                y,
                crate::kql::beside::without(t.row, hidden_texts(y)),
                set_fates(w, last, here),
            ),
        ),
{
    let n = y.lists@.len();
    let more = if x.index is Some {
        Seq::<Text>::empty()
    } else {
        seq![hidden()]
    };
    assert(hidden_texts(x) == hidden_texts(y)) by {
        lemma_same_hidden(x, y, n);
    }
    let fates = set_fates(w, last, here);
    let less = crate::kql::beside::without(t.row, hidden_texts(y));
    lemma_staying_dropped(t.row, drop);
    let stay = crate::kql::beside::without(t.row, gone_of(x));
    assert(opentide_semantics::nodes::staying(t.row, keep, drop) == stay);
    super::beside::lemma_without(t.row, gone_of(x));
    super::beside::lemma_without(t.row, hidden_texts(y));
    if let Ok(values) = crate::told::outcomes::in_order(fates) {
        lemma_values(fates);
        let names = cast_names(y, n);
        super::cast::lemma_as_many_names(y, n);
        lemma_cast_names_of(y, n);
        lemma_of_casts(y, n, |k: int| name_of(y.lists@[k].0));
        let set = with_names(names, values);
        assert(Seq::new(last.len(), |m: int| (last[m].0, values[m])) =~= set) by {
            assert forall|m: int| 0 <= m < last.len() implies (#[trigger] last[m]).0
                == names[m] by {
                let k = lemma_nth_cast(y, n, m);
                assert(super::cast::is_cast_of(then[m], y.lists@[k], rows));
            }
        }
        let a = over(stay, set);
        let b = crate::kql::beside::without(over(less, set), more);
        lemma_over_in_order(stay, set);
        lemma_over_in_order(less, set);
        super::beside::lemma_without(over(less, set), more);
        lemma_over_union(stay, set);
        lemma_over_union(less, set);
        lemma_less_map(t.row, |c: Text| gone_of(x).contains(c));
        lemma_less_map(t.row, |c: Text| hidden_texts(y).contains(c));
        lemma_less_map(over(less, set), |c: Text| more.contains(c));
        assert(x.index is None ==> !as_map(set).contains_key(hidden())) by {
            if x.index is None && as_map(set).contains_key(hidden()) {
                lemma_keys(set, hidden());
                super::super::told::applied::lemma_key_at(set, hidden());
                let m = choose|m: int| 0 <= m < set.len() && (#[trigger] set[m]).0 == hidden();
                let k = lemma_nth_cast(y, n, m);
                assert(name_of(y.lists@[k].0) == hidden());
            }
        }
        assert forall|c: Text| #[trigger]
            gone_of(x).contains(c) == (hidden_texts(y).contains(c) || more.contains(c)) by {
            if x.index is None {
                let h = hidden_texts(y);
                let all = h.push(hidden());
                assert(gone_of(x) == all);
                assert(more[0] == hidden());
                if all.contains(c) {
                    let m = choose|m: int| 0 <= m < all.len() && all[m] == c;
                    if m < h.len() {
                        assert(h[m] == c);
                    }
                }
                if h.contains(c) {
                    let m = choose|m: int| 0 <= m < h.len() && h[m] == c;
                    assert(all[m] == c);
                }
                if more.contains(c) {
                    assert(all[h.len() as int] == c);
                }
            }
        }
        assert(as_map(a) =~= as_map(b));
        lemma_same_columns(a, b);
        assert(set_on(t.row, last, keep, drop, values) == a);
        assert(cast_row(y, less, fates) == Ok::<Seq<Record>, Stop>(seq![over(less, set)]));
        assert(crate::kql::abreast::all_without(seq![over(less, set)], more) =~= seq![b]);
        assert(bare_rows(seq![Tuple { row: a, ..t }]) =~= seq![a]);
    }
}

/// The hidden names are the same whatever the stage says of its number.
pub(in crate::kql) proof fn lemma_same_hidden(x: Expand, y: Expand, k: nat)
    requires
        x.lists == y.lists,
    ensures
        of_casts(x, k, |i: int| hides_as(x, i)) == of_casts(y, k, |i: int| hides_as(y, i)),
    decreases k,
{
    if k > 0 {
        lemma_same_hidden(x, y, (k - 1) as nat);
    }
}

/// Rows that some places give, one after the other, are good where those of each place are.
proof fn lemma_each_good(
    n: nat,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    good: spec_fn(Record) -> bool,
)
    requires
        forall|i: int|
            0 <= i < n ==> ((#[trigger] g(i)) matches Ok(rows) ==> forall|j: int|
                0 <= j < rows.len() ==> good(#[trigger] rows[j])),
    ensures
        each_row(n, g) matches Ok(rows) ==> forall|j: int|
            0 <= j < rows.len() ==> good(#[trigger] rows[j]),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_good(m, g, good);
        assert(g(m as int) == g(n - 1));
    }
}

/// The rows of the last `map` are those of the casts without the hidden number, and so what the
/// stage allows.
proof fn lemma_finish(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    n: nat,
    rows: Tuples,
    f: spec_fn(int) -> Fate<Tuples>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    g2: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        covers_kept(q, t, x),
        numbered_as(x, y),
        is_kept_stage(t, y),
        names_well(t, y),
        t.stored == Map::<Text, Text>::empty(),
        (held_table(q, t, y).may)(each_row(n, g2)),
        forall|i: int|
            0 <= i < n ==> (#[trigger] g2(i) matches Ok(more) ==> all_fit(
                q,
                held_table(q, t, y),
                more,
            )),
        forall|i: int| 0 <= i < n ==> (#[trigger] g(i)) == bared(f(i)),
        forall|i: int|
            0 <= i < n ==> #[trigger] g(i) == dropped_all(
                if x.index is Some {
                    Seq::empty()
                } else {
                    seq![hidden()]
                },
                g2(i),
            ),
    ensures
        match each_row(n, f) {
            Ok(all) => (held_table(q, t, x).may)(Ok(bare_rows(all))) && all_fit(
                q,
                held_table(q, t, x),
                bare_rows(all),
            ),
            Err(stop) => (held_table(q, t, x).may)(Err(stop)),
        },
{
    let more = if x.index is Some {
        Seq::<Text>::empty()
    } else {
        seq![hidden()]
    };
    let v = held_table(q, t, y);
    let good = |row: Record| fits_row(q, v, row);
    let whole = each_row(n, g2);
    super::spread::lemma_good(q, v, n, g2, good);
    lemma_each_good(n, g2, good);
    if let Ok(all) = whole {
        super::spread::lemma_good_fit(q, v, all, good);
    }
    lemma_dropped_each(more, n, g2, g);
    let kept = dropped_all(more, whole);
    if x.index is Some {
        assert(y == x);
        if let Ok(all) = whole {
            assert forall|i: int| 0 <= i < all.len() implies #[trigger] crate::kql::beside::without(
                all[i],
                more,
            ) == all[i] by {
                assert(fits_row(q, v, all[i]));
                lemma_without_none(all[i], more);
            }
            assert(crate::kql::abreast::all_without(all, more) =~= all);
        }
        assert(kept == whole);
    } else {
        lemma_hidden_plain();
        lemma_apart(t, y);
        super::hidden::lemma_none_listed(t, x, hidden(), x.lists@.len());
        assert(super::meaning::tables::expanded::well_listed(t, x)) by {
            assert forall|k: int|
                0 <= k < x.lists@.len() implies super::meaning::tables::expanded::list_name(
                t,
                (#[trigger] x.lists@[k]).0,
            ) is Some by {
                assert(super::spread::is_list(t.columns, x.lists@[k]));
            }
        }
        lemma_dropped(q, t, x, y, hidden(), whole);
    }
    assert(each_row(n, g) == kept);
    let bare_g = |i: int| bared(f(i));
    lemma_each_row_alike(n, g, bare_g);
    let any = |row: Record| true;
    super::extended::lemma_bare_each(n, f, g, any);
}

/// Without no name a row is itself.
proof fn lemma_without_none(row: Record, gone: Seq<Text>)
    requires
        names_in_order(row),
        gone.len() == 0,
    ensures
        crate::kql::beside::without(row, gone) == row,
{
    let less = crate::kql::beside::without(row, gone);
    super::beside::lemma_without(row, gone);
    lemma_less_map(row, |c: Text| gone.contains(c));
    assert(as_map(less) =~= as_map(row));
    lemma_same_columns(less, row);
}

/// The plan of such a table gives what the stage allows.
pub(in crate::kql) proof fn lemma_kept_plan(
    q: Asked,
    t: Tabled,
    x: Expand,
    named: Seq<(Text, formal::Json)>,
    j: formal::Json,
    r: formal::Json,
)
    requires
        covers_kept(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        is_kept_plan(j, r, x, q.rows),
        gives(j, named, q, t),
    ensures
        gives(r, named, q, held_table(q, t, x)),
{
    let (y, set, pairs, made, then, gone, a, b, c, d) = choose|
        y: Expand,
        set: Seq<(String, Term)>,
        pairs: Seq<(String, String)>,
        made: Seq<(String, Term)>,
        then: Seq<(String, Term)>,
        gone: Seq<String>,
        a: formal::Json,
        b: formal::Json,
        c: formal::Json,
        d: formal::Json,
    |
        numbered_as(x, y) && #[trigger] kept_by(
            j,
            r,
            x,
            y,
            q.rows,
            set,
            pairs,
            made,
            then,
            gone,
            a,
            b,
            c,
            d,
        );
    lemma_numbered_stage(q, t, x, y);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(held_table(q, t, x), at) implies #[trigger] gives_so(
        q,
        held_table(q, t, x),
        w,
        p,
        at,
    ) by {
        lemma_kept_here(
            q,
            t,
            x,
            y,
            j,
            r,
            named,
            set,
            pairs,
            made,
            then,
            gone,
            a,
            b,
            c,
            d,
            w,
            p,
            at,
        );
    }
    reveal(gives);
}

/// What is asked of the stage with its number follows from what is asked of the stage.
proof fn lemma_numbered_stage(q: Asked, t: Tabled, x: Expand, y: Expand)
    requires
        covers_kept(q, t, x),
        numbered_as(x, y),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        is_kept_stage(t, y),
        names_well(t, y),
        texts_there(q, t, y),
{
    let n = x.lists@.len();
    assert(x.lists == y.lists);
    super::spread::lemma_same_lists(t.columns, x, y, n);
    assert forall|k: int| 0 <= k < n implies #[trigger] hides_as(x, k) == hides_as(y, k) by {}
    if x.index is None {
        lemma_hidden_plain();
        assert forall|k: int| 0 <= k < n implies y.index->0@ != #[trigger] hides_as(y, k) by {
            lemma_plain_hidden(name_of(y.lists@[k].0));
        }
    }
    assert(names_well(t, y));
    assert forall|j: int, k: int| 0 <= j < n && 0 <= k < n implies name_of(
        (#[trigger] y.lists@[j]).0,
    ) != #[trigger] hides_as(y, k) by {
        assert(x.lists@[j] == y.lists@[j]);
        assert(hides_as(x, k) == hides_as(y, k));
    }
    assert forall|k: int| 0 <= k < n implies !has_column(t.columns, #[trigger] hides_as(y, k)) by {
        assert(hides_as(x, k) == hides_as(y, k));
    }
    lemma_apart(t, y);
    assert(texts_there(q, t, y)) by {
        assert forall|k: int, row: Record, el: Value|
            #![trigger y.lists@[k], super::meaning::tables::expanded::typed_element(super::meaning::tables::on_row(q, t, row), Type::Str, el)]
            0 <= k < y.lists@.len() && y.lists@[k].1 == Some(
                Type::Str,
            ) implies super::extended::always_there(
            super::meaning::tables::expanded::typed_element(
                super::meaning::tables::on_row(q, t, row),
                Type::Str,
                el,
            ),
        ) by {
            assert(x.lists@[k] == y.lists@[k]);
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ for the code
/// The number's name put on the node is the node with that member, wherever it stands.
pub(in crate::kql) proof fn lemma_index_member(
    j: formal::Json,
    r: formal::Json,
    from: formal::Json,
    pairs: Seq<(String, String)>,
    place: Text,
)
    requires
        put_in(j, "index"@, formal::Json::Str(place), r),
        is_node(j, "expand"@, members(from, pairs, None)),
    ensures
        is_node(r, "expand"@, members(from, pairs, Some(place))),
{
    letters!["node" "input" "columns" "index" "missing" "empty" "maps"];
    let index = ("index"@, formal::Json::Str(place));
    let (last, ordered) = (
        members(from, pairs, None).push(index),
        members(from, pairs, Some(place)),
    );
    lemma_adds_one(j, index.0, index.1, r);
    assert(members(from, pairs, None) + seq![index] =~= last);
    assert(is_node(r, "expand"@, last));
    let node = seq![("node"@, formal::Json::Str("expand"@))];
    assert forall|k: Text| #[trigger] member(node + last, k) == member(node + ordered, k) by {
        reveal_with_fuel(member, 9);
        let (a, b) = (node + last, node + ordered);
        assert(a.len() == 7 && b.len() == 7);
        assert(a =~= seq![a[0], a[1], a[2], a[3], a[4], a[5], a[6]]);
        assert(b =~= seq![a[0], a[1], a[2], a[6], a[3], a[4], a[5]]);
    }
}

/// What says of the lists says nothing else of the stage.
pub(in crate::kql) proof fn lemma_kept_alone(
    x: Expand,
    y: Expand,
    set: Seq<(String, Term)>,
    pairs: Seq<(String, String)>,
    made: Seq<(String, Term)>,
    then: Seq<(String, Term)>,
    place: Text,
    rows: RowsSay,
)
    requires
        x.lists == y.lists,
        are_held(set, x, x.lists@.len()),
        are_kept_pairs(pairs, x),
        are_elements(made, x, place, x.lists@.len()),
        are_casts(then, x, rows, x.lists@.len()),
    ensures
        are_held(set, y, y.lists@.len()),
        are_kept_pairs(pairs, y),
        are_elements(made, y, place, y.lists@.len()),
        are_casts(then, y, rows, y.lists@.len()),
{
    let n = x.lists@.len();
    super::cast::lemma_casts_in_alone(x, y, n);
    assert forall|i: int| 0 <= i <= n implies #[trigger] casts_in(x, i as nat) == casts_in(
        y,
        i as nat,
    ) by {
        super::cast::lemma_casts_in_alone(x, y, i as nat);
    }
    assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies ({
        let of = set[casts_in(y, i as nat) as int];
        &&& of.0@ == hides_as(y, i)
        &&& forall|z: means_as::Term| #[trigger]
            says_term(of.1.formal(), z) ==> z == means_as::Term::Held(
                list_of(y.lists@[i].0)->0,
                None,
            )
    }) by {
        assert(x.lists@[i] == y.lists@[i]);
        assert(casts_in(x, i as nat) == casts_in(y, i as nat));
        assert(hides_as(x, i) == hides_as(y, i));
    }
    assert forall|i: int| 0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies ({
        let of = made[casts_in(y, i as nat) as int];
        &&& of.0@ == name_of(y.lists@[i].0)
        &&& forall|z: means_as::Term| #[trigger]
            says_term(of.1.formal(), z) ==> is_element_term(
                z,
                hides_as(y, i),
                place,
                name_of(y.lists@[i].0),
            )
    }) by {
        assert(x.lists@[i] == y.lists@[i]);
        assert(casts_in(x, i as nat) == casts_in(y, i as nat));
        assert(hides_as(x, i) == hides_as(y, i));
    }
    assert forall|i: int|
        0 <= i < n && is_cast(#[trigger] y.lists@[i]) implies super::cast::is_cast_of(
        then[casts_in(y, i as nat) as int],
        y.lists@[i],
        rows,
    ) by {
        assert(x.lists@[i] == y.lists@[i]);
        assert(casts_in(x, i as nat) == casts_in(y, i as nat));
    }
    assert forall|k: int| 0 <= k < pairs.len() implies (#[trigger] pairs[k]).0@ == source_of(y, k)
        && pairs[k].1@ == name_of(y.lists@[k].0) by {
        assert(source_of(x, k) == source_of(y, k));
        assert(x.lists@[k] == y.lists@[k]);
    }
}

} // verus!

verus! {

/// What the lowering of `mv-expand` makes where it keeps lists is such a plan of the table it
/// had.
pub(in crate::kql) proof fn lemma_kept(k: Kql, from: Table, to: Table, x: Expand, s: Stage)
    requires
        s.is matches Does::Expand(of) && of == x,
        forall|t: Tabled| t.columns == known(from.columns@) ==> #[trigger] placed(t, x, true) == x,
        are_kept(known(from.columns@), x),
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_kept(
            from,
            to,
            x,
            k.s.follows().says().rows,
        ),
    ensures
        walks_stage(k, from, k, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        k,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        assert(placed(t, x, true) == x);
        let u = expanded(q, t, s);
        if covers_computed(q, t, x) {
            super::computed_plan::lemma_not_columns(t.columns, x);
        }
        lemma_is(q, t, s, x);
        lemma_columns(t, x, x.lists@.len());
        assert(after_stage(q, t, s) == u);
        assert(at_work(k, to, q, u));
        if stands(k, from, q, t) {
            assert(covers_kept(q, t, x));
            lemma_kept_plan(q, t, x, k.s.named(), from.plan.formal(), to.plan.formal());
            lemma_held_meant(q, t, s, x, k.s.named(), to.plan.formal());
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ that something is covered
/// `mv-expand l to typeof(long)` of a table whose one column is `l` is covered, with a row where
/// `l` is `[[5], 6]`. The first element stands as the list that it is, so it is cast as one, which
/// no number is, and the second as 6.
proof fn check_a_typed_column_is_covered(q: Asked, base: Tabled, x: Expand)
    requires
        !x.copied && !x.as_arrays && x.limit is None && x.index is None && x.later@.len() == 0,
        x.lists@.len() == 1 && x.lists@[0].1 == Some(Type::Long),
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing && n.text@ == "l"@,
        doubled("l"@) == "l"@,
{
    let l = "l"@;
    let five = Value::List(seq![Value::Int(5)]);
    let row: Record = seq![(l, Value::List(seq![five, Value::Int(6)]))];
    let t = Tabled {
        columns: seq![(l, Type::Dyn)],
        may: |f: Fate<Seq<Record>>| f == Ok::<Seq<Record>, Stop>(seq![row]),
        ..base
    };
    reveal_strlit("l");
    reveal_strlit("list::");
    reveal_strlit("index::1");
    assert(l.len() == 1);
    let hidden_name = hides_as(x, 0);
    assert(hidden_name.len() == 7);
    assert(hidden().len() == 8);
    assert(name_of(x.lists@[0].0) == l);
    assert(list_of(x.lists@[0].0) == Some(l));
    assert(t.columns.drop_last() =~= Seq::empty());
    reveal_with_fuel(found, 3);
    assert(found(t.columns, l) == Some(Type::Dyn));
    super::beside::lemma_found_has(t.columns, hidden_name);
    super::beside::lemma_found_has(t.columns, hidden());
    assert(!has_column(t.columns, hidden_name));
    assert(!has_column(t.columns, hidden()));
    assert(row.drop_last() =~= Seq::empty());
    assert(as_map(row) =~= Map::<Text, Value>::empty().insert(l, row[0].1)) by {
        reveal_with_fuel(as_map, 3);
    }
    lemma_keys(row, l);
    lemma_keys(row, hidden_name);
    lemma_keys(row, hidden());
    assert(!holds(row, hidden_name));
    assert(!holds(row, hidden()));
    assert(names_in_order(row));
    assert(column(Value::Map(row), l) == row[0].1) by {
        lemma_column_there(row, l);
    }
    assert(held(x, row, 0) == row[0].1);
    assert(is_cast(x.lists@[0]));
    assert(is_list(t.columns, x.lists@[0]));
    assert(are_lists(t.columns, x));
    assert(covers_kept(q, t, x));
    assert(meant_element(x, row, 0, 0) == five);
    assert(meant_element(x, row, 0, 1) == Value::Int(6));
}

} // verus!
