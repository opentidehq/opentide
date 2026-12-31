//! That what the module's terms hold of a named group is what the meaning of `rex` writes, in one
//! row.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::function::present;
use opentide_semantics::json::as_text;
use opentide_semantics::text::{Asks, Match, regex_matches};
use opentide_semantics::value::{Record, Text, Value, listed, one, own as is_own, with};
use vstd::prelude::*;

use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_put, lemma_reads_itself,
    lemma_same_row, lemma_time_names, lemma_written,
};
use super::expression::as_splunk_holds;
use super::expression::captured::{
    caught, caught_in, first_or_joined, held_in, lemma_held_add, of_one, took, written,
};
use super::expression::sides::of_a_list;
use super::expression::texted::{in_order, text_at};
use super::extracted::holds_or_not;
use super::filled::{columns_of, is_filled, lemma_first_column, lemma_still_filled, next_layout};
use super::flows::{asks_of, is_row};
use super::held::{Whole, is_flat, laid_out};
use super::meaning::stages::rows::{
    added, at, first_matches, found, gathered, group_names, group_of, group_values, group_written,
    put, rex_added, rex_row, rex_written, same_row, texts_held, texts_written, with_text,
};
use super::meaning::stages::{Searched, on_row};
use super::meaning::terms::text_of;
use super::meaning::{
    self, Layout, can_hold, column_of, known_of, place_of, plain as as_splunk_has,
};
use super::pins::{is_held, is_read, lemma_places_read, lemma_set_row, set_layout};
use super::renamed::lemma_known_held;
use super::table::{Column, Kind};
use crate::told::many::together;
use crate::told::plans::Ground;
use crate::told::there;

verus! {

// ---- What a column gets
/// The values of a column, none where it has none.
pub(in crate::spl) open spec fn values_of(v: Value) -> Seq<Value> {
    if v is Missing {
        Seq::empty()
    } else {
        listed(v)
    }
}

/// Whether what is caught stands alone, and not after what the column had: the field holds one
/// value, and its first match has the group.
pub(in crate::spl) open spec fn stands_alone(p: Text, name: Text, s: Value) -> bool {
    there(took(p, name, false, false, s))
}

/// What a column has after it, where the field holds `s` and the column had `old`.
pub(in crate::spl) open spec fn normal(
    p: Text,
    name: Text,
    all: bool,
    s: Value,
    old: Value,
) -> Value {
    let held = held_in(caught_in(p, all, values_of(s)), name);
    if held.len() == 0 {
        old
    } else if stands_alone(p, name, s) {
        gathered(held)
    } else {
        gathered(values_of(old) + held)
    }
}

/// What a value of a field is to Splunk: texts, each of which it is tested as.
pub(in crate::spl) proof fn lemma_held_side(column: Column, v: Value)
    requires
        is_held(column, v),
        !(v is Missing),
    ensures
        ({
            let s = as_splunk_has(v);
            &&& !(s is Missing)
            &&& one(s) == s
            &&& in_order(s)
            &&& s is List <==> v is List
            &&& v is List ==> s == v
            &&& listed(s).len() == listed(v).len()
            &&& forall|i: int|
                0 <= i < listed(s).len() ==> as_text(#[trigger] listed(s)[i]) is Some && text_of(
                    listed(v)[i],
                ) == as_text(listed(s)[i])
        }),
{
    if let Value::List(items) = v {
        assert forall|i: int| 0 <= i < items.len() implies of_a_list(#[trigger] items[i]) by {
            assert(listed(v)[i] == items[i]);
        }
        if items.len() == 1 {
            assert(one(items[0]) == items[0]);
        }
    } else {
        assert(listed(v)[0] == v);
        if v is Time {
            super::compared::lemma_has_seconds(v);
        }
        assert(one(as_splunk_has(v)) == as_splunk_has(v));
    }
}

/// A pattern that has names is one that is read.
pub(in crate::spl) proof fn lemma_names_read(p: Text, s: Text)
    requires
        group_names(p).len() > 0,
    ensures
        found(p, Asks::Groups, s) is Some,
{
    reveal(regex_matches);
}

/// The matches in each text are those that the module's call takes.
proof fn lemma_first_matches(p: Text, all: bool, texts: Seq<Option<Text>>, items: Seq<Value>)
    requires
        group_names(p).len() > 0,
        texts.len() == items.len(),
        forall|i: int|
            0 <= i < items.len() ==> as_text(#[trigger] items[i]) is Some && texts[i] == as_text(
                items[i],
            ),
    ensures
        first_matches(
            p,
            if all {
                0
            } else {
                1
            },
            texts,
        ) == Some(caught_in(p, all, items)),
    decreases items.len(),
{
    if items.len() > 0 {
        let (rest, left) = (items.skip(1), texts.skip(1));
        assert forall|i: int| 0 <= i < rest.len() implies as_text(#[trigger] rest[i]) is Some
            && left[i] == as_text(rest[i]) by {
            assert(rest[i] == items[i + 1]);
        }
        lemma_first_matches(p, all, left, rest);
        assert(as_text(items[0]) is Some);
        lemma_names_read(p, text_at(items[0]));
        let m = found(p, Asks::Groups, text_at(items[0]))->0;
        if m.len() == 1 {
            assert(m.take(1) =~= m);
        }
    }
}

/// Some values, gathered, are one value or a list of them.
proof fn lemma_gathered(items: Seq<Value>)
    requires
        forall|i: int|
            0 <= i < items.len() ==> of_a_list(#[trigger] items[i]) || items.len() == 1 && one(
                items[i],
            ) == items[i] && !(items[i] is Missing),
    ensures
        items.len() > 0 ==> one(gathered(items)) == gathered(items) && !(gathered(items) is Missing)
            && one(Value::List(items)) == gathered(items),
{
    if items.len() == 1 {
        assert(of_a_list(items[0]) || one(items[0]) == items[0]);
    }
}

/// The values of two in one list.
proof fn lemma_two_together(a: Value, b: Value)
    requires
        forall|i: int| 0 <= i < values_of(a).len() ==> !(#[trigger] values_of(a)[i] is Missing),
        forall|i: int| 0 <= i < values_of(b).len() ==> !(#[trigger] values_of(b)[i] is Missing),
    ensures
        together(seq![a, b]) == Value::List(values_of(a) + values_of(b)),
{
    let parts = seq![a, b].map_values(|v: Value| listed(v));
    assert(parts =~= seq![listed(a), listed(b)]);
    reveal_with_fuel(Seq::<Seq<Value>>::flatten, 3);
    assert(parts.drop_first() =~= seq![listed(b)]);
    assert(parts.drop_first().drop_first() =~= Seq::empty());
    assert(parts.flatten() =~= listed(a) + listed(b));
    super::expression::captured::lemma_present_add(listed(a), listed(b));
    lemma_present_listed(a);
    lemma_present_listed(b);
}

proof fn lemma_present_listed(a: Value)
    requires
        forall|i: int| 0 <= i < values_of(a).len() ==> !(#[trigger] values_of(a)[i] is Missing),
    ensures
        present(listed(a)) == values_of(a),
{
    if a is Missing {
        let none = seq![a];
        assert(listed(a) =~= none);
        reveal_with_fuel(Seq::filter, 2);
        assert(none.drop_last() =~= Seq::<Value>::empty());
        assert(none.last() is Missing);
        assert(present(none) =~= Seq::<Value>::empty());
    } else {
        assert forall|i: int| 0 <= i < listed(a).len() implies !(#[trigger] listed(
            a,
        )[i] is Missing) by {
            assert(values_of(a)[i] == listed(a)[i]);
        }
        super::expression::captured::lemma_all_present(listed(a));
    }
}

/// Whether a value is one that a column had: of Splunk's, and no list of one.
pub(in crate::spl) open spec fn is_old(v: Value) -> bool {
    is_flat(v) && one(v) == v && as_splunk_holds(v)
}

/// The values of a column are there, and what is caught stands after them.
proof fn lemma_after_old(old: Value, held: Seq<Value>)
    requires
        is_old(old),
        held.len() > 0,
        forall|i: int| 0 <= i < held.len() ==> #[trigger] held[i] is Str,
    ensures
        one(gathered(values_of(old) + held)) == gathered(values_of(old) + held),
        !(gathered(values_of(old) + held) is Missing),
        one(Value::List(values_of(old) + held)) == gathered(values_of(old) + held),
        together(seq![old, Value::List(held)]) == Value::List(values_of(old) + held),
        held.len() == 1 ==> together(seq![old, held[0]]) == Value::List(values_of(old) + held),
        gathered(values_of(old)) == old,
{
    let items = values_of(old) + held;
    assert forall|i: int| 0 <= i < values_of(old).len() implies !(#[trigger] values_of(
        old,
    )[i] is Missing) by {
        assert(listed(old)[i] == values_of(old)[i]);
    }
    if values_of(old).len() == 0 {
        assert(items =~= held);
        assert forall|i: int| 0 <= i < items.len() implies of_a_list(#[trigger] items[i]) by {
            assert(items[i] == held[i]);
        }
        lemma_gathered(items);
    } else {
        assert(items.len() > 1);
        assert(gathered(items) == Value::List(items));
    }
    lemma_two_together(old, Value::List(held));
    if held.len() == 1 {
        assert(held[0] is Str);
        assert(values_of(held[0]) =~= held);
        lemma_two_together(old, held[0]);
    }
    if let Value::List(all) = old {
        assert(values_of(old) == all);
        if all.len() == 1 {
            assert(!(listed(old)[0] is List));
            assert(one(all[0]) == all[0]);
        } else if all.len() == 0 {
            assert(as_splunk_holds(old));
        }
    }
}

/// What a group holds are texts.
proof fn lemma_held_texts(ms: Seq<Match>, name: Text)
    ensures
        forall|i: int| 0 <= i < held_in(ms, name).len() ==> #[trigger] held_in(ms, name)[i] is Str,
{
}

/// Of the first match a group holds its text.
proof fn lemma_first_held(ms: Seq<Match>, name: Text)
    requires
        ms.len() > 0,
    ensures
        held_in(ms.take(1), name) == match group_of(ms[0], name) {
            Some(t) => seq![Value::Str(t)],
            None => Seq::empty(),
        },
        held_in(ms, name) == held_in(ms.take(1), name) + held_in(ms.skip(1), name),
{
    let first = ms.take(1);
    reveal_with_fuel(Seq::filter, 2);
    assert(first.drop_last() =~= Seq::<Match>::empty());
    assert(first.last() == ms[0]);
    assert(held_in(first, name) =~= match group_of(ms[0], name) {
        Some(t) => seq![Value::Str(t)],
        None => Seq::empty(),
    });
    assert(ms =~= first + ms.skip(1));
    lemma_held_add(first, ms.skip(1), name);
}

/// The term of the module has it, up to a list of one value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_term_normal(
    p: Text,
    name: Text,
    all: bool,
    lists: bool,
    s: Value,
    old: Value,
    has_it: bool,
)
    requires
        is_old(old),
        one(s) == s,
        in_order(s),
        s is List ==> lists,
        !has_it ==> old is Missing,
    ensures
        one(written(p, name, all, lists, s, old, has_it)) == normal(p, name, all, s, old),
        written(p, name, all, lists, s, old, has_it) is Missing <==> normal(
            p,
            name,
            all,
            s,
            old,
        ) is Missing,
        one(normal(p, name, all, s, old)) == normal(p, name, all, s, old),
{
    hide(together);
    hide(group_of);
    let held = held_in(caught_in(p, all, values_of(s)), name);
    lemma_held_texts(caught_in(p, all, values_of(s)), name);
    let now = took(p, name, all, lists, s);
    if s is Missing {
        assert(held =~= Seq::empty());
    } else {
        if !(s is List) {
            lemma_one_caught(p, all, s);
            super::expression::captured::lemma_one_held(p, text_at(s), name);
            lemma_alone_held(p, all, s, name);
        }
        if held.len() > 0 {
            lemma_after_old(old, held);
            assert forall|i: int| 0 <= i < held.len() implies of_a_list(#[trigger] held[i]) by {
                assert(held[i] is Str);
            }
            lemma_gathered(held);
            assert(values_of(Value::Missing) + held =~= held);
            assert(there(now));
        }
    }
}

/// One value has the matches of its text.
proof fn lemma_one_caught(p: Text, all: bool, s: Value)
    requires
        !(s is List),
        !(s is Missing),
    ensures
        caught_in(p, all, values_of(s)) == caught(p, all, text_at(s)),
{
    reveal_with_fuel(caught_in, 2);
    assert(values_of(s).skip(1) =~= Seq::empty());
    assert(values_of(s)[0] == s);
    assert(caught(p, all, text_at(s)) + Seq::<Match>::empty() =~= caught(p, all, text_at(s)));
}

/// What the first match has is caught, and nothing else where only it counts.
proof fn lemma_alone_held(p: Text, all: bool, s: Value, name: Text)
    requires
        !(s is List),
        !(s is Missing),
    ensures
        stands_alone(p, name, s) ==> held_in(caught(p, all, text_at(s)), name).len() > 0,
        !all ==> (stands_alone(p, name, s) <==> held_in(caught(p, all, text_at(s)), name).len()
            > 0),
{
    let first = held_in(caught(p, false, text_at(s)), name);
    lemma_held_texts(caught(p, false, text_at(s)), name);
    if let Some(ms) = found(p, Asks::Groups, text_at(s)) {
        if ms.len() > 0 {
            lemma_first_held(ms, name);
        }
    }
    if first.len() > 0 {
        assert(first[0] is Str);
    }
}

/// So has the meaning where the field holds one value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_group_normal(p: Text, name: Text, all: bool, s: Value, old: Value)
    requires
        group_names(p).len() > 0,
        is_old(old),
        !(s is List),
        !(s is Missing),
    ensures
        group_written(
            old,
            found(p, Asks::Groups, text_at(s))->0,
            if all {
                0
            } else {
                1
            },
            name,
        ) == normal(p, name, all, s, old),
{
    hide(group_of);
    lemma_names_read(p, text_at(s));
    lemma_one_caught(p, all, s);
    lemma_alone_held(p, all, s, name);
    let ms = found(p, Asks::Groups, text_at(s))->0;
    if ms.len() > 0 {
        lemma_first_held(ms, name);
        if ms.len() == 1 {
            assert(ms.take(1) =~= ms);
        }
        let later = held_in(ms.skip(1), name);
        let whole = held_in(ms, name);
        let first = held_in(ms.take(1), name);
        lemma_held_texts(ms, name);
        if all {
            assert(group_values(old, ms, name) =~= if first.len() > 0 {
                whole
            } else {
                values_of(old) + whole
            });
            if whole.len() == 0 {
                assert(values_of(old) + whole =~= values_of(old));
                lemma_gathered_old(old);
            }
            assert(stands_alone(p, name, s) <==> first.len() > 0);
        } else {
            assert(first.len() <= 1);
        }
    } else {
        lemma_no_matches(name);
        if !all {
            assert(caught(p, all, text_at(s)) =~= Seq::<Match>::empty());
        }
    }
}

pub(in crate::spl) proof fn lemma_no_matches(name: Text)
    ensures
        held_in(Seq::<Match>::empty(), name) == Seq::<Value>::empty(),
{
    reveal(Seq::filter);
    assert(held_in(Seq::<Match>::empty(), name) =~= Seq::<Value>::empty());
}

/// What a column had, gathered, is what it had.
proof fn lemma_gathered_old(old: Value)
    requires
        is_old(old),
    ensures
        gathered(values_of(old)) == old,
{
    lemma_after_old(old, seq![Value::Str(Seq::empty())]);
}

/// And where it holds several.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_added_normal(p: Text, name: Text, all: bool, s: Value, old: Value)
    requires
        is_old(old),
        s is List,
    ensures
        added(old, caught_in(p, all, listed(s)), name) == normal(p, name, all, s, old),
{
    hide(group_of);
    let ms = caught_in(p, all, listed(s));
    assert(added(old, ms, name) == if held_in(ms, name).len() == 0 {
        old
    } else {
        gathered(values_of(old) + held_in(ms, name))
    });
    assert(!stands_alone(p, name, s));
}

/// What a column gets is what it can hold.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_normal_held(
    column: Column,
    p: Text,
    name: Text,
    all: bool,
    s: Value,
    old: Value,
)
    requires
        is_held(column, old),
        !(column.kind is Time),
        s is List ==> all || column.list,
        listed(old).len() + held_in(caught_in(p, all, values_of(s)), name).len()
            <= 0x7fff_ffff_ffff_ffff,
    ensures
        is_held(with_text(column, all), normal(p, name, all, s, old)),
{
    hide(group_of);
    let to = with_text(column, all);
    let held = held_in(caught_in(p, all, values_of(s)), name);
    let r = normal(p, name, all, s, old);
    lemma_held_texts(caught_in(p, all, values_of(s)), name);
    assert forall|i: int| 0 <= i < values_of(old).len() implies {
        let x = #[trigger] values_of(old)[i];
        !(x is List) && !(x is Map) && !(x is Missing) && super::meaning::is_of(column.kind, x)
    } by {
        assert(listed(old)[i] == values_of(old)[i]);
    }
    if held.len() == 0 {
        assert(r == old);
    } else {
        lemma_after_old(old, held);
        assert forall|i: int| 0 <= i < held.len() implies of_a_list(#[trigger] held[i]) by {
            assert(held[i] is Str);
        }
        lemma_gathered(held);
        if !all && !(s is List) {
            if !(s is Missing) {
                lemma_one_caught(p, all, s);
                lemma_alone_held(p, all, s, name);
                super::expression::captured::lemma_one_held(p, text_at(s), name);
            } else {
                lemma_no_matches(name);
            }
            assert(held.len() == 1 && r == held[0]);
        }
        if let Value::List(items) = old {
            assert(column.list);
            assert forall|i: int| 0 <= i < items.len() implies !(#[trigger] items[i] is Bool) && !(
            items[i] is Duration) by {}
        }
        let both = values_of(old) + held;
        assert forall|i: int| 0 <= i < both.len() implies {
            let x = #[trigger] both[i];
            !(x is List) && !(x is Map) && !(x is Missing) && !(x is Bool) && !(x is Duration)
                && super::meaning::is_of(to.kind, x)
        } by {
            if i < values_of(old).len() {
                assert(both[i] == values_of(old)[i]);
            } else {
                assert(both[i] == held[i - values_of(old).len()]);
            }
        }
        assert(is_held(to, r));
    }
}

// ---- One row
/// A row with each of some fields written by what it had.
pub(in crate::spl) open spec fn each_put(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    f: spec_fn(Text, Value) -> Value,
) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        let place = place_of(cols, names[0]);
        each_put(cols, put(row, place, f(names[0], at(row, place))), names.skip(1), f)
    }
}

/// The values that are written.
pub(in crate::spl) open spec fn writer(p: Text, all: bool, s: Value) -> spec_fn(
    Text,
    Value,
) -> Value {
    |name: Text, old: Value| normal(p, name, all, s, old)
}

/// Whether no name comes twice.
pub(in crate::spl) open spec fn apart(names: Seq<Text>) -> bool {
    forall|i: int, j: int| 0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j]
}

/// Whether each of some fields is one that is written, and has what may be written over.
pub(in crate::spl) open spec fn are_old(cols: Layout, row: Record, names: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i]) && is_old(
            one(cell(row, column_of(names[i]))),
        )
}

/// What stands in the row after it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_each_put(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    f: spec_fn(Text, Value) -> Value,
)
    requires
        is_plain_row(row),
        apart(names),
        are_old(cols, row, names),
        forall|i: int|
            0 <= i < names.len() ==> is_flat(
                one(f(#[trigger] names[i], one(cell(row, column_of(names[i]))))),
            ),
    ensures
        is_plain_row(each_put(cols, row, names, f)),
        forall|c: Text|
            !columns_of(names).contains(c) ==> #[trigger] cell(each_put(cols, row, names, f), c)
                == cell(row, c),
        forall|i: int|
            0 <= i < names.len() ==> cell(
                each_put(cols, row, names, f),
                column_of(#[trigger] names[i]),
            ) == f(names[i], one(cell(row, column_of(names[i])))),
    decreases names.len(),
{
    if names.len() > 0 {
        let (name, rest) = (names[0], names.skip(1));
        let c = column_of(name);
        assert(is_filled(cols, names[0]));
        assert(place_of(cols, name) == c);
        lemma_reads_itself(row, c);
        let v = f(name, at(row, c));
        lemma_put(row, c, v);
        let next = put(row, c, v);
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == names[i + 1]
            && column_of(rest[i]) != c && cell(next, column_of(rest[i])) == cell(
            row,
            column_of(names[i + 1]),
        ) by {
            lemma_column_of(name, rest[i]);
            assert(names[0] != names[i + 1]);
        }
        assert(apart(rest)) by {
            assert forall|i: int, j: int| 0 <= i < j < rest.len() implies #[trigger] rest[i]
                != #[trigger] rest[j] by {
                assert(names[i + 1] != names[j + 1]);
            }
        }
        lemma_each_put(cols, next, rest, f);
        let r = each_put(cols, row, names, f);
        assert(r == each_put(cols, next, rest, f));
        assert forall|d: Text| !columns_of(names).contains(d) implies #[trigger] cell(r, d) == cell(
            row,
            d,
        ) by {
            lemma_first_column(names, d);
        }
        assert forall|i: int| 0 <= i < names.len() implies cell(r, column_of(#[trigger] names[i]))
            == f(names[i], one(cell(row, column_of(names[i])))) by {
            if i == 0 {
                assert(!columns_of(rest).contains(c)) by {
                    if columns_of(rest).contains(c) {
                        let k = choose|k: int| 0 <= k < rest.len() && columns_of(rest)[k] == c;
                        assert(column_of(rest[k]) == c);
                    }
                }
            } else {
                assert(rest[i - 1] == names[i]);
            }
        }
    }
}

/// `rex` of one value writes so.
pub(in crate::spl) proof fn lemma_rex_written(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    ms: Seq<Match>,
    most: nat,
)
    ensures
        rex_written(cols, row, names, ms, most) == each_put(
            cols,
            row,
            names,
            |name: Text, old: Value| group_written(old, ms, most, name),
        ),
    decreases names.len(),
{
    if names.len() > 0 {
        let place = place_of(cols, names[0]);
        lemma_rex_written(
            cols,
            put(row, place, group_written(at(row, place), ms, most, names[0])),
            names.skip(1),
            ms,
            most,
        );
    }
}

/// And of several.
pub(in crate::spl) proof fn lemma_rex_added(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    ms: Seq<Match>,
)
    ensures
        rex_added(cols, row, names, ms) == each_put(
            cols,
            row,
            names,
            |name: Text, old: Value| added(old, ms, name),
        ),
    decreases names.len(),
{
    if names.len() > 0 {
        let place = place_of(cols, names[0]);
        lemma_rex_added(
            cols,
            put(row, place, added(at(row, place), ms, names[0])),
            names.skip(1),
            ms,
        );
    }
}

/// A row in which each column has, up to a list of one value, what another has.
pub(in crate::spl) open spec fn alike_at(a: Record, b: Record) -> bool {
    &&& is_plain_row(a)
    &&& is_plain_row(b)
    &&& forall|c: Text| #[trigger]
        is_read(c) ==> one(cell(a, c)) == one(cell(b, c)) && (cell(a, c) is Missing <==> cell(
            b,
            c,
        ) is Missing)
}

/// It is as good a row.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_alike_at(g: Ground, of: Whole, cols: Layout, a: Record, b: Record)
    requires
        is_row(g, of, cols, a),
        alike_at(b, a),
    ensures
        is_row(g, of, cols, b),
{
    let (x, y) = (on_row(asks_of(g, of), cols, a), on_row(asks_of(g, of), cols, b));
    assert forall|name: Text| #[trigger]
        meaning::read(y, name) == one(cell(b, name)) && is_flat(meaning::read(y, name)) by {
        lemma_reads_itself(b, name);
    }
    assert forall|name: Text| is_read(name) implies #[trigger] meaning::read(y, name)
        == meaning::read(x, name) by {
        lemma_reads_itself(a, name);
    }
    lemma_places_read(cols);
    lemma_time_names();
    assert(is_read("_time"@) && is_read("_indextime"@));
    assert forall|name: Text| #[trigger] meaning::field(y, name) == meaning::field(x, name) by {
        assert(is_read(place_of(cols, name)));
    }
    assert(laid_out(y)) by {
        assert forall|name: Text| #[trigger] is_read(column_of(name)) by {
            lemma_column_of(name, name);
        }
    }
}

/// The row that a stage after it may be asked of.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_put_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    p: Text,
    all: bool,
    s: Value,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        apart(names),
        forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i]),
        forall|i: int|
            0 <= i < names.len() ==> (s is List ==> all || known_of(cols, #[trigger] names[i]).list)
                && listed(one(cell(row, column_of(names[i])))).len() + held_in(
                caught_in(p, all, values_of(s)),
                names[i],
            ).len() <= 0x7fff_ffff_ffff_ffff,
    ensures
        is_row(
            g,
            of,
            texts_written(cols, names, all),
            each_put(cols, row, names, writer(p, all, s)),
        ),
    decreases names.len(),
{
    hide(normal);
    if names.len() > 0 {
        let (name, rest) = (names[0], names.skip(1));
        let c = column_of(name);
        let f = writer(p, all, s);
        let was = one(cell(row, c));
        let column = with_text(known_of(cols, name), all);
        let next = set_layout(cols, name, column);
        assert(is_filled(cols, names[0]));
        assert(place_of(cols, name) == c);
        lemma_known_held(g, of, cols, row, name);
        lemma_reads_itself(row, c);
        let value = f(name, was);
        lemma_normal_held(known_of(cols, name), p, name, all, s, was);
        lemma_set_row(g, of, cols, row, name, column, value);
        let one_more = put(row, c, value);
        lemma_put(row, c, value);
        lemma_written(row, c, value);
        super::pins::lemma_alike_row(g, of, next, with(row, c, value), one_more);
        assert forall|i: int| 0 <= i < rest.len() implies is_filled(next, #[trigger] rest[i]) && (
        s is List ==> all || known_of(next, rest[i]).list) && cell(one_more, column_of(rest[i]))
            == cell(row, column_of(names[i + 1])) && rest[i] == names[i + 1] by {
            lemma_column_of(name, rest[i]);
            assert(names[0] != names[i + 1]);
            assert(is_filled(cols, names[i + 1]));
        }
        assert(apart(rest)) by {
            assert forall|i: int, j: int| 0 <= i < j < rest.len() implies #[trigger] rest[i]
                != #[trigger] rest[j] by {
                assert(names[i + 1] != names[j + 1]);
            }
        }
        lemma_put_row(g, of, next, one_more, rest, p, all, s);
        lemma_put_places(cols, next, one_more, rest, f);
        assert(texts_written(cols, names, all) == texts_written(next, rest, all));
    }
}

/// The places of the fields do not go by what is known of the others.
proof fn lemma_put_places(
    cols: Layout,
    next: Layout,
    row: Record,
    names: Seq<Text>,
    f: spec_fn(Text, Value) -> Value,
)
    requires
        forall|i: int|
            0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i]) && is_filled(
                next,
                names[i],
            ),
    ensures
        each_put(cols, row, names, f) == each_put(next, row, names, f),
    decreases names.len(),
{
    if names.len() > 0 {
        assert(is_filled(cols, names[0]));
        let rest = names.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies is_filled(cols, #[trigger] rest[i])
            && is_filled(next, rest[i]) by {
            assert(rest[i] == names[i + 1]);
        }
        let place = place_of(cols, names[0]);
        lemma_put_places(cols, next, put(row, place, f(names[0], at(row, place))), rest, f);
    }
}

/// What a field of a row holds stands in its place.
pub(in crate::spl) proof fn lemma_field_cell(s: Searched, cols: Layout, row: Record, name: Text)
    requires
        is_plain_row(row),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        meaning::field(on_row(s, cols, row), name) == one(cell(row, place_of(cols, name))),
{
    lemma_reads_itself(row, place_of(cols, name));
    lemma_one_twice(cell(row, place_of(cols, name)));
}

// ---- The row of the meaning
/// The row that each column has what it gets in is one that `rex` allows.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_allowed(
    s: Searched,
    cols: Layout,
    source: Text,
    p: Text,
    all: bool,
    column: Column,
    was: Record,
    out: Record,
)
    requires
        is_plain_row(was),
        cols.elements == Map::<Text, Text>::empty(),
        group_names(p).len() > 0,
        apart(group_names(p)),
        are_old(cols, was, group_names(p)),
        holds_or_not(cols, was, group_names(p)),
        is_held(column, one(cell(was, place_of(cols, source)))),
        alike_at(
            out,
            each_put(
                cols,
                was,
                group_names(p),
                writer(p, all, as_splunk_has(one(cell(was, place_of(cols, source))))),
            ),
        ),
    ensures
        rex_row(
            s,
            cols,
            source,
            p,
            if all {
                0
            } else {
                1
            },
            was,
            out,
        ),
{
    hide(normal);
    hide(group_written);
    hide(added);
    hide(first_matches);
    hide(caught_in);
    hide(rex_written);
    hide(rex_added);
    let names = group_names(p);
    let most: nat = if all {
        0
    } else {
        1
    };
    let v = one(cell(was, place_of(cols, source)));
    let side = as_splunk_has(v);
    let f = writer(p, all, side);
    lemma_field_cell(s, cols, was, source);
    lemma_one_twice(cell(was, place_of(cols, source)));
    assert forall|i: int| 0 <= i < names.len() implies is_flat(
        one(f(#[trigger] names[i], one(cell(was, column_of(names[i]))))),
    ) by {
        assert(is_old(one(cell(was, column_of(names[i])))));
        lemma_normal_flat(p, names[i], all, side, one(cell(was, column_of(names[i]))));
    }
    lemma_each_put(cols, was, names, f);
    if v is Missing {
        assert forall|i: int| 0 <= i < names.len() implies f(
            #[trigger] names[i],
            one(cell(was, column_of(names[i]))),
        ) == one(cell(was, column_of(names[i]))) by {
            lemma_no_matches(names[i]);
            reveal(normal);
            reveal(caught_in);
        }
        lemma_none_written(cols, was, names, f);
        lemma_alike_same(cols, out, each_put(cols, was, names, f), was);
    } else {
        lemma_held_side(column, v);
        if v is List {
            lemma_first_matches(p, all, texts_held(v), listed(side));
            let ms = caught_in(p, all, listed(side));
            let g = |name: Text, old: Value| added(old, ms, name);
            assert forall|i: int| 0 <= i < names.len() implies g(
                #[trigger] names[i],
                one(cell(was, column_of(names[i]))),
            ) == f(names[i], one(cell(was, column_of(names[i])))) by {
                assert(is_old(one(cell(was, column_of(names[i])))));
                lemma_added_normal(p, names[i], all, side, one(cell(was, column_of(names[i]))));
            }
            lemma_each_put(cols, was, names, g);
            lemma_rex_added(cols, was, names, ms);
            lemma_put_same(cols, was, names, f, g);
            lemma_alike_same(
                cols,
                out,
                each_put(cols, was, names, f),
                each_put(cols, was, names, g),
            );
            assert(listed(one(v)).len() != 1);
        } else {
            assert(listed(v)[0] == v && listed(side)[0] == side);
            assert(text_of(v) == as_text(side));
            lemma_names_read(p, text_at(side));
            let ms = found(p, Asks::Groups, text_at(side))->0;
            let g = |name: Text, old: Value| group_written(old, ms, most, name);
            assert forall|i: int| 0 <= i < names.len() implies g(
                #[trigger] names[i],
                one(cell(was, column_of(names[i]))),
            ) == f(names[i], one(cell(was, column_of(names[i])))) by {
                assert(is_old(one(cell(was, column_of(names[i])))));
                lemma_group_normal(p, names[i], all, side, one(cell(was, column_of(names[i]))));
            }
            lemma_each_put(cols, was, names, g);
            lemma_rex_written(cols, was, names, ms, most);
            lemma_put_same(cols, was, names, f, g);
            lemma_alike_same(
                cols,
                out,
                each_put(cols, was, names, f),
                each_put(cols, was, names, g),
            );
        }
    }
}

/// Whatever a column gets is flat.
pub(in crate::spl) proof fn lemma_normal_flat(p: Text, name: Text, all: bool, s: Value, old: Value)
    requires
        is_old(old),
    ensures
        is_flat(one(normal(p, name, all, s, old))),
{
    hide(group_of);
    let held = held_in(caught_in(p, all, values_of(s)), name);
    lemma_held_texts(caught_in(p, all, values_of(s)), name);
    if held.len() > 0 {
        lemma_after_old(old, held);
        assert forall|i: int| 0 <= i < held.len() implies of_a_list(#[trigger] held[i]) by {
            assert(held[i] is Str);
        }
        lemma_gathered(held);
        let both = values_of(old) + held;
        assert forall|i: int| 0 <= i < both.len() implies !(#[trigger] both[i] is List) && !(
        both[i] is Map) && !(both[i] is Missing) by {
            if i < values_of(old).len() {
                assert(listed(old)[i] == both[i]);
            } else {
                assert(both[i] == held[i - values_of(old).len()]);
            }
        }
    }
}

/// Two ways to write the same values give rows alike.
proof fn lemma_put_same(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    f: spec_fn(Text, Value) -> Value,
    g: spec_fn(Text, Value) -> Value,
)
    requires
        apart(names),
        are_old(cols, row, names),
        is_plain_row(row),
        forall|i: int|
            0 <= i < names.len() ==> g(#[trigger] names[i], one(cell(row, column_of(names[i]))))
                == f(names[i], one(cell(row, column_of(names[i])))),
        forall|i: int|
            0 <= i < names.len() ==> is_flat(
                one(f(#[trigger] names[i], one(cell(row, column_of(names[i]))))),
            ),
    ensures
        alike_at(each_put(cols, row, names, f), each_put(cols, row, names, g)),
{
    lemma_each_put(cols, row, names, f);
    lemma_each_put(cols, row, names, g);
    let (a, b) = (each_put(cols, row, names, f), each_put(cols, row, names, g));
    assert forall|c: Text| #[trigger] is_read(c) implies cell(a, c) == cell(b, c) by {
        if columns_of(names).contains(c) {
            let i = choose|i: int| 0 <= i < names.len() && columns_of(names)[i] == c;
            assert(column_of(names[i]) == c);
        }
    }
}

/// What a column had, written again, changes nothing.
proof fn lemma_none_written(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    f: spec_fn(Text, Value) -> Value,
)
    requires
        apart(names),
        are_old(cols, row, names),
        is_plain_row(row),
        forall|i: int|
            0 <= i < names.len() ==> f(#[trigger] names[i], one(cell(row, column_of(names[i]))))
                == one(cell(row, column_of(names[i]))),
        holds_or_not(cols, row, names),
    ensures
        alike_at(each_put(cols, row, names, f), row),
{
    assert forall|i: int| 0 <= i < names.len() implies is_flat(
        one(f(#[trigger] names[i], one(cell(row, column_of(names[i]))))),
    ) by {
        assert(is_old(one(cell(row, column_of(names[i])))));
    }
    lemma_each_put(cols, row, names, f);
    let a = each_put(cols, row, names, f);
    assert forall|c: Text| #[trigger] is_read(c) implies one(cell(a, c)) == one(cell(row, c)) && (
    cell(a, c) is Missing <==> cell(row, c) is Missing) by {
        lemma_one_twice(cell(row, c));
        if columns_of(names).contains(c) {
            let i = choose|i: int| 0 <= i < names.len() && columns_of(names)[i] == c;
            assert(column_of(names[i]) == c);
        }
    }
}

/// Rows alike are the same to a search.
proof fn lemma_alike_same(cols: Layout, a: Record, b: Record, c: Record)
    requires
        alike_at(a, b),
        alike_at(b, c),
    ensures
        same_row(cols, a, c),
{
    assert(is_read("$time"@) && is_read("$arrived"@));
    assert forall|n: Text| !is_own(n) implies (#[trigger] cell(a, n) is Missing <==> cell(
        c,
        n,
    ) is Missing) && one(cell(a, n)) == one(cell(c, n)) by {
        assert(is_read(n));
    }
    lemma_same_row(cols, a, c);
}

/// Two rows alike that are written the same are alike.
pub(in crate::spl) proof fn lemma_put_alike(
    cols: Layout,
    a: Record,
    b: Record,
    names: Seq<Text>,
    p: Text,
    all: bool,
    s: Value,
)
    requires
        super::pins::row_alike(a, b),
        apart(names),
        are_old(cols, a, names),
        are_old(cols, b, names),
        forall|i: int|
            0 <= i < names.len() ==> cell(a, column_of(#[trigger] names[i])) == cell(
                b,
                column_of(names[i]),
            ),
    ensures
        alike_at(
            each_put(cols, a, names, writer(p, all, s)),
            each_put(cols, b, names, writer(p, all, s)),
        ),
{
    hide(normal);
    let f = writer(p, all, s);
    assert forall|i: int| 0 <= i < names.len() implies is_flat(
        one(f(#[trigger] names[i], one(cell(a, column_of(names[i]))))),
    ) by {
        assert(is_old(one(cell(a, column_of(names[i])))));
        lemma_normal_flat(p, names[i], all, s, one(cell(a, column_of(names[i]))));
    }
    lemma_each_put(cols, a, names, f);
    lemma_each_put(cols, b, names, f);
    let (x, y) = (each_put(cols, a, names, f), each_put(cols, b, names, f));
    assert forall|c: Text| #[trigger] is_read(c) implies cell(x, c) == cell(y, c) by {
        if columns_of(names).contains(c) {
            let i = choose|i: int| 0 <= i < names.len() && columns_of(names)[i] == c;
            assert(column_of(names[i]) == c);
        }
    }
}

} // verus!
