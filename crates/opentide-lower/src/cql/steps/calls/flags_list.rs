//! `bitfield:extractFlagsAsArray()` (functions-bitfield-extractflagsasarray): a `map` sets
//! the list column of the output array to the names of the set bits of a number, the lowest
//! first.
//!
//! What is proved: the events are those of `flags_array_means`. A value whose bits are not
//! read (`held_number`) has LogScale's array. In an event without the field the array stays:
//! an array that is one column as it is, one held as fields as far as it is read, and
//! LogScale's where it has more elements than that.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed as items_of_value, one, value_at};
use vstd::prelude::*;

use super::super::super::elements::{ELEMENTS, flat};
use super::super::super::names::bare;
#[cfg(verus_keep_ghost)]
use super::super::super::numbers::flag_text::{as_pairs, lemma_one_listing};
use super::super::super::steps::written::{each_once, given, text_written};
use super::super::super::steps::flags_given;
use super::super::super::{DEPTH, Flow, Lowerer};
use crate::form::{Op, Term};
use crate::placed::present;

#[cfg(verus_keep_ghost)]
use super::super::super::elements::{gap, holds_elements, lemma_gap};
#[cfg(verus_keep_ghost)]
use super::super::super::expr::vendors_worth;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_nodes::{first_from, lemma_first_from};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_stage::{count_says, of_asked};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_nodes::lemma_digits_decimal;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{
    holds_parts, lemma_element_name, lemma_others, lemma_parts_set, lemma_still_sound, list_set,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_field_one, list_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    Stage, alike, asked, behind, each_by, event_of, flat as flat_value, is_row, sound, vendors,
};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_list_columns_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::numbers::{bits_of, set_names};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, Layout, args_of, argument, field, list_column, read, unticked,
};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_field_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    behind_gap, but_for_the_array, but_for_the_name, filtered_as_a_whole, longer_than_read,
    parts_written,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::{
    flags_apart, flags_array_args, flags_array_does, flags_array_means, row_asked, run_stays,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{name_in, rows_asked, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::fields::{flags_of, held_number};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{self, written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, nth, there};
#[cfg(verus_keep_ghost)]
use super::super::super::steps::as_flags;
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use super::append_fields::{compares, compares_to, counts_first, int_meets, op_of};
#[cfg(verus_keep_ghost)]
use super::array_filter::{
    Does, Says, a_run, elements_of, gives_as, held, held_items, lemma_asked_written,
    lemma_column_reads, lemma_element_read, lemma_held_items, lemma_in_place, lemma_longer,
    lemma_one_flat,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};

verus! {

/// What the list column of the array holds in an event without the field: what it held, or
/// LogScale's answer where the array has more elements than are read.
spec fn stayed(q: Asked, to: Text, answer: Value) -> Value {
    if q.cols.lists.contains(list_column(to)) {
        if read(q, list_column(to)) is Missing {
            Value::List(Seq::empty())
        } else {
            read(q, list_column(to))
        }
    } else if first_from(of_asked(q), to, 0) == 17 {
        answer
    } else {
        Value::List(held_items(q, to))
    }
}

/// What the list column of the array is set to.
spec fn set_to(q: Asked, name: Text, flags: Seq<(u32, String)>, to: Text, answer: Value) -> Value {
    if there(field(q, name)) {
        match held_number(field(q, name)) {
            Some(n) => Value::List(
                rows::texts_as_values(set_names(as_pairs(flags), bits_of(n), 0)),
            ),
            None => answer,
        }
    } else {
        stayed(q, to, answer)
    }
}

/// The names of set flags are at most 64.
proof fn lemma_few_names(n: int, flags: Seq<(nat, Text)>)
    ensures
        rows::set_flags(n, flags).len() <= 64,
{
    Seq::new(64, |i: int| i).lemma_filter_len(
        |i: int| rows::bit(n, i as nat) && rows::named(flags, i),
    );
}

/// A row with the names of the set flags is what the meaning asks.
#[verifier::spinoff_prover]
proof fn lemma_names_give(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    call: Call,
    name: Text,
    flags: Seq<(u32, String)>,
    to: Text,
)
    requires
        sound(g, query, cols, row),
        name.len() > 0,
        flags_apart(as_flags(flags)),
        there(field(asked(g, query, cols, row), name)),
        held_number(field(asked(g, query, cols, row), name)) is Some,
        list_set(
            row,
            new,
            to,
            Value::List(
                rows::texts_as_values(
                    set_names(
                        as_pairs(flags),
                        bits_of(held_number(field(asked(g, query, cols, row), name))->0),
                        0,
                    ),
                ),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            flags_array_does(query, cols, depth, call, (name, as_flags(flags), to))(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let n = held_number(field(q, name))->0;
    lemma_one_listing(n as i64, flags);
    lemma_few_names(n, as_flags(flags));
    let parts = rows::texts_as_values(rows::set_flags(n, as_flags(flags)));
    let v = Value::List(parts);
    assert(holds_parts(v, parts));
    lemma_parts_set(g, query, cols, row, new, to, v, parts);
    let parted = choose|parted: Event| #[trigger]
        parts_written(x, parted, to, parts) && alike(parted, y);
    lemma_in_place(x, parted, y, to, parts);
    let wrote = written(x, to, 0, parts, false);
    assert(x(name) == field(q, name));
    assert(rows::extract_flags_as_array(rows_asked(g), x, name, as_flags(flags), to, wrote));
    assert(but_for_the_name(wrote, parted, to));
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    assert(flags_array_does(query, cols, depth, call, (name, as_flags(flags), to))(g, x, parted));
}

/// An array that is one column stays as it is.
#[verifier::spinoff_prover]
proof fn lemma_column_stays(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(to)),
        list_set(row, new, to, stayed(asked(g, query, cols, row), to, Value::Missing)),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            but_for_the_name(event_of(g, query, cols, row), made, to) && alike(
                made,
                event_of(g, query, list_in(cols, to), new),
            ),
{
    let after = list_in(cols, to);
    let c = list_column(to);
    let q = asked(g, query, cols, row);
    let p = asked(g, query, after, new);
    let (x, y) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let v = stayed(q, to, Value::Missing);
    let raw = value_at(row, c);
    super::super::super::flow::arrays::split_written::lemma_column_of_the_name(to);
    super::super::super::flow::columns::lemma_reads(g, query, cols, row, c);
    assert(flat_value(raw));
    lemma_one_flat(raw);
    lemma_column_reads(g, query, cols, row, to);
    assert(held(v) =~= held(raw));
    assert(flat_value(v)) by {
        if v is List {
            assert(items_of_value(v) == held(raw));
        }
    }
    lemma_still_sound(g, query, cols, row, new, to, v);
    lemma_others(g, query, cols, row, new, to, v);
    assert(after.lists.contains(c));
    assert(value_at(new, c) == v);
    lemma_column_reads(g, query, after, new, to);
    let made = |name: Text|
        if name.len() == 0 {
            x(name)
        } else {
            y(name)
        };
    assert(but_for_the_array(x, made, to));
    assert forall|name: Text| name != to + seq!['[', ']'] implies #[trigger] made(name) == x(
        name,
    ) by {
        if exists|i: nat| name == #[trigger] nth(to, i) {
            let i = choose|i: nat| name == #[trigger] nth(to, i);
            lemma_element_name(to, i);
            lemma_element_read(g, query, cols, row, to, i);
            lemma_element_read(g, query, after, new, to, i);
        }
    }
    assert(but_for_the_name(x, made, to));
    assert(alike(made, y));
}

/// The values of an array held as fields, as a list, are the array as far as it is read.
#[verifier::spinoff_prover]
proof fn lemma_held_stay(cols: Layout, x: Event, made: Event, to: Text, items: Seq<Value>)
    requires
        !cols.lists.contains(list_column(to)),
        items.len() <= 16,
        forall|i: int| 0 <= i < items.len() ==> there(#[trigger] items[i]) && items[i] == x(
            nth(to, i as nat),
        ),
        !there(x(nth(to, items.len()))),
        but_for_the_name(written(x, to, 0, items, false), made, to),
    ensures
        but_for_the_array(x, made, to) && run_stays(x, made, to),
        !behind_gap(cols, x, to) ==> but_for_the_name(x, made, to),
{
    let wrote = written(x, to, 0, items, false);
    let whole = to + seq!['[', ']'];
    let n = items.len();
    assert forall|i: nat, k: nat| k <= 16 && #[trigger] nth(to, i) == #[trigger] nth(to, k) implies i
        == k by {
        lemma_element_name(to, i);
        lemma_element_name(to, k);
    }
    assert forall|i: nat| i < n implies wrote(#[trigger] nth(to, i)) == x(nth(to, i)) by {
        assert(nth(to, i) == nth(to, 0 + i));
        let k = choose|k: nat| k < n && nth(to, i) == #[trigger] nth(to, 0 + k);
        assert(0 + k == k);
        assert(items[k as int] == x(nth(to, k)));
    }
    assert forall|i: nat| #[trigger] nth(to, i) != whole by {
        lemma_digits_decimal(i);
        assert(nth(to, i).len() > whole.len());
    }
    assert(run_stays(x, made, to)) by {
        assert forall|k: nat| (forall|j: nat| j <= k ==> there(x(#[trigger] nth(to, j))))
            implies #[trigger] made(nth(to, k)) == x(nth(to, k)) by {
            if k >= n {
                assert(there(x(nth(to, n))));
            }
        }
    }
    if !behind_gap(cols, x, to) {
        assert forall|name: Text| name != whole implies #[trigger] made(name) == x(name) by {
            assert(made(name) == wrote(name));
            if exists|i: nat| name == #[trigger] nth(to, i) {
                let i = choose|i: nat| name == #[trigger] nth(to, i);
                if i >= n {
                    lemma_element_name(to, i);
                    lemma_digits_decimal(i);
                    assert(name == nth(to, 0 + i));
                    assert(!there(wrote(name))) by {
                        if exists|k: nat| k < n && name == #[trigger] nth(to, 0 + k) {
                            let k = choose|k: nat| k < n && name == #[trigger] nth(to, 0 + k);
                            assert(nth(to, i) == nth(to, k));
                        }
                    }
                    if there(x(name)) {
                        assert(name.len() > to.len() && name.take(to.len() as int) == to
                            && name[to.len() as int] == '[');
                        let k = choose|k: nat|
                            name == #[trigger] nth(to, k) && forall|j: nat|
                                j <= k ==> there(x(#[trigger] nth(to, j)));
                        if k >= n {
                            assert(there(x(nth(to, n))));
                        } else {
                            assert(nth(to, i) == nth(to, k));
                        }
                    }
                }
            } else {
                assert(!exists|k: nat| k < n && name == #[trigger] nth(to, 0 + k)) by {
                    if exists|k: nat| k < n && name == #[trigger] nth(to, 0 + k) {
                        let k = choose|k: nat| k < n && name == #[trigger] nth(to, 0 + k);
                        assert(name == nth(to, k));
                    }
                }
            }
        }
    }
    assert(but_for_the_array(x, made, to)) by {
        assert forall|name: Text|
            name.len() > 0 && name != whole && !(exists|i: nat| name == #[trigger] nth(to, i))
                implies #[trigger] made(name) == x(name) by {
            assert(made(name) == wrote(name));
            if exists|k: nat| k < n && name == #[trigger] nth(to, 0 + k) {
                let k = choose|k: nat| k < n && name == #[trigger] nth(to, 0 + k);
                assert(name == nth(to, k));
            }
            if exists|i: nat| i >= 0 + n && name == #[trigger] nth(to, i) {
            }
        }
    }
}

/// A row with the elements read of an array held as fields is what the meaning asks.
#[verifier::spinoff_prover]
proof fn lemma_fields_stay(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
)
    requires
        sound(g, query, cols, row),
        to.len() > 0,
        !cols.lists.contains(list_column(to)),
        first_from(of_asked(asked(g, query, cols, row)), to, 0) <= 16,
        list_set(row, new, to, Value::List(held_items(asked(g, query, cols, row), to))),
    ensures
        sound(g, query, list_in(cols, to), new),
        !longer_than_read(cols, event_of(g, query, cols, row), to, to),
        exists|made: Event|
            {
                let x = event_of(g, query, cols, row);
                &&& #[trigger] but_for_the_array(x, made, to)
                &&& run_stays(x, made, to)
                &&& !behind_gap(cols, x, to) ==> but_for_the_name(x, made, to)
                &&& alike(made, event_of(g, query, list_in(cols, to), new))
            },
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let o = of_asked(q);
    let n = first_from(o, to, 0);
    lemma_first_from(o, to, 0);
    lemma_longer(g, query, cols, row, to, to);
    let items = held_items(q, to);
    assert forall|i: nat| i <= 16 implies x(#[trigger] nth(to, i)) == field(q, nth(to, i)) by {
        lemma_digits_decimal(i);
    }
    assert forall|i: int| 0 <= i < items.len() implies there(#[trigger] items[i]) && items[i] == x(
        nth(to, i as nat),
    ) && !(items[i] is Map) && !(items[i] is List) by {
        assert(there(o(nth(to, i as nat))));
        lemma_digits_decimal(i as nat);
        assert(cols.elements == Map::<Text, Text>::empty());
        super::super::super::columns::lemma_field_one_string(q, nth(to, i as nat));
    }
    assert(!there(x(nth(to, items.len())))) by {
        assert(!there(o(nth(to, n))));
    }
    let v = Value::List(items);
    assert(holds_parts(v, items));
    lemma_parts_set(g, query, cols, row, new, to, v, items);
    let parted = choose|parted: Event| #[trigger]
        parts_written(x, parted, to, items) && alike(parted, y);
    lemma_in_place(x, parted, y, to, items);
    lemma_held_stay(cols, x, parted, to, items);
}

/// Every such row is what the meaning asks.
proof fn lemma_flags_give(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    call: Call,
    name: Text,
    flags: Seq<(u32, String)>,
    to: Text,
)
    requires
        sound(g, query, cols, row),
        name.len() > 0,
        to.len() > 0,
        flags_apart(as_flags(flags)),
        one_string(vendors_worth(call, depth)(asked(g, query, cols, row))),
        list_set(
            row,
            new,
            to,
            set_to(
                asked(g, query, cols, row),
                name,
                flags,
                to,
                vendors_worth(call, depth)(asked(g, query, cols, row)),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            flags_array_does(query, cols, depth, call, (name, as_flags(flags), to))(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let answer = vendors_worth(call, depth)(q);
    let does = flags_array_does(query, cols, depth, call, (name, as_flags(flags), to));
    assert(x(name) == field(q, name));
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    let listed = cols.lists.contains(list_column(to));
    if !listed {
        lemma_longer(g, query, cols, row, to, to);
        lemma_first_from(of_asked(q), to, 0);
    }
    if there(field(q, name)) && held_number(field(q, name)) is Some {
        lemma_names_give(g, query, cols, row, new, depth, call, name, flags, to);
    } else if there(field(q, name)) || !listed && first_from(of_asked(q), to, 0) == 17 {
        lemma_asked_written(g, query, cols, row, new, to, answer);
        let made = choose|made: Event| #[trigger]
            filtered_as_a_whole(x, made, to, answer) && alike(made, y);
        assert(does(g, x, made));
    } else if listed {
        lemma_column_stays(g, query, cols, row, new, to);
        let made = choose|made: Event| #[trigger] but_for_the_name(x, made, to) && alike(made, y);
        assert(does(g, x, made));
    } else {
        lemma_fields_stay(g, query, cols, row, new, to);
        let made = choose|made: Event|
            {
                &&& #[trigger] but_for_the_array(x, made, to)
                &&& run_stays(x, made, to)
                &&& !behind_gap(cols, x, to) ==> but_for_the_name(x, made, to)
                &&& alike(made, y)
            };
        assert(does(g, x, made));
    }
}

} // verus!

/// Whether no two flags have one bit.
#[verus_spec(r => ensures r ==> flags_apart(as_flags(flags@)))]
fn bits_apart(flags: &[(u32, String)]) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= flags@.len(),
            forall|i: int, j: int| #![trigger flags@[i], flags@[j]]
                0 <= i < j < next ==> flags@[i].0 != flags@[j].0,
        decreases flags@.len() - next,
    ))]
    while next < flags.len() {
        let mut before = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                before <= next < flags@.len(),
                forall|i: int| 0 <= i < before ==> (#[trigger] flags@[i]).0 != flags@[next as int].0,
            decreases next - before,
        ))]
        while before < next {
            if flags[before].0 == flags[next].0 {
                return false;
            }
            before += 1;
        }
        next += 1;
    }
    proof! {
        let of = as_flags(flags@);
        assert forall|i: int, j: int|
            #![trigger of[i], of[j]]
            0 <= i < of.len() && 0 <= j < of.len() && of[i].0 == of[j].0 implies i == j by {
            assert(of[i].0 == flags@[i].0 && of[j].0 == flags@[j].0);
        }
    }
    true
}

/// The field, the flags and the array of a call that is proved here.
#[verus_spec(r =>
    requires
        call.name@ == "bitfield:extractFlagsAsArray"@,
    ensures
        r matches Some((name, flags, to)) ==> flags_array_args(*call) == Some((name@, as_flags(flags@), to@))
            && name@.len() > 0 && to@.len() > 0 && flags_apart(as_flags(flags@)),
)]
fn flags_asked(call: &Call) -> Option<(String, Vec<(u32, String)>, String)> {
    let parameters = ["asArray", "field", "flagNames"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    // A name in backticks is left to a box: no page says what it is inside a text.
    let arg = given(call, "field")?;
    let spelt = text_written(arg)?;
    let name = bare(spelt.as_str());
    if name.as_str() != spelt.as_str() || name.as_str().unicode_len() == 0 {
        return None;
    }
    let flags = flags_given(call, "flagNames")?;
    let to = match given(call, "asArray") {
        Some(other) => flat(text_written(other)?.as_str())?,
        None => "_flags".to_owned(),
    };
    if to.as_str().unicode_len() == 0 || !bits_apart(&flags) {
        return None;
    }
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["asArray"@, "field"@, "flagNames"@]);
        assert(name_in(*arg) == Some(name@));
    }
    Some((name, flags, to))
}

#[verus_verify]
impl Lowerer<'_> {
    /// The list column of the array in an event without the field.
    #[verus_spec(r =>
        requires
            to@.len() > 0,
        ensures
            final(self).as_before(*old(self)),
            forall|w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s), worth(w, boxed, s, v0)]
                old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)
                    && sound(ground(w), old(self).query@, cols.layout(), s.row)
                    && worth(w, boxed, s, v0)
                    ==> worth(w, r, s, stayed(asked(ground(w), old(self).query@, cols.layout(), s.row), to@, v0)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn array_stays(
        &mut self,
        to: &str,
        cols: &crate::cql::Columns,
        boxed: Term,
        at: ByteSpan,
    ) -> Term {
        proof! { lemma_list_columns_of(cols.lists.of(), to@); }
        if cols.lists.contains(to) {
            return self.elements_of_column(to, cols, at);
        }
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost answered = boxed;
        }
        let list = self.all_elements(to, cols, at);
        proof_decl! { let ghost source = list; }
        let first = self.first_missing(to, cols, at);
        let past = self.whole(i64::from(ELEMENTS + 1), at);
        proof_decl! { let ghost (counted, bound_to) = (first, past); }
        let more = self.compared_whole(&first, Op::Eq(None), past, at);
        proof_decl! { let ghost test_more = more; }
        let r = self.filtered_or_asked(more, boxed, list, at);
        proof! {
            let (query, layout) = (self.query@, cols.layout());
            reveal(counts_first);
            reveal(compares_to);
            assert forall|w: World, s: Scope, v0: Value|
                #![trigger place.sees(asked(ground(w), query, layout, s.row), w, s), worth(w, answered, s, v0)]
                place.sees(asked(ground(w), query, layout, s.row), w, s)
                    && sound(ground(w), query, layout, s.row)
                    && worth(w, answered, s, v0)
                    implies worth(w, r, s, stayed(asked(ground(w), query, layout, s.row), to@, v0)) by {
                let q = asked(ground(w), query, layout, s.row);
                let o = of_asked(q);
                let n = first_from(o, to@, 0);
                lemma_first_from(o, to@, 0);
                assert(worth(w, counted, s, count_says(q, to@)));
                assert(worth(w, bound_to, s, Value::Int(17)));
                assert(compares(w, test_more, s, op_of(Op::Eq(None)), n as int, Value::Int(17)));
                let h = choose|h: bool| #[trigger]
                    true_when(w, test_more, s, h) && (Value::Int(17) is Int ==> h == int_meets(
                        op_of(Op::Eq(None)),
                        n as int,
                        Value::Int(17)->Int_0,
                    ));
                assert(true_when(w, test_more, s, n == 17));
                let v = choose|v: Value| #[trigger] worth(w, source, s, v) && holds_elements(q, to@, v)
                    && (q.cols.lists.contains(list_column(to@)) || gap(items_of_value(v), 0) == items_of_value(v).len());
                if n <= 16 {
                    assert forall|other: Text| one_string(#[trigger] field(q, other)) by {
                        lemma_field_seen(place, q, w, s, other);
                    }
                    lemma_held_items(q, to@, v);
                    assert(v == Value::List(held_items(q, to@)));
                }
            }
        }
        r
    }

    /// `bitfield:extractFlagsAsArray()`: the names of the set flags as an array. `None` for
    /// a call that is not proved here, and the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "bitfield:extractFlagsAsArray"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r is None ==> *final(flow) == *old(flow),
            r is Some ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|stage: Stage| {
                    &&& #[trigger] flags_array_means(old(self).query@, old(flow).cols.layout(), *call,
                        old(self).depth as nat, stage)
                    &&& final(flow).may() == behind(old(flow).may(), stage)
                },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn flags_array(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> Option<()> {
        let asked_for = flags_asked(call);
        let Some((name, flags, to)) = asked_for else {
            return None;
        };
        if self.depth >= DEPTH {
            return None;
        }
        proof_decl! {
            let ghost (place, cols) = (self.place(flow.cols), flow.cols.layout());
            let ghost (query, depth) = (self.query@, self.depth as nat);
            let ghost answer = vendors_worth(*call, depth);
            let ghost says: Says = |q: Asked| set_to(q, name@, flags@, to@, answer(q));
            let ghost does: Does = flags_array_does(query, cols, depth, *call, (name@, as_flags(flags@), to@));
        }
        let value = self.read(&name, &flow.cols, at).0;
        proof_decl! { let ghost asked_of = value; }
        let is_there = present(&self.s, value.again(), at);
        proof_decl! { let ghost there_is = is_there; }
        let boxed = self.boxed_worth(call, &flow.cols);
        proof_decl! { let ghost other = boxed; }
        let stays = self.array_stays(&to, &flow.cols, boxed.again(), at);
        proof_decl! { let ghost kept = stays; }
        let names = self.listed_flags(value, boxed, &flags, at);
        proof_decl! { let ghost named = names; }
        let list = self.filtered_or_asked(is_there, names, stays, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] place.sees(asked(ground(w), query, cols, s.row), w, s)
                && sound(ground(w), query, cols, s.row)
                implies worth(w, list, s, says(asked(ground(w), query, cols, s.row))) by {
                let q = asked(ground(w), query, cols, s.row);
                let v = field(q, name@);
                lemma_field_one(q, name@);
                assert(worth(w, asked_of, s, v));
                assert(true_when(w, there_is, s, there(v)));
                assert(worth(w, other, s, answer(q)));
                assert(worth(w, kept, s, stayed(q, to@, answer(q))));
            }
            assert(gives_as(query, cols, to@, says, does)) by {
                assert forall|g: Ground, row: Record, new: Record|
                    #![trigger list_set(row, new, to@, says(asked(g, query, cols, row))), sound(g, query, cols, row)]
                    sound(g, query, cols, row) && vendors(g) && a_run(g) && list_set(
                        row,
                        new,
                        to@,
                        says(asked(g, query, cols, row)),
                    ) implies sound(g, query, list_in(cols, to@), new) && exists|made: Event| #[trigger]
                        does(g, event_of(g, query, cols, row), made) && alike(
                            made,
                            event_of(g, query, list_in(cols, to@), new),
                        ) by {
                    assert(one_string(answer(asked(g, query, cols, row))));
                    lemma_flags_give(g, query, cols, row, new, depth, *call, name@, flags@, to@);
                }
            }
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.list_node(flow, &to, list, at);
        proof! {
            assert(flags_array_means(query, cols, *call, depth, each_by(does)));
        }
        Some(())
    }
}
