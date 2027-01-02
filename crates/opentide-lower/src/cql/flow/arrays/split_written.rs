//! `splitString()` to a list: a row whose list column is set to the parts is the event that
//! the meaning states, for every event with the field or without it. Where the parts are the
//! vendor's, the meaning asks more than a list column can give ([`lemma_field_of_the_name`]),
//! so the entry is not taken over here.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::digits_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Layout, column_of, field, index_of, item, last_open, list_column, list_of, numbered, read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{but_for_the_array, parts_written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::but_for_array;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::written;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, digits, nth};
#[cfg(verus_keep_ghost)]
use super::super::columns::{
    lemma_columns_apart, lemma_lists, lemma_own_columns, lemma_reads, list_in, no_dot,
};
#[cfg(verus_keep_ghost)]
use super::super::{alike, asked, event_of, flat, sound};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Whether a text is digits, without a leading zero.
spec fn canonical(d: Text) -> bool {
    &&& d.len() > 0
    &&& d.len() == 1 || d[0] != '0'
    &&& forall|i: int| 0 <= i < d.len() ==> '0' <= #[trigger] d[i] <= '9'
}

/// The text of a number is canonical and says the number.
proof fn lemma_written_number(n: nat)
    ensures
        canonical(digits(n)),
        digits_value(digits(n)) == n,
        n > 0 ==> digits(n)[0] != '0',
    decreases n,
{
    let last = (('0' as u32) + (n % 10)) as u32 as char;
    assert(last as u32 == 48 + n % 10);
    assert('0' <= last <= '9');
    if n >= 10 {
        lemma_written_number(n / 10);
        let d = digits(n);
        assert(d == digits(n / 10) + seq![last]);
        assert(d.drop_last() =~= digits(n / 10));
        assert(d.last() == last);
        assert(d[0] == digits(n / 10)[0]);
        assert forall|i: int| 0 <= i < d.len() implies '0' <= #[trigger] d[i] <= '9' by {
            if i < d.len() - 1 {
                assert(d[i] == digits(n / 10)[i]);
            }
        }
    } else {
        assert(digits(n) =~= seq![last]);
        assert(digits(n).drop_last() =~= Seq::<char>::empty());
        assert(digits_value(digits(n).drop_last()) == 0);
        assert(digits(n).last() == last);
    }
}

/// A canonical text is that of the number it says.
proof fn lemma_says_itself(d: Text)
    requires
        canonical(d),
    ensures
        digits(digits_value(d)) == d,
        d[0] != '0' ==> digits_value(d) > 0,
    decreases d.len(),
{
    let n = digits_value(d);
    let unit = (d.last() as nat - 48) as nat;
    assert(unit < 10);
    let last = (('0' as u32) + unit) as u32 as char;
    assert(last == d.last());
    let rest = d.drop_last();
    if d.len() == 1 {
        assert(rest =~= Seq::<char>::empty());
        assert(digits_value(rest) == 0);
        assert(n == unit);
        assert(digits(n) =~= seq![last]);
        assert(d =~= seq![last]);
    } else {
        assert(canonical(rest)) by {
            assert(rest[0] == d[0]);
            assert forall|i: int| 0 <= i < rest.len() implies '0' <= #[trigger] rest[i] <= '9' by {
                assert(rest[i] == d[i]);
            }
        }
        lemma_says_itself(rest);
        assert(rest[0] == d[0]);
        let m = digits_value(rest);
        assert(n == 10 * m + unit);
        assert(m > 0 && n >= 10 && n / 10 == m && n % 10 == unit);
        assert(digits(n) == digits(m) + seq![last]);
        assert(rest + seq![last] =~= d);
    }
}

/// The last `[` of a name whose tail has none.
pub(in crate::cql) proof fn lemma_last_open(head: Text, tail: Text)
    requires
        forall|i: int| 0 <= i < tail.len() ==> #[trigger] tail[i] != '[',
    ensures
        last_open(head.push('[') + tail) == head.len(),
    decreases tail.len(),
{
    let name = head.push('[') + tail;
    if tail.len() == 0 {
        assert(name =~= head.push('['));
    } else {
        assert(name.last() == tail.last());
        assert(name.drop_last() =~= head.push('[') + tail.drop_last());
        assert forall|i: int| 0 <= i < tail.drop_last().len() implies #[trigger] tail.drop_last()[i]
            != '[' by {
            assert(tail.drop_last()[i] == tail[i]);
        }
        lemma_last_open(head, tail.drop_last());
    }
}

/// The name of an element is read as one.
pub(in crate::cql) proof fn lemma_element_name(array: Text, i: nat)
    ensures
        ({
            let name = nth(array, i);
            &&& name.len() > 0 && name.last() == ']'
            &&& last_open(name) == array.len()
            &&& name.take(array.len() as int) == array
            &&& numbered(name)
            &&& index_of(name) == if i <= i64::MAX {
                Some(i)
            } else {
                None::<nat>
            }
        }),
{
    let name = nth(array, i);
    let d = digits(i);
    lemma_written_number(i);
    assert(name.drop_last() =~= array.push('[') + d);
    assert(name.last() == ']');
    assert forall|k: int| 0 <= k < d.len() implies #[trigger] d[k] != '[' by {}
    lemma_last_open(array, d);
    assert(name.take(array.len() as int) =~= array);
    assert(name.subrange(array.len() + 1int, name.len() - 1) =~= d);
}

/// A name that is read as an element of an array is the name of one.
proof fn lemma_read_name(name: Text)
    requires
        numbered(name),
    ensures
        name == nth(
            name.take(last_open(name)),
            digits_value(name.subrange(last_open(name) + 1, name.len() - 1)),
        ),
{
    let at = last_open(name);
    let d = name.subrange(at + 1, name.len() - 1);
    lemma_says_itself(d);
    lemma_open_there(name);
    assert(name =~= name.take(at) + seq!['['] + d + seq![']']);
}

/// Where a name has a last `[`, that is what stands there.
proof fn lemma_open_there(name: Text)
    requires
        0 <= last_open(name),
    ensures
        last_open(name) < name.len(),
        name[last_open(name)] == '[',
    decreases name.len(),
{
    if name.last() != '[' {
        lemma_open_there(name.drop_last());
    }
}

/// A row whose list column of one array is set, and no other column.
pub open spec fn list_set(row: Record, new: Record, to: Text, v: Value) -> bool {
    forall|c: Text| #[trigger]
        value_at(new, c) == if c == list_column(to) {
            v
        } else {
            value_at(row, c)
        }
}

/// What the column of a list holds for the parts: nothing where there is none to hold.
pub open spec fn holds_parts(v: Value, parts: Seq<Value>) -> bool {
    &&& flat(v)
    &&& v == Value::List(parts) || v is Missing && parts.len() == 0
}

/// `a` and `a[]` have one column.
pub(in crate::cql) proof fn lemma_column_of_the_name(to: Text)
    ensures
        column_of(to + seq!['[', ']']) == list_column(to),
        !own(list_column(to)),
{
    let all = to + seq!['[', ']'];
    assert(to.len() > 0 ==> all[0] == to[0]);
    assert(column_of(all) =~= list_column(to));
    lemma_columns_apart(all, all);
}

/// Two arrays have two list columns.
proof fn lemma_two_lists(a: Text, b: Text)
    ensures
        list_column(a) == list_column(b) ==> a == b,
{
    if list_column(a) == list_column(b) {
        assert(column_of(a) =~= list_column(a).drop_last().drop_last());
        assert(column_of(b) =~= list_column(b).drop_last().drop_last());
        lemma_columns_apart(a, b);
    }
}

/// The columns of both rows are flat.
proof fn lemma_new_flat(row: Record, new: Record, to: Text, v: Value)
    requires
        forall|k: Text| !own(k) ==> flat(#[trigger] value_at(row, k)),
        list_set(row, new, to, v),
        flat(v),
    ensures
        forall|k: Text| !own(k) ==> flat(#[trigger] value_at(new, k)),
{
    assert forall|k: Text| !own(k) implies flat(#[trigger] value_at(new, k)) by {}
}

/// Such a row is still one of the flow, and every other column reads as before.
pub(in crate::cql) proof fn lemma_still_sound(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    v: Value,
)
    requires
        sound(g, query, cols, row),
        list_set(row, new, to, v),
        flat(v),
    ensures
        sound(g, query, list_in(cols, to), new),
        forall|k: Text|
            k != list_column(to) && (!own(k) || no_dot(k)) ==> #[trigger] read(
                asked(g, query, list_in(cols, to), new),
                k,
            ) == read(asked(g, query, cols, row), k),
{
    let c = list_column(to);
    let after = list_in(cols, to);
    lemma_column_of_the_name(to);
    lemma_own_columns();
    lemma_new_flat(row, new, to, v);
    let (q, p) = (asked(g, query, cols, row), asked(g, query, after, new));
    assert forall|k: Text| k != c && (!own(k) || no_dot(k)) implies #[trigger] read(p, k) == read(
        q,
        k,
    ) by {
        lemma_reads(g, query, cols, row, k);
        lemma_reads(g, query, after, new, k);
        assert(value_at(new, k) == value_at(row, k));
    }
    assert("$time"@ != c && "$arrived"@ != c && "$id"@ != c);
    assert(value_at(new, "$time"@) == value_at(row, "$time"@));
    assert(value_at(new, "$arrived"@) == value_at(row, "$arrived"@));
    assert(value_at(new, "$id"@) == value_at(row, "$id"@));
    assert forall|name: Text| #[trigger] after.numbers.contains(name) implies read(p, name) == read(
        q,
        name,
    ) && !own(name) by {
        assert(cols.numbers.contains(name));
    }
}

/// A name that is no element of `to` and not `to[]` reads as before.
pub(in crate::cql) proof fn lemma_other_field(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    v: Value,
    name: Text,
)
    requires
        sound(g, query, cols, row),
        list_set(row, new, to, v),
        flat(v),
        name.len() > 0,
        name != to + seq!['[', ']'],
        forall|i: nat| name != #[trigger] nth(to, i),
    ensures
        field(asked(g, query, list_in(cols, to), new), name) == field(
            asked(g, query, cols, row),
            name,
        ),
{
    let c = list_column(to);
    let after = list_in(cols, to);
    let whole = to + seq!['[', ']'];
    lemma_column_of_the_name(to);
    lemma_own_columns();
    lemma_still_sound(g, query, cols, row, new, to, v);
    let (q, p) = (asked(g, query, cols, row), asked(g, query, after, new));
    assert(cols.elements == Map::<Text, Text>::empty());
    lemma_columns_apart(name, whole);
    assert(column_of(name) != c);
    let at = last_open(name);
    if 0 <= at && name.last() == ']' && numbered(name) {
        lemma_read_name(name);
        let other = name.take(at);
        assert(other != to);
        lemma_two_lists(other, to);
        assert(after.lists.contains(list_column(other)) == cols.lists.contains(list_column(other)));
    }
    assert(list_of(p, name) == list_of(q, name));
    assert(after.lists.contains(column_of(name)) == cols.lists.contains(column_of(name)));
    if list_of(q, name) is Some {
        let list = list_of(q, name)->0;
        lemma_two_lists(list, to);
        lemma_new_flat(row, new, to, v);
        lemma_lists(g, query, cols, row, list);
        lemma_lists(g, query, after, new, list);
        assert(value_at(new, list_column(list)) == value_at(row, list_column(list)));
    }
    lemma_columns_apart(name, name);
}

/// Every field behind such a row that is no element of the array, and not the one named
/// `a[]`, is what it was.
pub(in crate::cql) proof fn lemma_others(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    v: Value,
)
    requires
        sound(g, query, cols, row),
        list_set(row, new, to, v),
        flat(v),
    ensures
        but_for_the_array(
            event_of(g, query, cols, row),
            |name: Text|
                if name.len() == 0 {
                    event_of(g, query, cols, row)(name)
                } else {
                    event_of(g, query, list_in(cols, to), new)(name)
                },
            to,
        ),
{
    let (x, y) = (event_of(g, query, cols, row), event_of(g, query, list_in(cols, to), new));
    let made = |name: Text|
        if name.len() == 0 {
            x(name)
        } else {
            y(name)
        };
    assert forall|name: Text|
        name.len() > 0 && name != to + seq!['[', ']'] && !(exists|i: nat|
            name == #[trigger] nth(to, i)) implies #[trigger] made(name) == x(name) by {
        lemma_other_field(g, query, cols, row, new, to, v, name);
    }
}

/// The part at a place of what the column holds.
proof fn lemma_part(v: Value, parts: Seq<Value>, i: nat)
    requires
        holds_parts(v, parts),
        i <= i64::MAX,
    ensures
        one(get(v, Value::Int(i as int))) == if i < parts.len() {
            parts[i as int]
        } else {
            Value::Missing
        },
{
    let at = Value::Int(i as int);
    if v is Missing {
        assert(get(v, at) is Missing);
    } else if i < parts.len() {
        assert(v == Value::List(parts));
        assert(whole(at) == Some(i as int));
        assert(listed(v) == parts);
        assert(!(parts[i as int] is List) && !(parts[i as int] is Map));
        assert(get(v, at) == parts[i as int]);
        super::super::columns::lemma_flat_one(parts[i as int]);
    } else {
        assert(get(v, at) is Missing);
    }
}

/// An element of the array behind such a row.
#[verifier::spinoff_prover]
proof fn lemma_element(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    v: Value,
    parts: Seq<Value>,
    i: nat,
)
    requires
        sound(g, query, cols, row),
        list_set(row, new, to, v),
        holds_parts(v, parts),
    ensures
        field(asked(g, query, list_in(cols, to), new), nth(to, i)) == if i < parts.len() && i
            <= i64::MAX {
            parts[i as int]
        } else {
            Value::Missing
        },
{
    let after = list_in(cols, to);
    let name = nth(to, i);
    let p = asked(g, query, after, new);
    lemma_element_name(to, i);
    lemma_new_flat(row, new, to, v);
    lemma_lists(g, query, after, new, to);
    assert(value_at(new, list_column(to)) == v);
    assert(cols.elements == Map::<Text, Text>::empty());
    assert(after.lists.contains(list_column(to)));
    assert(list_of(p, name) == Some(to));
    if i <= i64::MAX {
        assert(field(p, name) == item(p, to, i));
        lemma_part(v, parts, i);
    }
}

/// The event of such a row is one with the parts in the array from its start and no element
/// past them, but for the field named `a[]`, which is not there.
pub proof fn lemma_parts_set(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    v: Value,
    parts: Seq<Value>,
)
    requires
        sound(g, query, cols, row),
        list_set(row, new, to, v),
        holds_parts(v, parts),
        parts.len() <= i64::MAX,
    ensures
        sound(g, query, list_in(cols, to), new),
        event_of(g, query, list_in(cols, to), new)(to + seq!['[', ']']) is Missing,
        exists|made: Event| #[trigger]
            parts_written(event_of(g, query, cols, row), made, to, parts) && alike(
                made,
                event_of(g, query, list_in(cols, to), new),
            ),
        forall|name: Text|
            name.len() > 0 && name != to + seq!['[', ']'] ==> #[trigger] event_of(
                g,
                query,
                list_in(cols, to),
                new,
            )(name) == written(event_of(g, query, cols, row), to, 0, parts, false)(name),
{
    let after = list_in(cols, to);
    let whole = to + seq!['[', ']'];
    lemma_still_sound(g, query, cols, row, new, to, v);
    let p = asked(g, query, after, new);
    let (x, y) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let to_be = written(x, to, 0, parts, false);
    let made = |name: Text|
        if name.len() == 0 {
            x(name)
        } else {
            y(name)
        };
    assert forall|name: Text| name != whole implies #[trigger] made(name) == to_be(name) by {
        if exists|i: nat| i < parts.len() && name == #[trigger] nth(to, 0 + i) {
            let i = choose|i: nat| i < parts.len() && name == #[trigger] nth(to, 0 + i);
            assert(name == nth(to, i));
            lemma_element_name(to, i);
            lemma_element(g, query, cols, row, new, to, v, parts, i);
        } else if exists|i: nat| i >= 0 + parts.len() && name == #[trigger] nth(to, i) {
            let i = choose|i: nat| i >= 0 + parts.len() && name == #[trigger] nth(to, i);
            lemma_element_name(to, i);
            lemma_element(g, query, cols, row, new, to, v, parts, i);
        } else if name.len() > 0 {
            assert forall|i: nat| name != #[trigger] nth(to, i) by {
                if name == nth(to, i) {
                    assert(name == nth(to, 0 + i));
                }
            }
            lemma_other_field(g, query, cols, row, new, to, v, name);
        } else {
            assert forall|i: nat| name != #[trigger] nth(to, i) by {
                lemma_element_name(to, i);
            }
        }
    }
    assert(parts_written(x, made, to, parts));
    assert(alike(made, y));
    assert forall|name: Text| name.len() > 0 && name != whole implies #[trigger] y(name) == to_be(
        name,
    ) by {
        assert(made(name) == to_be(name));
    }
    assert(y(whole) is Missing) by {
        lemma_column_of_the_name(to);
        assert(whole.len() == to.len() + 2);
        assert(to.push('[') + seq![']'] =~= whole);
        lemma_last_open(to, seq![']']);
        assert(whole.subrange(to.len() + 1int, whole.len() - 1) =~= Seq::<char>::empty());
        assert(!numbered(whole));
        assert(cols.elements == Map::<Text, Text>::empty());
        assert(p.cols == after);
        assert(list_of(p, whole) is None);
        assert(after.lists.contains(column_of(whole)));
    }
}

/// Before the stage the field named `a[]` is the column that the list is written to, so a
/// row with something in it is not what the meaning asks behind it where the parts are the
/// vendor's: no event that has nothing there is the event "but for the array".
pub proof fn lemma_field_of_the_name(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    v: Value,
    made: Event,
)
    requires
        sound(g, query, cols, row),
        !cols.lists.contains(list_column(to)),
        !(value_at(row, list_column(to)) is Missing),
        list_set(row, new, to, v),
        flat(v),
        alike(made, event_of(g, query, list_in(cols, to), new)),
        to.len() > 0,
    ensures
        !but_for_array(event_of(g, query, cols, row), made, to),
{
    let after = list_in(cols, to);
    let whole = to + seq!['[', ']'];
    let c = list_column(to);
    let (x, y) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let (q, p) = (asked(g, query, cols, row), asked(g, query, after, new));
    lemma_column_of_the_name(to);
    assert(to.push('[') + seq![']'] =~= whole);
    lemma_last_open(to, seq![']']);
    assert(whole.subrange(to.len() + 1int, whole.len() - 1) =~= Seq::<char>::empty());
    assert(!numbered(whole));
    assert(cols.elements == Map::<Text, Text>::empty());
    assert(list_of(p, whole) is None);
    assert(after.lists.contains(column_of(whole)));
    assert(y(whole) is Missing);
    assert(list_of(q, whole) is None);
    lemma_reads(g, query, cols, row, c);
    super::super::columns::lemma_flat_one(value_at(row, c));
    assert(x(whole) == read(q, c)) by {
        reveal_strlit("@timestamp");
        reveal_strlit("@ingesttimestamp");
        reveal_strlit("@id");
        assert(whole.last() == ']');
        assert("@timestamp"@.last() == 'p' && "@ingesttimestamp"@.last() == 'p' && "@id"@.last()
            == 'd');
        assert(column_of(whole) == c);
        assert(x(whole) == field(q, whole));
    }
    assert(!(x(whole) is Missing)) by {
        reveal_with_fuel(one, 3);
    }
    assert(made(whole) == y(whole));
    assert forall|i: nat| whole != #[trigger] nth(to, i) by {
        lemma_element_name(to, i);
    }
}

} // verus!
