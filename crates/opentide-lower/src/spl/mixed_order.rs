//! How two rows stand by the keys that `sort` has of fields of which nobody knows the kind: as the
//! written meaning says, where the texts of each such field go in no circle ([`lemma_rows_stand`]).
//!
//! A field that holds numbers or times is one key, and any other is four
//! ([`natural_worth`](super::mixed_keys::natural_worth)), by the kinds of the texts that the whole
//! column has ([`kinds_in`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::flows::{asks_of, is_row};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{field_of, key_order, rows_order, sort_text};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::mixed_keys::{keys_of_field, lemma_natural_keys, natural_worth};
#[cfg(verus_keep_ghost)]
use super::sorted::{counted, lemma_field_known, lemma_one_key_order, one_stands};
#[cfg(verus_keep_ghost)]
use super::text_kinds::{circles, goes_on, kind_of, lemma_natural_order, stand_by};
#[cfg(verus_keep_ghost)]
use super::text_shapes::in_double;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, one, then};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

verus! {

// ---- The texts of a column
/// Whether the column of a field is looked at as a whole first: it may hold texts.
pub(in crate::spl) open spec fn looked(cols: Layout, name: Text) -> bool {
    let kind = known_of(cols, name).kind;
    !(kind is Num || kind is Time)
}

/// The text that `sort` has of a field of a row.
pub(in crate::spl) open spec fn text_in(
    s: Searched,
    cols: Layout,
    row: Record,
    name: Text,
) -> Option<Text> {
    sort_text(field_of(s, cols, row, name))
}

/// The same as a value of the module.
pub(in crate::spl) open spec fn as_said(t: Option<Text>) -> Value {
    match t {
        Some(t) => Value::Str(t),
        None => Value::Missing,
    }
}

/// The kinds of the texts that a field has in these rows.
pub(in crate::spl) open spec fn kinds_in(
    s: Searched,
    cols: Layout,
    all: Seq<Record>,
    name: Text,
) -> spec_fn(Text) -> bool {
    |kind: Text|
        exists|i: int|
            0 <= i < all.len() && (text_in(s, cols, #[trigger] all[i], name) matches Some(t)
                && kind_of(t) == Some(kind))
}

/// Whether what a row has of a key is one that something is said of: a number or a time that `sort`
/// reads in its text as it is, or a text that a double holds.
pub(in crate::spl) open spec fn key_in_reach(
    s: Searched,
    cols: Layout,
    row: Record,
    name: Text,
) -> bool {
    if looked(cols, name) {
        text_in(s, cols, row, name) matches Some(t) ==> in_double(t)
    } else {
        counted(field_of(s, cols, row, name))
    }
}

/// The same of each key; and that no texts of a column go in a circle.
pub(in crate::spl) open spec fn all_in_reach(
    s: Searched,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
) -> bool {
    &&& forall|i: int, k: int|
        0 <= i < all.len() && 0 <= k < by.len() ==> key_in_reach(
            s,
            cols,
            #[trigger] all[i],
            (#[trigger] by[k]).0,
        )
    &&& forall|k: int|
        0 <= k < by.len() && looked(cols, (#[trigger] by[k]).0) ==> !circles(
            kinds_in(s, cols, all, by[k].0),
        )
}

// ---- The keys of a row
/// The values of one key of a row among these.
pub(in crate::spl) open spec fn key_values(
    s: Searched,
    cols: Layout,
    all: Seq<Record>,
    row: Record,
    name: Text,
) -> Seq<Value> {
    if looked(cols, name) {
        natural_worth(as_said(text_in(s, cols, row, name)), goes_on(kinds_in(s, cols, all, name)))
    } else {
        seq![field_of(s, cols, row, name)]
    }
}

/// How many terms the key of a field takes.
pub(in crate::spl) open spec fn width(cols: Layout, name: Text) -> nat {
    if looked(cols, name) {
        4
    } else {
        1
    }
}

/// How many the first `n` keys do.
pub(in crate::spl) open spec fn start(cols: Layout, by: Seq<(Text, bool)>, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > by.len() {
        0
    } else {
        start(cols, by, (n - 1) as nat) + width(cols, by[n - 1].0)
    }
}

/// How many of the first `n` keys are of a column that is looked at as a whole.
pub(in crate::spl) open spec fn looks_before(cols: Layout, by: Seq<(Text, bool)>, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > by.len() {
        0
    } else {
        looks_before(cols, by, (n - 1) as nat) + if looked(cols, by[n - 1].0) {
            1nat
        } else {
            0nat
        }
    }
}

/// The values of the first `n` keys.
pub(in crate::spl) open spec fn values_upto(
    s: Searched,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
    row: Record,
    n: nat,
) -> Seq<Value>
    decreases n,
{
    if n == 0 || n > by.len() {
        Seq::empty()
    } else {
        values_upto(s, cols, by, all, row, (n - 1) as nat) + key_values(
            s,
            cols,
            all,
            row,
            by[n - 1].0,
        )
    }
}

/// The direction of a key: what lacks it comes last.
pub(in crate::spl) open spec fn way(down: bool) -> (Dir, Place) {
    (
        if down {
            Dir::Desc
        } else {
            Dir::Asc
        },
        Place::Last,
    )
}

/// The directions of the first `n` keys.
pub(in crate::spl) open spec fn ways_upto(cols: Layout, by: Seq<(Text, bool)>, n: nat) -> Seq<
    (Dir, Place),
>
    decreases n,
{
    if n == 0 || n > by.len() {
        Seq::empty()
    } else {
        ways_upto(cols, by, (n - 1) as nat) + Seq::new(
            width(cols, by[n - 1].0),
            |i: int| way(by[n - 1].1),
        )
    }
}

/// A key has as many values as it takes terms.
pub(in crate::spl) proof fn lemma_key_width(
    s: Searched,
    cols: Layout,
    all: Seq<Record>,
    row: Record,
    name: Text,
)
    ensures
        key_values(s, cols, all, row, name).len() == width(cols, name),
{
    hide(goes_on);
    hide(kinds_in);
    lemma_four_values(as_said(text_in(s, cols, row, name)), goes_on(kinds_in(s, cols, all, name)));
}

/// A text has four keys.
pub(in crate::spl) proof fn lemma_four_values(v: Value, more: bool)
    ensures
        natural_worth(v, more).len() == 4,
{
    hide(super::mixed_keys::size_worth);
    hide(super::mixed_said::address_worth);
    hide(super::mixed_keys::text_worth);
    hide(super::text_kinds::place_of_text);
}

/// There are as many.
pub(in crate::spl) proof fn lemma_as_many(
    s: Searched,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
    row: Record,
    n: nat,
)
    requires
        n <= by.len(),
    ensures
        values_upto(s, cols, by, all, row, n).len() == start(cols, by, n),
        ways_upto(cols, by, n).len() == start(cols, by, n),
    decreases n,
{
    hide(natural_worth);
    hide(looked);
    hide(text_in);
    hide(field_of);
    hide(goes_on);
    hide(kinds_in);
    if n > 0 {
        lemma_as_many(s, cols, by, all, row, (n - 1) as nat);
        lemma_key_width(s, cols, all, row, by[n - 1].0);
    }
}

/// What stands at the place of a key's terms.
pub(in crate::spl) proof fn lemma_value_at(
    s: Searched,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
    row: Record,
    n: nat,
    k: int,
    c: int,
)
    requires
        0 <= k < n <= by.len(),
        0 <= c < width(cols, by[k].0),
    ensures
        start(cols, by, k as nat) + c < start(cols, by, n),
        values_upto(s, cols, by, all, row, n)[start(cols, by, k as nat) + c] == key_values(
            s,
            cols,
            all,
            row,
            by[k].0,
        )[c],
        ways_upto(cols, by, n)[start(cols, by, k as nat) + c] == way(by[k].1),
    decreases n,
{
    hide(natural_worth);
    hide(looked);
    hide(key_values);
    lemma_as_many(s, cols, by, all, row, (n - 1) as nat);
    lemma_key_width(s, cols, all, row, by[n - 1].0);
    if k < n - 1 {
        lemma_value_at(s, cols, by, all, row, (n - 1) as nat, k, c);
    }
}

// ---- How two lists of keys stand
/// By the first `n` of two lists, whatever follows.
proof fn lemma_stands_before(
    by: Seq<(Dir, Place)>,
    more: Seq<(Dir, Place)>,
    a: Seq<Key>,
    x: Seq<Key>,
    b: Seq<Key>,
    y: Seq<Key>,
    n: nat,
)
    requires
        n <= by.len(),
        a.len() == by.len(),
        b.len() == by.len(),
    ensures
        stands(by + more, a + x, b + y, n) == stands(by, a, b, n),
    decreases n,
{
    if n > 0 {
        lemma_stands_before(by, more, a, x, b, y, (n - 1) as nat);
        assert((by + more)[n - 1] == by[n - 1]);
        assert((a + x)[n - 1] == a[n - 1]);
        assert((b + y)[n - 1] == b[n - 1]);
    }
}

/// By one list of keys after another: by the first, and where that ties by the second.
proof fn lemma_stands_after(
    by: Seq<(Dir, Place)>,
    more: Seq<(Dir, Place)>,
    a: Seq<Key>,
    x: Seq<Key>,
    b: Seq<Key>,
    y: Seq<Key>,
    m: nat,
)
    requires
        m <= more.len(),
        a.len() == by.len(),
        b.len() == by.len(),
        x.len() == more.len(),
        y.len() == more.len(),
    ensures
        stands(by + more, a + x, b + y, by.len() + m) == then(
            stands(by, a, b, by.len()),
            stands(more, x, y, m),
        ),
    decreases m,
{
    if m == 0 {
        lemma_stands_before(by, more, a, x, b, y, by.len());
    } else {
        lemma_stands_after(by, more, a, x, b, y, (m - 1) as nat);
        let i = by.len() + m - 1;
        assert((by + more)[i] == more[m - 1]);
        assert((a + x)[i] == x[m - 1]);
        assert((b + y)[i] == y[m - 1]);
    }
}

/// Keys that go all one way stand as [`stand_by`] says.
proof fn lemma_one_way(by: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>, down: bool, n: nat)
    requires
        n <= by.len(),
        n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < by.len() ==> #[trigger] by[i] == way(down),
    ensures
        stands(by, a, b, n) == stand_by(a, b, n, down),
    decreases n,
{
    if n > 0 {
        lemma_one_way(by, a, b, down, (n - 1) as nat);
        assert(by[n - 1] == way(down));
    }
}

/// Two rows stand by the four keys of a field that may be a text as `sort` says.
proof fn lemma_four(
    by: Seq<(Dir, Place)>,
    a: Option<Text>,
    b: Option<Text>,
    has: spec_fn(Text) -> bool,
    down: bool,
)
    requires
        by.len() == 4,
        forall|i: int| 0 <= i < 4 ==> #[trigger] by[i] == way(down),
        a matches Some(t) ==> in_double(t) && (kind_of(t) matches Some(k) ==> has(k)),
        b matches Some(t) ==> in_double(t) && (kind_of(t) matches Some(k) ==> has(k)),
        !circles(has),
    ensures
        stands(
            by,
            as_keys(natural_worth(as_said(a), goes_on(has))),
            as_keys(natural_worth(as_said(b), goes_on(has))),
            4,
        ) == key_order(a, b, down),
{
    hide(circles);
    hide(goes_on);
    hide(in_double);
    hide(kind_of);
    hide(natural_worth);
    hide(key_order);
    hide(super::text_kinds::natural_keys);
    let more = goes_on(has);
    let (x, y) = (
        as_keys(natural_worth(as_said(a), more)),
        as_keys(natural_worth(as_said(b), more)),
    );
    lemma_keyed(a, more);
    lemma_keyed(b, more);
    lemma_one_way(by, x, y, down, 4);
    match (a, b) {
        (Some(s), Some(t)) => {
            lemma_natural_order(s, t, has, down);
        },
        _ => {
            lemma_four_missing(a, b, more, down);
        },
    }
}

/// The keys of a text, all missing where there is none.
proof fn lemma_keyed(a: Option<Text>, more: bool)
    requires
        a matches Some(t) ==> in_double(t),
    ensures
        as_keys(natural_worth(as_said(a), more)) == keys_of_field(a, more),
        keys_of_field(a, more).len() == 4,
{
    hide(super::mixed_keys::size_worth);
    hide(super::mixed_said::address_worth);
    hide(super::mixed_keys::text_worth);
    hide(super::text_kinds::place_of_text);
    hide(super::text_kinds::size_key);
    hide(super::text_kinds::address_key);
    hide(super::text_kinds::text_key);
    hide(in_double);
    if let Some(t) = a {
        lemma_natural_keys(t, more);
    }
    assert(as_keys(natural_worth(as_said(a), more)) =~= keys_of_field(a, more));
}

/// Where one has no text it comes last.
proof fn lemma_four_missing(a: Option<Text>, b: Option<Text>, more: bool, down: bool)
    requires
        a is None || b is None,
    ensures
        stand_by(keys_of_field(a, more), keys_of_field(b, more), 4, down) == key_order(a, b, down),
{
    hide(super::text_kinds::place_of_text);
    hide(super::text_kinds::size_key);
    hide(super::text_kinds::address_key);
    hide(super::text_kinds::text_key);
    let (x, y) = (keys_of_field(a, more), keys_of_field(b, more));
    reveal_with_fuel(stand_by, 5);
    if let Some(t) = a {
        assert(!(x[0] is Missing));
    }
    if let Some(t) = b {
        assert(!(y[0] is Missing));
    }
}

/// Two rows stand by one key as `sort` says.
#[verifier::spinoff_prover]
proof fn lemma_one_key(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
    i: int,
    j: int,
    k: int,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        0 <= i < all.len(),
        0 <= j < all.len(),
        0 <= k < by.len(),
        is_row(g, of, cols, all[i]),
        is_row(g, of, cols, all[j]),
        all_in_reach(asks_of(g, of), cols, by, all),
    ensures
        ({
            let s = asks_of(g, of);
            let w = width(cols, by[k].0);
            stands(
                Seq::new(w, |c: int| way(by[k].1)),
                as_keys(key_values(s, cols, all, all[i], by[k].0)),
                as_keys(key_values(s, cols, all, all[j], by[k].0)),
                w,
            ) == key_order(
                text_in(s, cols, all[i], by[k].0),
                text_in(s, cols, all[j], by[k].0),
                by[k].1,
            )
        }),
{
    hide(is_row);
    hide(key_order);
    hide(sort_text);
    hide(counted);
    hide(field_of);
    hide(circles);
    hide(goes_on);
    hide(in_double);
    hide(kind_of);
    hide(natural_worth);
    let s = asks_of(g, of);
    let (name, down) = by[k];
    let (a, b) = (all[i], all[j]);
    let w = width(cols, name);
    let order = Seq::new(w, |c: int| way(down));
    assert(key_in_reach(s, cols, all[i], by[k].0) && key_in_reach(s, cols, all[j], by[k].0));
    if looked(cols, name) {
        let has = kinds_in(s, cols, all, name);
        assert(!circles(kinds_in(s, cols, all, by[k].0)));
        assert(text_in(s, cols, all[i], name) matches Some(t) ==> (kind_of(t) matches Some(x)
            ==> has(x)));
        assert(text_in(s, cols, all[j], name) matches Some(t) ==> (kind_of(t) matches Some(x)
            ==> has(x)));
        lemma_four(order, text_in(s, cols, a, name), text_in(s, cols, b, name), has, down);
    } else {
        let kind = known_of(cols, name).kind;
        let (v, u) = (field_of(s, cols, a, name), field_of(s, cols, b, name));
        lemma_field_known(g, of, cols, a, name);
        lemma_field_known(g, of, cols, b, name);
        assert(!(v is List) && !(u is List)) by {
            reveal(counted);
        }
        lemma_one_key_order(v, u, down, kind);
        assert(order[0] == way(down));
        let (x, y) = (as_keys(seq![v]), as_keys(seq![u]));
        assert(x[0] == key(v) && y[0] == key(u));
        reveal_with_fuel(stands, 2);
        assert(stands(order, x, y, 1) == one_stands(key(v), key(u), down));
    }
}

/// Two rows stand by the first `n` keys as `sort` says.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_rows_stand(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
    i: int,
    j: int,
    n: nat,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        0 <= i < all.len(),
        0 <= j < all.len(),
        n <= by.len(),
        is_row(g, of, cols, all[i]),
        is_row(g, of, cols, all[j]),
        all_in_reach(asks_of(g, of), cols, by, all),
    ensures
        stands(
            ways_upto(cols, by, n),
            as_keys(values_upto(asks_of(g, of), cols, by, all, all[i], n)),
            as_keys(values_upto(asks_of(g, of), cols, by, all, all[j], n)),
            start(cols, by, n),
        ) == rows_order(asks_of(g, of), cols, by, n, all[i], all[j]),
    decreases n,
{
    hide(is_row);
    hide(key_order);
    hide(natural_worth);
    hide(ways_upto);
    hide(values_upto);
    hide(key_values);
    hide(all_in_reach);
    hide(sort_text);
    hide(field_of);
    hide(looked);
    if n > 0 {
        let s = asks_of(g, of);
        let less = (n - 1) as nat;
        let (a, b) = (all[i], all[j]);
        lemma_rows_stand(g, of, cols, by, all, i, j, less);
        lemma_one_key(g, of, cols, by, all, i, j, n - 1);
        lemma_as_many(s, cols, by, all, a, less);
        lemma_as_many(s, cols, by, all, b, less);
        let name = by[n - 1].0;
        let w = width(cols, name);
        let (x, y) = (key_values(s, cols, all, a, name), key_values(s, cols, all, b, name));
        lemma_key_width(s, cols, all, a, name);
        lemma_key_width(s, cols, all, b, name);
        let (p, q) = (
            values_upto(s, cols, by, all, a, less),
            values_upto(s, cols, by, all, b, less),
        );
        assert(as_keys(p + x) =~= as_keys(p) + as_keys(x));
        assert(as_keys(q + y) =~= as_keys(q) + as_keys(y));
        let more = Seq::new(w, |c: int| way(by[n - 1].1));
        assert(ways_upto(cols, by, n) == ways_upto(cols, by, less) + more) by {
            reveal(ways_upto);
        }
        assert(values_upto(s, cols, by, all, a, n) == p + x) by {
            reveal(values_upto);
        }
        assert(values_upto(s, cols, by, all, b, n) == q + y) by {
            reveal(values_upto);
        }
        assert(text_in(s, cols, a, name) == sort_text(field_of(s, cols, a, name)));
        assert(text_in(s, cols, b, name) == sort_text(field_of(s, cols, b, name)));
        lemma_stands_after(
            ways_upto(cols, by, less),
            more,
            as_keys(p),
            as_keys(x),
            as_keys(q),
            as_keys(y),
            w,
        );
    }
}

} // verus!
