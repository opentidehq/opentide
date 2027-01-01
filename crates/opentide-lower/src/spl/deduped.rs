//! `dedup`: the first rows of each key in the running order.
//!
//! What is proved: the rows that `dedup_command` keeps, as they were, where the table before it
//! runs in an order that is known; with `sortby`, that of its keys, of the kinds that
//! [`sorted`](super::sorted) covers.
//!
//! Left out, by name ([`told_dedup`], [`dedup_in_reach`]):
//! - `sortby` a field that is not known to hold numbers or times, as in a `sort`;
//! - `keepempty=t`, with which each row without a key stays;
//! - a number that a `keep` cannot hold;
//! - a row with a key that holds a number or a time: Splunk compares texts, so `5` is `"5"`, and
//!   the module the values as they are.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, lacks};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::firsts::{counts, first_each, keeps, lemma_first_each_told, whole_key};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flows, is_row, lemma_asked, lemma_goes_on_itself, names, order_known,
};
use super::headed::{count_of, limited};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    dedup_count, dedup_rows, deduped as is_deduped, field_of, flag, key_of, option_flag,
    option_says, options_in, row_key, same_rows, sort_keys as sort_keys_said, sorts, texts_held,
    texts_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Dedup, Stage};
use super::sorted::sort_keys;
#[cfg(verus_keep_ghost)]
use super::sorted::{
    all_from, in_that_order, keys_in_reach, keys_read, lemma_sorted_flow, read_at, told_keys,
};
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::{Running, Table};
#[cfg(verus_keep_ghost)]
use super::table::{keys_of, runs_by};
#[cfg(verus_keep_ghost)]
use crate::form::Chosen as _;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Term};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::told::deduped::{is_early, lemma_places_alike};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::windowed::ones;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::MissingKey as Lacking;

verus! {

// ---- What is said
/// The options that a `dedup` has.
pub(in crate::spl) open spec fn dedup_options() -> Seq<Text> {
    seq!["keepevents"@, "keepempty"@, "consecutive"@]
}

/// Whether each option that a `dedup` writes is one it has, once, and says no.
pub(in crate::spl) open spec fn plain_options(of: Stage) -> bool {
    &&& options_in(of, dedup_options())
    &&& option_flag(of, "keepempty"@) && !option_says(of, "keepempty"@)
    &&& option_flag(of, "keepevents"@) && !option_says(of, "keepevents"@)
    &&& option_flag(of, "consecutive"@) && !option_says(of, "consecutive"@)
}

/// Whether something is said of a `dedup`: Splunk takes it, and it is of no kind that the head of
/// this module leaves out.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_dedup(cols: Layout, of: Stage, dedup: Dedup) -> bool {
    &&& !dedup.other && dedup.names@.len() > 0
    &&& dedup.keys@.len() > 0 ==> told_keys(cols, dedup.keys@)
    &&& plain_options(of)
    &&& dedup_count(dedup) matches Some(n) && n <= u32::MAX
}

/// Whether a value is a text, or a list of texts.
pub(in crate::spl) open spec fn holds_texts(v: Value) -> bool {
    match v {
        Value::Missing | Value::Str(_) => true,
        Value::List(items) => forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] is Str,
        _ => false,
    }
}

/// Whether each field that a `dedup` names holds texts in a row, or nothing, and each that it sorts
/// by a number that is told of.
#[verifier::opaque]
pub(in crate::spl) open spec fn dedup_in_reach(
    s: Searched,
    cols: Layout,
    dedup: Dedup,
    row: Record,
) -> bool {
    &&& keys_in_reach(s, cols, dedup.keys@, row)
    &&& forall|i: int|
        0 <= i < dedup.names@.len() ==> holds_texts(
            field_of(s, cols, row, #[trigger] texts_of(dedup.names@)[i]),
        )
}

} // verus!

// ---- The code
/// A yes or a no as an option writes it.
#[verus_spec(r => ensures r == flag(of@))]
pub(super) fn yes_or_no(of: &str) -> Option<bool> {
    if of == "t" || of == "true" || of == "1" {
        Some(true)
    } else if of == "f" || of == "false" || of == "0" {
        Some(false)
    } else {
        None
    }
}

/// Whether the rows without a key stay. None where an option is written that is not read, or one
/// that makes the stage a box.
#[verus_spec(r =>
    ensures
        r != Some(false) ==> !plain_options(*of),
)]
pub(super) fn keeps_empty(of: &Stage) -> Option<bool> {
    let mut stays = false;
    let mut i = 0;
    let all = of.options.as_slice();
    proof! {
        assert(dedup_options()[0] == "keepevents"@ && dedup_options()[1] == "keepempty"@ && dedup_options()[2] == "consecutive"@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of.options@,
            dedup_options().len() == 3,
            dedup_options()[0] == "keepevents"@ && dedup_options()[1] == "keepempty"@ && dedup_options()[2] == "consecutive"@,
            stays ==> !plain_options(*of),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let one = &all[i];
        proof! { assert(of.options@[i as int] == *one); }
        let name = one.name.as_str();
        if one.joins || !(name == "keepevents" || name == "keepempty" || name == "consecutive") {
            proof! { lemma_refused(*of, i as int); }
            return None;
        }
        match yes_or_no(one.value.as_str()) {
            Some(false) => {}
            Some(true) if name == "keepempty" => {
                proof! { lemma_refused(*of, i as int); }
                stays = true;
            }
            _ => {
                proof! { lemma_refused(*of, i as int); }
                return None;
            }
        }
        i += 1;
    }
    Some(stays)
}

impl Lowering<'_> {
    /// The terms that read some fields.
    #[verus_spec(r =>
        ensures
            r@.len() == of@.len(),
            forall|k: int| 0 <= k < of@.len() ==> reads_field(*self, *table, of@[k]@, #[trigger] r@[k]),
    )]
    pub(super) fn keys_named(&self, of: &[String], table: &Table) -> Vec<Term> {
        let mut out: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                out@.len() == i,
                forall|k: int| 0 <= k < i ==> reads_field(*self, *table, of@[k]@, #[trigger] out@[k]),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            out.push(self.field(of[i].as_str(), table).term);
            i += 1;
        }
        out
    }
}

/// `dedup`: the first rows of each key in the running order.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*me, table, *me, to) && forall|first: bool| #![trigger stage_said(*me, table, *me, to, *of, first)]
                of.does == Does::Dedup(*dedup) ==> stage_said(*me, table, *me, to, *of, first),
            Err(from) => from == table && !told_dedup(cols_of(table), *of, *dedup),
        },
)]
pub(super) fn deduped(
    me: &Lowering<'_>,
    of: &Stage,
    dedup: &Dedup,
    table: Table,
) -> Result<Table, Table> {
    if dedup.other || dedup.names.is_empty() {
        proof! { reveal(told_dedup); }
        return Err(table);
    }
    let Some(empty) = keeps_empty(of) else {
        proof! { reveal(told_dedup); }
        return Err(table);
    };
    let (n, stated) = match &dedup.number {
        None => (1, false),
        Some(number) => match count_of(number.as_str()) {
            Some(n) if n > 0 => (n, true),
            _ => {
                proof! { reveal(told_dedup); }
                return Err(table);
            }
        },
    };
    let limit = limited(n, stated);
    let keys = me.keys_named(dedup.names.as_slice(), &table);
    proof_decl! { let ghost from = table; }
    let table = if dedup.keys.is_empty() {
        table
    } else {
        let Some(by) = sort_keys(dedup.keys.as_slice(), false, &table) else {
            proof! { reveal(told_dedup); }
            return Err(table);
        };
        Table {
            order: Running::By(by),
            ..table
        }
    };
    let order = table.running(me.session.profile());
    let missing = if empty { Lacking::Alone } else { Lacking::Drop };
    proof_decl! { let ghost (mid, by, most, terms, lacking) = (table, order.formal(), limit.formal(), keys@, missing.chosen()); }
    let to = Table {
        plan: table.plan.keep(limit, Keys::by(keys, missing), order),
        ..table
    };
    proof! {
        reveal(told_dedup);
        let fields = seq![("input"@, from.plan.formal()), ("n"@, most), ("per"@, each(terms))] + (if terms.len() == 0 {
            Seq::<(Text, formal::Json)>::empty()
        } else {
            seq![("missing_key"@, lacking)]
        }) + seq![("order"@, by)];
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("n");
        reveal_strlit("per");
        reveal_strlit("missing_key");
        reveal_strlit("order");
        assert("node"@.len() == 4 && "order"@.len() == 5 && "input"@.len() == 5 && "n"@.len() == 1 && "per"@.len() == 3 && "missing_key"@.len() == 11 && "order"@[0] == 'o' && "input"@[0] == 'i');
        lemma_goes_on_itself(*me);
        super::stopped::lemma_carries_first(*me, from, *me, to, fields);
        assert forall|first: bool| #![trigger stage_said(*me, from, *me, to, *of, first)]
            of.does == Does::Dedup(*dedup) implies stage_said(*me, from, *me, to, *of, first) by {
            lemma_goes_on_itself(*me);
            if told_dedup(cols_of(from), *of, *dedup) && mid.order is By {
                let start = seq![("input"@, from.plan.formal()), ("n"@, most), ("per"@, each(terms))];
                assert(runs_by(by, keys_of(mid.order)));
                assert(counts(most, n as nat));
                assert(keeps(to.plan.formal(), from.plan.formal(), n as nat, each(terms)->List_0, MissingKey::Drop, keys_of(mid.order)));
                lemma_deduped(*me, from, mid, to, *of, first, *dedup, n as nat, terms);
            }
        }
    }
    Ok(to)
}

verus! {

/// Whether a term reads a field, wherever it is asked.
pub(in crate::spl) open spec fn reads_field(
    me: Lowering,
    table: Table,
    name: Text,
    of: Term,
) -> bool {
    forall|on: super::meaning::On, w: World, at: Scope| #[trigger]
        me.fits(table, on, w, at) ==> worth(w, of, at, super::meaning::field(on, name))
}

/// An option that is not read, or that says yes, is one of which nothing is said.
proof fn lemma_refused(of: Stage, i: int)
    requires
        0 <= i < of.options@.len(),
        ({
            let o = of.options@[i];
            ||| o.joins
            ||| !(o.name@ == "keepevents"@ || o.name@ == "keepempty"@ || o.name@ == "consecutive"@)
            ||| flag(o.value@) != Some(false)
        }),
    ensures
        !plain_options(of),
{
    let o = of.options@[i];
    if plain_options(of) {
        assert(dedup_options().contains(o.name@));
        assert(super::meaning::stages::rows::option(of, o.name@) is Some);
        let k = choose|k: int|
            0 <= k < of.options@.len() && (#[trigger] of.options@[k]).name@ == o.name@;
        assert(k == i);
    }
}

/// Whether a key is that of these texts: one text, or a list of them.
spec fn is_key_of(k: Key, t: Seq<Option<Text>>) -> bool {
    &&& forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]) is Some
    &&& k == if t.len() == 1 {
        Key::Str(t[0]->0)
    } else {
        Key::List(as_list(t))
    }
}

/// A value that holds texts, as a key: the text, or its texts.
proof fn lemma_text_key(v: Value)
    requires
        holds_texts(v),
        one(v) == v,
        !(v is Missing),
    ensures
        is_key_of(key(v), texts_held(v)),
{
    let items = opentide_semantics::value::listed(v);
    let t = texts_held(v);
    assert(t.len() == items.len());
    assert forall|i: int| 0 <= i < items.len() implies items[i] is Str && #[trigger] t[i] == Some(
        items[i]->Str_0,
    ) && key(items[i]) == Key::Str(items[i]->Str_0) by {
        assert(one(items[i]) == items[i]);
    }
    if v is List {
        if items.len() == 1 {
            assert(one(v) == one(items[0]));
        }
        assert(key(v)->List_0 =~= as_list(t));
    }
}

/// Texts are one key where they are the same.
proof fn lemma_one_key_of(k: Key, l: Key, s: Seq<Option<Text>>, t: Seq<Option<Text>>)
    requires
        is_key_of(k, s),
        is_key_of(l, t),
    ensures
        k == l <==> s == t,
{
    if k == l {
        if s.len() == 1 {
            assert(t.len() == 1);
            assert(s[0] is Some && t[0] is Some);
            assert(s =~= t);
        } else {
            lemma_from_keys(s, t);
        }
    }
}

/// Two values that hold texts are one key to the module where they are one to Splunk.
proof fn lemma_one_text_key(a: Value, b: Value)
    requires
        holds_texts(a),
        holds_texts(b),
        one(a) == a,
        one(b) == b,
        !(a is Missing),
        !(b is Missing),
    ensures
        key(a) == key(b) <==> texts_held(a) == texts_held(b),
{
    hide(is_key_of);
    lemma_text_key(a);
    lemma_text_key(b);
    lemma_one_key_of(key(a), key(b), texts_held(a), texts_held(b));
}

/// The keys of some texts.
spec fn as_list(of: Seq<Option<Text>>) -> Seq<Key> {
    of.map_values(|x: Option<Text>| Key::Str(x->0))
}

/// Texts with the same keys are the same.
proof fn lemma_from_keys(s: Seq<Option<Text>>, t: Seq<Option<Text>>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) is Some,
        forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]) is Some,
        as_list(s) == as_list(t),
    ensures
        s == t,
{
    assert(as_list(s).len() == s.len() && as_list(t).len() == t.len());
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] s[i] == t[i] by {
        assert(as_list(s)[i] == Key::Str(s[i]->0) && as_list(t)[i] == Key::Str(t[i]->0));
    }
    assert(s =~= t);
}

/// The values of the fields that a `dedup` names.
pub(in crate::spl) open spec fn key_values(
    s: Searched,
    cols: Layout,
    names: Seq<Text>,
    row: Record,
) -> Seq<Value> {
    names.map_values(|n: Text| field_of(s, cols, row, n))
}

/// A row has a key to the module where it has one to Splunk.
proof fn lemma_has_key(s: Searched, cols: Layout, names: Seq<Text>, row: Record)
    requires
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        key_values(s, cols, names, row) == ones(key_values(s, cols, names, row)),
        whole_key(key_values(s, cols, names, row)) is None <==> row_key(
            s,
            cols,
            names,
            row,
        ) is None,
{
    let values = key_values(s, cols, names, row);
    assert forall|i: int| 0 <= i < values.len() implies #[trigger] ones(values)[i] == values[i] by {
        lemma_one_field(s, cols, row, names[i]);
    }
    assert(ones(values) =~= values);
    if lacks(values) {
        let i = choose|i: int| 0 <= i < values.len() && (#[trigger] values[i]) is Missing;
        assert(key_of(field_of(s, cols, row, names[i])) is None);
    }
    if row_key(s, cols, names, row) is None {
        let i = choose|i: int|
            0 <= i < names.len() && key_of(field_of(s, cols, row, #[trigger] names[i])) is None;
        assert(values[i] is Missing);
    }
}

/// What a field holds is never a list of one value.
proof fn lemma_one_field(s: Searched, cols: Layout, row: Record, name: Text)
    requires
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        one(field_of(s, cols, row, name)) == field_of(s, cols, row, name),
{
    super::cells::lemma_one_twice(
        opentide_semantics::value::column(Value::Map(row), super::meaning::place_of(cols, name)),
    );
}

/// Two rows whose keys are texts have one key to the module where they have one to Splunk.
#[verifier::spinoff_prover]
proof fn lemma_one_row_key(s: Searched, cols: Layout, dedup: Dedup, a: Record, b: Record)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        dedup_in_reach(s, cols, dedup, a),
        dedup_in_reach(s, cols, dedup, b),
        row_key(s, cols, texts_of(dedup.names@), a) is Some,
    ensures
        whole_key(key_values(s, cols, texts_of(dedup.names@), a)) == whole_key(
            key_values(s, cols, texts_of(dedup.names@), b),
        ) <==> row_key(s, cols, texts_of(dedup.names@), a) == row_key(
            s,
            cols,
            texts_of(dedup.names@),
            b,
        ),
{
    hide(texts_held);
    hide(field_of);
    reveal(dedup_in_reach);
    let names = texts_of(dedup.names@);
    lemma_has_key(s, cols, names, a);
    lemma_has_key(s, cols, names, b);
    if row_key(s, cols, names, b) is Some {
        let (x, y) = (key_values(s, cols, names, a), key_values(s, cols, names, b));
        let (p, q) = (as_keys(x), as_keys(y));
        let (t, u) = (row_key(s, cols, names, a)->0, row_key(s, cols, names, b)->0);
        assert forall|i: int| 0 <= i < names.len() implies (#[trigger] p[i] == q[i] <==> t[i]
            == u[i]) by {
            let (v, w) = (field_of(s, cols, a, names[i]), field_of(s, cols, b, names[i]));
            assert(key_of(v) is Some && key_of(w) is Some);
            lemma_one_field(s, cols, a, names[i]);
            lemma_one_field(s, cols, b, names[i]);
            assert(holds_texts(v) && holds_texts(w));
            lemma_one_text_key(v, w);
            assert(p[i] == key(v) && q[i] == key(w));
            assert(t[i] == texts_held(v) && u[i] == texts_held(w));
        }
        if p == q {
            assert forall|i: int| 0 <= i < names.len() implies #[trigger] t[i] == u[i] by {
                assert(p[i] == q[i]);
            }
            assert(t =~= u);
        }
        if t == u {
            assert forall|i: int| 0 <= i < names.len() implies #[trigger] p[i] == q[i] by {
                assert(t[i] == u[i]);
            }
            assert(p =~= q);
        }
    }
}

/// The rows that `dedup` keeps are those a `keep` leaves of each key.
#[verifier::spinoff_prover]
proof fn lemma_dedup_rows(s: Searched, cols: Layout, dedup: Dedup, n: nat, rows: Seq<Record>)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> dedup_in_reach(s, cols, dedup, #[trigger] rows[i]),
    ensures
        first_each(rows, |row: Record| key_values(s, cols, texts_of(dedup.names@), row), n)
            == dedup_rows(s, cols, texts_of(dedup.names@), n, false, rows),
{
    hide(row_key);
    hide(whole_key);
    hide(key_values);
    let names = texts_of(dedup.names@);
    let of = |r: Record| whole_key(key_values(s, cols, names, r));
    let early = |i: int| is_early(rows, of, n, i);
    let stays = |i: int| is_deduped(s, cols, names, n, false, rows, i);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] early(i) == stays(i) by {
        lemma_has_key(s, cols, names, rows[i]);
        if row_key(s, cols, names, rows[i]) is Some {
            let k = row_key(s, cols, names, rows[i])->0;
            let some = rows.take(i);
            let (f, g) = (
                |r: Record| of(r) == of(rows[i]),
                |r: Record| row_key(s, cols, names, r) == Some(k),
            );
            assert forall|j: int| 0 <= j < some.len() implies f(#[trigger] some[j]) == g(
                some[j],
            ) by {
                assert(some[j] == rows[j]);
                lemma_one_row_key(s, cols, dedup, rows[i], rows[j]);
            }
            crate::told::deduped::lemma_kept_alike(some, f, g);
        }
    }
    lemma_places_alike(rows, early, stays);
    let key_at = |row: Record| key_values(s, cols, names, row);
    assert((|r: Record| whole_key(key_at(r))) =~= of);
    assert(first_each(rows, key_at, n) == crate::told::deduped::at_places(rows, early));
    let pairs = Seq::new(rows.len(), |i: int| (i, rows[i]));
    crate::told::deduped::lemma_kept_alike(
        pairs,
        |p: (int, Record)| stays(p.0),
        |p: (int, Record)| is_deduped(s, cols, names, n, false, rows, p.0),
    );
}

/// Whether the rows of a table are those that a `dedup` goes through: the rows before it, sorted
/// where it has a `sortby`.
spec fn comes_from(s: Searched, cols: Layout, dedup: Dedup, before: Flow, f: Flow) -> bool {
    &&& all_from(before.rows, f.rows)
    &&& if dedup.keys@.len() == 0 {
        f == before
    } else {
        sorts(s, cols, sort_keys_said(dedup.keys@, false)->0, before.rows, f.rows)
    }
}

/// The table that a `dedup` goes through, with the values of its keys.
#[verifier::spinoff_prover]
proof fn lemma_run(
    me: Lowering,
    from: Table,
    mid: Table,
    of: Stage,
    dedup: Dedup,
    may: spec_fn(Ground, Flow) -> bool,
) -> (r: (spec_fn(Ground, Record) -> Seq<Value>, spec_fn(Ground, Flow) -> bool))
    requires
        of.does == Does::Dedup(dedup),
        told_dedup(cols_of(from), of, dedup),
        dedup.keys@.len() == 0 ==> mid == from,
        dedup.keys@.len() > 0 ==> mid == (Table { order: mid.order, ..from }) && keys_read(
            cols_of(from),
            keys_of(mid.order),
            sort_keys_said(dedup.keys@, false)->0,
        ),
        mid.order is By,
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
    ensures
        me.elements() == Map::<Text, Text>::empty(),
        order_known(names(me), mid.order, r.0),
        table_of(
            from.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(from), mid.order, r.0, r.1),
        ),
        forall|g: Ground, f: Flow| #[trigger]
            (r.1)(g, f) && f.cols == cols_of(from) ==> exists|before: Flow| #[trigger]
                may(g, before) && before.cols == cols_of(from) && comes_from(
                    asks_of(g, me.whole()),
                    cols_of(from),
                    dedup,
                    before,
                    f,
                ),
{
    let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
    if dedup.keys@.len() == 0 {
        reveal(flows);
        let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
            order_known(all, from.order, values) && table_of(
                from.plan.formal(),
                all,
                as_told(whole, cols, from.order, values, may),
            );
        assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies comes_from(
            asks_of(g, whole),
            cols,
            dedup,
            f,
            f,
        ) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies f.rows.contains(
                #[trigger] f.rows[i],
            ) by {}
        }
        (values, may)
    } else {
        assert(told_keys(cols, dedup.keys@)) by {
            reveal(told_dedup);
        }
        let by = sort_keys_said(dedup.keys@, false)->0;
        assert forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() implies keys_in_reach(
            asks_of(g, whole),
            cols,
            dedup.keys@,
            f.rows[i],
        ) by {
            assert(in_reach(asks_of(g, whole), cols, of, f.rows[i]));
            reveal(dedup_in_reach);
        }
        lemma_sorted_flow(me, from, dedup.keys@, false, keys_of(mid.order), mid.order, may);
        let run = in_that_order(me, cols, by, may);
        assert forall|g: Ground, f: Flow| #[trigger] run(g, f) implies exists|before: Flow|
         #[trigger]
            may(g, before) && before.cols == cols && comes_from(
                asks_of(g, whole),
                cols,
                dedup,
                before,
                f,
            ) by {
            let before = choose|before: Flow| #[trigger]
                may(g, before) && before.cols == cols && sorts(
                    asks_of(g, whole),
                    cols,
                    by,
                    before.rows,
                    f.rows,
                ) && all_from(before.rows, f.rows);
            assert(comes_from(asks_of(g, whole), cols, dedup, before, f));
        }
        (read_at(cols, by), run)
    }
}

/// The rows after a `dedup`.
#[verifier::spinoff_prover]
proof fn lemma_deduped(
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    dedup: Dedup,
    n: nat,
    terms: Seq<Term>,
)
    requires
        of.does == Does::Dedup(dedup),
        told_dedup(cols_of(from), of, dedup),
        dedup_count(dedup) == Some(n),
        dedup.keys@.len() == 0 ==> mid == from,
        dedup.keys@.len() > 0 ==> mid == (Table { order: mid.order, ..from }) && keys_read(
            cols_of(from),
            keys_of(mid.order),
            sort_keys_said(dedup.keys@, false)->0,
        ),
        mid.order is By,
        to == (Table { plan: to.plan, ..mid }),
        terms.len() == dedup.names@.len(),
        forall|k: int|
            0 <= k < terms.len() ==> reads_field(me, from, dedup.names@[k]@, #[trigger] terms[k]),
        keeps(
            to.plan.formal(),
            from.plan.formal(),
            n,
            each(terms)->List_0,
            MissingKey::Drop,
            keys_of(mid.order),
        ),
    ensures
        stage_said(me, from, me, to, of, first),
{
    reveal(told_dedup);
    lemma_goes_on_itself(me);
    let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
    let fields = texts_of(dedup.names@);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(whole, cols, of, may) implies flows(
        me,
        to,
        given(whole, of, first, may),
    ) by {
        let more = given(whole, of, first, may);
        let (values, run) = lemma_run(me, from, mid, of, dedup, may);
        reveal(flows);
        let parts = |g: Ground, row: Record| key_values(asks_of(g, whole), cols, fields, row);
        assert forall|g: Ground, f: Flow| #[trigger] run(g, f) && f.cols == cols implies more(
            g,
            Flow { rows: first_each(f.rows, |row: Record| parts(g, row), n), cols },
        ) by {
            let s = asks_of(g, whole);
            let before = choose|before: Flow| #[trigger]
                may(g, before) && before.cols == cols && comes_from(s, cols, dedup, before, f);
            assert forall|i: int| 0 <= i < f.rows.len() implies dedup_in_reach(
                s,
                cols,
                dedup,
                #[trigger] f.rows[i],
            ) by {
                assert(before.rows.contains(f.rows[i]));
                let k = choose|k: int| 0 <= k < before.rows.len() && before.rows[k] == f.rows[i];
                assert(in_reach(s, cols, of, before.rows[k]));
            }
            lemma_dedup_rows(s, cols, dedup, n, f.rows);
            let key_at = |row: Record| key_values(s, cols, fields, row);
            assert((|row: Record| parts(g, row)) =~= key_at);
            let after = Flow { rows: first_each(f.rows, key_at, n), cols };
            assert(same_rows(cols, after.rows, after.rows));
            assert(command(s, of, first, before, after));
        }
        assert forall|w: World, here: Scope, k: int|
            has_plans(w, all) && is_row(ground(w), whole, cols, here.row) && 0 <= k
                < terms.len() implies #[trigger] worth(
            w,
            terms[k],
            here,
            parts(ground(w), here.row)[k],
        ) by {
            lemma_asked(me, from, w, here);
            assert(reads_field(me, from, dedup.names@[k]@, terms[k]));
            let on = on_row(asks_of(ground(w), whole), cols, here.row);
            assert(me.fits(from, on, w, here));
            assert(fields[k] == dedup.names@[k]@);
        }
        lemma_first_each_told(
            all,
            whole,
            cols,
            from.plan.formal(),
            to.plan.formal(),
            n,
            terms,
            parts,
            mid.order,
            values,
            run,
            more,
        );
    }
}

} // verus!
