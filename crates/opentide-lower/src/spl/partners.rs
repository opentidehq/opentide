//! The rows of a subsearch that `join` may give a row as its partners.
//!
//! What is proved ([`Lowering::few`]): the plan gives the first 50,000 rows of the subsearch in
//! its order, and of these the first `max` of each key; and of these the ones with the key of a
//! row are the first `max` with that key of all ([`lemma_first_of_key`]), which are the row's
//! partners.
//!
//! It is so where the subsearch has an order. Where its order was lost (behind a `join`), which
//! rows are the first is not said.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, one};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::{as_splunk_holds, asked, told_val};
#[cfg(verus_keep_ghost)]
use super::expression::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::firsts::{
    counts, first_each, keeps, lemma_first_each_told, lemma_first_told, upto, whole_key,
};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, lemma_asked, names,
    order_known,
};
use super::headed::limited;
#[cfg(verus_keep_ghost)]
use super::held::Whole;
use super::joined::{Asked, key_text};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{join_key, taken_rows};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{field_of, first_rows};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{Made as Meant, Ty};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, field, known_of};
use super::table::{Running, Table};
#[cfg(verus_keep_ghost)]
use super::table::{keys_of, runs_by};
use crate::form::{Keys, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::told::deduped::{at_places, is_early, lemma_kept_alike, lemma_places_alike};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_less, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::windowed::ones;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::MissingKey as Lacking;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;

/// The most rows of a subsearch that a `join` takes (`limits.conf`).
#[verus_verify]
const MOST_OF_A_JOIN: u32 = 50_000;

verus! {

/// The texts that a row is joined on.
pub(in crate::spl) open spec fn key_texts(
    s: Searched,
    cols: Layout,
    fields: Seq<Text>,
    row: Record,
) -> Seq<Value> {
    fields.map_values(|name: Text| Value::Str(join_key(field_of(s, cols, row, name))))
}

/// The rows of a subsearch that are left of each key: the first `most`, all for 0.
pub(in crate::spl) open spec fn few_rows(
    s: Searched,
    fields: Seq<Text>,
    most: nat,
    sub: Flow,
) -> Seq<Record> {
    if most == 0 {
        taken_rows(sub)
    } else {
        first_each(taken_rows(sub), |row: Record| key_texts(s, sub.cols, fields, row), most)
    }
}

/// The tables with those rows of a table that is allowed.
pub(in crate::spl) open spec fn few_from(
    whole: Whole,
    b: Layout,
    fields: Seq<Text>,
    most: nat,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|sub: Flow| #[trigger]
            may(g, sub) && sub.cols == b && f.cols == b && f.rows == few_rows(
                asks_of(g, whole),
                fields,
                most,
                sub,
            )
}

/// Whether a term is worth the key of a field on each row.
pub(in crate::spl) open spec fn is_key(me: Lowering, table: Table, name: Text, term: Term) -> bool {
    forall|w: World, here: Scope| #[trigger]
        asked(
            me,
            table,
            on_row(asks_of(ground(w), me.whole()), cols_of(table), here.row),
            w,
            here,
        ) ==> worth(
            w,
            term,
            here,
            Value::Str(
                join_key(
                    field_of(asks_of(ground(w), me.whole()), cols_of(table), here.row, name),
                ),
            ),
        )
}

} // verus!

impl Lowering<'_> {
    /// The key of a row by one field.
    #[verus_spec(r => ensures is_key(*self, *table, name@, r))]
    pub(super) fn join_key(&self, name: &str, table: &Table) -> Term {
        let of = self.field(name, table);
        let r = key_text(&of);
        proof! {
            assert forall|w: World, here: Scope| #[trigger]
                asked(*self, *table, on_row(asks_of(ground(w), self.whole()), cols_of(*table), here.row), w, here) implies
                worth(w, r, here, Value::Str(join_key(field_of(asks_of(ground(w), self.whole()), cols_of(*table), here.row, name@)))) by {
                let on = on_row(asks_of(ground(w), self.whole()), cols_of(*table), here.row);
                assert(on.cols.elements == self.elements());
                lemma_field_told(*self, *table, on, w, here, name@, of);
                let v = field(on, name@);
                assert(as_splunk_holds(v));
                assert(one(v) == v);
                assert(told_val(of, w, here, Meant { v, ty: Ty::Field }));
            }
        }
        r
    }

    /// The key of a row by some fields.
    #[verus_spec(r =>
        ensures
            r@.len() == fields@.len(),
            forall|k: int| 0 <= k < r@.len() ==> is_key(*self, *table, fields@[k]@, #[trigger] r@[k]),
    )]
    fn join_keys(&self, fields: &[String], table: &Table) -> Vec<Term> {
        let mut r: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                r@.len() == i,
                forall|k: int| 0 <= k < i ==> is_key(*self, *table, fields@[k]@, #[trigger] r@[k]),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            r.push(self.join_key(fields[i].as_str(), table));
            i += 1;
        }
        r
    }

    /// The rows of a subsearch that a `join` reads.
    #[verus_spec(r =>
        requires
            fields@.len() > 0,
        ensures
            cols_of(r) == cols_of(inner) && r.listed == inner.listed && r.order is Unknown,
            forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(*self, inner, may) && inner.order is By
                ==> flows(*self, r, few_from(self.whole(), cols_of(inner), texts_of(fields@), how.most as nat, may)),
    )]
    pub(super) fn few(&self, inner: Table, fields: &[String], how: &Asked) -> Table {
        let keys = self.join_keys(fields, &inner);
        let order = inner.running(self.session.profile());
        let again = inner.running(self.session.profile());
        let (all, most) = (limited(MOST_OF_A_JOIN, false), limited(how.most, how.stated));
        proof_decl! { let ghost (from, terms, by, then, n, m) = (inner, keys@, order.formal(), again.formal(), all.formal(), most.formal()); }
        let first = inner.plan.keep(all, Keys::None, order);
        proof_decl! { let ghost mid = first; }
        let plan = if how.most == 0 {
            first
        } else {
            first.keep(most, Keys::by(keys, Lacking::Drop), again)
        };
        let r = Table {
            plan,
            columns: inner.columns,
            closed: inner.closed,
            clock: inner.clock,
            arrival: inner.arrival,
            order: Running::Unknown,
            listed: inner.listed,
        };
        proof! {
            let none = Seq::<formal::Json>::empty();
            let run = keys_of(from.order);
            assert(each(Seq::<Term>::empty()) == formal::Json::List(none)) by {
                assert(each(Seq::<Term>::empty())->List_0 =~= none);
            }
            assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(*self, from, may) && from.order is By
                implies flows(*self, r, few_from(self.whole(), cols_of(from), texts_of(fields@), how.most as nat, may)) by {
                assert(keeps(mid.formal(), from.plan.formal(), 50_000, none, MissingKey::Drop, run)) by {
                    let start = seq![("input"@, from.plan.formal()), ("n"@, n), ("per"@, formal::Json::List(none))];
                    assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
                    assert(counts(n, 50_000) && runs_by(by, run));
                }
                if how.most > 0 {
                    assert(keeps(r.plan.formal(), mid.formal(), how.most as nat, each(terms)->List_0, MissingKey::Drop, run)) by {
                        assert(counts(m, how.most as nat) && runs_by(then, run));
                    }
                }
                lemma_few(*self, from, mid, r, texts_of(fields@), how.most as nat, terms, may);
            }
        }
        r
    }
}

verus! {

// ---- The first of each key
/// Of the rows that are the first of their keys, those of one key are the first with it.
pub(in crate::spl) proof fn lemma_first_of_key(
    rows: Seq<Record>,
    key: spec_fn(Record) -> Option<Seq<Key>>,
    n: nat,
    k: Seq<Key>,
)
    requires
        n > 0,
    ensures
        at_places(rows, |i: int| is_early(rows, key, n, i)).filter(|r: Record| key(r) == Some(k))
            == first_rows(rows.filter(|r: Record| key(r) == Some(k)), n),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let has = |r: Record| key(r) == Some(k);
    let test = |i: int| is_early(rows, key, n, i);
    if rows.len() == 0 {
        assert(at_places(rows, test) =~= Seq::empty());
        assert(rows.filter(has) =~= Seq::empty());
    } else {
        let (less, x) = (rows.drop_last(), rows.last());
        let was = |i: int| is_early(less, key, n, i);
        lemma_first_of_key(less, key, n, k);
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] test(i) == was(i) by {
            assert(less.take(i) =~= rows.take(i));
            assert(less[i] == rows[i]);
        }
        lemma_places_alike(less, test, was);
        lemma_places_push(less, x, test);
        assert(less.push(x) =~= rows);
        let m = less.len() as int;
        assert(rows.take(m) =~= less);
        let (all, before) = (at_places(rows, test), at_places(less, test));
        if test(m) {
            assert(all == before.push(x));
            assert(all.drop_last() =~= before);
        }
        if has(x) {
            let same = |r: Record| key(r) == key(rows[m]);
            lemma_kept_alike(less, same, has);
            assert(rows.filter(has) == less.filter(has).push(x));
            assert(test(m) == (less.filter(has).len() < n));
            assert(all.filter(has) =~= first_rows(rows.filter(has), n));
        } else {
            assert(rows.filter(has) == less.filter(has));
            assert(all.filter(has) == before.filter(has));
        }
    }
}

/// The rows at some places of a list with one more.
proof fn lemma_places_push(less: Seq<Record>, x: Record, test: spec_fn(int) -> bool)
    ensures
        at_places(less.push(x), test) =~= if test(less.len() as int) {
            at_places(less, test).push(x)
        } else {
            at_places(less, test)
        },
{
    reveal(Seq::filter);
    let rows = less.push(x);
    let (a, b) = (
        Seq::new(rows.len(), |i: int| (i, rows[i])),
        Seq::new(less.len(), |i: int| (i, less[i])),
    );
    let f = |p: (int, Record)| test(p.0);
    assert(a.drop_last() =~= b);
    assert(a.last() == (less.len() as int, x));
}

// ---- The tables
/// The plan gives those rows.
#[verifier::spinoff_prover]
proof fn lemma_few(
    me: Lowering,
    from: Table,
    mid: Plan,
    to: Table,
    fields: Seq<Text>,
    most: nat,
    terms: Seq<Term>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        from.order is By,
        to.order is Unknown && cols_of(to) == cols_of(from),
        fields.len() > 0 && terms.len() == fields.len(),
        forall|k: int| 0 <= k < terms.len() ==> is_key(me, from, fields[k], #[trigger] terms[k]),
        keeps(
            mid.formal(),
            from.plan.formal(),
            50_000,
            Seq::empty(),
            MissingKey::Drop,
            keys_of(from.order),
        ),
        most == 0 ==> to.plan == mid,
        most > 0 ==> keeps(
            to.plan.formal(),
            mid.formal(),
            most,
            each(terms)->List_0,
            MissingKey::Drop,
            keys_of(from.order),
        ),
    ensures
        flows(me, to, few_from(me.whole(), cols_of(from), fields, most, may)),
{
    hide(is_row);
    hide(join_key);
    reveal(flows);
    let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
    let more = few_from(whole, cols, fields, most, may);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(whole, cols, from.order, values, may),
        );
    let taken = |g: Ground, f: Flow|
        exists|sub: Flow| #[trigger]
            may(g, sub) && sub.cols == cols && f.cols == cols && f.rows == taken_rows(sub);
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies taken(
        g,
        Flow { rows: upto(f.rows, 50_000), cols },
    ) by {
        assert(upto(f.rows, 50_000) =~= taken_rows(f));
    }
    lemma_first_told(
        all,
        whole,
        cols,
        from.plan.formal(),
        mid.formal(),
        50_000,
        MissingKey::Drop,
        from.order,
        values,
        may,
        taken,
    );
    if most > 0 {
        let parts = |g: Ground, row: Record| key_texts(asks_of(g, whole), cols, fields, row);
        assert forall|w: World, here: Scope, k: int|
            has_plans(w, all) && is_row(ground(w), whole, cols, here.row) && 0 <= k
                < terms.len() implies #[trigger] worth(
            w,
            terms[k],
            here,
            parts(ground(w), here.row)[k],
        ) by {
            lemma_asked(me, from, w, here);
            assert(is_key(me, from, fields[k], terms[k]));
        }
        assert forall|g: Ground, f: Flow| #[trigger] taken(g, f) && f.cols == cols implies more(
            g,
            Flow { rows: first_each(f.rows, |row: Record| parts(g, row), most), cols },
        ) by {
            let s = asks_of(g, whole);
            let sub = choose|sub: Flow| #[trigger]
                may(g, sub) && sub.cols == cols && f.cols == cols && f.rows == taken_rows(sub);
            assert((|row: Record| parts(g, row)) =~= (|row: Record|
                key_texts(s, sub.cols, fields, row)));
        }
        lemma_first_each_told(
            all,
            whole,
            cols,
            mid.formal(),
            to.plan.formal(),
            most,
            terms,
            parts,
            from.order,
            values,
            taken,
            more,
        );
    } else {
        assert forall|g: Ground, f: Flow| #[trigger] taken(g, f) implies more(g, f) by {}
    }
    let last = if most > 0 {
        more
    } else {
        taken
    };
    lemma_unordered(all, whole, cols, to.plan.formal(), from.order, values, last, more);
    assert(order_known(all, to.order, values));
}

/// A table whose rows are read in no order has them in some order.
proof fn lemma_unordered(
    all: Names,
    whole: Whole,
    cols: Layout,
    j: formal::Json,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        table_of(j, all, as_told(whole, cols, order, values, may)),
        forall|g: Ground, f: Flow| #[trigger] may(g, f) ==> more(g, f),
    ensures
        table_of(j, all, as_told(whole, cols, Running::Unknown, values, more)),
{
    let (a, b) = (
        as_told(whole, cols, order, values, may),
        as_told(whole, cols, Running::Unknown, values, more),
    );
    assert forall|g: Ground, rows: opentide_semantics::env::Table| #[trigger]
        a(g, rows) implies b(g, rows) by {
        assert(flowing(g, whole, cols, order, values, may, rows));
        let found = lemma_a_flow(g, whole, cols, order, values, may, rows);
        assert(may(g, flow_in(cols, rows, found)));
        assert(super::flows::may_run(g, Running::Unknown, values, rows, found));
        assert(flowing(g, whole, cols, Running::Unknown, values, more, rows));
    }
    lemma_table_less(j, all, a, b);
}

/// Keys that are texts are the same where the texts are.
pub(in crate::spl) proof fn lemma_text_keys(a: Seq<Value>, b: Seq<Value>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is Str,
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]) is Str,
    ensures
        as_keys(a) == as_keys(b) <==> a == b,
        whole_key(b) == Some(as_keys(b)),
        ones(b) == b,
{
    assert(ones(b) =~= b);
    if as_keys(a) == as_keys(b) {
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(as_keys(a)[i] == as_keys(b)[i]);
        }
        assert(a =~= b);
    }
}

} // verus!
