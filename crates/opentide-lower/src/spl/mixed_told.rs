//! What is said of a `sort` by fields that may be texts: of which ones, of which rows, and that the
//! stage promises what [`staged`](super::staged) asks.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::firsts::{keeps, lemma_first_told, upto};
#[cfg(verus_keep_ghost)]
use super::flows::{as_told, asks_of, cols_of, flows, lemma_goes_on_itself, names, order_known};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    first_rows, options_in, same_rows, sort_count, sort_keys as sort_keys_said, sorts,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of};
#[cfg(verus_keep_ghost)]
use super::mixed_order::{all_in_reach, key_in_reach, kinds_in, looked};
#[cfg(verus_keep_ghost)]
use super::mixed_run::{kept_at, keys_fit, lemma_look_field, look_fields, sorted_ones};
#[cfg(verus_keep_ghost)]
use super::mixed_stage::{kept_rows, lemma_sorted_through, sorted_through};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Sort, SortKey, Stage};
#[cfg(verus_keep_ghost)]
use super::sorted::{told_key, told_keys, told_sort};
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said, table_in_reach};
#[cfg(verus_keep_ghost)]
use super::table::{Running, Table};
#[cfg(verus_keep_ghost)]
use super::text_kinds::circles;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, table_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

verus! {

// ---- What is said
/// Whether something is said of a `sort`: its keys are fields, or `auto` of one, whatever is known
/// of them; where it keeps all rows, they are numbers or times.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_any_sort(cols: Layout, of: Stage, sort: Sort) -> bool {
    &&& options_in(of, seq!["limit"@])
    &&& sort_count(of, sort) matches Some(n) && n <= u32::MAX
    &&& sort_keys_said(sort.keys@, sort.turned) is Some
    &&& sort_count(of, sort) == Some(0nat) ==> told_keys(cols, sort.keys@)
}

/// Whether a key is a field as it is.
pub(in crate::spl) open spec fn is_auto(of: SortKey) -> bool {
    of.how is None || (of.how matches Some(how) && how@ == "auto"@)
}

/// Whether what a row has in the fields of a `sort` is what something is said of: a number or a
/// time that `sort` reads in its text as it is, or a text that a double holds.
#[verifier::opaque]
pub(in crate::spl) open spec fn sort_in_reach(
    s: Searched,
    cols: Layout,
    sort: Sort,
    row: Record,
) -> bool {
    sort_keys_said(sort.keys@, sort.turned) matches Some(by) ==> forall|k: int|
        0 <= k < by.len() ==> key_in_reach(s, cols, row, (#[trigger] by[k]).0)
}

/// Whether the texts that a table has in them go together: no two kinds of one column go in a
/// circle with others.
#[verifier::opaque]
pub(in crate::spl) open spec fn goes_together(
    s: Searched,
    cols: Layout,
    sort: Sort,
    rows: Seq<Record>,
) -> bool {
    sort_keys_said(sort.keys@, sort.turned) matches Some(by) ==> forall|k: int|
        0 <= k < by.len() && looked(cols, (#[trigger] by[k]).0) ==> !circles(
            kinds_in(s, cols, rows, by[k].0),
        )
}

/// A `sort` by numbers and times is one of them.
pub(in crate::spl) proof fn lemma_told_keys_any(cols: Layout, of: Stage, sort: Sort)
    requires
        told_any_sort(cols, of, sort),
        told_keys(cols, sort.keys@),
    ensures
        told_sort(cols, of, sort),
{
    reveal(told_sort);
    reveal(told_any_sort);
}

/// One that is not has a field whose column is looked at as a whole.
pub(in crate::spl) proof fn lemma_some_looked(cols: Layout, of: Stage, sort: Sort)
    requires
        told_any_sort(cols, of, sort),
        !told_sort(cols, of, sort),
    ensures
        ({
            let by = sort_keys_said(sort.keys@, sort.turned)->0;
            look_fields(cols, by, by.len()).len() > 0
        }),
{
    reveal(told_sort);
    reveal(told_any_sort);
    let by = sort_keys_said(sort.keys@, sort.turned)->0;
    assert(!told_keys(cols, sort.keys@));
    let k = choose|k: int| 0 <= k < sort.keys@.len() && !told_key(cols, #[trigger] sort.keys@[k]);
    assert(sort.keys@[k] is Some);
    assert(by[k].0 == sort.keys@[k]->0.name@);
    assert(looked(cols, by[k].0));
    lemma_look_field(cols, by, by.len(), k);
}

/// What a stage is asked of is what its keys are.
proof fn lemma_sort_fits(
    whole: Whole,
    cols: Layout,
    of: Stage,
    sort: Sort,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Sort(sort),
        sort_keys_said(sort.keys@, sort.turned) is Some,
        reached(whole, cols, of, may),
    ensures
        keys_fit(whole, cols, sort_keys_said(sort.keys@, sort.turned)->0, may),
{
    let by = sort_keys_said(sort.keys@, sort.turned)->0;
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies all_in_reach(
        asks_of(g, whole),
        cols,
        by,
        f.rows,
    ) by {
        let s = asks_of(g, whole);
        assert(table_in_reach(s, cols, of, f.rows));
        assert(goes_together(s, cols, sort, f.rows));
        reveal(goes_together);
        assert forall|i: int, k: int|
            0 <= i < f.rows.len() && 0 <= k < by.len() implies key_in_reach(
            s,
            cols,
            #[trigger] f.rows[i],
            (#[trigger] by[k]).0,
        ) by {
            assert(in_reach(s, cols, of, f.rows[i]));
            reveal(sort_in_reach);
        }
    }
}

/// What a `sort` gives.
pub(in crate::spl) proof fn lemma_any_sort_command(
    s: Searched,
    of: Stage,
    first: bool,
    sort: Sort,
    before: Flow,
    after: Flow,
    all: Seq<Record>,
    n: nat,
)
    requires
        of.does == Does::Sort(sort),
        told_any_sort(before.cols, of, sort),
        sort_count(of, sort) == Some(n),
        after.cols == before.cols,
        after.rows == first_rows(all, n),
        sorts(s, before.cols, sort_keys_said(sort.keys@, sort.turned)->0, before.rows, all),
    ensures
        command(s, of, first, before, after),
{
    reveal(told_any_sort);
    assert(same_rows(after.cols, after.rows, first_rows(all, n)));
}

// ---- The stage
/// The first rows in that order, of one table that is allowed.
#[verifier::spinoff_prover]
proof fn lemma_texts_first_flow(
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    sort: Sort,
    keys: Seq<(Term, bool)>,
    n: nat,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Sort(sort),
        told_any_sort(cols_of(from), of, sort),
        sort_count(of, sort) == Some(n),
        n > 0,
        sorted_through(from, mid, sort_keys_said(sort.keys@, sort.turned)->0),
        mid.order matches Running::By(all) && all@ == keys,
        to == (Table { plan: to.plan, ..mid }),
        keeps(to.plan.formal(), mid.plan.formal(), n, Seq::empty(), MissingKey::Drop, keys),
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
    ensures
        cols_of(to) == cols_of(from),
        flows(me, to, given(me.whole(), of, first, may)),
{
    hide(kept_rows);
    hide(sorts);
    hide(keeps);
    hide(reached);
    hide(command);
    hide(sorted_through);
    hide(sort_keys_said);
    hide(sort_count);
    hide(keys_fit);
    let (whole, cols) = (me.whole(), cols_of(from));
    let by = sort_keys_said(sort.keys@, sort.turned)->0;
    assert(sort_keys_said(sort.keys@, sort.turned) is Some) by {
        reveal(told_any_sort);
    }
    let more = given(whole, of, first, may);
    lemma_sort_fits(whole, cols, of, sort, may);
    lemma_sorted_through(me, from, mid, may, by);
    let sorted = sorted_ones(whole, cols, by, may);
    let values = kept_at(super::mixed_order::start(cols, by, by.len()));
    assert forall|g: Ground, f: Flow| #[trigger] sorted(g, f) && f.cols == cols implies more(
        g,
        Flow { rows: upto(f.rows, n), cols },
    ) by {
        let before = choose|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && sorts(
                asks_of(g, whole),
                cols,
                by,
                before.rows,
                f.rows,
            );
        let after = Flow { rows: upto(f.rows, n), cols };
        assert(upto(f.rows, n) =~= first_rows(f.rows, n));
        lemma_any_sort_command(asks_of(g, whole), of, first, sort, before, after, f.rows, n);
    }
    reveal(kept_rows);
    lemma_first_told(
        names(me),
        whole,
        cols,
        mid.plan.formal(),
        to.plan.formal(),
        n,
        MissingKey::Drop,
        mid.order,
        values,
        sorted,
        more,
    );
    reveal(flows);
}

/// `sort`: the first rows in that order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_texts_first(
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    sort: Sort,
    keys: Seq<(Term, bool)>,
    n: nat,
)
    requires
        of.does == Does::Sort(sort),
        told_any_sort(cols_of(from), of, sort),
        sort_count(of, sort) == Some(n),
        n > 0,
        sorted_through(from, mid, sort_keys_said(sort.keys@, sort.turned)->0),
        mid.order matches Running::By(all) && all@ == keys,
        to == (Table { plan: to.plan, ..mid }),
        keeps(to.plan.formal(), mid.plan.formal(), n, Seq::empty(), MissingKey::Drop, keys),
    ensures
        stage_said(me, from, me, to, of, first),
{
    hide(keeps);
    hide(reached);
    hide(given);
    hide(sort_count);
    lemma_goes_on_itself(me);
    assert(cols_of(mid) == cols_of(from));
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(me.whole(), cols_of(from), of, may) implies flows(
        me,
        to,
        given(me.whole(), of, first, may),
    ) by {
        lemma_texts_first_flow(me, from, mid, to, of, first, sort, keys, n, may);
    }
}

} // verus!
