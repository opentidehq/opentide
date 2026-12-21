//! The documented merge as a model, and the one-pass plan proved equal to
//! it (#2626).
//!
//! A table is modelled as its entries, a string key and a value each (a
//! TOML table's), and `m` as the merge of two values of one key. The
//! documented merge is pairwise: `merge_one` merges one entry onto a table
//! (a key it has keeps its place and merges its value, a new key is added
//! after the others), `fold_flat` folds the layers' entries onto a base,
//! and `fold_values` folds a key's values from the first. Proved:
//!
//! - `lemma_plan_is_the_fold`: for any groups meeting `group_keys`'
//!   contract (`plan_ok`; `lemma_group_keys_plan` derives it from that
//!   contract), the table of the groups in order, each with its key and
//!   its values merged (`plan_table`), is the pairwise fold;
//! - `lemma_run_is_the_fold`: a key's values folded pairwise are the run of
//!   tables after the last value that is not one, folded from its first
//!   (`run_start`'s run), or the last value when it is not a table;
//! - `lemma_tables_fold`: tables folded pairwise are the first's entries
//!   with all the others' merged onto it in one flat fold: the base and
//!   entries the plan takes;
//! - `lemma_chain_is_the_values`: following `chain_groups`' `next` from
//!   the entry that opens a group visits that group's entries in order, so
//!   the values `merge_entries` gathers for a key are the plan's;
//! - `lemma_replace_is_the_last`: when a value replaces the one before it,
//!   a key's values merge to the last: `sharing.toml`'s merge (`merge_named`,
//!   through `merge::Plan`: blocks by name, a block's keys), a later layer's
//!   key replacing the earlier one in its place.
//!
//! Not proved here: that `merge_entries`, `merge_values` and `merge_layers`
//! (plain code: they read `Node` and drive `Builder`) do what the plan says,
//! grafting each group's key and merging its values by recursion, nor that
//! `Node` is the model (`Entry`'s key and value; `entries` in order). The
//! randomized test `the_one_pass_merge_is_the_pairwise_merge_folded_left`
//! holds the whole against the pairwise merge.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{SKIP, joins_first, name_at, next_ok, none_before, own_group, placed};

verus! {

// TOML table's); `m` merges two values of one key.
/// The first entry of `x` whose key is `k`, `-1` when none is.
pub(crate) open spec fn index_of<V>(x: Seq<(Seq<u8>, V)>, k: Seq<u8>) -> int
    decreases x.len(),
{
    if x.len() == 0 {
        -1
    } else {
        let i = index_of(x.drop_last(), k);
        if i >= 0 {
            i
        } else if x.last().0 == k {
            x.len() - 1
        } else {
            -1
        }
    }
}

/// The documented merge of one entry onto a table, pairwise: a key the table
/// has (its first entry with it) keeps its place and merges its value with
/// the entry's (`m`); a new key is added after the others.
pub(crate) open spec fn merge_one<V>(
    x: Seq<(Seq<u8>, V)>,
    e: (Seq<u8>, V),
    m: spec_fn(V, V) -> V,
) -> Seq<(Seq<u8>, V)> {
    let p = index_of(x, e.0);
    if p >= 0 {
        x.update(p, (e.0, m(x[p].1, e.1)))
    } else {
        x.push(e)
    }
}

/// The entries `es` merged onto `base` one by one, pairwise: the layers
/// after the base, folded left.
pub(crate) open spec fn fold_flat<V>(
    base: Seq<(Seq<u8>, V)>,
    es: Seq<(Seq<u8>, V)>,
    m: spec_fn(V, V) -> V,
) -> Seq<(Seq<u8>, V)>
    decreases es.len(),
{
    if es.len() == 0 {
        base
    } else {
        merge_one(fold_flat(base, es.drop_last(), m), es.last(), m)
    }
}

/// The values of one key merged pairwise, folded left from the first.
pub(crate) open spec fn fold_values<V>(vs: Seq<V>, m: spec_fn(V, V) -> V) -> V
    decreases vs.len(),
{
    if vs.len() <= 1 {
        vs[0]
    } else {
        m(fold_values(vs.drop_last(), m), vs.last())
    }
}

/// The values of the first `n` entries of `all` in group `g`, in order.
pub(crate) open spec fn vals<V>(
    all: Seq<(Seq<u8>, V)>,
    group_of: Seq<usize>,
    g: int,
    n: nat,
) -> Seq<V>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let rest = vals(all, group_of, g, (n - 1) as nat);
        if group_of[n - 1] == g {
            rest.push(all[n - 1].1)
        } else {
            rest
        }
    }
}

/// The one-pass plan's table: for each of the first `c` groups, in order,
/// the key of the entry that opens it and its values (of the first `n`
/// entries) merged.
pub(crate) open spec fn plan_table<V>(
    all: Seq<(Seq<u8>, V)>,
    group_of: Seq<usize>,
    lead: Seq<usize>,
    c: int,
    n: nat,
    m: spec_fn(V, V) -> V,
) -> Seq<(Seq<u8>, V)> {
    Seq::new(c as nat, |g: int| (all[lead[g] as int].0, fold_values(vals(all, group_of, g, n), m)))
}

/// What `group_keys` proves of its groups, for entries whose keys are all
/// strings: the first `base_len` the base's, each its own group; every
/// other entry in the first group with its key.
pub(crate) open spec fn plan_ok<V>(
    all: Seq<(Seq<u8>, V)>,
    base_len: int,
    group_of: Seq<usize>,
    lead: Seq<usize>,
    count: int,
) -> bool {
    &&& group_of.len() == all.len()
    &&& lead.len() == all.len()
    &&& 0 <= base_len <= all.len()
    &&& 0 <= count <= all.len()
    &&& forall|g: int| 0 <= g < count ==> #[trigger] lead[g] < all.len()
    &&& forall|g: int, h: int| 0 <= g < h < count ==> #[trigger] lead[g] < #[trigger] lead[h]
    &&& forall|g: int| 0 <= g < count ==> group_of[#[trigger] lead[g] as int] == g
    &&& forall|j: int|
        0 <= j < all.len() ==> #[trigger] group_of[j] < count && lead[group_of[j] as int] <= j
    &&& forall|j: int| 0 <= j < base_len ==> #[trigger] group_of[j] == j && lead[j] == j
    &&& forall|j: int|
        base_len <= j < all.len() ==> all[lead[#[trigger] group_of[j] as int] as int].0 == all[j].0
            && forall|g: int| 0 <= g < group_of[j] ==> all[#[trigger] lead[g] as int].0 != all[j].0
}

/// `index_of` finds the first entry with the key.
proof fn lemma_index_first<V>(x: Seq<(Seq<u8>, V)>, k: Seq<u8>, p: int)
    requires
        0 <= p < x.len(),
        x[p].0 == k,
        forall|q: int| 0 <= q < p ==> (#[trigger] x[q]).0 != k,
    ensures
        index_of(x, k) == p,
    decreases x.len(),
{
    if p < x.len() - 1 {
        assert forall|q: int| 0 <= q < p implies (#[trigger] x.drop_last()[q]).0 != k by {
            assert(x.drop_last()[q] == x[q]);
        }
        lemma_index_first(x.drop_last(), k, p);
    } else {
        assert forall|q: int| 0 <= q < x.drop_last().len() implies (#[trigger] x.drop_last()[q]).0
            != k by {
            assert(x.drop_last()[q] == x[q]);
        }
        lemma_index_none(x.drop_last(), k);
    }
}

/// `index_of` of a key no entry has is `-1`.
proof fn lemma_index_none<V>(x: Seq<(Seq<u8>, V)>, k: Seq<u8>)
    requires
        forall|q: int| 0 <= q < x.len() ==> (#[trigger] x[q]).0 != k,
    ensures
        index_of(x, k) == -1,
    decreases x.len(),
{
    if x.len() > 0 {
        assert forall|q: int| 0 <= q < x.drop_last().len() implies (#[trigger] x.drop_last()[q]).0
            != k by {
            assert(x.drop_last()[q] == x[q]);
        }
        lemma_index_none(x.drop_last(), k);
    }
}

/// A group none of the first `n` entries is in has no values yet.
proof fn lemma_vals_none<V>(all: Seq<(Seq<u8>, V)>, group_of: Seq<usize>, g: int, n: nat)
    requires
        n <= group_of.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] group_of[i] != g,
    ensures
        vals(all, group_of, g, n) == Seq::<V>::empty(),
    decreases n,
{
    if n > 0 {
        lemma_vals_none(all, group_of, g, (n - 1) as nat);
    }
}

/// A group one of the first `n` entries is in has a value.
proof fn lemma_vals_some<V>(all: Seq<(Seq<u8>, V)>, group_of: Seq<usize>, g: int, n: nat, i: int)
    requires
        0 <= i < n <= group_of.len(),
        group_of[i] == g,
    ensures
        vals(all, group_of, g, n).len() >= 1,
    decreases n,
{
    if i < n - 1 {
        lemma_vals_some(all, group_of, g, (n - 1) as nat, i);
    }
}

/// In the base, where each entry is its own group, a group's values are its
/// entry's.
proof fn lemma_vals_base<V>(all: Seq<(Seq<u8>, V)>, group_of: Seq<usize>, g: int, n: nat)
    requires
        n <= group_of.len(),
        n <= all.len(),
        0 <= g,
        forall|j: int| 0 <= j < n ==> #[trigger] group_of[j] == j,
    ensures
        g < n ==> vals(all, group_of, g, n) == seq![all[g].1],
        g >= n ==> vals(all, group_of, g, n) == Seq::<V>::empty(),
    decreases n,
{
    if n > 0 {
        lemma_vals_base(all, group_of, g, (n - 1) as nat);
        assert(group_of[n - 1] == n - 1);
        if g == n - 1 {
            assert(vals(all, group_of, g, (n - 1) as nat) == Seq::<V>::empty());
            assert(Seq::<V>::empty().push(all[g].1) =~= seq![all[g].1]);
        }
    }
}

/// One more value of a key merges onto what its values merged to.
proof fn lemma_fold_values_push<V>(s: Seq<V>, v: V, m: spec_fn(V, V) -> V)
    ensures
        s.len() >= 1 ==> fold_values(s.push(v), m) == m(fold_values(s, m), v),
        s.len() == 0 ==> fold_values(s.push(v), m) == v,
{
    assert(s.push(v).drop_last() =~= s);
    if s.len() == 0 {
        assert(s.push(v)[0] == v);
    }
}

/// The plan's table of the groups opened by the first `n` entries (`c`
/// of them) is the pairwise fold of those entries after the base onto it.
#[verifier::rlimit(60)]
proof fn lemma_plan_prefix<V>(
    all: Seq<(Seq<u8>, V)>,
    base_len: int,
    group_of: Seq<usize>,
    lead: Seq<usize>,
    count: int,
    m: spec_fn(V, V) -> V,
    n: nat,
    c: int,
)
    requires
        plan_ok(all, base_len, group_of, lead, count),
        base_len <= n <= all.len(),
        0 <= c <= count,
        forall|g: int| 0 <= g < c ==> #[trigger] lead[g] < n,
        forall|g: int| c <= g < count ==> #[trigger] lead[g] >= n,
    ensures
        plan_table(all, group_of, lead, c, n, m) == fold_flat(
            all.take(base_len),
            all.subrange(base_len, n as int),
            m,
        ),
    decreases n,
{
    let base = all.take(base_len);
    if n == base_len {
        // The base: each entry its own group, so `c` is its length.
        if c < base_len {
            assert(group_of[c] == c && lead[c] == c);
            assert(lead[c] >= n);
        }
        if c > base_len {
            assert(lead[base_len] < n);
            if base_len > 0 {
                assert(lead[base_len - 1] == base_len - 1);
                assert(lead[base_len - 1] < lead[base_len]);
            }
        }
        assert(c == base_len);
        assert(all.subrange(base_len, n as int) =~= Seq::<(Seq<u8>, V)>::empty());
        assert forall|g: int| 0 <= g < c implies #[trigger] plan_table(
            all,
            group_of,
            lead,
            c,
            n,
            m,
        )[g] == base[g] by {
            assert(group_of[g] == g && lead[g] == g);
            assert forall|j: int| 0 <= j < n implies #[trigger] group_of[j] == j by {}
            lemma_vals_base(all, group_of, g, n);
            assert(fold_values(seq![all[g].1], m) == all[g].1);
        }
        assert(plan_table(all, group_of, lead, c, n, m) =~= base);
    } else {
        let j = n - 1;
        let h = group_of[j] as int;
        let e = all[j];
        assert(base_len <= j);
        assert(h < count && lead[h] <= j);
        assert(h < c) by {
            if h >= c {
                assert(lead[h] >= n);
            }
        }
        let es = all.subrange(base_len, n as int);
        assert(es.drop_last() =~= all.subrange(base_len, j));
        assert(es.last() == e);
        let new_group = lead[h] == j;
        let c2 = if new_group {
            c - 1
        } else {
            c
        };
        if new_group {
            // the group `j` opens is the last of the `c`
            assert(h == c - 1) by {
                if h < c - 1 {
                    assert(lead[h] < lead[c - 1]);
                    assert(lead[c - 1] < n);
                }
            }
        } else {
            // no group is opened by `j`
            assert forall|g: int| 0 <= g < c implies #[trigger] lead[g] < j by {
                assert(lead[g] < n);
                if lead[g] == j {
                    assert(group_of[lead[g] as int] == g);
                }
            }
        }
        assert forall|g: int| 0 <= g < c2 implies #[trigger] lead[g] < j by {
            if new_group {
                assert(lead[g] < lead[h]);
            }
        }
        assert forall|g: int| c2 <= g < count implies #[trigger] lead[g] >= j by {
            if g >= c {
                assert(lead[g] >= n);
            }
        }
        lemma_plan_prefix(all, base_len, group_of, lead, count, m, (n - 1) as nat, c2);
        let x = plan_table(all, group_of, lead, c2, (n - 1) as nat, m);
        let y = plan_table(all, group_of, lead, c, n, m);
        assert(fold_flat(base, es, m) == merge_one(x, e, m));
        // A group other than `h` has the same values among the first `n`.
        assert forall|g: int| 0 <= g < c && g != h implies vals(all, group_of, g, n) == vals(
            all,
            group_of,
            g,
            (n - 1) as nat,
        ) by {}
        assert(vals(all, group_of, h, n) == vals(all, group_of, h, (n - 1) as nat).push(e.1));
        if new_group {
            assert forall|q: int| 0 <= q < x.len() implies (#[trigger] x[q]).0 != e.0 by {
                assert(all[lead[q] as int].0 != all[j].0);
            }
            lemma_index_none(x, e.0);
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] group_of[i] != h by {
                if group_of[i] == h {
                    assert(lead[h] <= i);
                }
            }
            lemma_vals_none(all, group_of, h, (n - 1) as nat);
            lemma_fold_values_push(vals(all, group_of, h, (n - 1) as nat), e.1, m);
            assert(y =~= x.push(e));
        } else {
            assert(x[h].0 == e.0);
            assert forall|q: int| 0 <= q < h implies (#[trigger] x[q]).0 != e.0 by {
                assert(all[lead[q] as int].0 != all[j].0);
            }
            lemma_index_first(x, e.0, h);
            assert(group_of[lead[h] as int] == h);
            lemma_vals_some(all, group_of, h, (n - 1) as nat, lead[h] as int);
            lemma_fold_values_push(vals(all, group_of, h, (n - 1) as nat), e.1, m);
            assert(y =~= x.update(h, (e.0, m(x[h].1, e.1))));
        }
    }
}

/// The one-pass merge of a table's entries is the documented pairwise merge
/// folded left (#2626): for any groups that meet `group_keys`' contract
/// (`plan_ok`) over the entries of the base and of the layers after it, the
/// table of the groups in order, each with its key and its values merged,
/// is the layers' entries merged onto the base one by one. `m`, the merge
/// of two values, is any.
pub(crate) proof fn lemma_plan_is_the_fold<V>(
    all: Seq<(Seq<u8>, V)>,
    base_len: int,
    group_of: Seq<usize>,
    lead: Seq<usize>,
    count: int,
    m: spec_fn(V, V) -> V,
)
    requires
        plan_ok(all, base_len, group_of, lead, count),
    ensures
        plan_table(all, group_of, lead, count, all.len(), m) == fold_flat(
            all.take(base_len),
            all.skip(base_len),
            m,
        ),
{
    assert(all.subrange(base_len, all.len() as int) =~= all.skip(base_len));
    lemma_plan_prefix(all, base_len, group_of, lead, count, m, all.len(), count);
}

/// `group_keys`' contract, for entries whose keys are all strings, is the
/// plan the fold lemma takes.
pub(crate) proof fn lemma_group_keys_plan<V>(
    names: Seq<Option<&[u8]>>,
    all: Seq<(Seq<u8>, V)>,
    base_len: usize,
    group_of: Seq<usize>,
    lead: Seq<usize>,
    count: usize,
)
    requires
        names.len() == all.len(),
        forall|j: int| 0 <= j < all.len() ==> #[trigger] name_at(names, j) == Some(all[j].0),
        group_of.len() == names.len(),
        lead.len() == names.len(),
        count <= names.len(),
        base_len <= names.len(),
        forall|g: int| 0 <= g < count ==> #[trigger] lead[g] < names.len(),
        forall|g: int, h: int| 0 <= g < h < count ==> #[trigger] lead[g] < #[trigger] lead[h],
        forall|g: int| 0 <= g < count ==> group_of[#[trigger] lead[g] as int] == g,
        forall|j: int| 0 <= j < names.len() ==> #[trigger] placed(group_of, lead, count as int, j),
        forall|j: int|
            0 <= j < names.len() && j < base_len ==> #[trigger] own_group(group_of, lead, j),
        forall|j: int|
            base_len <= j < names.len() && name_at(names, j) is Some ==> #[trigger] joins_first(
                names,
                group_of,
                lead,
                count as int,
                j,
            ),
    ensures
        plan_ok(all, base_len as int, group_of, lead, count as int),
{
    assert forall|j: int| 0 <= j < base_len implies #[trigger] group_of[j] == j && lead[j] == j by {
        assert(own_group(group_of, lead, j));
    }
    assert forall|j: int| 0 <= j < all.len() implies #[trigger] group_of[j] < count
        && lead[group_of[j] as int] <= j by {
        assert(placed(group_of, lead, count as int, j));
        if j >= base_len {
            assert(joins_first(names, group_of, lead, count as int, j));
        }
    }
    assert forall|j: int|
        base_len <= j < all.len() implies all[lead[#[trigger] group_of[j] as int] as int].0
        == all[j].0 && forall|g: int|
        0 <= g < group_of[j] ==> all[#[trigger] lead[g] as int].0 != all[j].0 by {
        assert(joins_first(names, group_of, lead, count as int, j));
        let l = lead[group_of[j] as int] as int;
        assert(name_at(names, l) == Some(all[l].0));
        assert forall|g: int| 0 <= g < group_of[j] implies all[#[trigger] lead[g] as int].0
            != all[j].0 by {
            assert(none_before(names, lead, group_of[j] as int, j));
            assert(name_at(names, lead[g] as int) == Some(all[lead[g] as int].0));
        }
    }
}

/// `m` replaces a value with any that is not a table, and a table with
/// anything after a value that is not one: what the merge of two values of
/// a key does, a table merging into a table only.
pub(crate) open spec fn replaces<V>(m: spec_fn(V, V) -> V, is_table: spec_fn(V) -> bool) -> bool {
    forall|a: V, b: V| !(is_table(a) && is_table(b)) ==> #[trigger] m(a, b) == b
}

/// The values of a key merged pairwise are, when the last is not a table,
/// the last; else the run of tables after the last value that is not one,
/// merged from its first (`run_start`'s run): what `merge_values` merges.
pub(crate) proof fn lemma_run_is_the_fold<V>(
    vs: Seq<V>,
    s: int,
    m: spec_fn(V, V) -> V,
    is_table: spec_fn(V) -> bool,
)
    requires
        replaces(m, is_table),
        0 <= s < vs.len(),
        forall|i: int| s <= i < vs.len() ==> #[trigger] is_table(vs[i]),
        s == 0 || !is_table(vs[s - 1]),
    ensures
        fold_values(vs, m) == fold_values(vs.skip(s), m),
    decreases vs.len(),
{
    if vs.len() - 1 == s {
        if s > 0 {
            lemma_last_not_table(vs.drop_last(), m, is_table);
            assert(fold_values(vs, m) == m(fold_values(vs.drop_last(), m), vs.last()));
        }
        assert(vs.skip(s) =~= seq![vs[s]]);
    } else {
        lemma_run_is_the_fold(vs.drop_last(), s, m, is_table);
        assert(vs.skip(s).drop_last() =~= vs.drop_last().skip(s));
        assert(vs.skip(s).last() == vs.last());
    }
}

/// Values whose last is not a table merge pairwise to that last value.
pub(crate) proof fn lemma_last_not_table<V>(
    vs: Seq<V>,
    m: spec_fn(V, V) -> V,
    is_table: spec_fn(V) -> bool,
)
    requires
        replaces(m, is_table),
        vs.len() > 0,
        !is_table(vs.last()),
    ensures
        fold_values(vs, m) == vs.last(),
{
    if vs.len() > 1 {
        assert(m(fold_values(vs.drop_last(), m), vs.last()) == vs.last());
    }
}

/// Merging `x` then `y` onto `base` is merging `x + y`.
pub(crate) proof fn lemma_fold_flat_concat<V>(
    base: Seq<(Seq<u8>, V)>,
    x: Seq<(Seq<u8>, V)>,
    y: Seq<(Seq<u8>, V)>,
    m: spec_fn(V, V) -> V,
)
    ensures
        fold_flat(fold_flat(base, x, m), y, m) == fold_flat(base, x + y, m),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        lemma_fold_flat_concat(base, x, y.drop_last(), m);
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
    }
}

/// The entries of the tables `ts`, one after another.
pub(crate) open spec fn all_entries<V>(ts: Seq<V>, ent: spec_fn(V) -> Seq<(Seq<u8>, V)>) -> Seq<
    (Seq<u8>, V),
>
    decreases ts.len(),
{
    if ts.len() == 0 {
        Seq::empty()
    } else {
        all_entries(ts.drop_last(), ent) + ent(ts.last())
    }
}

/// A table merging into a table is its entries merged onto the other's,
/// pairwise (`mk` makes a table of entries, `ent` reads them back).
pub(crate) open spec fn merges_tables<V>(
    m: spec_fn(V, V) -> V,
    is_table: spec_fn(V) -> bool,
    ent: spec_fn(V) -> Seq<(Seq<u8>, V)>,
    mk: spec_fn(Seq<(Seq<u8>, V)>) -> V,
) -> bool {
    &&& forall|a: V, b: V|
        is_table(a) && is_table(b) ==> #[trigger] m(a, b) == mk(fold_flat(ent(a), ent(b), m))
    &&& forall|x: Seq<(Seq<u8>, V)>| #![trigger mk(x)] ent(mk(x)) == x && is_table(mk(x))
}

/// Tables merged pairwise, from the first, are the first's table with the
/// others' entries merged onto it one by one, in one pass: the base and the
/// entries `lemma_plan_is_the_fold` takes.
pub(crate) proof fn lemma_tables_fold<V>(
    ts: Seq<V>,
    m: spec_fn(V, V) -> V,
    is_table: spec_fn(V) -> bool,
    ent: spec_fn(V) -> Seq<(Seq<u8>, V)>,
    mk: spec_fn(Seq<(Seq<u8>, V)>) -> V,
)
    requires
        merges_tables(m, is_table, ent, mk),
        ts.len() >= 2,
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] is_table(ts[i]),
    ensures
        fold_values(ts, m) == mk(fold_flat(ent(ts[0]), all_entries(ts.skip(1), ent), m)),
    decreases ts.len(),
{
    let last = ts.last();
    if ts.len() == 2 {
        assert(ts.drop_last() =~= seq![ts[0]]);
        assert(ts.skip(1) =~= seq![last]);
        assert(seq![last].drop_last() =~= Seq::<V>::empty());
        assert(all_entries(Seq::<V>::empty(), ent) == Seq::<(Seq<u8>, V)>::empty());
        assert(all_entries(seq![last], ent) == all_entries(Seq::<V>::empty(), ent) + ent(last));
        assert(all_entries(seq![last], ent) =~= ent(last));
        assert(fold_values(seq![ts[0]], m) == ts[0]);
    } else {
        lemma_tables_fold(ts.drop_last(), m, is_table, ent, mk);
        let before = fold_flat(ent(ts[0]), all_entries(ts.drop_last().skip(1), ent), m);
        assert(is_table(mk(before)));
        lemma_fold_flat_concat(ent(ts[0]), all_entries(ts.drop_last().skip(1), ent), ent(last), m);
        assert(ts.skip(1).drop_last() =~= ts.drop_last().skip(1));
        assert(ts.skip(1).last() == last);
    }
}

/// The entries of group `g` among `[j, n)`, in order.
pub(crate) open spec fn members_in(group_of: Seq<usize>, g: int, j: int, n: int) -> Seq<int>
    decreases n - j,
{
    if j >= n {
        Seq::empty()
    } else {
        let rest = members_in(group_of, g, j + 1, n);
        if group_of[j] == g {
            seq![j] + rest
        } else {
            rest
        }
    }
}

/// The entries the chain from `j` visits: `j`, then `next[j]`'s chain,
/// until [`SKIP`] (or a link that does not go forward, which `chain_groups`
/// proves none is).
pub(crate) open spec fn chain_from(next: Seq<usize>, j: int) -> Seq<int>
    decreases next.len() - j,
{
    if j < 0 || j >= next.len() {
        Seq::empty()
    } else if next[j] == SKIP || next[j] <= j || next[j] >= next.len() {
        seq![j]
    } else {
        seq![j] + chain_from(next, next[j] as int)
    }
}

/// The values of the entries `idx` names, in order.
pub(crate) open spec fn values_at<V>(all: Seq<(Seq<u8>, V)>, idx: Seq<int>) -> Seq<V> {
    Seq::new(idx.len(), |k: int| all[idx[k]].1)
}

/// No entry of `g` among `[a, b)`: the members from `a` are those from `b`.
proof fn lemma_members_skip(group_of: Seq<usize>, g: int, a: int, b: int, n: int)
    requires
        a <= b <= n,
        forall|k: int| a <= k < b ==> #[trigger] group_of[k] != g,
    ensures
        members_in(group_of, g, a, n) == members_in(group_of, g, b, n),
    decreases b - a,
{
    if a < b {
        lemma_members_skip(group_of, g, a + 1, b, n);
    }
}

/// One entry more at the end adds it, when it is in `g`.
proof fn lemma_members_push(group_of: Seq<usize>, g: int, j: int, n: int)
    requires
        j <= n,
    ensures
        members_in(group_of, g, j, n + 1) == members_in(group_of, g, j, n) + if group_of[n] == g {
            seq![n]
        } else {
            Seq::<int>::empty()
        },
    decreases n - j,
{
    if j < n {
        lemma_members_push(group_of, g, j + 1, n);
        if group_of[j] == g {
            assert(seq![j] + (members_in(group_of, g, j + 1, n) + if group_of[n] == g {
                seq![n]
            } else {
                Seq::<int>::empty()
            }) =~= (seq![j] + members_in(group_of, g, j + 1, n)) + if group_of[n] == g {
                seq![n]
            } else {
                Seq::<int>::empty()
            });
        }
    } else {
        assert(members_in(group_of, g, n + 1, n + 1) == Seq::<int>::empty());
        assert(members_in(group_of, g, n, n) == Seq::<int>::empty());
        if group_of[n] == g {
            assert(seq![n] + Seq::<int>::empty() =~= Seq::<int>::empty() + seq![n]);
        } else {
            assert(Seq::<int>::empty() + Seq::<int>::empty() =~= Seq::<int>::empty());
        }
    }
}

/// `vals` are the values of the group's members, in order.
proof fn lemma_vals_members<V>(all: Seq<(Seq<u8>, V)>, group_of: Seq<usize>, g: int, n: nat)
    requires
        n <= group_of.len(),
    ensures
        vals(all, group_of, g, n) == values_at(all, members_in(group_of, g, 0, n as int)),
    decreases n,
{
    if n == 0 {
        assert(values_at(all, Seq::<int>::empty()) =~= Seq::<V>::empty());
    } else {
        let p = (n - 1) as nat;
        lemma_vals_members(all, group_of, g, p);
        lemma_members_push(group_of, g, 0, p as int);
        let before = members_in(group_of, g, 0, p as int);
        if group_of[p as int] == g {
            assert(values_at(all, before + seq![p as int]) =~= values_at(all, before).push(
                all[p as int].1,
            ));
        } else {
            assert(before + Seq::<int>::empty() =~= before);
        }
    }
}

/// On chains `chain_groups` proved (`next_ok`), the chain from an entry of
/// `g` is the members of `g` from it on.
proof fn lemma_chain_members(group_of: Seq<usize>, next: Seq<usize>, j: int)
    requires
        next.len() == group_of.len(),
        0 <= j < group_of.len(),
        group_of[j] != SKIP,
        forall|k: int| 0 <= k < group_of.len() ==> #[trigger] next_ok(group_of, next, k),
    ensures
        chain_from(next, j) == members_in(group_of, group_of[j] as int, j, group_of.len() as int),
    decreases group_of.len() - j,
{
    let g = group_of[j] as int;
    let n = group_of.len() as int;
    assert(next_ok(group_of, next, j));
    if next[j] == SKIP {
        lemma_members_skip(group_of, g, j + 1, n, n);
        assert(members_in(group_of, g, n, n) == Seq::<int>::empty());
        assert(seq![j] + Seq::<int>::empty() =~= seq![j]);
    } else {
        let k = next[j] as int;
        lemma_members_skip(group_of, g, j + 1, k, n);
        lemma_chain_members(group_of, next, k);
    }
}

/// Following `next` from the entry that opens group `g` visits the entries
/// of `g` in order: the values the merge gathers for a key are `vals`, the
/// values the fold lemma merges.
pub(crate) proof fn lemma_chain_is_the_values<V>(
    all: Seq<(Seq<u8>, V)>,
    group_of: Seq<usize>,
    lead: Seq<usize>,
    next: Seq<usize>,
    count: int,
    g: int,
)
    requires
        group_of.len() == all.len(),
        next.len() == all.len(),
        0 <= g < count,
        g < SKIP,
        lead[g] < all.len(),
        group_of[lead[g] as int] == g,
        forall|j: int| 0 <= j < all.len() ==> #[trigger] placed(group_of, lead, count, j),
        forall|k: int| 0 <= k < group_of.len() ==> #[trigger] next_ok(group_of, next, k),
    ensures
        values_at(all, chain_from(next, lead[g] as int)) == vals(all, group_of, g, all.len()),
{
    let n = all.len() as int;
    let l = lead[g] as int;
    assert(g != SKIP);
    lemma_chain_members(group_of, next, l);
    assert forall|k: int| 0 <= k < l implies #[trigger] group_of[k] != g by {
        assert(placed(group_of, lead, count, k));
    }
    lemma_members_skip(group_of, g, 0, l, n);
    lemma_vals_members(all, group_of, g, all.len());
}

/// When a value replaces the one before it (`sharing.toml`'s blocks: a
/// later layer's key wins), a key's values merge to the last of them.
pub(crate) proof fn lemma_replace_is_the_last<V>(vs: Seq<V>, m: spec_fn(V, V) -> V)
    requires
        vs.len() >= 1,
        forall|a: V, b: V| #[trigger] m(a, b) == b,
    ensures
        fold_values(vs, m) == vs.last(),
{
    if vs.len() > 1 {
        assert(m(fold_values(vs.drop_last(), m), vs.last()) == vs.last());
    }
}

} // verus!
