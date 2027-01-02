//! What `Making::group` is proved from: whose each draft of the aggregates is ([`drafts`]), that the
//! drafts fit together under one node, and that the node with the two maps after it is what `group`
//! makes of a table ([`lemma_grouped`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Does, Gives, Group, Set, Stage};
use opentide_s1ql::reading::Part;
use opentide_semantics::env::{Scope, Table as Tuples, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_left, lemma_listed, lemma_over};
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, holds as has_name, over, own, value_at};
use vstd::prelude::*;

use super::super::meaning as core_meaning;
use super::flows::{
    Hunting, Knows, Ordering, after_knows, carries, commands, flow_of, found_at, hunted, is_ours,
    is_plain, made_at, makes, may_be_put, neat, nth_name, plain, rank_of, read_name, starts,
};
use super::group_told::{
    agg_read, aggs_named, aggs_say, all_groups, all_set, always_gives, becomes, drafted,
    fit_together, gave, group_holds, group_read, grouped_at, grouped_so, has_group, has_named,
    has_set, is_kept, keys_read, lemma_group_parts, node_gave, own_column, parts_of, past_most,
    read_off, read_rows, rows_of, same_keys, says_agg, says_written, sets_values,
};
use super::meaning::groups::{
    allowed, computed_at, copied_at, covered, every_group, gives, group_rank, group_ways, grouped,
    has_keys, inner_row, is_column, is_key, is_partial, is_set_after, key_value, meets, members,
    of_engine, of_group, one_of_each, outer_row, reads_row, rows_of_groups, shown_key, times_at,
    together, unsaid,
};
use super::meaning::rows::{set_names, unusable, widened};
use super::meaning::{Flow, Hunted, Row, a_table, is_box, on, seen};
use super::order_told::{lemma_map_node, values_set};
use super::rows_told::{lemma_kept_alike, lemma_nth, lemma_record_value, reads_same};
use crate::form::{Aggregate, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{dressed, each_pair, lemma_dressed_plan, says_plan, says_term};
use crate::told::groups::are_rows;
use crate::told::plans::{Names, ground};
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{gives as term_gives, worth};

verus! {

// ---- Whose each draft is
/// Where the part of each of `n` aggregates starts in a list of this length.
pub open spec fn cuts(c: Seq<int>, n: nat, len: nat) -> bool {
    &&& c.len() == n + 1
    &&& c[0] == 0
    &&& c[n as int] == len
    &&& forall|a: int, b: int| 0 <= a <= b <= n ==> #[trigger] c[a] <= #[trigger] c[b]
}

/// Which part of the columns, of the drafts and of the map after the node is each aggregate's.
pub ghost struct Drafts {
    pub vat: Seq<int>,
    pub aat: Seq<int>,
    pub terms_of: Seq<Option<Term>>,
    /// The aggregate of each column of the map.
    pub whose: Seq<int>,
    /// The column of the map of each aggregate that has one.
    pub spot: Seq<int>,
}

/// Whether the parts of the aggregate at `a` are [`drafted`].
pub open spec fn draft_at(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    d: Drafts,
    a: int,
) -> bool {
    drafted(
        names,
        of,
        terms,
        k,
        group.aggs@[a],
        a as nat,
        values.subrange(d.vat[a], d.vat[a + 1]),
        aggs.subrange(d.aat[a], d.aat[a + 1]),
        d.terms_of[a],
    )
}

/// Whether the first `n` aggregates of a `group` have been drafted, each part as `d` says.
pub open spec fn drafts(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    n: nat,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
) -> bool {
    &&& n <= group.aggs@.len()
    &&& cuts(d.vat, n, values.len())
    &&& cuts(d.aat, n, aggs.len())
    &&& d.terms_of.len() == n
    &&& d.spot.len() == n
    &&& forall|a: int|
        0 <= a < n ==> #[trigger] draft_at(names, of, terms, k, group, values, aggs, d, a)
    &&& d.whose.len() == made.len()
    &&& forall|m: int|
        0 <= m < made.len() ==> {
            let a = #[trigger] d.whose[m];
            &&& 0 <= a < n
            &&& d.terms_of[a] == Some(made[m].1)
            &&& made[m].0@ == group.aggs@[a].column@
        }
    &&& forall|m: int, l: int|
        0 <= m < l < made.len() ==> #[trigger] d.whose[m] < #[trigger] d.whose[l]
    &&& forall|a: int|
        0 <= a < n && (#[trigger] d.terms_of[a]) is Some ==> 0 <= d.spot[a] < made.len()
            && d.whose[d.spot[a]] == a
}

/// Before the first aggregate.
pub proof fn lemma_no_drafts(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
) -> (d: Drafts)
    ensures
        drafts(names, of, terms, k, group, 0, Seq::empty(), Seq::empty(), Seq::empty(), d),
{
    Drafts {
        vat: seq![0int],
        aat: seq![0int],
        terms_of: Seq::empty(),
        whose: Seq::empty(),
        spot: Seq::empty(),
    }
}

/// One aggregate more.
pub proof fn lemma_one_more_draft(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    n: nat,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    values1: Seq<(String, Term)>,
    aggs1: Seq<Aggregate>,
    made1: Seq<(String, Term)>,
    term: Option<Term>,
) -> (r: Drafts)
    requires
        drafts(names, of, terms, k, group, n, values, aggs, made, d),
        n < group.aggs@.len(),
        values1.len() >= values.len(),
        values1.take(values.len() as int) == values,
        aggs1.len() >= aggs.len(),
        aggs1.take(aggs.len() as int) == aggs,
        drafted(
            names,
            of,
            terms,
            k,
            group.aggs@[n as int],
            n,
            values1.skip(values.len() as int),
            aggs1.skip(aggs.len() as int),
            term,
        ),
        match term {
            Some(term) => made1.len() == made.len() + 1 && made1.drop_last() == made
                && made1.last().0@ == group.aggs@[n as int].column@ && made1.last().1 == term,
            None => made1 == made,
        },
    ensures
        drafts(names, of, terms, k, group, n + 1, values1, aggs1, made1, r),
{
    let r = Drafts {
        vat: d.vat.push(values1.len() as int),
        aat: d.aat.push(aggs1.len() as int),
        terms_of: d.terms_of.push(term),
        whose: if term is Some {
            d.whose.push(n as int)
        } else {
            d.whose
        },
        spot: d.spot.push(
            if term is Some {
                made.len() as int
            } else {
                0
            },
        ),
    };
    assert forall|a: int| 0 <= a < n + 1 implies #[trigger] draft_at(
        names,
        of,
        terms,
        k,
        group,
        values1,
        aggs1,
        r,
        a,
    ) by {
        if a < n {
            assert(draft_at(names, of, terms, k, group, values, aggs, d, a));
            assert(d.vat[a] <= d.vat[a + 1] && d.vat[a + 1] <= d.vat[n as int]);
            assert(d.aat[a] <= d.aat[a + 1] && d.aat[a + 1] <= d.aat[n as int]);
            assert(d.vat[0] <= d.vat[a] && d.aat[0] <= d.aat[a]);
            assert(values1.subrange(r.vat[a], r.vat[a + 1]) =~= values.subrange(
                d.vat[a],
                d.vat[a + 1],
            )) by {
                assert forall|i: int| 0 <= i < values.len() implies values1[i] == values[i] by {
                    assert(values1.take(values.len() as int)[i] == values1[i]);
                }
            }
            assert(aggs1.subrange(r.aat[a], r.aat[a + 1]) =~= aggs.subrange(d.aat[a], d.aat[a + 1]))
                by {
                assert forall|i: int| 0 <= i < aggs.len() implies aggs1[i] == aggs[i] by {
                    assert(aggs1.take(aggs.len() as int)[i] == aggs1[i]);
                }
            }
        } else {
            assert(values1.subrange(r.vat[a], r.vat[a + 1]) =~= values1.skip(values.len() as int));
            assert(aggs1.subrange(r.aat[a], r.aat[a + 1]) =~= aggs1.skip(aggs.len() as int));
        }
    }
    assert forall|m: int| 0 <= m < made1.len() implies {
        let a = #[trigger] r.whose[m];
        &&& 0 <= a < n + 1
        &&& r.terms_of[a] == Some(made1[m].1)
        &&& made1[m].0@ == group.aggs@[a].column@
    } by {
        if m < made.len() {
            if term is Some {
                assert(made1[m] == made1.drop_last()[m]);
            }
            assert(r.whose[m] == d.whose[m]);
        }
    }
    assert forall|a: int| 0 <= a < n + 1 && (#[trigger] r.terms_of[a]) is Some implies 0
        <= r.spot[a] < made1.len() && r.whose[r.spot[a]] == a by {
        if a < n {
            assert(d.terms_of[a] == r.terms_of[a]);
        }
    }
    assert forall|a: int, b: int| 0 <= a <= b <= n + 1 implies #[trigger] r.vat[a]
        <= #[trigger] r.vat[b] by {
        if b <= n {
            assert(d.vat[a] <= d.vat[b]);
        } else if a <= n {
            assert(d.vat[a] <= d.vat[n as int]);
        }
    }
    assert forall|a: int, b: int| 0 <= a <= b <= n + 1 implies #[trigger] r.aat[a]
        <= #[trigger] r.aat[b] by {
        if b <= n {
            assert(d.aat[a] <= d.aat[b]);
        } else if a <= n {
            assert(d.aat[a] <= d.aat[n as int]);
        }
    }
    assert forall|m: int, l: int| 0 <= m < l < made1.len() implies #[trigger] r.whose[m]
        < #[trigger] r.whose[l] by {
        assert(r.whose[m] == d.whose[m]);
        if l < made.len() {
            assert(r.whose[l] == d.whose[l]);
        }
    }
    r
}

/// Whose part a place of a list is.
pub proof fn lemma_owner(c: Seq<int>, n: nat, len: nat, i: int) -> (a: int)
    requires
        cuts(c, n, len),
        0 <= i < len,
    ensures
        0 <= a < n,
        c[a] <= i < c[a + 1],
    decreases n,
{
    if n == 0 {
        assert(false);
        0
    } else if c[n - 1] <= i {
        n - 1
    } else {
        let less = c.drop_last();
        assert forall|a: int, b: int| 0 <= a <= b <= n - 1 implies #[trigger] less[a]
            <= #[trigger] less[b] by {
            assert(c[a] <= c[b]);
        }
        lemma_owner(less, (n - 1) as nat, c[n - 1] as nat, i)
    }
}

// ---- Names
/// The names of a `group` that is no box are those that a query may give.
pub proof fn lemma_group_names(group: Group)
    requires
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
    ensures
        forall|b: int| 0 <= b < group.by@.len() ==> is_plain((#[trigger] group.by@[b]).name@),
        forall|k: int| 0 <= k < group.after@.len() ==> is_plain((#[trigger] group.after@[k]).name@),
        forall|a: int|
            0 <= a < group.aggs@.len() ==> is_plain((#[trigger] group.aggs@[a]).column@) || starts(
                group.aggs@[a].column@,
                "$agg"@,
            ),
        forall|name: Text| #[trigger] has_named(group.names@, name) ==> is_plain(name),
        forall|b: int, c: int|
            0 <= b < c < group.by@.len() ==> (#[trigger] group.by@[b]).name@ != (
            #[trigger] group.by@[c]).name@,
        forall|k: int, c: int|
            0 <= k < c < group.after@.len() ==> (#[trigger] group.after@[k]).name@ != (
            #[trigger] group.after@[c]).name@,
        forall|a: int, c: int|
            0 <= a < c < group.aggs@.len() ==> (#[trigger] group.aggs@[a]).column@ != (
            #[trigger] group.aggs@[c]).column@,
        forall|b: int, a: int|
            0 <= b < group.by@.len() && 0 <= a < group.aggs@.len() ==> (
            #[trigger] group.by@[b]).name@ != (#[trigger] group.aggs@[a]).column@,
        forall|k: int, a: int|
            0 <= k < group.after@.len() && 0 <= a < group.aggs@.len() ==> (
            #[trigger] group.after@[k]).name@ != (#[trigger] group.aggs@[a]).column@,
        forall|k: int, b: int|
            0 <= k < group.after@.len() && 0 <= b < group.by@.len() ==> (
            #[trigger] group.after@[k]).name@ != (#[trigger] group.by@[b]).name@,
{
    lemma_group_parts(group);
    let all = group.names@.map_values(|n: String| n@);
    assert forall|name: Text| #[trigger] has_named(group.names@, name) implies is_plain(name) by {
        let i = choose|i: int| 0 <= i < group.names@.len() && (#[trigger] group.names@[i])@ == name;
        assert(all[i] == name);
    }
    let parts = parts_of(group);
    let (nb, na) = (group.by@.len() as int, group.aggs@.len() as int);
    assert forall|b: int| 0 <= b < nb implies #[trigger] parts[b] == group.by@[b].name@ by {}
    assert forall|a: int| 0 <= a < na implies #[trigger] parts[nb + a]
        == group.aggs@[a].column@ by {}
    assert forall|k: int| 0 <= k < group.after@.len() implies #[trigger] parts[nb + na + k]
        == group.after@[k].name@ by {}
    assert forall|b: int, c: int| 0 <= b < c < nb implies (#[trigger] group.by@[b]).name@ != (
    #[trigger] group.by@[c]).name@ by {
        assert(parts[b] != parts[c]);
    }
    assert forall|k: int, c: int| 0 <= k < c < group.after@.len() implies (
    #[trigger] group.after@[k]).name@ != (#[trigger] group.after@[c]).name@ by {
        assert(parts[nb + na + k] != parts[nb + na + c]);
    }
    assert forall|a: int, c: int| 0 <= a < c < na implies (#[trigger] group.aggs@[a]).column@ != (
    #[trigger] group.aggs@[c]).column@ by {
        assert(parts[nb + a] != parts[nb + c]);
    }
    assert forall|b: int, a: int| 0 <= b < nb && 0 <= a < na implies (#[trigger] group.by@[b]).name@
        != (#[trigger] group.aggs@[a]).column@ by {
        assert(parts[b] != parts[nb + a]);
    }
    assert forall|k: int, a: int| 0 <= k < group.after@.len() && 0 <= a < na implies (
    #[trigger] group.after@[k]).name@ != (#[trigger] group.aggs@[a]).column@ by {
        assert(parts[nb + na + k] != parts[nb + a]);
    }
    assert forall|k: int, b: int| 0 <= k < group.after@.len() && 0 <= b < nb implies (
    #[trigger] group.after@[k]).name@ != (#[trigger] group.by@[b]).name@ by {
        assert(parts[nb + na + k] != parts[b]);
    }
}

/// A name that an aggregate makes beside its column begins with `$`, then a letter that says which.
pub proof fn lemma_beside_column(n: nat, column: Text, name: Text)
    requires
        own_column(n, column, name),
        name != column,
    ensures
        name.len() > 1 && name[0] == '$' && (name[1] == 'g' || name[1] == 't' || name[1] == 'm'
            || name[1] == 'd' || name[1] == 'n'),
        is_ours(name),
        !seen(name),
{
    reveal_strlit("$given");
    reveal_strlit("$text");
    reveal_strlit("$met");
    reveal_strlit("$distinct");
    reveal_strlit("$null");
    reveal_strlit("$time");
    reveal_strlit("$table");
    reveal_strlit("$agg");
    lemma_nth("$given"@, n);
    lemma_nth("$text"@, n);
    lemma_nth("$met"@, n);
    lemma_nth("$distinct"@, n);
    lemma_nth("$null"@, n);
    assert("$given"@[0] == '$' && "$text"@[0] == '$' && "$met"@[0] == '$' && "$distinct"@[0] == '$'
        && "$null"@[0] == '$');
    assert("$given"@[1] == 'g' && "$text"@[1] == 't' && "$met"@[1] == 'm' && "$distinct"@[1] == 'd'
        && "$null"@[1] == 'n');
    assert("$time"@[1] == 't' && "$time"@[2] == 'i' && "$table"@[1] == 't' && "$table"@[2] == 'a');
    assert("$agg"@[1] == 'a');
    if name == nth_name("$text"@, n) {
        assert("$text"@[2] == 'e');
        assert(name[2] == 'e');
    }
    if starts(name, "$table"@) {
        assert(name.take("$table"@.len() as int)[1] == name[1]);
        assert(name.take("$table"@.len() as int)[2] == name[2]);
    }
    if starts(name, "$agg"@) {
        assert(name.take("$agg"@.len() as int)[1] == name[1]);
    }
}

/// A column of an aggregate is plain, or one that the reader makes: seen by no query, and kept.
pub proof fn lemma_agg_column(column: Text)
    requires
        is_plain(column) || starts(column, "$agg"@),
    ensures
        !is_ours(column),
        column.len() > 1 && column[0] == '$' ==> column[1] == 'a',
        column.len() > 0,
{
    reveal_strlit("$agg");
    if starts(column, "$agg"@) {
        assert(column.take("$agg"@.len() as int)[0] == column[0]);
        assert(column.take("$agg"@.len() as int)[1] == column[1]);
    }
}

/// The names that two aggregates make are two.
pub proof fn lemma_own_columns(n: nat, m: nat, a: Text, b: Text, x: Text, y: Text)
    requires
        n != m,
        a != b,
        is_plain(a) || starts(a, "$agg"@),
        is_plain(b) || starts(b, "$agg"@),
        own_column(n, a, x),
        own_column(m, b, y),
    ensures
        x != y,
{
    lemma_agg_column(a);
    lemma_agg_column(b);
    if x != a {
        lemma_beside_column(n, a, x);
    }
    if y != b {
        lemma_beside_column(m, b, y);
    }
    if x == y && x != a && y != b {
        reveal_strlit("$given");
        reveal_strlit("$text");
        reveal_strlit("$met");
        reveal_strlit("$distinct");
        reveal_strlit("$null");
        lemma_nth("$given"@, n);
        lemma_nth("$text"@, n);
        lemma_nth("$met"@, n);
        lemma_nth("$distinct"@, n);
        lemma_nth("$null"@, n);
        lemma_nth("$given"@, m);
        lemma_nth("$text"@, m);
        lemma_nth("$met"@, m);
        lemma_nth("$distinct"@, m);
        lemma_nth("$null"@, m);
        assert("$given"@[1] == 'g' && "$text"@[1] == 't' && "$met"@[1] == 'm' && "$distinct"@[1]
            == 'd' && "$null"@[1] == 'n');
    }
}

// ---- The drafts under one node
/// The drafts of all aggregates have what the node asks of them.
#[verifier::spinoff_prover]
pub proof fn lemma_fit(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
)
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
    ensures
        sets_values(names, of, terms, values),
        fit_together(names, terms, group.by@, values, aggs),
{
    lemma_values_set(names, of, terms, k, group, values, aggs, made, d);
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        carries(w, names) && #[trigger] found_at(w, terms, found) && #[trigger] aggs_say(
            aggs,
            ms,
        ) implies {
        &&& (set_names(group.by@) + aggs_named(ms)).no_duplicates()
        &&& forall|rows: Tuples, i: int|
            0 <= i < ms.len() && all_set(w, values, rows) ==> #[trigger] always_gives(
                w,
                ms[i],
                rows,
            )
    } by {
        lemma_names_apart(names, of, terms, k, group, values, aggs, made, d, w, found, ms);
        assert forall|rows: Tuples, i: int|
            0 <= i < ms.len() && all_set(w, values, rows) implies #[trigger] always_gives(
            w,
            ms[i],
            rows,
        ) by {
            let a = lemma_owner(d.aat, group.aggs@.len(), aggs.len(), i);
            let (sub, some) = lemma_part(
                names,
                of,
                terms,
                k,
                group,
                values,
                aggs,
                made,
                d,
                w,
                ms,
                a,
            );
            lemma_part_set(w, values, rows, d, group.aggs@.len(), a);
            assert(says_agg(
                w,
                hunted(ground(w), of),
                k,
                group.aggs@[a],
                found,
                sub,
                some,
                d.terms_of[a],
            )) by {
                lemma_drafted_at(
                    names,
                    of,
                    terms,
                    k,
                    group,
                    values,
                    aggs,
                    made,
                    d,
                    w,
                    found,
                    ms,
                    a,
                );
            }
            assert(some[i - d.aat[a]] == ms[i]);
            assert(always_gives(w, some[i - d.aat[a]], rows));
        }
    }
}

/// The parts of one aggregate.
pub proof fn lemma_part(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    ms: Seq<means::Aggregate>,
    a: int,
) -> (r: (Seq<(String, Term)>, Seq<means::Aggregate>))
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
        aggs_say(aggs, ms),
        0 <= a < group.aggs@.len(),
    ensures
        r.0 == values.subrange(d.vat[a], d.vat[a + 1]),
        r.1 == ms.subrange(d.aat[a], d.aat[a + 1]),
        0 <= d.aat[a] <= d.aat[a + 1] <= ms.len(),
        0 <= d.vat[a] <= d.vat[a + 1] <= values.len(),
        aggs_say(aggs.subrange(d.aat[a], d.aat[a + 1]), r.1),
{
    let n = group.aggs@.len() as int;
    assert(d.aat[0] <= d.aat[a] && d.aat[a] <= d.aat[a + 1] && d.aat[a + 1] <= d.aat[n]);
    assert(d.vat[0] <= d.vat[a] && d.vat[a] <= d.vat[a + 1] && d.vat[a + 1] <= d.vat[n]);
    let sub = aggs.subrange(d.aat[a], d.aat[a + 1]);
    let some = ms.subrange(d.aat[a], d.aat[a + 1]);
    assert forall|i: int| 0 <= i < some.len() implies crate::made::nodes::says_aggregate(
        (#[trigger] sub[i]).formal(),
        some[i],
    ) by {
        assert(sub[i] == aggs[d.aat[a] + i]);
    }
    (values.subrange(d.vat[a], d.vat[a + 1]), some)
}

/// What [`drafted`] says of one aggregate, in one run.
pub proof fn lemma_drafted_at(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    found: Seq<Value>,
    ms: Seq<means::Aggregate>,
    a: int,
)
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(aggs, ms),
        0 <= a < group.aggs@.len(),
    ensures
        ({
            let some = ms.subrange(d.aat[a], d.aat[a + 1]);
            let column = group.aggs@[a].column@;
            &&& forall|i: int|
                0 <= i < some.len() ==> own_column(a as nat, column, #[trigger] some[i].name)
            &&& aggs_named(some).no_duplicates()
            &&& d.terms_of[a] is None ==> aggs_named(some).contains(column)
            &&& says_agg(
                w,
                hunted(ground(w), of),
                k,
                group.aggs@[a],
                found,
                values.subrange(d.vat[a], d.vat[a + 1]),
                some,
                d.terms_of[a],
            )
        }),
{
    let (sub_set, some) = lemma_part(names, of, terms, k, group, values, aggs, made, d, w, ms, a);
    assert(draft_at(names, of, terms, k, group, values, aggs, d, a));
    assert(found_at(w, terms, found) && aggs_say(aggs.subrange(d.aat[a], d.aat[a + 1]), some));
}

/// Rows that have all columns have those of one aggregate.
pub proof fn lemma_part_set(
    w: World,
    values: Seq<(String, Term)>,
    rows: Tuples,
    d: Drafts,
    n: nat,
    a: int,
)
    requires
        all_set(w, values, rows),
        cuts(d.vat, n, values.len()),
        0 <= a < n,
    ensures
        all_set(w, values.subrange(d.vat[a], d.vat[a + 1]), rows),
{
    assert(d.vat[0] <= d.vat[a] && d.vat[a] <= d.vat[a + 1] && d.vat[a + 1] <= d.vat[n as int]);
    let sub = values.subrange(d.vat[a], d.vat[a + 1]);
    assert forall|i: int| 0 <= i < rows.len() implies has_set(w, sub, (#[trigger] rows[i]).row) by {
        let row = rows[i].row;
        assert(has_set(w, values, row));
        assert forall|j: int, here: Scope|
            0 <= j < sub.len() && plain(here) && here.row == row implies #[trigger] worth(
            w,
            sub[j].1,
            here,
            value_at(row, sub[j].0@),
        ) by {
            let at = d.vat[a] + j;
            assert(sub[j] == values[at]);
            assert(worth(w, values[at].1, here, value_at(row, values[at].0@)));
        }
    }
}

/// The columns set before the node are named and made as it asks.
proof fn lemma_values_set(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
)
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
    ensures
        sets_values(names, of, terms, values),
{
    let n = group.aggs@.len();
    reveal_strlit("$value");
    assert forall|i: int| 0 <= i < values.len() implies starts((#[trigger] values[i]).0@, "$value"@)
        && !values[i].0@.contains('.') && says_written(names, of, terms, values[i].1) by {
        let a = lemma_value_owner(names, of, terms, k, group, values, aggs, made, d, i);
        lemma_nth("$value"@, a as nat);
        assert(!"$value"@.contains('.'));
        assert(values[i].0@.take("$value"@.len() as int) =~= "$value"@);
    }
    assert forall|i: int, j: int| 0 <= i < j < values.len() implies (#[trigger] values[i]).0@ != (
    #[trigger] values[j]).0@ by {
        let a = lemma_value_owner(names, of, terms, k, group, values, aggs, made, d, i);
        let b = lemma_value_owner(names, of, terms, k, group, values, aggs, made, d, j);
        if a == b {
            assert(draft_at(names, of, terms, k, group, values, aggs, d, a));
            assert(d.vat[a + 1] - d.vat[a] <= 1);
        }
        lemma_nth("$value"@, a as nat);
    }
}

proof fn lemma_value_owner(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    i: int,
) -> (a: int)
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
        0 <= i < values.len(),
    ensures
        0 <= a < group.aggs@.len(),
        d.vat[a] <= i < d.vat[a + 1],
        values[i].0@ == nth_name("$value"@, a as nat),
        says_written(names, of, terms, values[i].1),
{
    let n = group.aggs@.len();
    let a = lemma_owner(d.vat, n, values.len(), i);
    assert(draft_at(names, of, terms, k, group, values, aggs, d, a));
    assert(d.vat[0] <= d.vat[a] && d.vat[a + 1] <= d.vat[n as int]);
    let sub = values.subrange(d.vat[a], d.vat[a + 1]);
    assert(sub.len() <= 1);
    assert(sub[0] == values[i]);
    a
}

/// No two names of the node are one.
#[verifier::spinoff_prover]
proof fn lemma_names_apart(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    found: Seq<Value>,
    ms: Seq<means::Aggregate>,
)
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(aggs, ms),
    ensures
        (set_names(group.by@) + aggs_named(ms)).no_duplicates(),
{
    lemma_group_names(group);
    let (by, named) = (set_names(group.by@), aggs_named(ms));
    let all = by + named;
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i]
        != all[j] by {
        let (i, j) = if i < j {
            (i, j)
        } else {
            (j, i)
        };
        if j < by.len() {
            assert(group.by@[i].name@ != group.by@[j].name@);
        } else {
            let y = j - by.len();
            let b = lemma_owner(d.aat, group.aggs@.len(), aggs.len(), y);
            lemma_drafted_at(names, of, terms, k, group, values, aggs, made, d, w, found, ms, b);
            let (_, some_b) = lemma_part(
                names,
                of,
                terms,
                k,
                group,
                values,
                aggs,
                made,
                d,
                w,
                ms,
                b,
            );
            assert(some_b[y - d.aat[b]] == ms[y]);
            assert(own_column(b as nat, group.aggs@[b].column@, some_b[y - d.aat[b]].name));
            if i < by.len() {
                assert(all[i] == group.by@[i].name@);
                assert(group.by@[i].name@ != group.aggs@[b].column@);
                assert(is_plain(group.by@[i].name@));
                if all[j] != group.aggs@[b].column@ {
                    lemma_beside_column(b as nat, group.aggs@[b].column@, all[j]);
                }
            } else {
                let x = i - by.len();
                let a = lemma_owner(d.aat, group.aggs@.len(), aggs.len(), x);
                lemma_drafted_at(
                    names,
                    of,
                    terms,
                    k,
                    group,
                    values,
                    aggs,
                    made,
                    d,
                    w,
                    found,
                    ms,
                    a,
                );
                let (_, some_a) = lemma_part(
                    names,
                    of,
                    terms,
                    k,
                    group,
                    values,
                    aggs,
                    made,
                    d,
                    w,
                    ms,
                    a,
                );
                assert(some_a[x - d.aat[a]] == ms[x]);
                assert(own_column(a as nat, group.aggs@[a].column@, some_a[x - d.aat[a]].name));
                if a == b {
                    let of_a = aggs_named(some_a);
                    assert(of_a[x - d.aat[a]] == ms[x].name);
                    assert(of_a[y - d.aat[a]] == ms[y].name);
                } else {
                    let (u, v) = (group.aggs@[a].column@, group.aggs@[b].column@);
                    assert(u != v) by {
                        if a < b {
                            assert(group.aggs@[a].column@ != group.aggs@[b].column@);
                        } else {
                            assert(group.aggs@[b].column@ != group.aggs@[a].column@);
                        }
                    }
                    lemma_own_columns(a as nat, b as nat, u, v, ms[x].name, ms[y].name);
                }
            }
        }
    }
}

// ---- A node's rows
/// Whether `j` is what a plan is with columns set beside those of it, as `Making::with` writes it.
pub open spec fn is_with(j: formal::Json, from: formal::Json, set: Seq<(String, Term)>) -> bool {
    &&& set.len() == 0 ==> j == from
    &&& set.len() > 0 ==> exists|bare: formal::Json| #[trigger]
        dressed(j, bare) && is_node(bare, "map"@, seq![("input"@, from), ("set"@, each_pair(set))])
}

/// Whether each term of a `map` that was read is read from its draft.
pub open spec fn reads_set(p: means::Plan, set: Seq<(String, Term)>) -> bool {
    set.len() > 0 ==> (p matches means::Plan::Map { set: built, .. } && built.len() == set.len()
        && forall|i: int|
        0 <= i < set.len() ==> says_term((#[trigger] set[i]).1.formal(), built[i].1))
}

/// The plan under the columns that are set, and where it stands.
pub proof fn lemma_under(
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
) -> (r: (means::Plan, Scope))
    requires
        is_with(j, from, set),
        says_plan(j, p),
        plain(at),
    ensures
        says_plan(from, r.0),
        plain(r.1),
        reads_set(p, set),
        set.len() == 0 ==> r.0 == p && r.1 == at,
        set.len() > 0 ==> (p matches means::Plan::Map { input, set: built, keep, drop } && *input
            == r.0 && r.1 == at.part(0) && keep is None && drop.names.len() == 0 && drop.like.len()
            == 0 && built.len() == set.len() && forall|i: int|
            0 <= i < built.len() ==> (#[trigger] built[i]).0 == set[i].0@),
{
    if set.len() == 0 {
        (p, at)
    } else {
        let bare = choose|bare: formal::Json| #[trigger]
            dressed(j, bare) && is_node(
                bare,
                "map"@,
                seq![("input"@, from), ("set"@, each_pair(set))],
            );
        lemma_dressed_plan(j, bare, p);
        lemma_map_node(bare, from, set, p);
        let built = p->Map_set;
        assert forall|i: int| 0 <= i < set.len() implies says_term(
            (#[trigger] set[i]).1.formal(),
            built[i].1,
        ) by {
            assert(built[i].0 == set[i].0@);
        }
        (*p->Map_input, at.part(0))
    }
}

/// The rows of a table with the columns set, each term worth its value on the rows of which
/// `good` holds.
pub open spec fn set_rows(
    rows: Tuples,
    set: Seq<(String, Term)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> Tuples {
    rows.map_values(|t: Tuple| Tuple { row: over(t.row, values_set(set, values(t.row))), ..t })
}

pub proof fn lemma_with_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
    under: means::Plan,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    rows: Tuples,
)
    requires
        is_with(j, from, set),
        says_plan(j, p),
        plain(at),
        reads_set(p, set),
        set.len() == 0 ==> under == p && here == at,
        set.len() > 0 ==> (p matches means::Plan::Map { input, set: built, keep, drop } && *input
            == under && here == at.part(0) && keep is None && drop.names.len() == 0
            && drop.like.len() == 0 && built.len() == set.len() && forall|i: int|
            0 <= i < built.len() ==> (#[trigger] built[i]).0 == set[i].0@),
        gives_table(w, under, here) == Ok::<Tuples, opentide_semantics::env::Stop>(rows),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        forall|there: Scope, i: int|
            plain(there) && good(there.row) && 0 <= i < set.len() ==> #[trigger] worth(
                w,
                set[i].1,
                there,
                values(there.row)[i],
            ),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, opentide_semantics::env::Stop>(
            set_rows(rows, set, values),
        ),
{
    if set.len() == 0 {
        assert forall|t: Tuple| #[trigger] over(t.row, values_set(set, values(t.row))) == t.row by {
            assert(values_set(set, values(t.row)) =~= Seq::empty());
        }
        assert(set_rows(rows, set, values) =~= rows);
    } else {
        let built = p->Map_set;
        assert forall|there: Scope, i: int|
            within(there, at) && good(there.row) && 0 <= i
                < built.len() implies #[trigger] term_gives(
            w,
            built[i].1,
            there,
            values(there.row)[i],
        ) by {
            assert(plain(there));
            assert(worth(w, set[i].1, there, values(there.row)[i]));
            assert(says_term(set[i].1.formal(), built[i].1));
        }
        lemma_map_on(w, p, at, values, good);
        let drop = p->Map_drop;
        assert forall|t: Tuple| #[trigger]
            set_on(t.row, built, None, drop, values(t.row)) == over(
                t.row,
                values_set(set, values(t.row)),
            ) by {
            super::order_told::lemma_stays(t.row, drop);
            assert(Seq::new(built.len(), |i: int| (built[i].0, values(t.row)[i])) =~= values_set(
                set,
                values(t.row),
            ));
        }
        assert(rows.map_values(
            |t: Tuple| Tuple { row: set_on(t.row, built, None, drop, values(t.row)), ..t },
        ) =~= set_rows(rows, set, values));
    }
}

// ---- Rows with columns set
/// What a row has once columns of other names are set beside one another.
pub proof fn lemma_set_over(row: Record, set: Seq<(String, Term)>, values: Seq<Value>, name: Text)
    requires
        values.len() == set.len(),
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0@ != (#[trigger] set[j]).0@,
    ensures
        forall|i: int|
            0 <= i < set.len() && (#[trigger] set[i]).0@ == name ==> value_at(
                over(row, values_set(set, values)),
                name,
            ) == values[i],
        (forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0@ != name) ==> value_at(
            over(row, values_set(set, values)),
            name,
        ) == value_at(row, name),
{
    let added = values_set(set, values);
    lemma_over(row, added, name);
    lemma_listed(added, name);
    assert forall|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0@ == name implies value_at(
        over(row, added),
        name,
    ) == values[i] by {
        assert(added[i].0 == name);
        assert forall|j: int|
            0 <= j < added.len() && (#[trigger] added[j]).0 == name implies added[j].1
            == values[i] by {
            if j < i {
                assert(set[j].0@ != set[i].0@);
            } else if i < j {
                assert(set[i].0@ != set[j].0@);
            }
        }
        lemma_record_value(added, name, values[i]);
    }
    if forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0@ != name {
        if has_name(added, name) {
            let i = choose|i: int| 0 <= i < added.len() && (#[trigger] added[i]).0 == name;
            assert(set[i].0@ == name);
        }
    }
}

/// A row without the columns of the lowering's own.
pub open spec fn without_ours(row: Record) -> Record {
    row.filter(|c: (Text, Value)| !is_ours(c.0))
}

/// What it has, and that a part of a query reads it as the row.
pub proof fn lemma_without_ours(row: Record)
    ensures
        forall|name: Text| #[trigger]
            value_at(without_ours(row), name) == if is_ours(name) {
                Value::Missing
            } else {
                value_at(row, name)
            },
        reads_same(row, without_ours(row)),
{
    let keep = |c: (Text, Value)| !is_ours(c.0);
    let less = without_ours(row);
    assert forall|name: Text| #[trigger]
        value_at(less, name) == if is_ours(name) {
            Value::Missing
        } else {
            value_at(row, name)
        } by {
        lemma_left(row, keep, name);
        if !has_name(less, name) {
            lemma_not_held(less, name);
        }
        if !is_ours(name) && !has_name(row, name) {
            lemma_not_held(row, name);
        }
    }
    let seen_one = |c: (Text, Value)| !own(c.0) && !(c.1 is Missing);
    let named = |c: (Text, Value)| !own(c.0);
    lemma_filter_twice(row, keep, seen_one);
    lemma_filter_twice(row, keep, named);
    assert(opentide_semantics::meaning::visible(row) == row.filter(seen_one));
    assert(opentide_semantics::meaning::visible(less) == less.filter(seen_one));
    assert forall|name: Text| read_name(name) implies #[trigger] super::meaning::cell(row, name)
        == super::meaning::cell(less, name) by {
        assert forall|c: Text| #[trigger]
            opentide_semantics::demand::read_from(name, c) implies has_name(row, c) == has_name(
            less,
            c,
        ) && value_at(row, c) == value_at(less, c) by {
            lemma_read_is_not_ours(name, c);
            lemma_left(row, keep, c);
        }
        super::rows_told::lemma_same_cell(row, less, name);
    }
}

/// What the name of a part of a query is read from is no column of the lowering's own.
proof fn lemma_read_is_not_ours(name: Text, c: Text)
    requires
        read_name(name),
        opentide_semantics::demand::read_from(name, c),
    ensures
        !is_ours(c),
{
    if c != name {
        let at = c.len() as int;
        assert(name.contains(name[at]));
        assert(name.take(at)[0] == name[0]);
        reveal_strlit("$time");
        assert(!"$time"@.contains('.'));
    }
}

/// A name that a row does not hold is missing.
proof fn lemma_not_held(row: Record, name: Text)
    requires
        !has_name(row, name),
    ensures
        value_at(row, name) == Value::Missing,
{
    opentide_semantics::demand::lemma_place(row, name);
}

/// A filter that is less strict before another changes nothing.
proof fn lemma_filter_twice<A>(s: Seq<A>, first: spec_fn(A) -> bool, then: spec_fn(A) -> bool)
    requires
        forall|x: A| #[trigger] then(x) ==> first(x),
    ensures
        s.filter(first).filter(then) == s.filter(then),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        lemma_filter_twice(rest, first, then);
        if first(s.last()) {
            assert(s.filter(first).drop_last() =~= rest.filter(first));
        }
    }
}

/// What a filter leaves of some numbers, each there once.
pub proof fn lemma_left_once(s: Seq<int>, keep: spec_fn(int) -> bool)
    requires
        s.no_duplicates(),
    ensures
        s.filter(keep).no_duplicates(),
        forall|k: int|
            0 <= k < s.filter(keep).len() ==> keep(#[trigger] s.filter(keep)[k]) && s.contains(
                s.filter(keep)[k],
            ),
        forall|x: int| #[trigger] s.contains(x) && keep(x) ==> s.filter(keep).contains(x),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        lemma_left_once(rest, keep);
        let (left, less) = (s.filter(keep), rest.filter(keep));
        assert(left == if keep(s.last()) {
            less.push(s.last())
        } else {
            less
        });
        assert forall|k: int| 0 <= k < less.len() implies #[trigger] less[k] != s.last()
            && s.contains(less[k]) by {
            assert(rest.contains(less[k]));
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == less[k];
            assert(s[i] != s[s.len() - 1]);
        }
        assert forall|k: int| 0 <= k < left.len() implies keep(#[trigger] left[k]) && s.contains(
            left[k],
        ) by {
            if k < less.len() {
                assert(left[k] == less[k]);
            }
        }
        assert forall|x: int| #[trigger] s.contains(x) && keep(x) implies left.contains(x) by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            if i < rest.len() {
                assert(rest[i] == x);
                assert(rest.contains(x));
                let k = choose|k: int| 0 <= k < less.len() && less[k] == x;
                assert(left[k] == x);
            } else {
                assert(left[left.len() - 1] == x);
            }
        }
    }
}

// ---- The keys of an order that the node's rows are read by
/// An aggregate that is allowed gives the same of the table before its keys were columns.
pub proof fn lemma_gives_put(
    s: Hunted,
    of: hunt::Agg,
    found: Seq<Value>,
    k0: Knows,
    k: Knows,
    mid: Tuples,
    rows: Seq<int>,
    v: Value,
)
    requires
        neat(k0),
        may_be_put(k0, k),
        are_rows(rows, mid.len()),
        allowed(flow_of(s, k0, mid), of),
        gives(s, of.gives, found, flow_of(s, k0, mid), rows, v),
    ensures
        allowed(flow_of(s, k, mid), of),
        gives(s, of.gives, found, flow_of(s, k, mid), rows, v),
{
    if k == k0 {
        return;
    }
    let (a, b) = (flow_of(s, k0, mid), flow_of(s, k, mid));
    assert(k0.keys is Grouped ==> !k0.sorted);
    if k0.keys is By {
        assert(k == k0);
    }
    assert forall|i: int| 0 <= i < rows.len() implies a.rows[#[trigger] rows[i]].cols
        == b.rows[rows[i]].cols by {}
    assert forall|part: Part| #[trigger]
        computed_at(s, found, a, rows, part) == computed_at(s, found, b, rows, part) by {
        assert(computed_at(s, found, a, rows, part) =~= computed_at(s, found, b, rows, part));
    }
    assert forall|part: Part| #[trigger]
        copied_at(s, found, a, rows, part) == copied_at(s, found, b, rows, part) by {
        assert(copied_at(s, found, a, rows, part) =~= copied_at(s, found, b, rows, part));
    }
    assert(times_at(a, rows) =~= times_at(b, rows));
    match of.gives {
        Gives::AnyTrue(x) => {
            assert((exists|i: int|
                0 <= i < rows.len() && core_meaning::holds(
                    on(s, a.rows[#[trigger] rows[i]].cols, found),
                    x,
                    false,
                )) == (exists|i: int|
                0 <= i < rows.len() && core_meaning::holds(
                    on(s, b.rows[#[trigger] rows[i]].cols, found),
                    x,
                    false,
                )));
        },
        Gives::AllTrue(x) => {
            assert((forall|i: int|
                0 <= i < rows.len() ==> core_meaning::holds(
                    on(s, a.rows[#[trigger] rows[i]].cols, found),
                    x,
                    false,
                )) == (forall|i: int|
                0 <= i < rows.len() ==> core_meaning::holds(
                    on(s, b.rows[#[trigger] rows[i]].cols, found),
                    x,
                    false,
                )));
        },
        _ => {},
    }
}

// ---- Groups
/// Rows are of one group exactly when their keys are the same.
pub proof fn lemma_together(
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    k: Knows,
    mid: Tuples,
    i: int,
    j: int,
)
    requires
        0 <= i < mid.len(),
        0 <= j < mid.len(),
    ensures
        together(s, by, found, flow_of(s, k, mid), i, j) <==> same_keys(
            keys_read(s, by, found)(mid[i].row),
            keys_read(s, by, found)(mid[j].row),
        ),
{
    let wide = flow_of(s, k, mid);
    let (a, b) = (keys_read(s, by, found)(mid[i].row), keys_read(s, by, found)(mid[j].row));
    assert(wide.rows[i].cols == mid[i].row && wide.rows[j].cols == mid[j].row);
    if together(s, by, found, wide, i, j) {
        assert forall|c: int| 0 <= c < a.len() implies opentide_semantics::value::key(
            opentide_semantics::value::one(#[trigger] a[c]),
        ) == opentide_semantics::value::key(opentide_semantics::value::one(b[c])) by {
            let set = by[c];
            assert(opentide_semantics::value::key(key_value(s, found, wide, i, set))
                == opentide_semantics::value::key(key_value(s, found, wide, j, set)));
        }
    }
    if same_keys(a, b) {
        assert forall|c: int| 0 <= c < by.len() implies opentide_semantics::value::key(
            key_value(s, found, wide, i, #[trigger] by[c]),
        ) == opentide_semantics::value::key(key_value(s, found, wide, j, by[c])) by {
            assert(opentide_semantics::value::key(opentide_semantics::value::one(a[c]))
                == opentide_semantics::value::key(opentide_semantics::value::one(b[c])));
        }
    }
}

/// What the node's groups are to the meaning: one of each, and partial where it says.
#[verifier::spinoff_prover]
pub proof fn lemma_groups_are(
    w: World,
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    k: Knows,
    names: Seq<Text>,
    ms: Seq<means::Aggregate>,
    most: Option<nat>,
    mid: Tuples,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
    out: Tuples,
)
    requires
        node_gave(w, names, keys_read(s, by, found), ms, most, mid, reps, subs, out),
        most == if by.len() > 0 && !s.nolimit {
            Some(100_000nat)
        } else {
            None::<nat>
        },
    ensures
        one_of_each(s, by, found, flow_of(s, k, mid), reps),
        s.nolimit || reps.len() < 100_000 ==> every_group(s, by, found, flow_of(s, k, mid), reps),
        !s.nolimit ==> reps.len() <= 100_000,
        is_partial(s, by, found, flow_of(s, k, mid), reps) == past_most(
            keys_read(s, by, found),
            mid,
            reps,
            most,
        ),
{
    let wide = flow_of(s, k, mid);
    let read = keys_read(s, by, found);
    assert forall|i: int, j: int| 0 <= i < mid.len() && 0 <= j < mid.len() implies (
    #[trigger] together(s, by, found, wide, i, j)) == same_keys(
        read(mid[i].row),
        read(mid[j].row),
    ) by {
        lemma_together(s, by, found, k, mid, i, j);
    }
    assert forall|i: int| 0 <= i < mid.len() implies #[trigger] covered(s, by, found, wide, reps, i)
        == has_group(read, mid, reps, i) by {
        if covered(s, by, found, wide, reps, i) {
            let j = choose|j: int|
                0 <= j < reps.len() && together(s, by, found, wide, i, #[trigger] reps[j]);
            assert(same_keys(read(mid[i].row), read(mid[reps[j]].row)));
        }
        if has_group(read, mid, reps, i) {
            let j = choose|j: int|
                0 <= j < reps.len() && same_keys(
                    read(mid[i].row),
                    read(mid[#[trigger] reps[j]].row),
                );
            assert(together(s, by, found, wide, i, reps[j]));
        }
    }
    assert(every_group(s, by, found, wide, reps) == all_groups(read, mid, reps)) by {
        if every_group(s, by, found, wide, reps) {
            assert forall|i: int| 0 <= i < mid.len() implies #[trigger] has_group(
                read,
                mid,
                reps,
                i,
            ) by {
                assert(covered(s, by, found, wide, reps, i));
            }
        }
        if all_groups(read, mid, reps) {
            assert forall|i: int| 0 <= i < wide.rows.len() implies #[trigger] covered(
                s,
                by,
                found,
                wide,
                reps,
                i,
            ) by {
                assert(has_group(read, mid, reps, i));
            }
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < reps.len() implies !together(
        s,
        by,
        found,
        wide,
        #[trigger] reps[i],
        #[trigger] reps[j],
    ) by {
        assert(0 <= reps[i] < mid.len() && 0 <= reps[j] < mid.len());
        assert(!same_keys(read(mid[reps[i]].row), read(mid[reps[j]].row)));
    }
    if by.len() == 0 && reps.len() > 1 {
        assert(0 <= reps[0] < mid.len() && 0 <= reps[1] < mid.len());
        assert(!same_keys(read(mid[reps[0]].row), read(mid[reps[1]].row)));
    }
}

// ---- The rows of `group`
/// What an aggregate of the query comes to on the row of the group at `j`.
pub open spec fn comes_to(
    w: World,
    s: Hunted,
    k: Knows,
    group: Group,
    found: Seq<Value>,
    d: Drafts,
    mid: Tuples,
    subs: Seq<Seq<int>>,
    node: Tuples,
    a: int,
    j: int,
    v: Value,
) -> bool {
    let of = group.aggs@[a];
    &&& becomes(w, d.terms_of[a], of.column@, node[j].row, v)
    &&& allowed(flow_of(s, k, mid), of) ==> gives(
        s,
        of.gives,
        found,
        flow_of(s, k, mid),
        read_rows(s, of.when@, found, flow_of(s, k, mid), subs[j]),
        v,
    )
    &&& !allowed(flow_of(s, k, mid), of) ==> unsaid(s, of, node[j].row, v)
}

/// There is such a value.
proof fn lemma_comes_to(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k0: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    found: Seq<Value>,
    most: Option<nat>,
    mid: Tuples,
    ms: Seq<means::Aggregate>,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
    node: Tuples,
    a: int,
    j: int,
)
    requires
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(aggs, ms),
        all_set(w, values, mid),
        node_gave(
            w,
            set_names(group.by@),
            keys_read(hunted(ground(w), of), group.by@, found),
            ms,
            most,
            mid,
            reps,
            subs,
            node,
        ),
        0 <= a < group.aggs@.len(),
        0 <= j < node.len(),
    ensures
        exists|v: Value| #[trigger]
            comes_to(w, hunted(ground(w), of), k0, group, found, d, mid, subs, node, a, j, v),
{
    let s = hunted(ground(w), of);
    let read = keys_read(s, group.by@, found);
    let row = node[j].row;
    lemma_drafted_at(names, of, terms, k0, group, values, aggs, made, d, w, found, ms, a);
    let (sub, some) = lemma_part(names, of, terms, k0, group, values, aggs, made, d, w, ms, a);
    lemma_part_set(w, values, mid, d, group.aggs@.len(), a);
    let members = subs[j];
    assert(rows_of(read, mid, past_most(read, mid, reps, most), reps[j], subs[j]));
    assert(group_holds(w, set_names(group.by@), read(mid[reps[j]].row), ms, mid, subs[j], row));
    assert forall|t: int| 0 <= t < some.len() implies gave(
        w,
        #[trigger] some[t],
        mid,
        members,
        value_at(row, some[t].name),
    ) by {
        assert(some[t] == ms[d.aat[a] + t]);
    }
    assert(read_off(w, sub, some, mid, members, row));
    let v = choose|v: Value| #[trigger]
        becomes(w, d.terms_of[a], group.aggs@[a].column@, row, v) && (allowed(
            flow_of(s, k0, mid),
            group.aggs@[a],
        ) ==> gives(
            s,
            group.aggs@[a].gives,
            found,
            flow_of(s, k0, mid),
            read_rows(s, group.aggs@[a].when@, found, flow_of(s, k0, mid), members),
            v,
        )) && (!allowed(flow_of(s, k0, mid), group.aggs@[a]) ==> unsaid(s, group.aggs@[a], row, v));
    assert(comes_to(w, s, k0, group, found, d, mid, subs, node, a, j, v));
}

/// The rows that an aggregate reads of a group are as the meaning says.
pub proof fn lemma_members(
    w: World,
    s: Hunted,
    by: Seq<Set>,
    when: Seq<Part>,
    found: Seq<Value>,
    k0: Knows,
    k: Knows,
    mid: Tuples,
    partial: bool,
    rep: int,
    sub: Seq<int>,
)
    requires
        0 <= rep < mid.len(),
        rows_of(keys_read(s, by, found), mid, partial, rep, sub),
    ensures
        members(
            s,
            by,
            when,
            found,
            flow_of(s, k, mid),
            partial,
            rep,
            read_rows(s, when, found, flow_of(s, k0, mid), sub),
        ),
        are_rows(read_rows(s, when, found, flow_of(s, k0, mid), sub), mid.len()),
{
    let (a, wide) = (flow_of(s, k0, mid), flow_of(s, k, mid));
    let read = keys_read(s, by, found);
    let keep = |i: int| meets(s, when, found, a.rows[i].cols);
    let rows = read_rows(s, when, found, a, sub);
    assert(rows == sub.filter(keep));
    lemma_left_once(sub, keep);
    assert forall|x: int| 0 <= x < rows.len() implies 0 <= #[trigger] rows[x] < wide.rows.len()
        && reads_row(s, by, when, found, wide, rep, rows[x]) by {
        let i = rows[x];
        assert(keep(i) && sub.contains(i));
        let t = choose|t: int| 0 <= t < sub.len() && sub[t] == i;
        assert(0 <= sub[t] < mid.len());
        assert(same_keys(read(mid[sub[t]].row), read(mid[rep].row)));
        lemma_together(s, by, found, k, mid, i, rep);
        assert(wide.rows[i].cols == a.rows[i].cols);
    }
    assert forall|i: int|
        !partial && 0 <= i < wide.rows.len() && #[trigger] reads_row(
            s,
            by,
            when,
            found,
            wide,
            rep,
            i,
        ) implies rows.contains(i) by {
        lemma_together(s, by, found, k, mid, i, rep);
        assert(same_keys(read(mid[i].row), read(mid[rep].row)));
        assert(sub.contains(i));
        assert(wide.rows[i].cols == a.rows[i].cols);
        assert(keep(i));
    }
}

// ---- One row of the result
/// A term that is read is worth one value on a row.
pub proof fn lemma_one_worth(w: World, term: Term, x: means::Term, there: Scope, a: Value, b: Value)
    requires
        says_term(term.formal(), x),
        worth(w, term, there, a),
        worth(w, term, there, b),
    ensures
        a == b,
{
    reveal(crate::told::gives);
    assert(term_gives(w, x, there, a) && term_gives(w, x, there, b));
    assert(crate::told::alike(there, there));
}

/// What each column of the row that the assignments read holds.
pub open spec fn holds_made(
    group: Group,
    row: Record,
    one_row: Record,
    comes: spec_fn(int) -> Value,
) -> bool {
    &&& forall|a: int|
        0 <= a < group.aggs@.len() ==> value_at(one_row, (#[trigger] group.aggs@[a]).column@)
            == comes(a)
    &&& forall|name: Text|
        !is_column(group.aggs@, name) ==> #[trigger] value_at(one_row, name) == value_at(row, name)
}

/// The map after the node gives each column of an aggregate what it comes to.
#[verifier::spinoff_prover]
proof fn lemma_made_row(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k0: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    found: Seq<Value>,
    ms: Seq<means::Aggregate>,
    row: Record,
    first: Seq<Value>,
    comes: spec_fn(int) -> Value,
)
    requires
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
        first.len() == made.len(),
        forall|a: int|
            0 <= a < group.aggs@.len() && d.terms_of[a] is Some ==> first[d.spot[a]]
                == #[trigger] comes(a),
        forall|a: int|
            0 <= a < group.aggs@.len() && d.terms_of[a] is None ==> #[trigger] comes(a) == value_at(
                row,
                group.aggs@[a].column@,
            ),
    ensures
        holds_made(group, row, over(row, values_set(made, first)), comes),
{
    let n = group.aggs@.len();
    lemma_group_names(group);
    assert forall|m: int, l: int| 0 <= m < l < made.len() implies (#[trigger] made[m]).0@ != (
    #[trigger] made[l]).0@ by {
        let (a, b) = (d.whose[m], d.whose[l]);
        assert(a < b);
        assert(group.aggs@[a].column@ != group.aggs@[b].column@);
    }
    let one_row = over(row, values_set(made, first));
    assert forall|a: int| 0 <= a < n implies value_at(one_row, (#[trigger] group.aggs@[a]).column@)
        == comes(a) by {
        let column = group.aggs@[a].column@;
        lemma_set_over(row, made, first, column);
        if d.terms_of[a] is Some {
            let m = d.spot[a];
            assert(d.whose[m] == a);
            assert(made[m].0@ == column);
        } else {
            assert forall|m: int| 0 <= m < made.len() implies (#[trigger] made[m]).0@ != column by {
                let b = d.whose[m];
                assert(d.terms_of[b] == Some(made[m].1));
                if a < b {
                    assert(group.aggs@[a].column@ != group.aggs@[b].column@);
                } else {
                    assert(group.aggs@[b].column@ != group.aggs@[a].column@);
                }
            }
        }
    }
    assert forall|name: Text| !is_column(group.aggs@, name) implies #[trigger] value_at(
        one_row,
        name,
    ) == value_at(row, name) by {
        lemma_set_over(row, made, first, name);
        assert forall|m: int| 0 <= m < made.len() implies (#[trigger] made[m]).0@ != name by {
            let b = d.whose[m];
            assert(group.aggs@[b].column@ == made[m].0@);
        }
    }
}

/// A name that the node gives under no key and no aggregate holds nothing.
proof fn lemma_no_column(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k0: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    found: Seq<Value>,
    ms: Seq<means::Aggregate>,
    name: Text,
)
    requires
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(aggs, ms),
        !is_column(group.aggs@, name),
        !is_ours(name) || seen(name),
    ensures
        !aggs_named(ms).contains(name),
{
    if aggs_named(ms).contains(name) {
        let n = group.aggs@.len();
        let y = choose|y: int| 0 <= y < ms.len() && aggs_named(ms)[y] == name;
        let b = lemma_owner(d.aat, n, aggs.len(), y);
        lemma_drafted_at(names, of, terms, k0, group, values, aggs, made, d, w, found, ms, b);
        let (_, part) = lemma_part(names, of, terms, k0, group, values, aggs, made, d, w, ms, b);
        assert(part[y - d.aat[b]] == ms[y]);
        assert(own_column(b as nat, group.aggs@[b].column@, part[y - d.aat[b]].name));
        if name != group.aggs@[b].column@ {
            lemma_beside_column(b as nat, group.aggs@[b].column@, name);
        }
    }
}

/// The row that the assignments read is as the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_inner(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k0: Knows,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    found: Seq<Value>,
    mid: Tuples,
    ms: Seq<means::Aggregate>,
    sub: Seq<int>,
    nodes: Tuples,
    rep: int,
    j: int,
    partial: bool,
    row: Record,
    one_row: Record,
    comes: spec_fn(int) -> Value,
)
    requires
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
        neat(k0),
        may_be_put(k0, k),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(aggs, ms),
        0 <= rep < mid.len(),
        rows_of(keys_read(hunted(ground(w), of), group.by@, found), mid, partial, rep, sub),
        group_holds(
            w,
            set_names(group.by@),
            keys_read(hunted(ground(w), of), group.by@, found)(mid[rep].row),
            ms,
            mid,
            sub,
            row,
        ),
        holds_made(group, row, one_row, comes),
        forall|a: int|
            0 <= a < group.aggs@.len() && allowed(
                flow_of(hunted(ground(w), of), k0, mid),
                group.aggs@[a],
            ) ==> gives(
                hunted(ground(w), of),
                group.aggs@[a].gives,
                found,
                flow_of(hunted(ground(w), of), k0, mid),
                read_rows(
                    hunted(ground(w), of),
                    group.aggs@[a].when@,
                    found,
                    flow_of(hunted(ground(w), of), k0, mid),
                    sub,
                ),
                #[trigger] comes(a),
            ),
        forall|a: int|
            0 <= a < group.aggs@.len() && !allowed(
                flow_of(hunted(ground(w), of), k0, mid),
                group.aggs@[a],
            ) ==> unsaid(hunted(ground(w), of), group.aggs@[a], row, #[trigger] comes(a)),
    ensures
        inner_row(
            hunted(ground(w), of),
            group,
            found,
            flow_of(hunted(ground(w), of), k, mid),
            partial,
            rep,
            without_ours(one_row),
        ),
{
    let s = hunted(ground(w), of);
    let n = group.aggs@.len();
    let wide = flow_of(s, k, mid);
    let read = keys_read(s, group.by@, found);
    let less = without_ours(one_row);
    lemma_group_names(group);
    lemma_without_ours(one_row);
    assert forall|b: int| 0 <= b < group.by@.len() implies value_at(
        less,
        (#[trigger] group.by@[b]).name@,
    ) == shown_key(s, found, wide, rep, group.by@[b]) by {
        let name = group.by@[b].name@;
        assert(!is_ours(name));
        assert(!is_column(group.aggs@, name)) by {
            if is_column(group.aggs@, name) {
                let a = choose|a: int| 0 <= a < n && (#[trigger] group.aggs@[a]).column@ == name;
                assert(group.by@[b].name@ != group.aggs@[a].column@);
            }
        }
        assert(value_at(one_row, name) == value_at(row, name));
        assert(set_names(group.by@)[b] == name);
        assert(wide.rows[rep].cols == mid[rep].row);
        assert(value_at(row, set_names(group.by@)[b]) == opentide_semantics::keys::with_ints(
            opentide_semantics::value::one(read(mid[rep].row)[b]),
        ));
    }
    assert forall|a: int| 0 <= a < n && allowed(wide, #[trigger] group.aggs@[a]) implies of_group(
        s,
        group.by@,
        group.aggs@[a],
        found,
        wide,
        partial,
        rep,
        value_at(less, group.aggs@[a].column@),
    ) by {
        let agg = group.aggs@[a];
        let column = agg.column@;
        lemma_agg_column(column);
        let v = comes(a);
        assert(value_at(one_row, column) == v);
        assert(value_at(less, column) == v);
        let before = flow_of(s, k0, mid);
        assert(allowed(before, agg));
        let some = read_rows(s, agg.when@, found, before, sub);
        lemma_members(w, s, group.by@, agg.when@, found, k0, k, mid, partial, rep, sub);
        lemma_gives_put(s, agg, found, k0, k, mid, some, v);
        assert(members(s, group.by@, agg.when@, found, wide, partial, rep, some));
    }
    assert forall|a: int| 0 <= a < n && !allowed(wide, #[trigger] group.aggs@[a]) implies of_engine(
        s,
        group.by@,
        group.aggs@[a],
        found,
        wide,
        rep,
        value_at(less, group.aggs@[a].column@),
    ) by {
        let agg = group.aggs@[a];
        lemma_agg_column(agg.column@);
        let v = comes(a);
        assert(value_at(one_row, agg.column@) == v);
        assert(value_at(less, agg.column@) == v);
        assert(!allowed(flow_of(s, k0, mid), agg));
        assert(has_keys(s, group.by@, found, wide, rep, row)) by {
            assert forall|b: int| 0 <= b < group.by@.len() implies value_at(
                row,
                (#[trigger] group.by@[b]).name@,
            ) == shown_key(s, found, wide, rep, group.by@[b]) by {
                let name = group.by@[b].name@;
                assert(set_names(group.by@)[b] == name);
                assert(wide.rows[rep].cols == mid[rep].row);
            }
        }
        assert(unsaid(s, agg, row, v));
    }
    assert forall|name: Text|
        !is_key(group.by@, name) && !is_column(group.aggs@, name) implies #[trigger] value_at(
        less,
        name,
    ) is Missing by {
        if !is_ours(name) {
            assert(value_at(one_row, name) == value_at(row, name));
            assert(!set_names(group.by@).contains(name)) by {
                if set_names(group.by@).contains(name) {
                    let b = choose|b: int|
                        0 <= b < set_names(group.by@).len() && set_names(group.by@)[b] == name;
                    assert(group.by@[b].name@ == name);
                }
            }
            lemma_no_column(names, of, terms, k0, group, values, aggs, made, d, w, found, ms, name);
            assert(value_at(row, name) == Value::Missing);
        }
    }
}

/// The row of the result is as the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_outer(
    s: Hunted,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    group: Group,
    after: Seq<(String, Term)>,
    found: Seq<Value>,
    wide: Flow,
    ms: Seq<means::Aggregate>,
    row: Record,
    one_row: Record,
    full: Record,
    w: World,
    k0: Knows,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
)
    requires
        s == hunted(ground(w), of),
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        assigns(names, of, terms, group, after),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(aggs, ms),
        forall|name: Text|
            !set_names(group.by@).contains(name) && !aggs_named(ms).contains(name)
                ==> #[trigger] value_at(row, name) == Value::Missing,
        forall|name: Text|
            !is_column(group.aggs@, name) ==> #[trigger] value_at(one_row, name) == value_at(
                row,
                name,
            ),
        full == over(
            one_row,
            values_set(
                after,
                Seq::new(
                    after.len(),
                    |i: int| core_meaning::kept(on(s, one_row, found), group.after@[i].value),
                ),
            ),
        ),
    ensures
        outer_row(s, group, found, wide, without_ours(one_row), full),
{
    let n = group.aggs@.len();
    let less = without_ours(one_row);
    let then = Seq::new(
        after.len(),
        |i: int| core_meaning::kept(on(s, one_row, found), group.after@[i].value),
    );
    lemma_group_names(group);
    lemma_without_ours(one_row);
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies (#[trigger] after[i]).0@ != (
    #[trigger] after[j]).0@ by {
        assert(group.after@[i].name@ != group.after@[j].name@);
    }
    assert forall|name: Text|
        (forall|i: int|
            0 <= i < after.len() ==> (#[trigger] after[i]).0@ != name) implies #[trigger] value_at(
        full,
        name,
    ) == value_at(one_row, name) by {
        lemma_set_over(one_row, after, then, name);
    }
    assert forall|i: int| 0 <= i < group.after@.len() implies value_at(
        full,
        (#[trigger] group.after@[i]).name@,
    ) == core_meaning::kept(on(s, less, found), group.after@[i].value) by {
        assert(after[i].0@ == group.after@[i].name@);
        lemma_set_over(one_row, after, then, group.after@[i].name@);
        assert(value_at(full, after[i].0@) == then[i]);
        lemma_kept_alike(on(s, one_row, found), less, group.after@[i].value);
        assert(super::rows_told::of_row(on(s, one_row, found), less) == on(s, less, found));
    }
    assert forall|i: int|
        0 <= i < group.names@.len() && !is_set_after(
            group.after@,
            (#[trigger] group.names@[i])@,
        ) implies value_at(full, group.names@[i]@) == value_at(less, group.names@[i]@) by {
        let name = group.names@[i]@;
        assert(has_named(group.names@, name));
        assert(!is_ours(name));
        assert forall|x: int| 0 <= x < after.len() implies (#[trigger] after[x]).0@ != name by {
            assert(after[x].0@ == group.after@[x].name@);
        }
        assert(value_at(full, name) == value_at(one_row, name));
    }
    assert forall|name: Text|
        seen(name) && !super::meaning::groups::is_named(
            group.names@,
            name,
        ) implies #[trigger] value_at(full, name) is Missing by {
        assert forall|x: int| 0 <= x < after.len() implies (#[trigger] after[x]).0@ != name by {
            assert(after[x].0@ == group.after@[x].name@);
            assert(has_named(group.names@, group.after@[x].name@));
        }
        assert(value_at(full, name) == value_at(one_row, name));
        assert(!is_column(group.aggs@, name)) by {
            if is_column(group.aggs@, name) {
                let a = choose|a: int| 0 <= a < n && (#[trigger] group.aggs@[a]).column@ == name;
                assert(has_named(group.names@, group.aggs@[a].column@) || starts(
                    group.aggs@[a].column@,
                    "$agg"@,
                ));
                reveal_strlit("$agg");
                reveal_strlit("$time");
                if starts(name, "$agg"@) {
                    assert(name.take("$agg"@.len() as int)[0] == name[0]);
                    assert(name.take("$agg"@.len() as int)[1] == name[1]);
                    assert("$time"@[1] == 't');
                }
            }
        }
        assert(value_at(one_row, name) == value_at(row, name));
        assert(!set_names(group.by@).contains(name)) by {
            if set_names(group.by@).contains(name) {
                let b = choose|b: int|
                    0 <= b < set_names(group.by@).len() && set_names(group.by@)[b] == name;
                assert(group.by@[b].name@ == name);
                assert(has_named(group.names@, group.by@[b].name@));
            }
        }
        lemma_no_column(names, of, terms, k0, group, values, aggs, made, d, w, found, ms, name);
        assert(value_at(row, name) == Value::Missing);
    }
}

// ---- The node and the two maps after it
/// Whether the terms of the assignments after the aggregates are theirs.
pub open spec fn assigns(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    group: Group,
    after: Seq<(String, Term)>,
) -> bool {
    &&& after.len() == group.after@.len()
    &&& forall|k: int|
        0 <= k < after.len() ==> (#[trigger] after[k]).0@ == group.after@[k].name@ && is_kept(
            names,
            of,
            terms,
            after[k].1,
            group.after@[k].value,
        )
}

/// The `group` node, the map that makes the aggregates and the map of the assignments are what
/// `group` makes of a table.
pub proof fn lemma_grouped(
    to: formal::Json,
    mapped: formal::Json,
    node: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    group: Group,
    k0: Knows,
    k: Knows,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<nat>,
    made: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
    d: Drafts,
)
    requires
        makes(
            node,
            from,
            names,
            terms,
            grouped_so(of, stage.windows@, group.by@, k0, k, values, aggs, most),
        ),
        is_with(mapped, node, made),
        is_with(to, mapped, after),
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        assigns(names, of, terms, group, after),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
        stage.does == Does::Group(group),
        neat(k0),
        may_be_put(k0, k),
        most == if group.by@.len() > 0 && !of.nolimit {
            Some(100_000nat)
        } else {
            None::<nat>
        },
    ensures
        makes(to, from, names, terms, commands(of, stage, k0, after_knows(k, Does::Group(group)))),
{
    let so = grouped_so(of, stage.windows@, group.by@, k0, k, values, aggs, most);
    let does = commands(of, stage, k0, after_knows(k, Does::Group(group)));
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        let (pm, atm) = lemma_under(to, mapped, after, p, at);
        let (pg, atg) = lemma_under(mapped, node, made, pm, atm);
        assert(made_at(w, pg, atg, from, found, so));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(
                rows,
            ) ==> (gives_table(w, pg, atg) matches Ok(out) && so(w, found, rows, out)));
        if gives_table(w, q, here) is Ok {
            let rows = gives_table(w, q, here)->Ok_0;
            let nodes = gives_table(w, pg, atg)->Ok_0;
            assert(so(w, found, rows, nodes));
            let (mid, ms, reps, subs) = choose|
                mid: Tuples,
                ms: Seq<means::Aggregate>,
                reps: Seq<int>,
                subs: Seq<Seq<int>>,
            | #[trigger]
                grouped_at(
                    w,
                    of,
                    stage.windows@,
                    group.by@,
                    k0,
                    k,
                    values,
                    aggs,
                    most,
                    found,
                    rows,
                    nodes,
                    mid,
                    ms,
                    reps,
                    subs,
                );
            lemma_one_command(
                to,
                mapped,
                node,
                names,
                terms,
                of,
                stage,
                group,
                k0,
                k,
                values,
                aggs,
                most,
                made,
                after,
                d,
                w,
                p,
                at,
                pm,
                atm,
                pg,
                atg,
                found,
                rows,
                nodes,
                mid,
                ms,
                reps,
                subs,
            );
        }
        assert(says_plan(from, q) && gives_table(w, q, here) == gives_table(w, q, here));
    }
}

/// What a value that an aggregate comes to is worth.
proof fn lemma_comes_becomes(
    w: World,
    s: Hunted,
    k: Knows,
    group: Group,
    found: Seq<Value>,
    d: Drafts,
    mid: Tuples,
    subs: Seq<Seq<int>>,
    node: Tuples,
    a: int,
    j: int,
    v: Value,
)
    ensures
        comes_to(w, s, k, group, found, d, mid, subs, node, a, j, v) ==> becomes(
            w,
            d.terms_of[a],
            group.aggs@[a].column@,
            node[j].row,
            v,
        ),
{
}

/// A value that an aggregate comes to on the row of a group.
pub open spec fn value_of(
    w: World,
    s: Hunted,
    k: Knows,
    group: Group,
    found: Seq<Value>,
    d: Drafts,
    mid: Tuples,
    subs: Seq<Seq<int>>,
    node: Tuples,
    a: int,
    j: int,
) -> Value {
    choose|v: Value| #[trigger] comes_to(w, s, k, group, found, d, mid, subs, node, a, j, v)
}

/// The aggregate of a column of the map, and its term.
proof fn lemma_whose(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    m: int,
)
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
        0 <= m < made.len(),
    ensures
        d.whose.len() == made.len(),
        0 <= d.whose[m] < group.aggs@.len(),
        d.terms_of[d.whose[m]] == Some(made[m].1),
{
    let a = d.whose[m];
}

/// The column of the map of an aggregate that has one.
proof fn lemma_spot(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    group: Group,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    a: int,
)
    requires
        drafts(names, of, terms, k, group, group.aggs@.len(), values, aggs, made, d),
        0 <= a < group.aggs@.len(),
        d.terms_of[a] is Some,
    ensures
        0 <= d.spot[a] < made.len(),
        d.whose[d.spot[a]] == a,
        d.terms_of[a] == Some(made[d.spot[a]].1),
{
    let m = d.spot[a];
    let b = d.whose[m];
}

/// The map after the node leaves every other column.
proof fn lemma_made_elsewhere(
    group: Group,
    row: Record,
    one_row: Record,
    comes: spec_fn(int) -> Value,
)
    requires
        holds_made(group, row, one_row, comes),
    ensures
        forall|name: Text|
            !is_column(group.aggs@, name) ==> #[trigger] value_at(one_row, name) == value_at(
                row,
                name,
            ),
{
}

/// The row of a group holds no name but those of its keys and its aggregates.
proof fn lemma_others_missing(
    w: World,
    names: Seq<Text>,
    values: Seq<Value>,
    ms: Seq<means::Aggregate>,
    rows: Tuples,
    members: Seq<int>,
    row: Record,
)
    requires
        group_holds(w, names, values, ms, rows, members, row),
    ensures
        forall|name: Text|
            !names.contains(name) && !aggs_named(ms).contains(name) ==> #[trigger] value_at(
                row,
                name,
            ) == Value::Missing,
{
}

/// What a column becomes, its term is worth on the row.
proof fn lemma_becomes_worth(
    w: World,
    term: Term,
    column: Text,
    row: Record,
    there: Scope,
    v: Value,
)
    requires
        becomes(w, Some(term), column, row, v),
        plain(there),
        there.row == row,
    ensures
        worth(w, term, there, v),
{
    let some = Some(term);
    assert(some->Some_0 == term);
    assert(plain(there) && there.row == row);
    assert(worth(w, some->Some_0, there, v));
}

/// What a node gives of the group at `j`.
pub proof fn lemma_gave_group(
    w: World,
    names: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
    ms: Seq<means::Aggregate>,
    most: Option<nat>,
    rows: Tuples,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
    out: Tuples,
    j: int,
)
    requires
        node_gave(w, names, values, ms, most, rows, reps, subs, out),
        0 <= j < out.len(),
    ensures
        0 <= reps[j] < rows.len(),
        rows_of(values, rows, past_most(values, rows, reps, most), reps[j], subs[j]),
        group_holds(w, names, values(rows[reps[j]].row), ms, rows, subs[j], out[j].row),
{
    hide(rows_of);
    hide(group_holds);
}

/// What the columns of the aggregates are on the row of the group at `j`.
#[verifier::spinoff_prover]
proof fn lemma_row_values(
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    group: Group,
    k0: Knows,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    made: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    found: Seq<Value>,
    mid: Tuples,
    subs: Seq<Seq<int>>,
    nodes: Tuples,
    built: Seq<(Text, means::Term)>,
    atm: Scope,
    i: int,
    j: int,
    first: Seq<Value>,
    here_value: spec_fn(int) -> Value,
)
    requires
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        plain(atm),
        0 <= i < nodes.len(),
        0 <= j < nodes.len(),
        nodes[i].row == nodes[j].row,
        made.len() > 0 ==> built.len() == made.len() && forall|m: int|
            0 <= m < made.len() ==> says_term((#[trigger] made[m]).1.formal(), built[m].1),
        forall|a: int, x: int|
            0 <= a < group.aggs@.len() && 0 <= x < nodes.len() ==> comes_to(
                w,
                hunted(ground(w), of),
                k0,
                group,
                found,
                d,
                mid,
                subs,
                nodes,
                a,
                x,
                #[trigger] value_of(
                    w,
                    hunted(ground(w), of),
                    k0,
                    group,
                    found,
                    d,
                    mid,
                    subs,
                    nodes,
                    a,
                    x,
                ),
            ),
        first == Seq::new(
            made.len(),
            |m: int|
                value_of(
                    w,
                    hunted(ground(w), of),
                    k0,
                    group,
                    found,
                    d,
                    mid,
                    subs,
                    nodes,
                    d.whose[m],
                    i,
                ),
        ),
        here_value == |a: int|
            value_of(w, hunted(ground(w), of), k0, group, found, d, mid, subs, nodes, a, j),
    ensures
        forall|a: int|
            0 <= a < group.aggs@.len() && d.terms_of[a] is Some ==> first[d.spot[a]]
                == #[trigger] here_value(a),
        forall|a: int|
            0 <= a < group.aggs@.len() && d.terms_of[a] is None ==> #[trigger] here_value(a)
                == value_at(nodes[j].row, group.aggs@[a].column@),
        forall|a: int|
            0 <= a < group.aggs@.len() && allowed(
                flow_of(hunted(ground(w), of), k0, mid),
                group.aggs@[a],
            ) ==> gives(
                hunted(ground(w), of),
                group.aggs@[a].gives,
                found,
                flow_of(hunted(ground(w), of), k0, mid),
                read_rows(
                    hunted(ground(w), of),
                    group.aggs@[a].when@,
                    found,
                    flow_of(hunted(ground(w), of), k0, mid),
                    subs[j],
                ),
                #[trigger] here_value(a),
            ),
        forall|a: int|
            0 <= a < group.aggs@.len() && !allowed(
                flow_of(hunted(ground(w), of), k0, mid),
                group.aggs@[a],
            ) ==> unsaid(
                hunted(ground(w), of),
                group.aggs@[a],
                nodes[j].row,
                #[trigger] here_value(a),
            ),
{
    hide(drafts);
    hide(gives);
    hide(allowed);
    hide(read_rows);
    let s = hunted(ground(w), of);
    let n = group.aggs@.len();
    let row = nodes[j].row;
    assert forall|a: int| 0 <= a < n implies comes_to(
        w,
        s,
        k0,
        group,
        found,
        d,
        mid,
        subs,
        nodes,
        a,
        j,
        #[trigger] here_value(a),
    ) by {
        assert(comes_to(
            w,
            s,
            k0,
            group,
            found,
            d,
            mid,
            subs,
            nodes,
            a,
            j,
            value_of(w, s, k0, group, found, d, mid, subs, nodes, a, j),
        ));
    }
    assert forall|a: int| 0 <= a < n && d.terms_of[a] is Some implies first[d.spot[a]]
        == #[trigger] here_value(a) by {
        lemma_spot(names, of, terms, k0, group, values, aggs, made, d, a);
        let m = d.spot[a];
        let there_value = value_of(w, s, k0, group, found, d, mid, subs, nodes, a, i);
        assert(first[m] == there_value);
        assert(comes_to(w, s, k0, group, found, d, mid, subs, nodes, a, i, there_value));
        assert(comes_to(w, s, k0, group, found, d, mid, subs, nodes, a, j, here_value(a)));
        // One term on one row is worth one value.
        assert(says_term(made[m].1.formal(), built[m].1));
        let there = Scope { row, ..atm };
        let column = group.aggs@[a].column@;
        assert(plain(there));
        lemma_comes_becomes(w, s, k0, group, found, d, mid, subs, nodes, a, i, there_value);
        lemma_comes_becomes(w, s, k0, group, found, d, mid, subs, nodes, a, j, here_value(a));
        lemma_becomes_worth(w, made[m].1, column, row, there, there_value);
        lemma_becomes_worth(w, made[m].1, column, row, there, here_value(a));
        lemma_one_worth(w, made[m].1, built[m].1, there, there_value, here_value(a));
    }
    assert forall|a: int| 0 <= a < n && d.terms_of[a] is None implies #[trigger] here_value(a)
        == value_at(row, group.aggs@[a].column@) by {
        assert(comes_to(w, s, k0, group, found, d, mid, subs, nodes, a, j, here_value(a)));
    }
    assert forall|a: int|
        0 <= a < group.aggs@.len() && allowed(flow_of(s, k0, mid), group.aggs@[a]) implies gives(
        s,
        group.aggs@[a].gives,
        found,
        flow_of(s, k0, mid),
        read_rows(s, group.aggs@[a].when@, found, flow_of(s, k0, mid), subs[j]),
        #[trigger] here_value(a),
    ) by {
        assert(comes_to(w, s, k0, group, found, d, mid, subs, nodes, a, j, here_value(a)));
    }
    assert forall|a: int|
        0 <= a < group.aggs@.len() && !allowed(flow_of(s, k0, mid), group.aggs@[a]) implies unsaid(
        s,
        group.aggs@[a],
        row,
        #[trigger] here_value(a),
    ) by {
        assert(comes_to(w, s, k0, group, found, d, mid, subs, nodes, a, j, here_value(a)));
    }
}

/// The row of the group at `j`, before and after the assignments. The map gave it the values of
/// the group at `i`, which has the same row.
#[verifier::spinoff_prover]
proof fn lemma_row(
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    group: Group,
    k0: Knows,
    k: Knows,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<nat>,
    made: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    found: Seq<Value>,
    mid: Tuples,
    ms: Seq<means::Aggregate>,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
    nodes: Tuples,
    built: Seq<(Text, means::Term)>,
    atm: Scope,
    i: int,
    j: int,
    partial: bool,
    first: Seq<Value>,
    one_row: Record,
    full: Record,
)
    requires
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        assigns(names, of, terms, group, after),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
        neat(k0),
        may_be_put(k0, k),
        plain(atm),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(aggs, ms),
        node_gave(
            w,
            set_names(group.by@),
            keys_read(hunted(ground(w), of), group.by@, found),
            ms,
            most,
            mid,
            reps,
            subs,
            nodes,
        ),
        0 <= i < nodes.len(),
        0 <= j < nodes.len(),
        nodes[i].row == nodes[j].row,
        partial == past_most(keys_read(hunted(ground(w), of), group.by@, found), mid, reps, most),
        made.len() > 0 ==> built.len() == made.len() && forall|m: int|
            0 <= m < made.len() ==> says_term((#[trigger] made[m]).1.formal(), built[m].1),
        forall|a: int, x: int|
            0 <= a < group.aggs@.len() && 0 <= x < nodes.len() ==> comes_to(
                w,
                hunted(ground(w), of),
                k0,
                group,
                found,
                d,
                mid,
                subs,
                nodes,
                a,
                x,
                #[trigger] value_of(
                    w,
                    hunted(ground(w), of),
                    k0,
                    group,
                    found,
                    d,
                    mid,
                    subs,
                    nodes,
                    a,
                    x,
                ),
            ),
        first == Seq::new(
            made.len(),
            |m: int|
                value_of(
                    w,
                    hunted(ground(w), of),
                    k0,
                    group,
                    found,
                    d,
                    mid,
                    subs,
                    nodes,
                    d.whose[m],
                    i,
                ),
        ),
        one_row == over(nodes[j].row, values_set(made, first)),
        full == over(
            one_row,
            values_set(
                after,
                Seq::new(
                    after.len(),
                    |x: int|
                        core_meaning::kept(
                            on(hunted(ground(w), of), one_row, found),
                            group.after@[x].value,
                        ),
                ),
            ),
        ),
    ensures
        inner_row(
            hunted(ground(w), of),
            group,
            found,
            flow_of(hunted(ground(w), of), k, mid),
            partial,
            reps[j],
            without_ours(one_row),
        ),
        outer_row(
            hunted(ground(w), of),
            group,
            found,
            flow_of(hunted(ground(w), of), k, mid),
            without_ours(one_row),
            full,
        ),
{
    hide(drafts);
    hide(inner_row);
    hide(outer_row);
    hide(gives);
    hide(allowed);
    hide(read_rows);
    hide(holds_made);
    hide(gave);
    hide(node_gave);
    hide(rows_of);
    hide(group_holds);
    hide(comes_to);
    hide(value_of);
    let s = hunted(ground(w), of);
    let read = keys_read(s, group.by@, found);
    let n = group.aggs@.len();
    let row = nodes[j].row;
    let wide = flow_of(s, k, mid);
    lemma_gave_group(w, set_names(group.by@), read, ms, most, mid, reps, subs, nodes, j);
    let here_value = |a: int| value_of(w, s, k0, group, found, d, mid, subs, nodes, a, j);
    lemma_row_values(
        names,
        terms,
        of,
        group,
        k0,
        values,
        aggs,
        made,
        d,
        w,
        found,
        mid,
        subs,
        nodes,
        built,
        atm,
        i,
        j,
        first,
        here_value,
    );
    lemma_made_row(
        names,
        of,
        terms,
        k0,
        group,
        values,
        aggs,
        made,
        d,
        w,
        found,
        ms,
        row,
        first,
        here_value,
    );
    lemma_inner(
        w,
        names,
        of,
        terms,
        k0,
        k,
        group,
        values,
        aggs,
        made,
        d,
        found,
        mid,
        ms,
        subs[j],
        nodes,
        reps[j],
        j,
        partial,
        row,
        one_row,
        here_value,
    );
    lemma_made_elsewhere(group, row, one_row, here_value);
    lemma_others_missing(w, set_names(group.by@), read(mid[reps[j]].row), ms, mid, subs[j], row);
    lemma_outer(
        s,
        names,
        of,
        terms,
        group,
        after,
        found,
        wide,
        ms,
        row,
        one_row,
        full,
        w,
        k0,
        values,
        aggs,
        made,
        d,
    );
}

/// The same at one place, for one table before the command.
#[verifier::spinoff_prover]
proof fn lemma_one_command(
    to: formal::Json,
    mapped: formal::Json,
    node: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    group: Group,
    k0: Knows,
    k: Knows,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<nat>,
    made: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
    d: Drafts,
    w: World,
    p: means::Plan,
    at: Scope,
    pm: means::Plan,
    atm: Scope,
    pg: means::Plan,
    atg: Scope,
    found: Seq<Value>,
    rows: Tuples,
    nodes: Tuples,
    mid: Tuples,
    ms: Seq<means::Aggregate>,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
)
    requires
        is_with(mapped, node, made),
        is_with(to, mapped, after),
        says_plan(to, p),
        says_plan(mapped, pm),
        plain(at),
        plain(atm),
        reads_set(p, after),
        after.len() == 0 ==> pm == p && atm == at,
        after.len() > 0 ==> (p matches means::Plan::Map { input, set: built, keep, drop } && *input
            == pm && atm == at.part(0) && keep is None && drop.names.len() == 0 && drop.like.len()
            == 0 && built.len() == after.len() && forall|i: int|
            0 <= i < built.len() ==> (#[trigger] built[i]).0 == after[i].0@),
        reads_set(pm, made),
        made.len() == 0 ==> pg == pm && atg == atm,
        made.len() > 0 ==> (pm matches means::Plan::Map { input, set: built, keep, drop } && *input
            == pg && atg == atm.part(0) && keep is None && drop.names.len() == 0 && drop.like.len()
            == 0 && built.len() == made.len() && forall|i: int|
            0 <= i < built.len() ==> (#[trigger] built[i]).0 == made[i].0@),
        gives_table(w, pg, atg) == Ok::<Tuples, opentide_semantics::env::Stop>(nodes),
        drafts(names, of, terms, k0, group, group.aggs@.len(), values, aggs, made, d),
        assigns(names, of, terms, group, after),
        group_read(group),
        !unusable(group.names@.map_values(|n: String| n@)),
        stage.does == Does::Group(group),
        neat(k0),
        may_be_put(k0, k),
        most == if group.by@.len() > 0 && !of.nolimit {
            Some(100_000nat)
        } else {
            None::<nat>
        },
        carries(w, names),
        found_at(w, terms, found),
        grouped_at(
            w,
            of,
            stage.windows@,
            group.by@,
            k0,
            k,
            values,
            aggs,
            most,
            found,
            rows,
            nodes,
            mid,
            ms,
            reps,
            subs,
        ),
    ensures
        gives_table(w, p, at) matches Ok(out) && commands(
            of,
            stage,
            k0,
            after_knows(k, Does::Group(group)),
        )(w, found, rows, out),
{
    hide(drafts);
    hide(inner_row);
    hide(outer_row);
    hide(comes_to);
    hide(gives);
    hide(gave);
    hide(group_holds);
    hide(rows_of);
    let s = hunted(ground(w), of);
    let read = keys_read(s, group.by@, found);
    let n = group.aggs@.len();
    lemma_group_names(group);
    // What the map after the node makes.
    assert forall|a: int, j: int| 0 <= a < n && 0 <= j < nodes.len() implies comes_to(
        w,
        s,
        k0,
        group,
        found,
        d,
        mid,
        subs,
        nodes,
        a,
        j,
        #[trigger] value_of(w, s, k0, group, found, d, mid, subs, nodes, a, j),
    ) by {
        lemma_comes_to(
            names,
            of,
            terms,
            k0,
            group,
            values,
            aggs,
            made,
            d,
            w,
            found,
            most,
            mid,
            ms,
            reps,
            subs,
            nodes,
            a,
            j,
        );
    }
    let good = |row: Record|
        exists|j: int| 0 <= j < nodes.len() && (#[trigger] nodes[j]).row == row;
    let place = |row: Record|
        choose|j: int| 0 <= j < nodes.len() && (#[trigger] nodes[j]).row == row;
    let first = |row: Record|
        Seq::new(
            made.len(),
            |m: int| value_of(w, s, k0, group, found, d, mid, subs, nodes, d.whose[m], place(row)),
        );
    assert forall|there: Scope, m: int|
        plain(there) && good(there.row) && 0 <= m < made.len() implies #[trigger] worth(
        w,
        made[m].1,
        there,
        first(there.row)[m],
    ) by {
        lemma_whose(names, of, terms, k0, group, values, aggs, made, d, m);
        let (a, j) = (d.whose[m], place(there.row));
        assert(0 <= j < nodes.len() && nodes[j].row == there.row);
        let v = value_of(w, s, k0, group, found, d, mid, subs, nodes, a, j);
        lemma_comes_becomes(w, s, k0, group, found, d, mid, subs, nodes, a, j, v);
        assert(comes_to(
            w,
            s,
            k0,
            group,
            found,
            d,
            mid,
            subs,
            nodes,
            a,
            j,
            value_of(w, s, k0, group, found, d, mid, subs, nodes, a, j),
        ));
        assert(first(there.row)[m] == v);
        lemma_becomes_worth(w, made[m].1, group.aggs@[a].column@, nodes[j].row, there, v);
    }
    assert forall|i: int| 0 <= i < nodes.len() implies good(#[trigger] nodes[i].row) by {}
    lemma_with_rows(w, mapped, node, made, pm, atm, pg, atg, first, good, nodes);
    let ones = set_rows(nodes, made, first);
    // What the assignments make.
    let then = |row: Record|
        Seq::new(
            after.len(),
            |i: int| core_meaning::kept(on(s, row, found), group.after@[i].value),
        );
    let any = |row: Record| true;
    assert forall|there: Scope, i: int|
        plain(there) && any(there.row) && 0 <= i < after.len() implies #[trigger] worth(
        w,
        after[i].1,
        there,
        then(there.row)[i],
    ) by {
        assert(is_kept(names, of, terms, after[i].1, group.after@[i].value));
        assert(found_at(w, terms, found));
    }
    lemma_with_rows(w, to, mapped, after, p, at, pm, atm, then, any, ones);
    let out = set_rows(ones, after, then);
    // The row that the assignments read, and the row of the result.
    let inner = Seq::new(nodes.len(), |j: int| without_ours(ones[j].row));
    let flow = flow_of(s, after_knows(k, Does::Group(group)), out);
    let wide = flow_of(s, k, mid);
    lemma_groups_are(
        w,
        s,
        group.by@,
        found,
        k,
        set_names(group.by@),
        ms,
        most,
        mid,
        reps,
        subs,
        nodes,
    );
    let partial = is_partial(s, group.by@, found, wide, reps);
    assert forall|j: int| 0 <= j < flow.rows.len() implies {
        &&& inner_row(s, group, found, wide, partial, reps[j], #[trigger] inner[j])
        &&& outer_row(s, group, found, wide, inner[j], flow.rows[j].cols)
        &&& flow.rows[j].rank == group_rank(s, group.by@, flow.rows[j].cols)
    } by {
        let row = nodes[j].row;
        let one_row = ones[j].row;
        let full = out[j].row;
        assert(flow.rows[j].cols == full);
        assert(one_row == over(row, values_set(made, first(row))));
        assert(full == over(one_row, values_set(after, then(one_row))));
        assert(inner[j] == without_ours(one_row));
        assert(good(row)) by {
            assert(nodes[j].row == row);
        }
        let i = place(row);
        assert(0 <= i < nodes.len() && nodes[i].row == row);
        assert(first(row) =~= Seq::new(
            made.len(),
            |m: int| value_of(w, s, k0, group, found, d, mid, subs, nodes, d.whose[m], i),
        ));
        assert(then(one_row) =~= Seq::new(
            after.len(),
            |x: int| core_meaning::kept(on(s, one_row, found), group.after@[x].value),
        ));
        let built = if made.len() > 0 {
            pm->Map_set
        } else {
            Seq::empty()
        };
        lemma_row(
            names,
            terms,
            of,
            group,
            k0,
            k,
            values,
            aggs,
            most,
            made,
            after,
            d,
            w,
            found,
            mid,
            ms,
            reps,
            subs,
            nodes,
            built,
            atm,
            i,
            j,
            partial,
            first(row),
            one_row,
            full,
        );
        // What it stands by.
        let after_k = after_knows(k, Does::Group(group));
        assert(flow.rows[j].rank == rank_of(s, after_k, full));
        assert(rank_of(s, after_k, full) =~= group_rank(s, group.by@, full));
    }
    assert(rows_of_groups(s, group, found, wide, reps, inner, flow.rows));
    assert(flow.ways =~= group_ways(group.by@));
    assert(flow.rows.len() == reps.len());
    assert(grouped(s, group, found, wide, flow));
    assert(a_table(wide));
    assert(!is_box(stage, flow_of(s, k0, rows)));
}

} // verus!
