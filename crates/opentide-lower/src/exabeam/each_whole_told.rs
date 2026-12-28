//! The plans of a `FOREACH` together: they give the rows of the statement.
//!
//! Only ghost code: a normal build has none of it.
use super::each_first_told::{every_number, in_some, is_first_each, is_parted};
use super::each_run_told::{holds_value, is_marked, is_run, lemma_in_range, marking, running};
use super::each_told::{
    alone, each_at, each_name, is_listing, lemma_completed, lemma_flat_at, lemma_flat_empty_tail,
    lemma_flat_in, lemma_flat_map, lemma_flat_same, lemma_same_twice, offset, values_of,
};
use super::given::{May, then};
use super::results::{self, Known, Row, Setting};
use crate::told::applied::is_run_for;
use crate::told::groups::is_some_of;
use opentide_semantics::env::{as_map, is_order};
use opentide_semantics::value::{Text, Value, key, one};
use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, set_int_range};

verus! {

// ---- The whole
/// Whether these are the values that it ran for, what the statement gives for each, and
/// the rows of each as they are put together.
pub open spec fn is_each(
    s: Setting,
    k: Known,
    field: Text,
    own: May,
    marks: bool,
    before: Seq<Row>,
    values: Seq<Value>,
    found: Seq<Seq<Row>>,
    marked: Seq<Seq<Row>>,
) -> bool {
    &&& results::are_values(s, k, field, before, values)
    &&& found.len() == values.len()
    &&& marked.len() == values.len()
    &&& forall|n: int|
        0 <= n < values.len() ==> own(
            Setting { each: Some((field, values[n])), ..s },
            #[trigger] found[n],
        )
    &&& forall|n: int| 0 <= n < values.len() ==> results::same_rows(#[trigger] marked[n], found[n])
    &&& marks ==> forall|n: int, i: int|
        0 <= n < values.len() && 0 <= i < marked[n].len() ==> each_at((#[trigger] marked[n][i]).row)
            == values[n]
}

/// The step that lists the values and runs the statement for each.
pub open spec fn eaching(k: Known, field: Text, own: May, marks: bool) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        exists|values: Seq<Value>, found: Seq<Seq<Row>>, marked: Seq<Seq<Row>>|
            #![trigger is_each(s, k, field, own, marks, before, values, found, marked)]
            is_each(s, k, field, own, marks, before, values, found, marked) && out
                == marked.flatten()
}

/// The values that the plan inside ran for are those that the statement runs for.
proof fn lemma_values_run(
    s: Setting,
    k: Known,
    field: Text,
    before: Seq<Row>,
    listed: Seq<Row>,
    runs: Seq<int>,
)
    requires
        is_listing(s, k, field, before, listed),
        is_run_for(runs, listed.len(), Some(results::most_values())),
    ensures
        results::are_values(
            s,
            k,
            field,
            before,
            Seq::new(runs.len(), |n: int| values_of(listed)[runs[n]]),
        ),
{
    hide(results::is_value_among);
    hide(key);
    hide(one);
    let all = values_of(listed);
    lemma_in_range(runs, listed.len(), Some(results::most_values()));
    let values = Seq::new(runs.len(), |n: int| all[runs[n]]);
    assert forall|n: int, m: int| 0 <= n < m < values.len() implies key(#[trigger] values[n])
        != key(#[trigger] values[m]) by {
        let (a, b) = (runs[n], runs[m]);
        assert(a != b);
        if a < b {
            assert(key(all[a]) != key(all[b]));
        } else {
            assert(key(all[b]) != key(all[a]));
        }
    }
    assert forall|n: int| 0 <= n < values.len() implies results::is_value_among(
        s,
        k,
        field,
        before,
        #[trigger] values[n],
    ) by {
        let r = runs[n];
        assert(listed[r].row == alone(all[r]));
    }
    if values.len() < results::most_values() {
        assert(runs =~= Seq::new(listed.len(), |i: int| i));
        assert(values =~= all);
        assert forall|v: Value| #[trigger]
            results::is_value_among(s, k, field, before, v) implies exists|n: int|
            0 <= n < values.len() && key(#[trigger] values[n]) == key(v) by {
            let n = choose|n: int| 0 <= n < all.len() && key(#[trigger] all[n]) == key(v);
            assert(values[n] == all[n]);
        }
    }
}

/// Running the plan inside for each value listed is running the statement for each
/// value of the field.
pub proof fn lemma_each_run(
    s: Setting,
    k: Known,
    field: Text,
    own: May,
    inner: May,
    marks: bool,
    before: Seq<Row>,
    listed: Seq<Row>,
    out: Seq<Row>,
)
    requires
        is_listing(s, k, field, before, listed),
        running(field, inner)(s, listed, out),
        marks ==> inner == marking(own),
        !marks ==> inner == own,
    ensures
        eaching(k, field, own, marks)(s, before, out),
{
    hide(results::are_values);
    hide(results::is_value_among);
    hide(key);
    let (runs, ran, marked) = choose|runs: Seq<int>, ran: Seq<Seq<Row>>, marked: Seq<Seq<Row>>|
        #![trigger is_run(s, field, inner, listed, runs, ran, marked)]
        is_run(s, field, inner, listed, runs, ran, marked) && out == marked.flatten();
    let all = values_of(listed);
    let max = Some(results::most_values());
    lemma_in_range(runs, listed.len(), max);
    let values = Seq::new(runs.len(), |n: int| all[runs[n]]);
    let setting_at = |n: int| Setting { each: Some((field, values[n])), ..s };
    let found = Seq::new(
        runs.len(),
        |n: int|
            if marks {
                choose|t: Seq<Row>| #[trigger]
                    own(setting_at(n), t) && results::same_rows(ran[n], t) && holds_value(
                        ran[n],
                        values[n],
                    )
            } else {
                ran[n]
            },
    );
    assert forall|n: int| 0 <= n < values.len() implies {
        &&& own(setting_at(n), #[trigger] found[n])
        &&& results::same_rows(marked[n], found[n])
        &&& marks ==> forall|i: int|
            0 <= i < marked[n].len() ==> each_at((#[trigger] marked[n][i]).row) == values[n]
    } by {
        let r = runs[n];
        assert(all[r] == each_at(listed[r].row));
        assert(listed[r].row == alone(all[r]));
        assert(inner(setting_at(n), ran[n]) && is_marked(values[n], marked[n], ran[n]));
        if marks {
            let t = choose|t: Seq<Row>| #[trigger]
                own(setting_at(n), t) && results::same_rows(ran[n], t) && holds_value(
                    ran[n],
                    values[n],
                );
            assert(own(setting_at(n), t) && results::same_rows(ran[n], t));
            lemma_same_twice(marked[n], ran[n], t);
            assert forall|i: int| 0 <= i < marked[n].len() implies each_at(
                (#[trigger] marked[n][i]).row,
            ) == values[n] by {
                assert(as_map(ran[n][i].row).contains_pair(each_name(), values[n]));
                assert(!(values[n] is Missing) && one(values[n]) == values[n]);
            }
        }
    }
    lemma_values_run(s, k, field, before, listed, runs);
    assert(results::are_values(s, k, field, before, values));
    assert forall|n: int| 0 <= n < values.len() implies own(
        Setting { each: Some((field, values[n])), ..s },
        #[trigger] found[n],
    ) by {
        assert(own(setting_at(n), found[n]));
    }
    assert forall|n: int| 0 <= n < values.len() implies results::same_rows(
        #[trigger] marked[n],
        found[n],
    ) by {
        assert(own(setting_at(n), found[n]));
    }
    if marks {
        assert forall|n: int, i: int|
            0 <= n < values.len() && 0 <= i < marked[n].len() implies each_at(
            (#[trigger] marked[n][i]).row,
        ) == values[n] by {
            assert(own(setting_at(n), found[n]));
        }
    }
    assert(is_each(s, k, field, own, marks, before, values, found, marked));
}

/// With no limit, those are the rows of `FOREACH`.
pub proof fn lemma_all_rows(
    s: Setting,
    k: Known,
    field: Text,
    own: May,
    before: Seq<Row>,
    out: Seq<Row>,
)
    requires
        eaching(k, field, own, false)(s, before, out),
    ensures
        results::repeats(s, k, field, None, own, before, out),
{
    let (values, found, marked) = choose|
        values: Seq<Value>,
        found: Seq<Seq<Row>>,
        marked: Seq<Seq<Row>>,
    |
        #![trigger is_each(s, k, field, own, false, before, values, found, marked)]
        is_each(s, k, field, own, false, before, values, found, marked) && out == marked.flatten();
    lemma_flat_same(marked, found);
    assert(values.len() == found.len());
}

/// With a limit, the first of those rows are the rows of `FOREACH` with it.
pub proof fn lemma_first_rows(
    s: Setting,
    k: Known,
    field: Text,
    own: May,
    most: nat,
    before: Seq<Row>,
    mid: Seq<Row>,
    out: Seq<Row>,
)
    requires
        eaching(k, field, own, true)(s, before, mid),
        is_first_each(s.env, most, mid, out),
    ensures
        results::repeats(s, k, field, Some(most), own, before, out),
{
    let (values, found, marked) = choose|
        values: Seq<Value>,
        found: Seq<Seq<Row>>,
        marked: Seq<Seq<Row>>,
    |
        #![trigger is_each(s, k, field, own, true, before, values, found, marked)]
        is_each(s, k, field, own, true, before, values, found, marked) && mid == marked.flatten();
    if results::picks_second(s.env, "foreach_limit"@) {
        let (groups, picked) = choose|groups: Seq<Seq<int>>, picked: Seq<Seq<int>>|
            #![trigger is_parted(mid, groups), picked.len()]
            {
                &&& is_parted(mid, groups)
                &&& picked.len() == groups.len()
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g], most)
                &&& out == picked.flatten().map_values(|i: int| mid[i])
            };
        lemma_first_of_each(
            s,
            k,
            field,
            own,
            most,
            before,
            values,
            found,
            marked,
            groups,
            picked,
            out,
        );
    } else {
        let picked = choose|picked: Seq<int>| #[trigger]
            is_some_of(picked, every_number(mid.len()), most) && out == picked.map_values(
                |i: int| mid[i],
            );
        lemma_flat_same(marked, found);
        let flat = found.flatten();
        let range = every_number(mid.len());
        assert forall|i: int| 0 <= i < picked.len() implies 0 <= #[trigger] picked[i]
            < flat.len() by {
            assert(range.contains(picked[i]));
        }
        let order = lemma_completed(picked, flat.len());
        let left = picked.map_values(|i: int| flat[i]);
        let taken = Seq::new(
            if most < flat.len() {
                most
            } else {
                flat.len()
            },
            |i: int| flat[order[i]],
        );
        assert(left =~= taken);
        assert(is_order(order, flat.len()));
        assert(results::is_some_of(most, flat, left));
        assert forall|i: int| 0 <= i < out.len() implies results::same_row(
            #[trigger] out[i],
            left[i],
        ) by {
            let j = picked[i];
            assert(0 <= j < flat.len());
            assert(results::same_row(mid[j], flat[j]));
        }
        assert(results::same_rows(out, left));
        lemma_whole_limit(s, k, field, most, own, before, values, found, left, out);
    }
}

/// Where the limit counts for the whole result, these are the parts of `FOREACH` with it.
proof fn lemma_whole_limit(
    s: Setting,
    k: Known,
    field: Text,
    most: nat,
    own: May,
    before: Seq<Row>,
    values: Seq<Value>,
    found: Seq<Seq<Row>>,
    left: Seq<Row>,
    out: Seq<Row>,
)
    requires
        !results::picks_second(s.env, "foreach_limit"@),
        results::are_values(s, k, field, before, values),
        found.len() == values.len(),
        forall|n: int|
            0 <= n < values.len() ==> own(
                Setting { each: Some((field, values[n])), ..s },
                #[trigger] found[n],
            ),
        results::is_some_of(most, found.flatten(), left),
        results::same_rows(out, left),
    ensures
        results::repeats(s, k, field, Some(most), own, before, out),
{
    // The limit is looked for as it stands in the `Some`.
    let limit = Some(most);
    assert(results::is_some_of(limit->0, found.flatten(), left));
    assert(found.len() == values.len());
}

/// Where the limit counts for each value, these are the parts of `FOREACH` with it.
proof fn lemma_each_limit(
    s: Setting,
    k: Known,
    field: Text,
    most: nat,
    own: May,
    before: Seq<Row>,
    values: Seq<Value>,
    found: Seq<Seq<Row>>,
    left: Seq<Seq<Row>>,
    out: Seq<Row>,
)
    requires
        results::picks_second(s.env, "foreach_limit"@),
        results::are_values(s, k, field, before, values),
        found.len() == values.len(),
        forall|n: int|
            0 <= n < values.len() ==> own(
                Setting { each: Some((field, values[n])), ..s },
                #[trigger] found[n],
            ),
        left.len() == found.len(),
        forall|n: int|
            0 <= n < found.len() ==> results::is_some_of(most, found[n], #[trigger] left[n]),
        results::same_rows(out, left.flatten()),
    ensures
        results::repeats(s, k, field, Some(most), own, before, out),
{
    assert(found.len() == values.len());
}

/// Whether these numbers are those of the rows of this run.
spec fn is_run_group(marked: Seq<Seq<Row>>, n: int, members: Seq<int>) -> bool {
    &&& 0 <= n < marked.len()
    &&& members.len() == marked[n].len()
    &&& forall|j: int| #[trigger]
        members.contains(j) <==> offset(marked, n) <= j < offset(marked, n) + marked[n].len()
}

/// Where each run has a value of its own, the groups by the value are the runs that
/// have rows.
proof fn lemma_parts_are_runs(values: Seq<Value>, marked: Seq<Seq<Row>>, groups: Seq<Seq<int>>)
    requires
        marked.len() == values.len(),
        forall|n: int, i: int|
            0 <= n < values.len() && 0 <= i < marked[n].len() ==> each_at(
                (#[trigger] marked[n][i]).row,
            ) == values[n],
        forall|n: int, m: int|
            0 <= n < m < values.len() ==> key(#[trigger] values[n]) != key(#[trigger] values[m]),
        is_parted(marked.flatten(), groups),
    ensures
        forall|g: int|
            0 <= g < groups.len() ==> is_run_group(
                marked,
                run_of(marked, (#[trigger] groups[g])[0]),
                groups[g],
            ),
        forall|g: int, h: int|
            0 <= g < h < groups.len() ==> run_of(marked, (#[trigger] groups[g])[0]) != run_of(
                marked,
                (#[trigger] groups[h])[0],
            ),
        forall|n: int|
            0 <= n < marked.len() && (#[trigger] marked[n]).len() > 0 ==> exists|g: int|
                0 <= g < groups.len() && run_of(marked, (#[trigger] groups[g])[0]) == n,
{
    assert forall|g: int| 0 <= g < groups.len() implies is_run_group(
        marked,
        run_of(marked, (#[trigger] groups[g])[0]),
        groups[g],
    ) by {
        lemma_part_is_run(values, marked, groups, g);
    }
    assert forall|g: int, h: int| 0 <= g < h < groups.len() implies run_of(
        marked,
        (#[trigger] groups[g])[0],
    ) != run_of(marked, (#[trigger] groups[h])[0]) by {
        let mid = marked.flatten();
        assert(groups[g].len() > 0 && groups[h].len() > 0);
        assert(groups[g].contains(groups[g][0]) && groups[h].contains(groups[h][0]));
        lemma_key_of_run(values, marked, groups[g][0]);
        lemma_key_of_run(values, marked, groups[h][0]);
        assert(key(each_at(mid[groups[g][0]].row)) != key(each_at(mid[groups[h][0]].row)));
    }
    assert forall|n: int| 0 <= n < marked.len() && (#[trigger] marked[n]).len() > 0 implies exists|
        g: int,
    |
        0 <= g < groups.len() && run_of(marked, (#[trigger] groups[g])[0]) == n by {
        lemma_flat_at(marked, n, 0);
        lemma_run_of(marked, n, 0);
        let j = offset(marked, n);
        assert(in_some(groups, j));
        let g = choose|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).contains(j);
        lemma_part_is_run(values, marked, groups, g);
        let m = run_of(marked, groups[g][0]);
        let at = j - offset(marked, m);
        assert(offset(marked, m) <= j < offset(marked, m) + marked[m].len());
        lemma_run_of(marked, m, at);
    }
}

/// A row of all is of a run, and has the key of its value.
proof fn lemma_key_of_run(values: Seq<Value>, marked: Seq<Seq<Row>>, j: int)
    requires
        marked.len() == values.len(),
        forall|n: int, i: int|
            0 <= n < values.len() && 0 <= i < marked[n].len() ==> each_at(
                (#[trigger] marked[n][i]).row,
            ) == values[n],
        0 <= j < marked.flatten().len(),
    ensures
        ({
            let n = run_of(marked, j);
            &&& 0 <= n < values.len()
            &&& offset(marked, n) <= j < offset(marked, n) + marked[n].len()
            &&& key(each_at(marked.flatten()[j].row)) == key(values[n])
        }),
{
    let (n, i) = lemma_flat_in(marked, j);
    lemma_run_of(marked, n, i);
    assert(each_at(marked[n][i].row) == values[n]);
}

/// A group by the value is the run of its first row.
proof fn lemma_part_is_run(values: Seq<Value>, marked: Seq<Seq<Row>>, groups: Seq<Seq<int>>, g: int)
    requires
        marked.len() == values.len(),
        forall|n: int, i: int|
            0 <= n < values.len() && 0 <= i < marked[n].len() ==> each_at(
                (#[trigger] marked[n][i]).row,
            ) == values[n],
        forall|n: int, m: int|
            0 <= n < m < values.len() ==> key(#[trigger] values[n]) != key(#[trigger] values[m]),
        is_parted(marked.flatten(), groups),
        0 <= g < groups.len(),
    ensures
        is_run_group(marked, run_of(marked, groups[g][0]), groups[g]),
{
    let mid = marked.flatten();
    let members = groups[g];
    assert(members.len() > 0 && members.no_duplicates());
    let first = members[0];
    assert(members.contains(first));
    assert(groups[g].contains(first) <==> 0 <= first < mid.len() && key(each_at(mid[first].row))
        == key(each_at(mid[groups[g][0]].row)));
    lemma_key_of_run(values, marked, first);
    let n = run_of(marked, first);
    let start = offset(marked, n);
    let end = start + marked[n].len();
    assert forall|j: int| #[trigger] members.contains(j) <==> start <= j < end by {
        assert(groups[g].contains(j) <==> 0 <= j < mid.len() && key(each_at(mid[j].row)) == key(
            each_at(mid[groups[g][0]].row),
        ));
        if members.contains(j) {
            lemma_key_of_run(values, marked, j);
            let m = run_of(marked, j);
            if m < n {
                assert(key(values[m]) != key(values[n]));
            } else if n < m {
                assert(key(values[n]) != key(values[m]));
            }
        }
        if start <= j < end {
            lemma_flat_at(marked, n, j - start);
            assert(each_at(marked[n][j - start].row) == values[n]);
        }
    }
    lemma_flat_at(marked, n, marked[n].len() - 1);
    members.unique_seq_to_set();
    lemma_int_range(start, end);
    assert(members.to_set() =~= set_int_range(start, end));
}

/// What is picked of the rows of a run are some of what the statement gives for it.
proof fn lemma_picks_of_run(
    mid: Seq<Row>,
    marked: Seq<Seq<Row>>,
    n: int,
    members: Seq<int>,
    picks: Seq<int>,
    found: Seq<Row>,
    most: nat,
) -> (left: Seq<Row>)
    requires
        mid == marked.flatten(),
        is_run_group(marked, n, members),
        is_some_of(picks, members, most),
        results::same_rows(marked[n], found),
    ensures
        results::is_some_of(most, found, left),
        results::same_rows(picks.map_values(|j: int| mid[j]), left),
{
    let start = offset(marked, n);
    let local = picks.map_values(|j: int| j - start);
    assert(found.len() == marked[n].len());
    assert forall|i: int| 0 <= i < local.len() implies 0 <= #[trigger] local[i] < found.len() by {
        assert(members.contains(picks[i]));
    }
    assert(local.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < local.len() && 0 <= b < local.len() && a != b implies local[a] != local[b] by {
            if a < b {
                assert(picks[a] != picks[b]);
            } else {
                assert(picks[b] != picks[a]);
            }
        }
    }
    let order = lemma_completed(local, found.len());
    let left = local.map_values(|i: int| found[i]);
    let taken = Seq::new(
        if most < found.len() {
            most
        } else {
            found.len()
        },
        |i: int| found[order[i]],
    );
    assert(left =~= taken);
    assert(is_order(order, found.len()));
    let rows = picks.map_values(|j: int| mid[j]);
    assert forall|i: int| 0 <= i < rows.len() implies results::same_row(
        #[trigger] rows[i],
        left[i],
    ) by {
        let at = local[i];
        assert(0 <= at < found.len());
        lemma_flat_at(marked, n, at);
        assert(rows[i] == mid[picks[i]]);
        assert(results::same_row(marked[n][at], found[at]));
    }
    left
}

/// The same where the limit counts for each value.
proof fn lemma_first_of_each(
    s: Setting,
    k: Known,
    field: Text,
    own: May,
    most: nat,
    before: Seq<Row>,
    values: Seq<Value>,
    found: Seq<Seq<Row>>,
    marked: Seq<Seq<Row>>,
    groups: Seq<Seq<int>>,
    picked: Seq<Seq<int>>,
    out: Seq<Row>,
)
    requires
        results::picks_second(s.env, "foreach_limit"@),
        is_each(s, k, field, own, true, before, values, found, marked),
        is_parted(marked.flatten(), groups),
        picked.len() == groups.len(),
        forall|g: int| 0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g], most),
        out == picked.flatten().map_values(|i: int| marked.flatten()[i]),
    ensures
        results::repeats(s, k, field, Some(most), own, before, out),
{
    let mid = marked.flatten();
    let count = values.len();
    lemma_parts_are_runs(values, marked, groups);
    // The run that each group is of, and after those the runs that have no rows.
    let heads = Seq::new(groups.len(), |g: int| run_of(marked, groups[g][0]));
    assert forall|g: int| 0 <= g < heads.len() implies 0 <= #[trigger] heads[g] < count by {
        assert(is_run_group(marked, run_of(marked, groups[g][0]), groups[g]));
    }
    assert(heads.no_duplicates()) by {
        assert forall|g: int, h: int|
            0 <= g < heads.len() && 0 <= h < heads.len() && g != h implies heads[g] != heads[h] by {
            if g < h {
                assert(run_of(marked, groups[g][0]) != run_of(marked, groups[h][0]));
            } else {
                assert(run_of(marked, groups[h][0]) != run_of(marked, groups[g][0]));
            }
        }
    }
    let sigma = lemma_completed(heads, count);
    let values_then = Seq::new(count, |m: int| values[sigma[m]]);
    let found_then = Seq::new(count, |m: int| found[sigma[m]]);
    lemma_values_reordered(s, k, field, before, values, sigma);
    let mid_of = |j: int| mid[j];
    let parts = picked.map_values(|p: Seq<int>| p.map_values(mid_of));
    assert forall|m: int| #![trigger found_then[m]] 0 <= m < count implies exists|left: Seq<Row>|
        {
            &&& #[trigger] results::is_some_of(most, found_then[m], left)
            &&& m < groups.len() ==> results::same_rows(parts[m], left)
            &&& m >= groups.len() ==> left.len() == 0
        } by {
        let n = sigma[m];
        assert(sigma.contains(sigma[m]));
        assert(0 <= n < count);
        assert(results::same_rows(marked[n], found[n]));
        if m < groups.len() {
            assert(n == heads[m]);
            assert(is_run_group(marked, run_of(marked, groups[m][0]), groups[m]));
            assert(is_some_of(picked[m], groups[m], most));
            let left = lemma_picks_of_run(mid, marked, n, groups[m], picked[m], found[n], most);
            assert(parts[m] =~= picked[m].map_values(|j: int| mid[j]));
            assert(results::is_some_of(most, found_then[m], left));
        } else {
            if marked[n].len() > 0 {
                let g = choose|g: int|
                    0 <= g < groups.len() && run_of(marked, (#[trigger] groups[g])[0]) == n;
                assert(heads[g] == n);
                assert(sigma[g] == n);
                assert(sigma[g] != sigma[m]);
            }
            assert(found[n].len() == 0);
            let none = Seq::<int>::empty();
            let left = Seq::new(0, |i: int| found[n][none[i]]);
            assert(is_order(none, 0));
            assert(results::is_some_of(most, found_then[m], left));
        }
    }
    let left = Seq::new(
        count,
        |m: int|
            choose|left: Seq<Row>|
                {
                    &&& #[trigger] results::is_some_of(most, found_then[m], left)
                    &&& m < groups.len() ==> results::same_rows(parts[m], left)
                    &&& m >= groups.len() ==> left.len() == 0
                },
    );
    assert forall|m: int| 0 <= m < found_then.len() implies results::is_some_of(
        most,
        found_then[m],
        #[trigger] left[m],
    ) && (m < groups.len() ==> results::same_rows(parts[m], left[m])) && (m >= groups.len()
        ==> left[m].len() == 0) by {}
    lemma_flat_map(picked, mid_of);
    assert(out =~= picked.flatten().map_values(mid_of));
    assert(out == parts.flatten());
    assert(groups.len() <= count);
    let front = left.take(groups.len() as int);
    assert forall|g: int| 0 <= g < parts.len() implies results::same_rows(
        #[trigger] parts[g],
        front[g],
    ) by {
        assert(front[g] == left[g]);
    }
    lemma_flat_same(parts, front);
    lemma_flat_empty_tail(left, groups.len() as int);
    assert(results::same_rows(out, left.flatten()));
    assert forall|n: int| 0 <= n < values_then.len() implies own(
        Setting { each: Some((field, values_then[n])), ..s },
        #[trigger] found_then[n],
    ) by {
        assert(sigma.contains(sigma[n]));
        assert(own(Setting { each: Some((field, values[sigma[n]])), ..s }, found[sigma[n]]));
    }
    lemma_each_limit(s, k, field, most, own, before, values_then, found_then, left, out);
}

/// The values that `FOREACH` runs for are those in any order.
proof fn lemma_values_reordered(
    s: Setting,
    k: Known,
    field: Text,
    before: Seq<Row>,
    values: Seq<Value>,
    sigma: Seq<int>,
)
    requires
        results::are_values(s, k, field, before, values),
        is_order(sigma, values.len()),
        forall|n: int| 0 <= n < values.len() ==> #[trigger] sigma.contains(n),
    ensures
        results::are_values(s, k, field, before, Seq::new(values.len(), |m: int| values[sigma[m]])),
{
    hide(results::is_value_among);
    hide(key);
    let then = Seq::new(values.len(), |m: int| values[sigma[m]]);
    assert forall|a: int, b: int| 0 <= a < b < then.len() implies key(#[trigger] then[a]) != key(
        #[trigger] then[b],
    ) by {
        let (x, y) = (sigma[a], sigma[b]);
        assert(x != y);
        if x < y {
            assert(key(values[x]) != key(values[y]));
        } else {
            assert(key(values[y]) != key(values[x]));
        }
    }
    assert forall|m: int| 0 <= m < then.len() implies results::is_value_among(
        s,
        k,
        field,
        before,
        #[trigger] then[m],
    ) by {
        assert(results::is_value_among(s, k, field, before, values[sigma[m]]));
    }
    if then.len() < results::most_values() {
        assert forall|v: Value| #[trigger]
            results::is_value_among(s, k, field, before, v) implies exists|m: int|
            0 <= m < then.len() && key(#[trigger] then[m]) == key(v) by {
            let n = choose|n: int| 0 <= n < values.len() && key(#[trigger] values[n]) == key(v);
            assert(sigma.contains(n));
            let m = choose|m: int| 0 <= m < sigma.len() && sigma[m] == n;
            assert(then[m] == values[n]);
        }
    }
}

/// The run that a row of all is of.
spec fn run_of(marked: Seq<Seq<Row>>, j: int) -> int {
    choose|n: int|
        0 <= n < marked.len() && offset(marked, n) <= j < #[trigger] offset(marked, n)
            + marked[n].len()
}

/// A row of a run is of no other.
proof fn lemma_run_of(marked: Seq<Seq<Row>>, n: int, i: int)
    requires
        0 <= n < marked.len(),
        0 <= i < marked[n].len(),
    ensures
        run_of(marked, offset(marked, n) + i) == n,
{
    let j = offset(marked, n) + i;
    let m = run_of(marked, j);
    assert(0 <= m < marked.len() && offset(marked, m) <= j < offset(marked, m) + marked[m].len());
    if m < n {
        lemma_offsets(marked, m, n);
    } else if n < m {
        lemma_offsets(marked, n, m);
    }
}

/// A run ends before a later one begins.
proof fn lemma_offsets<A>(of: Seq<Seq<A>>, n: int, m: int)
    requires
        0 <= n < m < of.len(),
    ensures
        offset(of, n) + of[n].len() <= offset(of, m),
    decreases m - n,
{
    assert(of.take(n + 1) =~= of.take(n).push(of[n]));
    of.take(n).lemma_flatten_push(of[n]);
    if n + 1 < m {
        lemma_offsets(of, n + 1, m);
    }
}

} // verus!
