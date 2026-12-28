//! That the `keep` over the `sequence` of a correlation has the occurrences that the correlation
//! gives, every one or one for each group and time frame: `kept.rs`.
//!
//! Only ghost code.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Scope, Stop, Table, taken};
use opentide_semantics::form::{self, readers};
use opentide_semantics::function::extreme;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means;
use opentide_semantics::spelled::lemma_field;
use opentide_semantics::value::{Record, Text, Value, key, one as one_of};
use opentide_semantics::words::{KeepTies, ListKey, MissingKey, PastKeep};
use opentide_sigma::rule::{Correlation, Word as Named};
use vstd::prelude::*;

use super::super::super::correlated::{
    Hit, Rules, as_key, choice, ends_at, finds_near, in_frame, is_grouped as is_grouped_hit,
    occurs, on_a_grid, one_frame, span, together, under, when,
};
use super::super::grid::{
    Grid, grid, is_width, lemma_part, lemma_places, lemma_width, part_of, width_of,
};
use super::super::says::{
    all_lined_up, all_prepared, are_tables, by_column, is_time, one_stops, seen, times_of,
};
use super::super::windows::drafted::lemma_span;
use super::super::{Whole, are_once, is_whole};
use super::frame::{frame_read, framed, is_term, lemma_framed_reads};
use super::node::{field, open_of, reads_only, texts_of};
use super::rows::{
    are_shown, at_group, finds_every, has_group, key_of, lemma_at, lemma_find, lemma_indexes,
    lemma_key_values, lemma_keys_with, lemma_same_group, off, shows,
};
use crate::form::{From, Plan, Term, Value as _};
use crate::made::nodes::{by_whom, is_node, lemma_count, lemma_keep_says, lemma_set, says_order};
use crate::made::{lemma_absent, lemma_there, put_in, says_plan, says_term};
use crate::told::groups::{
    are_rows, as_many, has_key, in_a_group, is_grouped, is_some_of, keys_by, lemma_keep_ties_tells,
    lemma_no_more, lemma_one_key_in,
};
use crate::told::windowed::ones;
use crate::told::{alike as same_scope, gives};

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- what is written, and how it is read ----
/// The column that an occurrence has a key in: that of its first event.
pub(super) open spec fn of_occurrence(names: Seq<Text>, j: int) -> Text {
    "1."@ + by_column(names[j])
}

/// What the key terms of the `keep` are read as: the group, and the time frame of the last event.
pub(super) open spec fn key_of_one(names: Seq<Text>, g: Grid) -> Seq<means::Term> {
    Seq::new(names.len(), |j: int| field(of_occurrence(names, j))).push(
        framed(field("last"@), "last"@, g),
    )
}

/// Whether a plan is the `keep` over what `all` drafts.
pub(super) open spec fn is_kept(p: means::Plan, all: Plan, names: Seq<Text>, g: Grid) -> bool {
    p matches means::Plan::Keep { input, n, per, order, ties, past } && {
        &&& says_plan(all.formal(), *input)
        &&& n == means::Choice::Set(1nat)
        &&& per.terms == key_of_one(names, g)
        &&& per.missing == Some(means::Choice::Set(MissingKey::Same))
        &&& per.list == means::Choice::Set(ListKey::Whole)
        &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
        &&& ties == open_of("occurrences"@, seq![KeepTies::All, KeepTies::Pick])
        &&& past == means::Choice::Set(PastKeep::Cut)
    }
}

/// The node that is made is read as that.
pub(super) proof fn lemma_kept_reads(
    first: formal::Json,
    j: formal::Json,
    p: means::Plan,
    all: Plan,
    terms: Seq<Term>,
    ties: formal::Json,
    names: Seq<Text>,
    g: Grid,
)
    requires
        is_node(
            first,
            "keep"@,
            seq![
                ("input"@, all.formal()),
                ("n"@, by_whom(1u32.formal(), From::Engine)),
                ("per"@, crate::made::each(terms)),
            ] + seq![("missing_key"@, MissingKey::Same.formal())] + seq![
                ("order"@, formal::Json::List(Seq::empty())),
            ],
        ),
        put_in(first, "ties"@, ties, j),
        says_plan(j, p),
        terms.len() == names.len() + 1,
        forall|i: int|
            0 <= i < names.len() ==> is_term(
                (#[trigger] terms[i]).formal(),
                field(of_occurrence(names, i)),
            ),
        is_term(terms[names.len() as int].formal(), framed(field("last"@), "last"@, g)),
        reads_only::<KeepTies>(ties, open_of("occurrences"@, seq![KeepTies::All, KeepTies::Pick])),
    ensures
        is_kept(p, all, names, g),
{
    letters!["node" "input" "n" "per" "order" "past" "ties" "keep" "missing_key" "list_key"];
    let each = crate::made::each(terms);
    let of = seq![
        ("node"@, formal::Json::Str("keep"@)),
        ("input"@, all.formal()),
        ("n"@, by_whom(1u32.formal(), From::Engine)),
        ("per"@, each),
        ("missing_key"@, MissingKey::Same.formal()),
        ("order"@, formal::Json::List(Seq::empty())),
    ];
    assert(seq![("node"@, formal::Json::Str("keep"@))] + (seq![
        ("input"@, all.formal()),
        ("n"@, by_whom(1u32.formal(), From::Engine)),
        ("per"@, each),
    ] + seq![("missing_key"@, MissingKey::Same.formal())] + seq![
        ("order"@, formal::Json::List(Seq::empty())),
    ]) =~= of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    lemma_there(of, 3);
    lemma_there(of, 4);
    lemma_there(of, 5);
    lemma_absent(of);
    assert(get(first, "node"@) == member(of, "node"@));
    assert(get(first, "input"@) == member(of, "input"@));
    assert(get(first, "n"@) == member(of, "n"@));
    assert(get(first, "per"@) == member(of, "per"@));
    assert(get(first, "order"@) == member(of, "order"@));
    assert(get(first, "past"@) == member(of, "past"@));
    assert(get(first, "missing_key"@) == member(of, "missing_key"@));
    assert(get(first, "list_key"@) == member(of, "list_key"@));
    lemma_keep_says(j, p);
    if let means::Plan::Keep { input, n, per, order, ties: which, past } = p {
        lemma_count(1, n);
        lemma_set::<MissingKey>(MissingKey::Same, per.missing->0);
        lemma_empty_order(order);
        let keys = key_of_one(names, g);
        let written = each->List_0;
        assert(per.terms =~= keys) by {
            assert forall|i: int| 0 <= i < per.terms.len() implies #[trigger] per.terms[i]
                == keys[i] by {
                assert(written[i] == terms[i].formal());
                assert(says_term(written[i], per.terms[i]));
                if i < names.len() {
                    assert(is_term(terms[i].formal(), field(of_occurrence(names, i))));
                }
            }
        }
    }
}

/// An empty list is an order of no keys.
proof fn lemma_empty_order(order: means::Choice<Seq<means::OrderKey>>)
    requires
        says_order(formal::Json::List(Seq::empty()), order),
    ensures
        order == means::Choice::Set(Seq::<means::OrderKey>::empty()),
{
    reveal(says_order);
    let empty = formal::Json::List(Seq::empty());
    let deep = choose|deep: nat| #[trigger] form::order(readers(deep), empty) == Some(order);
    reveal(form::order);
    assert(order->Set_0 =~= Seq::empty());
}

// ---- which of the occurrences it keeps ----
/// Whether some rows are the occurrences of a correlation: every one, or those that it gives.
pub(super) open spec fn has_right(
    e: Env,
    rules: Rules,
    of: Correlation,
    kept: bool,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    out: Table,
) -> bool {
    exists|found: Seq<Seq<int>>| #[trigger]
        are_shown(e, rules, of, tabs.flatten(), hits.flatten(), out, found) && if kept {
            finds_near(e, rules, of, hits.flatten(), found)
        } else {
            finds_every(e, rules, of, hits.flatten(), found)
        }
}

/// Whether a table is right over the plans of the rules: that of the `sequence`, or that of the
/// `keep` over it.
pub(super) open spec fn is_right(
    of: Correlation,
    rules: Rules,
    kept: bool,
    w: World,
    qs: Seq<means::Plan>,
    made: Result<Table, Stop>,
) -> bool {
    match made {
        Err(stop) => one_stops(w, qs, stop),
        Ok(out) => exists|tabs: Seq<Table>| #[trigger]
            are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                all_lined_up(w.env, rules, of, hits, tabs) ==> has_right(
                    w.env,
                    rules,
                    of,
                    kept,
                    tabs,
                    hits,
                    out,
                ),
    }
}

/// What the key terms read of an occurrence.
spec fn values_of_one(e: Env, names: Seq<Text>, g: Grid) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        Seq::new(names.len(), |j: int| seen(row, of_occurrence(names, j))).push(
            (frame_read(e, |r: Record| seen(r, "last"@), "last"@, g))(row),
        )
}

/// And so the terms read it, wherever the row stands.
proof fn lemma_values_read(
    w: World,
    terms: Seq<means::Term>,
    names: Seq<Text>,
    g: Grid,
    here: Scope,
    k: int,
)
    requires
        terms == key_of_one(names, g),
        0 <= k < terms.len(),
    ensures
        gives(w, terms[k], here, (values_of_one(w.env, names, g))(here.row)[k]),
{
    reveal(gives);
    let v = (values_of_one(w.env, names, g))(here.row)[k];
    assert forall|there: Scope| #[trigger] same_scope(there, here) implies (term(
        w,
        terms[k],
        there,
    ) matches Ok(u) && u == v) by {
        if k < names.len() {
            lemma_field(w, of_occurrence(names, k), None, there);
        } else {
            lemma_field(w, "last"@, None, there);
            lemma_framed_reads(w, field("last"@), |r: Record| seen(r, "last"@), "last"@, g, there);
        }
    }
}

/// The table of the `keep`, over that of the `sequence`.
pub(super) proof fn lemma_kept_table(
    of: Whole<'_>,
    rules: Rules,
    p: means::Plan,
    every: Plan,
    keys: Seq<&Named>,
    qs: Seq<means::Plan>,
    w: World,
    at: Scope,
)
    requires
        is_whole(of, rules),
        are_once(keys, of.of.group_by@),
        is_kept(p, every, texts_of(keys), width_of(of)),
        is_right(*of.of, rules, false, w, qs, table(w, *p->Keep_input, at.part(0))),
    ensures
        is_right(*of.of, rules, true, w, qs, table(w, p, at)),
{
    let e = w.env;
    let names = texts_of(keys);
    let s = of.within.0 as int;
    let g = width_of(of);
    assert(g == grid(*of.of));
    let values = values_of_one(e, names, g);
    if let means::Plan::Keep { input, n, per, ties, .. } = p {
        assert forall|here: Scope, k: int| 0 <= k < per.terms.len() implies #[trigger] gives(
            w,
            per.terms[k],
            here,
            values(here.row)[k],
        ) by {
            lemma_values_read(w, per.terms, names, g, here, k);
        }
        lemma_keep_ties_tells(w, p, at, values);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let by = keys_by(e, per, values);
            let most = as_many(taken(e, ties), taken(e, n), rows.len());
            let (groups, picked) = choose|groups: Seq<Group>, picked: Seq<Seq<int>>|
                #![trigger groups.len(), picked.len()]
                {
                    &&& is_grouped(rows, by, groups)
                    &&& picked.len() == groups.len()
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_some_of(
                            #[trigger] picked[g],
                            groups[g].rows,
                            most,
                        )
                    &&& out == those(rows, picked.flatten())
                };
            assert forall|row: Record| #[trigger] by(row) == seq![ones(values(row))] by {
                lemma_one_key_in(values(row));
            }
            let tabs = choose|tabs: Seq<Table>| #[trigger]
                are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                    all_lined_up(e, rules, *of.of, hits, tabs) ==> has_right(
                        e,
                        rules,
                        *of.of,
                        false,
                        tabs,
                        hits,
                        rows,
                    );
            assert forall|hits: Seq<Seq<Hit>>| #[trigger]
                all_lined_up(e, rules, *of.of, hits, tabs) implies has_right(
                e,
                rules,
                *of.of,
                true,
                tabs,
                hits,
                out,
            ) by {
                lemma_kept_right(e, rules, *of.of, keys, s, tabs, hits, rows, groups, picked, by);
            }
        }
    }
}

/// How many of a group are kept.
spec fn most_of(e: Env, rows: Table) -> nat {
    if choice(e, "occurrences"@, 2) == 0 {
        rows.len()
    } else {
        1
    }
}

/// Whether two rows have one key.
spec fn has_one_key(rows: Table, by: spec_fn(Record) -> Seq<Seq<Value>>, i: int, j: int) -> bool {
    as_keys(by(rows[i].row)[0]) == as_keys(by(rows[j].row)[0])
}

/// What the groups of the occurrences leave of them.
proof fn lemma_kept_right(
    e: Env,
    rules: Rules,
    of: Correlation,
    keys: Seq<&Named>,
    s: int,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    rows: Table,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
)
    requires
        all_lined_up(e, rules, of, hits, tabs),
        are_once(keys, of.group_by@),
        span(of) == Some(s),
        of.rules@.len() > 0,
        has_right(e, rules, of, false, tabs, hits, rows),
        is_grouped(rows, by, groups),
        picked.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(
                #[trigger] picked[g],
                groups[g].rows,
                most_of(e, rows),
            ),
        forall|row: Record| #[trigger]
            by(row) == seq![ones(values_of_one(e, texts_of(keys), grid(of))(row))],
    ensures
        has_right(e, rules, of, true, tabs, hits, those(rows, picked.flatten())),
{
    let all = hits.flatten();
    let chosen = picked.flatten();
    let out = those(rows, chosen);
    let found = choose|found: Seq<Seq<int>>| #[trigger]
        are_shown(e, rules, of, tabs.flatten(), all, rows, found) && finds_every(
            e,
            rules,
            of,
            all,
            found,
        );
    let left = chosen.map_values(|i: int| found[i]);
    lemma_apart(rows, by, groups, picked, most_of(e, rows));
    assert(are_shown(e, rules, of, tabs.flatten(), all, out, left)) by {
        assert forall|k: int| 0 <= k < out.len() implies out[k] == rows[chosen[k]]
            && #[trigger] left[k] == found[chosen[k]] && 0 <= chosen[k] < rows.len() by {}
    }
    assert forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() implies #[trigger] has_one_key(rows, by, i, j)
        == one_frame(e, rules, of, all, found[i], found[j]) by {
        lemma_one_frame(e, rules, of, keys, s, tabs, hits, rows, found, by, i, j);
    }
    lemma_left_near(e, rules, of, all, rows, groups, picked, by, found);
}

/// The rows that are kept, group by group: each of them is a row, none is there twice, and two of
/// one key are of one group.
proof fn lemma_apart(
    rows: Table,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
    most: nat,
)
    requires
        is_grouped(rows, by, groups),
        picked.len() == groups.len(),
        forall|row: Record| (#[trigger] by(row)).len() == 1,
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g].rows, most),
    ensures
        picked.flatten().no_duplicates(),
        forall|k: int|
            0 <= k < picked.flatten().len() ==> 0 <= #[trigger] picked.flatten()[k] < rows.len(),
        most == 1 ==> forall|k: int, l: int|
            0 <= k < l < picked.flatten().len() ==> !has_one_key(
                rows,
                by,
                #[trigger] picked.flatten()[k],
                #[trigger] picked.flatten()[l],
            ),
{
    let chosen = picked.flatten();
    assert forall|k: int| 0 <= k < chosen.len() implies 0 <= #[trigger] chosen[k] < rows.len() by {
        let (g, i) = lemma_find(picked, k);
        lemma_at(picked, g, i);
        assert(is_some_of(picked[g], groups[g].rows, most));
        assert(groups[g].rows.contains(picked[g][i]));
    }
    assert forall|k: int, l: int| 0 <= k < l < chosen.len() implies #[trigger] chosen[k]
        != #[trigger] chosen[l] && (most == 1 ==> !has_one_key(rows, by, chosen[k], chosen[l])) by {
        let (g, i) = lemma_find(picked, k);
        let (h, j) = lemma_find(picked, l);
        lemma_at(picked, g, i);
        lemma_at(picked, h, j);
        assert(is_some_of(picked[g], groups[g].rows, most));
        assert(is_some_of(picked[h], groups[h].rows, most));
        assert(groups[g].rows.contains(picked[g][i]));
        assert(groups[h].rows.contains(picked[h][j]));
        if g == h {
            assert(picked[g][i] != picked[g][j]);
        } else {
            // One key of each row, and that of its group.
            let (x, y) = (by(rows[chosen[k]].row), by(rows[chosen[l]].row));
            assert(has_key(x, groups[g].values) && has_key(y, groups[h].values));
            assert(as_keys(x[0]) == as_keys(groups[g].values));
            assert(as_keys(y[0]) == as_keys(groups[h].values));
            if g < h {
                assert(as_keys(groups[g].values) != as_keys(groups[h].values));
            } else {
                assert(as_keys(groups[h].values) != as_keys(groups[g].values));
            }
        }
    }
}

/// What is left is what the correlation gives.
proof fn lemma_left_near(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Table,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    found: Seq<Seq<int>>,
)
    requires
        finds_every(e, rules, of, hits, found),
        found.len() == rows.len(),
        is_grouped(rows, by, groups),
        picked.len() == groups.len(),
        forall|row: Record| (#[trigger] by(row)).len() == 1,
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(
                #[trigger] picked[g],
                groups[g].rows,
                most_of(e, rows),
            ),
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < rows.len() ==> #[trigger] has_one_key(rows, by, i, j)
                == one_frame(e, rules, of, hits, found[i], found[j]),
    ensures
        finds_near(e, rules, of, hits, picked.flatten().map_values(|i: int| found[i])),
{
    hide(occurs);
    hide(one_frame);
    let chosen = picked.flatten();
    let left = chosen.map_values(|i: int| found[i]);
    lemma_apart(rows, by, groups, picked, most_of(e, rows));
    assert forall|k: int, l: int|
        0 <= k < left.len() && 0 <= l < left.len() && k != l implies left[k] != left[l] by {
        assert(chosen[k] != chosen[l]);
        assert(found[chosen[k]] != found[chosen[l]]);
    }
    assert forall|k: int| 0 <= k < left.len() implies occurs(
        e,
        rules,
        of,
        hits,
        #[trigger] left[k],
    ) by {
        assert(left[k] == found[chosen[k]]);
    }
    if choice(e, "occurrences"@, 2) == 0 {
        assert forall|one: Seq<int>| #[trigger]
            occurs(e, rules, of, hits, one) implies left.contains(one) by {
            assert(found.contains(one));
            let r = choose|r: int| 0 <= r < found.len() && found[r] == one;
            let k = lemma_all_there(rows, by, groups, picked, r);
            assert(left[k] == one);
        }
    } else {
        assert forall|one: Seq<int>| #[trigger] occurs(e, rules, of, hits, one) implies exists|
            i: int,
        |
            0 <= i < left.len() && one_frame(e, rules, of, hits, one, #[trigger] left[i]) by {
            assert(found.contains(one));
            let r = choose|r: int| 0 <= r < found.len() && found[r] == one;
            let k = lemma_one_there(rows, by, groups, picked, r);
            assert(has_one_key(rows, by, r, chosen[k]));
            assert(left[k] == found[chosen[k]]);
        }
        assert forall|k: int, l: int| 0 <= k < l < left.len() implies !one_frame(
            e,
            rules,
            of,
            hits,
            #[trigger] left[k],
            #[trigger] left[l],
        ) by {
            assert(left[k] == found[chosen[k]] && left[l] == found[chosen[l]]);
            assert(!has_one_key(rows, by, chosen[k], chosen[l]));
        }
    }
}

/// The group of a row.
proof fn lemma_group_of(
    rows: Table,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    r: int,
) -> (g: int)
    requires
        is_grouped(rows, by, groups),
        forall|row: Record| (#[trigger] by(row)).len() == 1,
        0 <= r < rows.len(),
    ensures
        0 <= g < groups.len(),
        groups[g].rows.contains(r),
        as_keys(groups[g].values) == as_keys(by(rows[r].row)[0]),
{
    let key = by(rows[r].row)[0];
    assert(in_a_group(groups, key));
    let g = choose|g: int|
        0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(key);
    assert(has_key(by(rows[r].row), groups[g].values));
    g
}

/// Where each group is kept whole, each row is there.
proof fn lemma_all_there(
    rows: Table,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
    r: int,
) -> (k: int)
    requires
        is_grouped(rows, by, groups),
        picked.len() == groups.len(),
        forall|row: Record| (#[trigger] by(row)).len() == 1,
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g].rows, rows.len()),
        0 <= r < rows.len(),
    ensures
        0 <= k < picked.flatten().len(),
        picked.flatten()[k] == r,
{
    let g = lemma_group_of(rows, by, groups, r);
    let (members, got) = (groups[g].rows, picked[g]);
    assert(is_some_of(got, members, rows.len()));
    assert(members.no_duplicates());
    assert(got.no_duplicates());
    assert(are_rows(members, rows.len())) by {
        assert forall|i: int| 0 <= i < members.len() implies 0 <= #[trigger] members[i]
            < rows.len() by {
            assert(groups[g].rows.contains(members[i]));
        }
    }
    lemma_no_more(members, rows.len());
    members.unique_seq_to_set();
    got.unique_seq_to_set();
    assert(got.to_set().subset_of(members.to_set())) by {
        assert forall|x: int| got.to_set().contains(x) implies members.to_set().contains(x) by {
            let i = choose|i: int| 0 <= i < got.len() && got[i] == x;
            assert(members.contains(got[i]));
        }
    }
    vstd::set_lib::lemma_subset_equality(got.to_set(), members.to_set());
    assert(members.to_set().contains(r));
    assert(got.to_set().contains(r));
    let i = choose|i: int| 0 <= i < got.len() && got[i] == r;
    lemma_at(picked, g, i);
    off(picked, g) + i
}

/// Where one is kept of each group, there is one of the key of each row.
proof fn lemma_one_there(
    rows: Table,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
    r: int,
) -> (k: int)
    requires
        is_grouped(rows, by, groups),
        picked.len() == groups.len(),
        forall|row: Record| (#[trigger] by(row)).len() == 1,
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g].rows, 1),
        0 <= r < rows.len(),
    ensures
        0 <= k < picked.flatten().len(),
        0 <= picked.flatten()[k] < rows.len(),
        has_one_key(rows, by, r, picked.flatten()[k]),
{
    let g = lemma_group_of(rows, by, groups, r);
    let got = picked[g];
    assert(is_some_of(got, groups[g].rows, 1));
    assert(groups[g].rows.len() > 0);
    assert(groups[g].rows.contains(got[0]));
    assert(has_key(by(rows[got[0]].row), groups[g].values));
    lemma_at(picked, g, 0);
    off(picked, g)
}

// ---- when two occurrences have one key ----
/// The last of some times is one of them, and none is after it.
proof fn lemma_last(items: Seq<Value>)
    requires
        items.len() > 0,
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Time,
    ensures
        extreme(items, true) is Time,
        exists|i: int| 0 <= i < items.len() && #[trigger] items[i] == extreme(items, true),
        forall|i: int|
            0 <= i < items.len() ==> (#[trigger] items[i])->Time_0 <= extreme(items, true)->Time_0,
    decreases items.len(),
{
    let n = items.len() - 1;
    assert(items[n] is Time);
    if n > 0 {
        let less = items.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]) is Time by {
            assert(less[i] == items[i]);
        }
        lemma_last(less);
        let i = choose|i: int| 0 <= i < less.len() && #[trigger] less[i] == extreme(less, true);
        assert(items[i] == less[i]);
        assert forall|i: int| 0 <= i < items.len() implies (#[trigger] items[i])->Time_0 <= extreme(
            items,
            true,
        )->Time_0 by {
            if i < n {
                assert(less[i] == items[i]);
            }
        }
    }
}

/// The time frame of an occurrence whose last event is at `t`.
spec fn frame_at(e: Env, t: int, g: Grid) -> Value {
    if on_a_grid(e) {
        part_of(t, g)
    } else {
        Value::Time(t)
    }
}

/// An occurrence ends once.
proof fn lemma_ends_once(e: Env, hits: Seq<Hit>, one: Seq<int>, x: Value, y: Value)
    requires
        ends_at(e, hits, one, x),
        ends_at(e, hits, one, y),
    ensures
        x == y,
{
    let n = choose|n: int| 0 <= n < one.len() && when(e, hits[#[trigger] one[n]]) == x;
    let m = choose|m: int| 0 <= m < one.len() && when(e, hits[#[trigger] one[m]]) == y;
    assert(when(e, hits[one[m]]) is Time && when(e, hits[one[n]]) is Time);
}

/// Two occurrences have one key where they are of one group and in one time frame.
proof fn lemma_one_frame(
    e: Env,
    rules: Rules,
    of: Correlation,
    keys: Seq<&Named>,
    s: int,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    rows: Table,
    found: Seq<Seq<int>>,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    i: int,
    j: int,
)
    requires
        all_lined_up(e, rules, of, hits, tabs),
        are_once(keys, of.group_by@),
        span(of) == Some(s),
        of.rules@.len() > 0,
        are_shown(e, rules, of, tabs.flatten(), hits.flatten(), rows, found),
        finds_every(e, rules, of, hits.flatten(), found),
        0 <= i < rows.len(),
        0 <= j < rows.len(),
        forall|row: Record| #[trigger]
            by(row) == seq![ones(values_of_one(e, texts_of(keys), grid(of))(row))],
    ensures
        has_one_key(rows, by, i, j) == one_frame(e, rules, of, hits.flatten(), found[i], found[j]),
{
    let all = hits.flatten();
    lemma_span(of);
    let (a, b) = (found[i], found[j]);
    assert(occurs(e, rules, of, all, a) && occurs(e, rules, of, all, b));
    let x = lemma_one_row(e, rules, of, keys, s, tabs, hits, rows, found, by, i);
    let y = lemma_one_row(e, rules, of, keys, s, tabs, hits, rows, found, by, j);
    let (g, h) = (all[a[0]], all[b[0]]);
    lemma_same_group(e, rules, of, keys, g, x.0, h, y.0);
    let (t, u) = (x.1, y.1);
    let (f, k) = (frame_at(e, t, grid(of)), frame_at(e, u, grid(of)));
    lemma_keys_with(key_of(keys, x.0), f, key_of(keys, y.0), k);
    lemma_places(of, t, u);
    let near = if on_a_grid(e) {
        in_frame(e, of, Value::Time(t), Value::Time(u))
    } else {
        Value::Time(t) == Value::Time(u)
    };
    assert((key(f) == key(k)) == near);
    assert(is_grouped_hit(e, rules, of, g) && is_grouped_hit(e, rules, of, h));
    assert(has_one_key(rows, by, i, j) == (together(e, rules, of, g, h) && near));
    if one_frame(e, rules, of, all, a, b) {
        let (v, z) = choose|v: Value, z: Value| #[trigger]
            ends_at(e, all, a, v) && #[trigger] ends_at(e, all, b, z) && if on_a_grid(e) {
                in_frame(e, of, v, z)
            } else {
                v == z
            };
        lemma_ends_once(e, all, a, v, Value::Time(t));
        lemma_ends_once(e, all, b, z, Value::Time(u));
    }
}

/// When the events of an occurrence were: times that can be written.
proof fn lemma_times_there(
    e: Env,
    rules: Rules,
    of: Correlation,
    s: int,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    one: Seq<int>,
)
    requires
        all_lined_up(e, rules, of, hits, tabs),
        span(of) == Some(s),
        occurs(e, rules, of, hits.flatten(), one),
    ensures
        forall|n: int|
            0 <= n < one.len() ==> (#[trigger] times_of(e, hits.flatten(), one)[n]) is Time
                && i64::MIN + s <= times_of(e, hits.flatten(), one)[n]->Time_0 <= i64::MAX,
{
    let all = hits.flatten();
    let times = times_of(e, all, one);
    assert forall|n: int| 0 <= n < one.len() implies (#[trigger] times[n]) is Time && i64::MIN + s
        <= times[n]->Time_0 <= i64::MAX by {
        assert(0 <= one[n] < all.len());
        let (m, k) = lemma_find(hits, one[n]);
        lemma_at(hits, m, k);
        assert(all_prepared(e, rules, of, hits[m], tabs[m]));
        let there = hits[m][k];
        assert(is_time(of, there.first) && is_time(of, there.last));
        assert(times[n] == when(e, all[one[n]]));
    }
}

/// The key of an occurrence: that of a row of its first event, and the time frame of its last.
proof fn lemma_one_row(
    e: Env,
    rules: Rules,
    of: Correlation,
    keys: Seq<&Named>,
    s: int,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    rows: Table,
    found: Seq<Seq<int>>,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    i: int,
) -> (r: (Record, int))
    requires
        all_lined_up(e, rules, of, hits, tabs),
        are_once(keys, of.group_by@),
        span(of) == Some(s),
        0 < s <= i64::MAX,
        of.rules@.len() > 0,
        are_shown(e, rules, of, tabs.flatten(), hits.flatten(), rows, found),
        0 <= i < rows.len(),
        occurs(e, rules, of, hits.flatten(), found[i]),
        forall|row: Record| #[trigger]
            by(row) == seq![ones(values_of_one(e, texts_of(keys), grid(of))(row))],
    ensures
        has_group(e, rules, of, hits.flatten()[found[i][0]], r.0),
        ends_at(e, hits.flatten(), found[i], Value::Time(r.1)),
        by(rows[i].row)[0] == key_of(keys, r.0).push(frame_at(e, r.1, grid(of))),
{
    let all = hits.flatten();
    let one = found[i];
    let row = rows[i].row;
    let hit = all[one[0]];
    // A row of the first event.
    assert(0 <= one[0] < all.len());
    let (m, k) = lemma_find(hits, one[0]);
    lemma_at(hits, m, k);
    assert(all_prepared(e, rules, of, hits[m], tabs[m]));
    let first = tabs[m][k].row;
    assert(super::super::says::prepared(e, rules, of, hits[m][k], first));
    assert(has_group(e, rules, of, hit, first));
    // The time of the last.
    let times = times_of(e, all, one);
    lemma_times_there(e, rules, of, s, tabs, hits, one);
    lemma_last(times);
    let t = extreme(times, true)->Time_0;
    let at = choose|n: int| 0 <= n < times.len() && #[trigger] times[n] == extreme(times, true);
    assert(when(e, all[one[at]]) == Value::Time(t));
    assert forall|n: int| 0 <= n < one.len() implies (when(
        e,
        all[#[trigger] one[n]],
    ) matches Value::Time(u) && u <= t) by {
        assert(times[n] == when(e, all[one[n]]));
    }
    assert(ends_at(e, all, one, Value::Time(t)));
    assert(shows(e, rules, of, all, rows, found));
    assert(seen(row, "last"@) == Value::Time(t));
    lemma_width(of);
    lemma_part(row, "last"@, t, grid(of));
    // The values of the key.
    let names = texts_of(keys);
    lemma_indexes(of, keys);
    lemma_key_values(e, rules, of, keys, hit, first);
    let values = values_of_one(e, names, grid(of))(row);
    let want = key_of(keys, first).push(frame_at(e, t, grid(of)));
    assert forall|j: int| 0 <= j < names.len() implies one_of(#[trigger] values[j]) == key_of(
        keys,
        first,
    )[j] by {
        let g = at_group(of, keys, j);
        assert(of.group_by@[g] == *keys[j]);
        let said = as_key(e, rules, of, of.group_by@[g], hit);
        assert(seen(row, "1."@ + by_column(of.group_by@[g].text@)) == said);
        assert(seen(first, by_column(of.group_by@[g].text@)) == said);
    }
    assert(ones(values) =~= want);
    (first, t)
}

} // verus!
