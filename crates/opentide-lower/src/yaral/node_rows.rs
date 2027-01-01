//! The rows of an input whose repeated fields are unnested: for each event of its source
//! those of the copies that the written meaning makes of it, each with the value that
//! each path has in the copy.
//!
//! What is proved: the node that `fields::Input::plan` makes gives, event after event,
//! `event_rows::rows_at` (`lemma_unnested_rows`), one row for each copy; the copies are
//! those of `meaning::stages::copies::copies_of`, as often and maybe in another order,
//! where the query reads the same repeated fields (`lemma_meant_copies`); and a path of
//! such a row is one that `fits::fits` asks for (`lemma_copy_fits`).
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, over, value_at};
use opentide_semantics::words::{DropKeep, Maps};
use opentide_yaral::reading::{Path, Step as Raw};
use vstd::prelude::*;

use super::beside::{
    answers, beside, gives_some, lemma_own_has, lemma_read_alike, lemma_reading_plain,
    lemma_set_alike, lemma_spread_alike, lemma_value_in, own_of, rows_alike, set_in, value_in,
};
use super::event_rows::{
    Layout, event_shaped, has_no_element, has_value, laid, lemma_each_pair, lemma_event_rows,
    lemma_lists_closed, lists_at, made, many, opening_of, opens_well, reads_well, rows_at, set_of,
    setter, spreader, stands, whole_of,
};
use super::fields::Input;
use super::fits::{
    comes_from, input_of, lemma_value_under, located, own_root, own_under, path_fits, path_value,
    plain, source_root, value_under,
};
use super::meaning::asked::{Asked, From, Root, Seen, Step, Typing};
use super::meaning::fields::{
    own_column, read_at, root_of, rootless, seen, start, step_of, steps_of, zero,
};
use super::meaning::stages::copies::{Copy, copies_from, copies_of, path_copies};
use super::opened::{
    closed, each_of, is_list, items, key, lemma_along, lemma_each_each, lemma_each_itself,
    lemma_each_same, lemma_found, lemma_opened_add, lemma_opened_each, lemma_same_copies,
    lists_from, opened, opens,
};
use super::own::{
    cell_of, lemma_first_steps, lemma_no_key, lemma_walked_repeats, names_only, of_a_time,
    repeated_at,
};
use super::own_rows::{
    lemma_all_stay, lemma_one_once, lemma_set_node, lemma_whole_column, sets_over,
};
use super::spelled::unique::spelled;
use super::spelled::{below_root, ends_repeated, read_name, walked};
use super::unnested::{
    Reading, bare, column_of, element_of, filling, readable, shaped_in, source_of, wanted,
};
use super::{Ctx, Lowering};
use crate::form::{Term, Value as _};
use crate::made::nodes::{each_two, is_node, lemma_expand_says, lemma_two_names, two};
use crate::made::{dressed, each_pair, lemma_dressed_plan, says_plan, says_term};
use crate::told::expanded::{lemma_expand_tells, rows_of, spread};
use crate::told::plans::lemma_node;
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{gives, lemma_plain_gives, worth};

verus! {

/// Whether a term is worth what the column of a path holds, by what it is read from.
pub(super) open spec fn reading_right(of: Typing, term: Term, r: Reading) -> bool {
    forall|q: Asked, w: World, s: Scope|
        #![trigger worth(w, term, s, filling(q, of, r, cell_of(s, source_of(of, r))))]
        q.env == w.env ==> worth(w, term, s, filling(q, of, r, cell_of(s, source_of(of, r))))
}

/// Whether the columns and the lists of each level are those of a layout.
pub(super) open spec fn made_as(
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    l: Layout,
) -> bool {
    &&& depths.len() == l.reads.len()
    &&& depths.len() == l.lists.len()
    &&& forall|d: int|
        0 <= d < depths.len() ==> level_as(#[trigger] depths[d], l.of, l.reads[d], l.lists[d])
}

/// Whether those of one level are: the columns of paths of names, in their order. Another one,
/// of a path with a place or a key ([`beside`]), only has to have some value.
pub(super) open spec fn level_as(
    level: (Vec<(String, Term)>, Vec<(String, String)>),
    of: Typing,
    reads: Seq<Reading>,
    lists: Seq<Seq<Step>>,
) -> bool {
    &&& own_of(level.0@).len() == reads.len()
    &&& level.1@.len() == lists.len()
    &&& forall|i: int|
        0 <= i < reads.len() ==> (#[trigger] own_of(level.0@)[i]).0@ == column_of(of, reads[i])
            && reading_right(of, own_of(level.0@)[i].1, reads[i])
    &&& forall|i: int|
        0 <= i < level.0@.len() && beside((#[trigger] level.0@[i]).0@) ==> answers(level.0@[i].1)
    &&& forall|k: int|
        0 <= k < lists.len() ==> (#[trigger] level.1@[k]).0@ == column_of(of, whole_of(lists[k]))
            && level.1@[k].1@ == element_of(lists[k])
}

/// Whether a plan is another with one list column unnested, where a row whose list has
/// no element stays.
pub(super) open spec fn spreads(j: formal::Json, from: formal::Json, of: (String, String)) -> bool {
    exists|m: formal::Json| #[trigger]
        dressed(j, m) && is_node(
            m,
            "expand"@,
            seq![
                ("input"@, from),
                ("columns"@, each_two(seq![of])),
                ("missing"@, DropKeep::Keep.formal()),
                ("empty"@, DropKeep::Keep.formal()),
                ("maps"@, Maps::One.formal()),
            ],
        )
}

/// How many lists the level before `ns` unnests.
pub(super) open spec fn last_of(
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    ns: int,
) -> int {
    if ns <= 0 {
        0
    } else {
        depths[ns - 1].1@.len() as int
    }
}

/// Whether a plan is another with `ns` levels' columns set, and `k` lists of the last one
/// unnested.
pub(super) open spec fn chained(
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    j: formal::Json,
    from: formal::Json,
    ns: int,
    k: int,
) -> bool
    decreases ns, k,
{
    if ns <= 0 {
        j == from
    } else if k <= 0 {
        exists|m: formal::Json| #[trigger]
            sets_over(j, m, depths[ns - 1].0@) && chained(
                depths,
                m,
                from,
                ns - 1,
                last_of(depths, ns - 1),
            )
    } else {
        exists|m: formal::Json| #[trigger]
            spreads(j, m, depths[ns - 1].1@[k - 1]) && chained(depths, m, from, ns, k - 1)
    }
}

/// A level's columns set are one level more.
pub(super) proof fn lemma_chain_set(
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    j: formal::Json,
    m: formal::Json,
    from: formal::Json,
    d: int,
)
    requires
        0 <= d,
        sets_over(j, m, depths[d].0@),
        chained(depths, m, from, d, last_of(depths, d)),
    ensures
        chained(depths, j, from, d + 1, 0),
{
    let ns = d + 1;
    assert(ns - 1 == d);
    assert(sets_over(j, m, depths[ns - 1].0@));
}

/// And a list unnested is one list more.
pub(super) proof fn lemma_chain_spread(
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    j: formal::Json,
    m: formal::Json,
    from: formal::Json,
    d: int,
    i: int,
)
    requires
        0 <= d,
        0 <= i,
        spreads(j, m, depths[d].1@[i]),
        chained(depths, m, from, d + 1, i),
    ensures
        chained(depths, j, from, d + 1, i + 1),
{
    let (ns, k) = (d + 1, i + 1);
    assert(ns - 1 == d && k - 1 == i);
    assert(spreads(j, m, depths[ns - 1].1@[k - 1]));
}

/// What a node that unnests one list is read as.
proof fn lemma_spread_node(
    j: formal::Json,
    from: formal::Json,
    of: (String, String),
    p: means::Plan,
)
    requires
        is_node(
            j,
            "expand"@,
            seq![
                ("input"@, from),
                ("columns"@, each_two(seq![of])),
                ("missing"@, DropKeep::Keep.formal()),
                ("empty"@, DropKeep::Keep.formal()),
                ("maps"@, Maps::One.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Expand { input, columns, index, missing, empty, maps } && says_plan(
            from,
            *input,
        ) && columns == seq![(of.0@, of.1@)] && index is None && missing == means::Choice::Set(
            DropKeep::Keep,
        ) && empty == means::Choice::Set(DropKeep::Keep) && maps == means::Choice::Set(Maps::One),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("columns");
    reveal_strlit("index");
    reveal_strlit("missing");
    reveal_strlit("empty");
    reveal_strlit("maps");
    let members = seq![
        ("input"@, from),
        ("columns"@, each_two(seq![of])),
        ("missing"@, DropKeep::Keep.formal()),
        ("empty"@, DropKeep::Keep.formal()),
        ("maps"@, Maps::One.formal()),
    ];
    lemma_node(j, "expand"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "columns"@ && members[2].0 == "missing"@);
    assert(members[3].0 == "empty"@ && members[4].0 == "maps"@);
    lemma_expand_says(j, p);
    crate::made::Reads::lemma_reads(DropKeep::Keep);
    crate::made::Reads::lemma_reads(Maps::One);
    lemma_two_names(seq![of]);
    assert(p->Expand_columns =~= seq![(of.0@, of.1@)]);
}

/// Where each gives one, they give those.
proof fn lemma_each_single<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>, ys: Seq<B>)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> f(#[trigger] xs[i]) == seq![ys[i]],
    ensures
        each_of(xs, f) == ys,
{
    let g = |y: B| seq![y];
    lemma_each_itself(ys, g);
    assert(xs.map_values(f) =~= ys.map_values(g));
}

/// What is done of a row where a level's columns are set, those beside the paths' too.
pub(super) open spec fn full_setter(w: World, s: Scope, set: Seq<(String, Term)>) -> spec_fn(
    Tuple,
) -> Table {
    |t: Tuple| seq![Tuple { row: over(t.row, set_in(w, s, set, t.row)), ..t }]
}

/// The rows that some rows give, where `ns` levels are set and `k` lists of the last one
/// unnested: those of `event_rows::rows_at` with the columns beside them.
pub(super) open spec fn full_rows(
    w: World,
    s: Scope,
    l: Layout,
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    ts: Table,
    ns: int,
    k: int,
) -> Table
    decreases ns, k,
{
    if ns <= 0 {
        ts
    } else if k <= 0 {
        each_of(
            full_rows(w, s, l, depths, ts, ns - 1, many(l, ns - 1)),
            full_setter(w, s, depths[ns - 1].0@),
        )
    } else {
        each_of(full_rows(w, s, l, depths, ts, ns, k - 1), spreader(l.of, l.lists[ns - 1][k - 1]))
    }
}

/// Whether the definition reads each term of the first levels.
pub(super) open spec fn all_read(
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    ns: int,
) -> bool {
    forall|d: int, i: int|
        #![trigger depths[d].0@[i]]
        0 <= d < ns && 0 <= i < depths[d].0@.len() ==> readable_as(depths[d].0@[i].1)
}

/// Whether the definition reads a term.
pub(super) open spec fn readable_as(term: Term) -> bool {
    exists|x: means::Term| #[trigger] says_term(term.formal(), x)
}

/// One more level that is read.
proof fn lemma_read_more(depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>, d: int)
    requires
        0 <= d,
        all_read(depths, d),
        forall|i: int| 0 <= i < depths[d].0@.len() ==> readable_as((#[trigger] depths[d].0@[i]).1),
    ensures
        all_read(depths, d + 1),
{
}

/// Each term that a level sets gives the value that the rows have.
proof fn lemma_level_gives(
    q: Asked,
    w: World,
    s: Scope,
    level: (Vec<(String, Term)>, Vec<(String, String)>),
    of: Typing,
    reads: Seq<Reading>,
    lists: Seq<Seq<Step>>,
    i: int,
    x: means::Term,
    here: Scope,
)
    requires
        q.env == w.env,
        level_as(level, of, reads, lists),
        0 <= i < level.0@.len(),
        says_term(level.0@[i].1.formal(), x),
        within(here, s),
    ensures
        gives(w, x, here, value_in(w, level.0@[i].1, Scope { row: here.row, ..s })),
{
    let set = level.0@;
    let term = set[i].1;
    let there = Scope { row: here.row, ..s };
    lemma_own_has(set);
    if beside(set[i].0@) {
        assert(answers(term));
        assert(gives_some(w, term, there));
        let v = choose|v: Value| #[trigger] worth(w, term, there, v);
        lemma_value_in(w, term, x, there, here, v);
    } else {
        let own = own_of(set);
        assert(own.contains(set[i]));
        let k = choose|k: int| 0 <= k < own.len() && own[k] == set[i];
        let r = reads[k];
        assert(own[k].0@ == column_of(of, r));
        let v = filling(q, of, r, cell_of(there, source_of(of, r)));
        assert(worth(w, term, there, v));
        lemma_value_in(w, term, x, there, here, v);
    }
}

/// The rows that a plan of levels gives, of those of its source: `full_rows`, and it stops
/// where its source does.
#[verifier::spinoff_prover]
proof fn lemma_chain(
    q: Asked,
    w: World,
    l: Layout,
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    from: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    ns: int,
    k: int,
) -> (source: (means::Plan, Scope))
    requires
        q.env == w.env,
        within(at, s),
        made_as(depths, l),
        chained(depths, j, from, ns, k),
        says_plan(j, p),
        0 <= ns <= depths.len(),
        0 <= k <= last_of(depths, ns),
    ensures
        says_plan(from, source.0),
        within(source.1, s),
        all_read(depths, ns),
        table(w, p, at) == match table(w, source.0, source.1) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(full_rows(w, s, l, depths, rows, ns, k)),
        },
    decreases ns, k,
{
    if ns <= 0 {
        (p, at)
    } else if k <= 0 {
        let d = ns - 1;
        let set = depths[d].0@;
        assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
        if d > 0 {
            assert(level_as(depths[d - 1], l.of, l.reads[d - 1], l.lists[d - 1]));
        }
        let m = choose|m: formal::Json| #[trigger]
            sets_over(j, m, set) && chained(depths, m, from, d, last_of(depths, d));
        let f = full_setter(w, s, set);
        if set.len() == 0 {
            let source = lemma_chain(q, w, l, depths, from, m, p, at, s, d, last_of(depths, d));
            lemma_read_more(depths, d);
            if let Ok(rows) = table(w, source.0, source.1) {
                let xs = full_rows(w, s, l, depths, rows, d, many(l, d));
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] f(xs[i]) == seq![
                    xs[i],
                ] by {
                    assert(set_in(w, s, set, xs[i].row).len() == 0);
                    assert(over(xs[i].row, set_in(w, s, set, xs[i].row)) == xs[i].row);
                }
                lemma_each_itself(xs, f);
            }
            source
        } else {
            let n = choose|n: formal::Json| #[trigger]
                dressed(j, n) && is_node(n, "map"@, seq![("input"@, m), ("set"@, each_pair(set))]);
            lemma_dressed_plan(j, n, p);
            lemma_set_node(n, m, set, p);
            let input = *p->Map_input;
            let named = p->Map_set;
            let nothing = means::Naming { names: Seq::empty(), like: Seq::empty() };
            let values = |row: Record|
                Seq::new(named.len(), |i: int| value_in(w, set[i].1, Scope { row, ..s }));
            let good = |row: Record| true;
            assert forall|here: Scope, i: int|
                within(here, at) && good(here.row) && 0 <= i < named.len() implies #[trigger] gives(
                w,
                named[i].1,
                here,
                values(here.row)[i],
            ) by {
                assert(named[i].0 == set[i].0@);
                lemma_level_gives(
                    q,
                    w,
                    s,
                    depths[d],
                    l.of,
                    l.reads[d],
                    l.lists[d],
                    i,
                    named[i].1,
                    here,
                );
            }
            lemma_map_on(w, p, at, values, good);
            let source = lemma_chain(
                q,
                w,
                l,
                depths,
                from,
                m,
                input,
                at.part(0),
                s,
                d,
                last_of(depths, d),
            );
            assert forall|i: int| 0 <= i < set.len() implies readable_as((#[trigger] set[i]).1) by {
                assert(named[i].0 == set[i].0@);
                assert(says_term(set[i].1.formal(), named[i].1));
            }
            lemma_read_more(depths, d);
            if let Ok(rows) = table(w, source.0, source.1) {
                let xs = full_rows(w, s, l, depths, rows, d, many(l, d));
                let ys = table(w, p, at)->Ok_0;
                assert(table(w, input, at.part(0)) == Ok::<Table, Stop>(xs));
                assert forall|i: int| 0 <= i < xs.len() implies f(#[trigger] xs[i]) == seq![
                    ys[i],
                ] by {
                    let row = xs[i].row;
                    lemma_all_stay(row);
                    let more = Seq::new(named.len(), |k: int| (named[k].0, values(row)[k]));
                    assert(more =~= set_in(w, s, set, row)) by {
                        assert forall|k: int| 0 <= k < more.len() implies more[k]
                            == #[trigger] set_in(w, s, set, row)[k] by {
                            assert(named[k].0 == set[k].0@);
                        }
                    }
                    assert(set_on(row, named, None, nothing, values(row)) == over(row, more));
                }
                lemma_each_single(xs, f, ys);
            }
            source
        }
    } else {
        let d = ns - 1;
        let pair = depths[d].1@[k - 1];
        let list = l.lists[d][k - 1];
        assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
        let m = choose|m: formal::Json| #[trigger]
            spreads(j, m, pair) && chained(depths, m, from, ns, k - 1);
        let n = choose|n: formal::Json| #[trigger]
            dressed(j, n) && is_node(
                n,
                "expand"@,
                seq![
                    ("input"@, m),
                    ("columns"@, each_two(seq![pair])),
                    ("missing"@, DropKeep::Keep.formal()),
                    ("empty"@, DropKeep::Keep.formal()),
                    ("maps"@, Maps::One.formal()),
                ],
            );
        lemma_dressed_plan(j, n, p);
        lemma_spread_node(n, m, pair, p);
        let input = *p->Expand_input;
        let source = lemma_chain(q, w, l, depths, from, m, input, at.part(0), s, ns, k - 1);
        let o = opening_of(l.of, list);
        match table(w, source.0, source.1) {
            Ok(rows) => {
                let xs = full_rows(w, s, l, depths, rows, ns, k - 1);
                lemma_expand_tells(w, p, at, xs);
                assert(xs.map_values(|t: Tuple| rows_of(t, o)) =~= xs.map_values(
                    spreader(l.of, list),
                ));
                assert(table(w, p, at) == Ok::<Table, Stop>(spread(xs, o)));
            },
            Err(stop) => {
                crate::told::expanded::lemma_expand_stops(w, p, at, stop);
            },
        }
        source
    }
}

/// What is done of one event.
pub(super) open spec fn event_of(
    w: World,
    s: Scope,
    l: Layout,
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    ns: int,
    k: int,
) -> spec_fn(Tuple) -> Table {
    |t: Tuple| full_rows(w, s, l, depths, seq![t], ns, k)
}

/// The rows of several events are those of each.
proof fn lemma_rows_each(
    w: World,
    s: Scope,
    l: Layout,
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    ts: Table,
    ns: int,
    k: int,
)
    ensures
        full_rows(w, s, l, depths, ts, ns, k) == each_of(ts, event_of(w, s, l, depths, ns, k)),
    decreases ns, k,
{
    let f = event_of(w, s, l, depths, ns, k);
    if ns <= 0 {
        lemma_each_itself(ts, f);
    } else {
        let (m, j) = if k <= 0 {
            (ns - 1, many(l, ns - 1))
        } else {
            (ns, k - 1)
        };
        let g = if k <= 0 {
            full_setter(w, s, depths[ns - 1].0@)
        } else {
            spreader(l.of, l.lists[ns - 1][k - 1])
        };
        lemma_rows_each(w, s, l, depths, ts, m, j);
        assert forall|i: int| 0 <= i < ts.len() implies #[trigger] f(ts[i]) == each_of(
            event_of(w, s, l, depths, m, j)(ts[i]),
            g,
        ) by {}
        lemma_each_each(ts, event_of(w, s, l, depths, m, j), g, f);
    }
}

/// Whether two rows are of the same events, and alike but for columns beside.
pub(super) open spec fn tuples_alike(a: Tuple, b: Tuple) -> bool {
    a.behind == b.behind && rows_alike(a.row, b.row)
}

/// A level's columns set leave two rows alike.
proof fn lemma_level_alike(
    q: Asked,
    w: World,
    s: Scope,
    l: Layout,
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    d: int,
    a: Tuple,
    b: Tuple,
)
    requires
        q.env == w.env,
        laid(l),
        made_as(depths, l),
        0 <= d < depths.len(),
        all_read(depths, d + 1),
        tuples_alike(a, b),
    ensures
        tuples_alike(full_setter(w, s, depths[d].0@)(a)[0], setter(q, l, d)(b)[0]),
{
    let set = depths[d].0@;
    let own = set_of(q, l, d, b.row);
    let there = Scope { row: a.row, ..s };
    assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
    lemma_own_has(set);
    assert forall|i: int| 0 <= i < own.len() implies (#[trigger] own[i]) == (
        own_of(set)[i].0@,
        value_in(w, own_of(set)[i].1, there),
    ) by {
        let r = l.reads[d][i];
        let one_of = own_of(set)[i];
        assert(reads_well(l, d, r));
        assert(one_of.0@ == column_of(l.of, r));
        lemma_reading_plain(l.of, r);
        lemma_read_alike(a.row, b.row, source_of(l.of, r));
        let v = filling(q, l.of, r, cell_of(there, source_of(l.of, r)));
        assert(worth(w, one_of.1, there, v));
        assert(set.contains(one_of));
        let k = choose|k: int| 0 <= k < set.len() && set[k] == one_of;
        assert(depths[d].0@[k] == one_of);
        let x = choose|x: means::Term| says_term(depths[d].0@[k].1.formal(), x);
        lemma_value_in(w, one_of.1, x, there, there, v);
    }
    lemma_set_alike(w, s, set, a.row, b.row, own);
}

/// The rows with the columns beside are those without them but for these.
#[verifier::spinoff_prover]
proof fn lemma_rows_alike(
    q: Asked,
    w: World,
    s: Scope,
    l: Layout,
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    ts: Table,
    ns: int,
    k: int,
)
    requires
        q.env == w.env,
        laid(l),
        made_as(depths, l),
        0 <= ns <= depths.len(),
        0 <= k <= many(l, ns),
        all_read(depths, ns),
    ensures
        full_rows(w, s, l, depths, ts, ns, k).len() == rows_at(q, l, ts, ns, k).len(),
        forall|i: int|
            0 <= i < full_rows(w, s, l, depths, ts, ns, k).len() ==> tuples_alike(
                #[trigger] full_rows(w, s, l, depths, ts, ns, k)[i],
                rows_at(q, l, ts, ns, k)[i],
            ),
    decreases ns, k,
{
    let good = |a: Tuple, b: Tuple| tuples_alike(a, b);
    if ns <= 0 {
    } else if k <= 0 {
        let d = ns - 1;
        lemma_rows_alike(q, w, s, l, depths, ts, d, many(l, d));
        let xs = full_rows(w, s, l, depths, ts, d, many(l, d));
        let ys = rows_at(q, l, ts, d, many(l, d));
        let (f, g) = (full_setter(w, s, depths[d].0@), setter(q, l, d));
        assert forall|i: int| 0 <= i < xs.len() implies f(#[trigger] xs[i]).len() == g(ys[i]).len()
            && forall|j: int|
            0 <= j < f(xs[i]).len() ==> good(#[trigger] f(xs[i])[j], g(ys[i])[j]) by {
            assert(tuples_alike(xs[i], ys[i]));
            lemma_level_alike(q, w, s, l, depths, d, xs[i], ys[i]);
        }
        lemma_each_pair(xs, ys, f, g, good);
    } else {
        lemma_rows_alike(q, w, s, l, depths, ts, ns, k - 1);
        let list = l.lists[ns - 1][k - 1];
        let o = opening_of(l.of, list);
        let xs = full_rows(w, s, l, depths, ts, ns, k - 1);
        let ys = rows_at(q, l, ts, ns, k - 1);
        let f = spreader(l.of, list);
        assert(opens_well(l, ns - 1, list));
        lemma_reading_plain(l.of, whole_of(list));
        assert forall|i: int| 0 <= i < xs.len() implies f(#[trigger] xs[i]).len() == f(ys[i]).len()
            && forall|j: int|
            0 <= j < f(xs[i]).len() ==> good(#[trigger] f(xs[i])[j], f(ys[i])[j]) by {
            assert(tuples_alike(xs[i], ys[i]));
            lemma_spread_alike(xs[i], ys[i], o);
        }
        lemma_each_pair(xs, ys, f, f, good);
    }
}

/// The repeated fields that a layout unnests, in the order it does.
pub(super) open spec fn all_lists(l: Layout) -> Seq<Seq<Step>> {
    lists_at(l, l.reads.len() as int, many(l, l.reads.len() as int))
}

/// The copies of an event that a layout has rows for.
pub(super) open spec fn copies_by(l: Layout, e: Record) -> Seq<Copy> {
    opened(seq![Map::empty()], l.of, Value::Map(e), all_lists(l))
}

/// The event of a copy, as the meaning of a field sees it.
pub(super) open spec fn seen_as(from: From, e: Record, c: Copy) -> Seen {
    Seen { from, event: e, there: true, copy: c }
}

/// Whether a row is that of a copy of an event: each path that is read has its value of
/// the copy in its own column, a list of the event's own that is unnested or read whole is
/// as the event has it, and every other column, but for those of paths with a place or a
/// key, and the events behind are the event's.
pub(super) open spec fn row_of_copy(
    q: Asked,
    l: Layout,
    root: Root,
    from: From,
    e: Tuple,
    c: Copy,
    t: Tuple,
) -> bool {
    &&& t.behind == e.behind
    &&& forall|d: int, i: int|
        0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() && !(#[trigger] l.reads[d][i]).list
            ==> one(column(Value::Map(t.row), column_of(l.of, l.reads[d][i]))) == read_at(
            q,
            seen_as(from, e.row, c),
            root,
            l.reads[d][i].under,
        )
    &&& forall|i: int|
        l.reads.len() > 0 && 0 <= i < l.reads[0].len() && (#[trigger] l.reads[0][i]).list ==> one(
            column(Value::Map(t.row), spelled(l.reads[0][i].under)),
        ) == super::own::or_none(one(column(Value::Map(e.row), spelled(l.reads[0][i].under))))
    &&& forall|name: Text| #[trigger]
        holds(t.row, name) != holds(e.row, name) || value_at(t.row, name) != value_at(e.row, name)
            ==> made(l, name, l.reads.len() as int, many(l, l.reads.len() as int)) || beside(name)
}

/// Whether some rows are those of the copies of an event, one for each.
pub(super) open spec fn rows_of_event(
    q: Asked,
    l: Layout,
    root: Root,
    from: From,
    e: Tuple,
    rows: Table,
) -> bool {
    &&& rows.len() == copies_by(l, e.row).len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> row_of_copy(
            q,
            l,
            root,
            from,
            e,
            copies_by(l, e.row)[i],
            #[trigger] rows[i],
        )
}

/// The row of a copy has the values that the meaning gives.
#[verifier::spinoff_prover]
proof fn lemma_row_meant(
    q: Asked,
    l: Layout,
    root: Root,
    from: From,
    e: Tuple,
    c: Copy,
    bare_row: Tuple,
    t: Tuple,
)
    requires
        tuples_alike(t, bare_row),
        laid(l),
        l.of == start(root),
        one(zero(q, Typing::Unknown)) == zero(q, Typing::Unknown),
        event_shaped(l, e.row),
        stands(q, l, e, c, bare_row, l.reads.len() as int, many(l, l.reads.len() as int)),
    ensures
        row_of_copy(q, l, root, from, e, c, t),
{
    let v = Value::Map(e.row);
    let of = seen_as(from, e.row, c);
    assert forall|d: int, i: int|
        0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() && !(
        #[trigger] l.reads[d][i]).list implies one(
        column(Value::Map(t.row), column_of(l.of, l.reads[d][i])),
    ) == read_at(q, of, root, l.reads[d][i].under) by {
        let r = l.reads[d][i];
        assert(reads_well(l, d, r));
        assert(shaped_in(l.of, v, r));
        assert(has_value(bare_row.row, column_of(l.of, r), wanted(q, c, l.of, v, r)));
        lemma_reading_plain(l.of, r);
        assert(!beside(column_of(l.of, r)));
        assert(holds(t.row, column_of(l.of, r)));
        lemma_whole_column(t.row, column_of(l.of, r));
        lemma_no_key(r.under);
        lemma_found(c, l.of, v, r.under);
        let b = bare(c, l.of, v, r);
        assert(one(b) == b) by {
            if repeated_at(l.of, r.under, r.under.len() - 1) {
                let all = items(c, l.of, v, r.under);
                if c.dom().contains(key(r.under)) && c[key(r.under)] < all.len() {
                    assert(!(all[c[key(r.under)] as int] is List));
                }
            } else {
                assert(one(super::opened::raw(c, l.of, v, r.under)) == super::opened::raw(
                    c,
                    l.of,
                    v,
                    r.under,
                ));
            }
        }
    }
    assert forall|i: int|
        l.reads.len() > 0 && 0 <= i < l.reads[0].len() && (
        #[trigger] l.reads[0][i]).list implies one(
        column(Value::Map(t.row), spelled(l.reads[0][i].under)),
    ) == super::own::or_none(one(column(Value::Map(e.row), spelled(l.reads[0][i].under)))) by {
        let r = l.reads[0][i];
        let n = r.under.len() as int;
        assert(reads_well(l, 0, r));
        assert(has_value(bare_row.row, column_of(l.of, r), wanted(q, c, l.of, v, r)));
        lemma_reading_plain(l.of, r);
        assert(!beside(column_of(l.of, r)));
        assert(holds(t.row, column_of(l.of, r)));
        lemma_whole_column(t.row, column_of(l.of, r));
        super::unnested::lemma_depth(l.of, r.under, 0, n - 1);
        super::unnested::lemma_text_there(r.under);
        assert(r.under.subrange(0, n) =~= r.under);
        lemma_one_once(column(v, spelled(r.under)));
    }
}

/// The rows of an input that unnests repeated fields: those of its source's events, one
/// after another, for each event one for each copy, with what each path has in it.
pub(super) proof fn lemma_unnested_rows(
    q: Asked,
    w: World,
    l: Layout,
    depths: Seq<(Vec<(String, Term)>, Vec<(String, String)>)>,
    root: Root,
    came: From,
    from: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
) -> (source: (means::Plan, Scope))
    requires
        q.env == w.env,
        within(at, s),
        one(zero(q, Typing::Unknown)) == zero(q, Typing::Unknown),
        laid(l),
        l.of == start(root),
        made_as(depths, l),
        chained(depths, j, from, depths.len() as int, last_of(depths, depths.len() as int)),
        says_plan(j, p),
    ensures
        says_plan(from, source.0),
        within(source.1, s),
        match table(w, source.0, source.1) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(events) => {
                let n = l.reads.len() as int;
                &&& table(w, p, at) == Ok::<Table, Stop>(
                    each_of(events, event_of(w, s, l, depths, n, many(l, n))),
                )
                &&& forall|i: int|
                    0 <= i < events.len() && event_shaped(l, events[i].row) && has_no_element(
                        events[i].row,
                    ) ==> rows_of_event(
                        q,
                        l,
                        root,
                        came,
                        #[trigger] events[i],
                        event_of(w, s, l, depths, n, many(l, n))(events[i]),
                    )
            },
        },
{
    let n = l.reads.len() as int;
    if n > 0 {
        assert(level_as(depths[n - 1], l.of, l.reads[n - 1], l.lists[n - 1]));
    }
    let source = lemma_chain(q, w, l, depths, from, j, p, at, s, n, many(l, n));
    if let Ok(events) = table(w, source.0, source.1) {
        lemma_rows_each(w, s, l, depths, events, n, many(l, n));
        assert forall|i: int|
            0 <= i < events.len() && event_shaped(l, events[i].row) && has_no_element(
                events[i].row,
            ) implies rows_of_event(
            q,
            l,
            root,
            came,
            #[trigger] events[i],
            event_of(w, s, l, depths, n, many(l, n))(events[i]),
        ) by {
            let e = events[i];
            lemma_event_rows(q, l, e, n, many(l, n));
            lemma_rows_alike(q, w, s, l, depths, seq![e], n, many(l, n));
            let bare_rows = rows_at(q, l, seq![e], n, many(l, n));
            let rows = full_rows(w, s, l, depths, seq![e], n, many(l, n));
            assert forall|m: int| 0 <= m < rows.len() implies row_of_copy(
                q,
                l,
                root,
                came,
                e,
                copies_by(l, e.row)[m],
                #[trigger] rows[m],
            ) by {
                assert(tuples_alike(rows[m], bare_rows[m]));
                lemma_row_meant(q, l, root, came, e, copies_by(l, e.row)[m], bare_rows[m], rows[m]);
            }
        }
    }
    source
}

/// Whether a path is one whose copies are proved: of names alone, that the source has no
/// name of its own for, in the source's own message.
pub(super) open spec fn copied_plainly(from: From, root: Root, path: Path) -> bool {
    &&& !(from is Stage) && !(from is Table)
    &&& names_only(rootless(steps_of(path)))
    &&& own_column(from, steps_of(path)) is None
    &&& root_of(from, steps_of(path)) == root
}

/// The repeated fields that some paths go through, path after path.
pub(super) open spec fn lists_read(of: Typing, read: Seq<Path>) -> Seq<Seq<Step>>
    decreases read.len(),
{
    if read.len() == 0 {
        Seq::empty()
    } else {
        lists_read(of, read.drop_last()) + lists_from(of, rootless(steps_of(read.last())), 0)
    }
}

/// The copies that the meaning makes for some paths are those that opening the repeated
/// fields they go through gives.
proof fn lemma_copies_opened(from: From, e: Record, read: Seq<Path>, root: Root, first: Copy)
    requires
        forall|i: int| 0 <= i < read.len() ==> copied_plainly(from, root, #[trigger] read[i]),
    ensures
        copies_from(from, e, read, first) == opened(
            seq![first],
            start(root),
            Value::Map(e),
            lists_read(start(root), read),
        ),
    decreases read.len(),
{
    if read.len() > 0 {
        let (less, path) = (read.drop_last(), read.last());
        let (of, v) = (start(root), Value::Map(e));
        assert forall|i: int| 0 <= i < less.len() implies copied_plainly(
            from,
            root,
            #[trigger] less[i],
        ) by {
            assert(less[i] == read[i]);
        }
        assert(copied_plainly(from, root, read[read.len() - 1]));
        lemma_copies_opened(from, e, less, root, first);
        let cs = copies_from(from, e, less, first);
        let under = rootless(steps_of(path));
        let lists = lists_from(of, under, 0);
        lemma_opened_add(seq![first], of, v, lists_read(of, less), lists);
        lemma_opened_each(cs, of, v, lists);
        lemma_no_key(under);
        let f = |c: Copy| path_copies(from, e, read.last(), c);
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] f(cs[i]) == opens(of, v, lists)(
            cs[i],
        ) by {
            lemma_along(cs[i], of, v, under);
        }
        lemma_each_same(cs, f, opens(of, v, lists));
    }
}

/// The repeated fields of a path, from the outermost in.
pub(super) proof fn lemma_lists_from(of: Typing, steps: Seq<Step>, n: int, list: Seq<Step>)
    requires
        0 <= n <= steps.len(),
    ensures
        lists_from(of, steps, n).contains(list) <==> exists|k: int|
            n <= k < steps.len() && #[trigger] repeated_at(of, steps, k) && list == steps.take(
                k + 1,
            ),
    decreases steps.len() - n,
{
    if n < steps.len() {
        lemma_lists_from(of, steps, n + 1, list);
        let rest = lists_from(of, steps, n + 1);
        if repeated_at(of, steps, n) {
            let first = seq![steps.take(n + 1)];
            assert((first + rest)[0] == steps.take(n + 1));
            if rest.contains(list) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == list;
                assert((first + rest)[i + 1] == list);
            }
            if (first + rest).contains(list) {
                let i = choose|i: int| 0 <= i < (first + rest).len() && (first + rest)[i] == list;
                if i > 0 {
                    assert(rest[i - 1] == list);
                }
            }
        }
    }
}

/// Each of them stands behind those above it, in front of what else is read.
proof fn lemma_path_closed(of: Typing, before: Seq<Seq<Step>>, steps: Seq<Step>, n: int)
    requires
        names_only(steps),
        0 <= n <= steps.len(),
        closed(of, before),
        forall|k: int|
            0 <= k < n && #[trigger] repeated_at(of, steps, k) ==> before.contains(
                steps.take(k + 1),
            ),
    ensures
        closed(of, before + lists_from(of, steps, n)),
    decreases steps.len() - n,
{
    if n >= steps.len() {
        assert(before + lists_from(of, steps, n) =~= before);
    } else if repeated_at(of, steps, n) {
        let list = steps.take(n + 1);
        let more = before.push(list);
        super::opened::lemma_prefix(of, steps, n + 1);
        assert forall|i: int| 0 <= i < more.len() implies is_list(of, #[trigger] more[i]) && forall|
            k: int,
        |
            0 <= k < more[i].len() - 1 && #[trigger] repeated_at(of, more[i], k) ==> more.take(
                i,
            ).contains(more[i].take(k + 1)) by {
            if i < before.len() {
                assert(more[i] == before[i]);
                assert(more.take(i) =~= before.take(i));
            } else {
                assert(more.take(i) =~= before);
                assert forall|k: int|
                    0 <= k < list.len() - 1 && #[trigger] repeated_at(
                        of,
                        list,
                        k,
                    ) implies before.contains(list.take(k + 1)) by {
                    assert(repeated_at(of, steps, k));
                    assert(list.take(k + 1) =~= steps.take(k + 1));
                }
            }
        }
        assert forall|k: int|
            0 <= k < n + 1 && #[trigger] repeated_at(of, steps, k) implies more.contains(
            steps.take(k + 1),
        ) by {
            if k < n {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == steps.take(k + 1);
                assert(more[i] == steps.take(k + 1));
            } else {
                assert(more[before.len() as int] == list);
            }
        }
        lemma_path_closed(of, more, steps, n + 1);
        assert(before + lists_from(of, steps, n) =~= more + lists_from(of, steps, n + 1));
    } else {
        lemma_path_closed(of, before, steps, n + 1);
    }
}

/// The repeated fields of several paths too.
proof fn lemma_read_closed(from: From, root: Root, read: Seq<Path>)
    requires
        forall|i: int| 0 <= i < read.len() ==> copied_plainly(from, root, #[trigger] read[i]),
    ensures
        closed(start(root), lists_read(start(root), read)),
    decreases read.len(),
{
    if read.len() > 0 {
        let less = read.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies copied_plainly(
            from,
            root,
            #[trigger] less[i],
        ) by {
            assert(less[i] == read[i]);
        }
        assert(copied_plainly(from, root, read[read.len() - 1]));
        lemma_read_closed(from, root, less);
        lemma_path_closed(
            start(root),
            lists_read(start(root), less),
            rootless(steps_of(read.last())),
            0,
        );
    }
}

/// The copies of an event that an input has rows for are those that the meaning makes for
/// the paths that the query reads, each as often, where the input unnests the repeated
/// fields that those go through and no other. The order may be another: the meaning
/// takes path after path, the input level after level.
pub(super) proof fn lemma_meant_copies(
    l: Layout,
    root: Root,
    from: From,
    e: Record,
    read: Seq<Path>,
)
    requires
        laid(l),
        l.of == start(root),
        forall|i: int| 0 <= i < read.len() ==> copied_plainly(from, root, #[trigger] read[i]),
        forall|list: Seq<Step>| #[trigger]
            all_lists(l).contains(list) <==> #[trigger] lists_read(l.of, read).contains(list),
    ensures
        copies_by(l, e).to_multiset() == copies_of(from, e, read).to_multiset(),
        all_lists(l) == lists_read(l.of, read) ==> copies_by(l, e) == copies_of(from, e, read),
{
    let n = l.reads.len() as int;
    lemma_copies_opened(from, e, read, root, Map::empty());
    lemma_read_closed(from, root, read);
    lemma_lists_closed(l, n, many(l, n));
    lemma_same_copies(l.of, Value::Map(e), all_lists(l), lists_read(l.of, read));
}

/// A path of an input is one that the row of a copy fits, where the row has the value
/// that the path has in the copy.
pub(super) proof fn lemma_copy_fits(l: Lowering, q: Asked, w: World, at: Scope, i: int, path: Path)
    requires
        0 <= i < l.inputs@.len() && i <= usize::MAX,
        plain(l, path),
        located(l, path) matches Some((n, _)) && n == i,
        !(l.inputs@[i].source is Stage),
        comes_from(l.inputs@[i].source, seen(q, path.of@).from),
        ({
            let (of, root) = (seen(q, path.of@), own_root(l.inputs@[i].source));
            let r = Reading { under: rootless(steps_of(path)), list: false };
            &&& readable(start(root), r)
            &&& own_under(of.from, root, r.under) is None
            &&& !of_a_time(root, r.under)
            &&& one(column(Value::Map(at.row), column_of(start(root), r))) == read_at(
                q,
                of,
                root,
                r.under,
            )
        }),
    ensures
        path_fits(l, Ctx::Below(i as usize), q, w, at, path, false),
{
    let source = l.inputs@[i].source;
    let steps = steps_of(path);
    let (of, root) = (seen(q, path.of@), own_root(source));
    let under = rootless(steps);
    let r = Reading { under, list: false };
    let raw = below_root(path.steps@);
    assert(input_of(l, path.of@) == Some(i));
    assert(path.steps@.map_values(|step: Raw| step_of(step)) =~= steps);
    assert(source_root(source, path.steps@) == root);
    assert(root_of(of.from, steps) == root);
    assert(raw.map_values(|step: Raw| step_of(step)) =~= under);
    let typed = walked(root, raw).steps;
    assert(located(l, path) == Some((i, typed)));
    let n = raw.len() as int;
    lemma_first_steps(root, raw, n);
    assert(typed.take(n) =~= typed);
    assert(under.take(n) =~= under);
    lemma_walked_repeats(root, raw, n - 1);
    assert(typed.last() == typed[n - 1]);
    assert(ends_repeated(typed) == repeated_at(start(root), under, n - 1));
    assert(read_name(typed, false) == column_of(start(root), r));
    lemma_value_under(q, path);
    assert(path_value(q, path, false, typed) == value_under(q, of, root, under));
    lemma_plain_gives(
        w,
        means::Term::Field(column_of(start(root), r), None),
        at,
        read_at(q, of, root, under),
    );
}

/// An example, so that what is asked of an event and of an input is seen to hold of some:
/// a repeated field `name` read as one of its elements, and an event with two texts in it,
/// are as asked, and the event has two rows, of its first and of its second text.
proof fn lemma_example_two(q: Asked, of: Typing, name: Text, a: Text, b: Text, t: Tuple)
    requires
        repeated_at(of, seq![Step::Name(name)], 0),
        super::spelled::unique::reader_name(name),
        t.row == seq![(name, Value::List(seq![Value::Str(a), Value::Str(b)]))],
    ensures
        ({
            let under = seq![Step::Name(name)];
            let one_of = Reading { under, list: false };
            let l = Layout {
                of,
                reads: seq![seq![whole_of(under)], seq![one_of]],
                lists: seq![seq![under], Seq::empty()],
            };
            let rows = rows_at(q, l, seq![t], 2, 0);
            &&& laid(l) && event_shaped(l, t.row) && has_no_element(t.row)
            &&& rows.len() == 2
            &&& value_at(rows[0].row, element_of(under)) == Value::Str(a)
            &&& value_at(rows[1].row, element_of(under)) == Value::Str(b)
        }),
{
    let under = seq![Step::Name(name)];
    let one_of = Reading { under, list: false };
    let l = Layout {
        of,
        reads: seq![seq![whole_of(under)], seq![one_of]],
        lists: seq![seq![under], Seq::empty()],
    };
    let v = Value::Map(t.row);
    let all = seq![Value::Str(a), Value::Str(b)];
    assert(under[0] == Step::Name(name));
    reveal_with_fuel(super::unnested::depth_of, 2);
    reveal_with_fuel(super::opened::last_open, 2);
    assert(under.take(1) =~= under);
    assert(l.reads[0][0] == whole_of(under) && l.reads[1][0] == one_of && l.lists[0][0] == under);
    assert(l.lists[0].contains(under));
    assert(l.reads[0].contains(whole_of(under)));
    assert(laid(l));
    assert(under.subrange(0, 1) =~= under);
    assert(under.drop_last() =~= Seq::<Step>::empty());
    assert(spelled(under.drop_last()) == Seq::<char>::empty());
    assert(spelled(under) == name);
    reveal_with_fuel(opentide_semantics::value::place, 2);
    assert(t.row.last() == t.row[0]);
    lemma_whole_column(t.row, name);
    assert forall|c: Copy| #[trigger] items(c, of, v, under) == all by {}
    assert(has_no_element(t.row)) by {
        reveal_strlit("$element.");
        assert forall|n: Text| #[trigger] holds(t.row, n) implies n == name by {
            assert(t.row.drop_last().len() == 0);
        }
        if name.len() > 9 && name.take(9) == "$element."@ {
            assert(name[0] == name.take(9)[0]);
            assert(super::spelled::unique::name_char(name[0]));
        }
    }
    assert(event_shaped(l, t.row));
    lemma_event_rows(q, l, t, 2, 0);
    reveal_with_fuel(lists_at, 4);
    let none: Copy = Map::empty();
    let lists = lists_at(l, 2, 0);
    assert(lists =~= seq![under]);
    assert(lists.drop_last() =~= Seq::<Seq<Step>>::empty());
    reveal_with_fuel(opened, 2);
    let g = super::opened::opener(of, v, under);
    super::opened::lemma_each_few(none, g);
    let cs = opened(seq![none], of, v, lists);
    assert(cs == super::opened::open_one(none, of, v, under));
    assert(cs.len() == 2);
    let rows = rows_at(q, l, seq![t], 2, 0);
    assert forall|i: int| 0 <= i < 2 implies value_at((#[trigger] rows[i]).row, element_of(under))
        == all[i] by {
        assert(stands(q, l, t, cs[i], rows[i], 2, 0));
        assert(has_value(
            rows[i].row,
            column_of(of, l.reads[1][0]),
            wanted(q, cs[i], of, v, one_of),
        ));
        lemma_found(cs[i], of, v, under);
    }
}

} // verus!
