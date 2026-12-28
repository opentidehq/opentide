//! `path`: "one row per chain of min to max link rows" (specs/mir.md,
//! "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_maybe_predicate, lemma_opens, lemma_plan, lemma_well_formed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Fate, Scope as Sees, Table, Tuple, behind, both as formal_both, each_row, taken, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{path_is, reading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Reads, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, says, table as formal_table, term as formal_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, Link, chains, holds_on, prefixed, under};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, key, over, own as is_own, with};

use crate::aggregated::how_many;
use crate::budget::Budget;
use crate::chained::{Linked, all_chains};
#[cfg(verus_keep_ghost)]
use crate::chained::{are_chains, first_chains, link_of, links_of, may_start, most_of, started};
use crate::constant::set;
use crate::family::both;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here, joined, lemma_joined};
use crate::given::{Ended, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lemma_open_both};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::keyed::again;
use crate::module::Plan;
#[cfg(verus_keep_ghost)]
use crate::option::limit_of_if;
use crate::option::{limit, limit_if};
use crate::parted::holds;
#[cfg(verus_keep_ghost)]
use crate::parted::test_if;
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, is_node, is_table, lemma_node, makes, term_if};
use crate::read::characters;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give, to_table};
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::sides::all_matches;
use crate::size::hold_line;
use crate::some_groups::events_behind;
#[cfg(verus_keep_ghost)]
use crate::stand::key_of;
use crate::stirred::row_over;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::to_value;
#[cfg(verus_keep_ghost)]
use crate::value::{Value, record_of, value_of};
#[cfg(verus_keep_ghost)]
use crate::view::{limit_of, module_of, plan_of, term_of};
use crate::work::{lay_columns, widths};

verus! {

/// What is read of the row with this number: a link.
spec fn link_at(f: World, p: Plan, table: Table, i: int, s: Sees) -> Fate<Link> {
    match p {
        Plan::Path { from, to, time, start, end, .. } => {
            let here = |n: nat| s.part(n).on(i as nat, table[i].row);
            match formal_both(
                formal_both(
                    formal_term(f, term_of(from), here(0)),
                    formal_term(f, term_of(to), here(1)),
                ),
                formal_both(
                    match time {
                        Some(time) => formal_term(f, term_of(time), here(2)),
                        None => Ok(Means::Missing),
                    },
                    formal_both(
                        holds_on(says(f, test_if(start)), table, i, s.part(3)),
                        holds_on(says(f, test_if(end)), table, i, s.part(4)),
                    ),
                ),
            ) {
                Err(stop) => Err(stop),
                Ok(((from, to), (when, (starts, ends)))) => Ok(
                    Link {
                        row: i,
                        from: key(from),
                        to: key(to),
                        time: match time {
                            Some(_) => Some(key(when)),
                            None => None,
                        },
                        starts: starts || start is None,
                        ends: ends || end is None,
                    },
                ),
            }
        },
        _ => arbitrary(),
    }
}

/// One link, as the rows one row gives.
spec fn as_rows(link: Fate<Link>) -> Fate<Seq<Link>> {
    match link {
        Ok(link) => Ok(seq![link]),
        Err(stop) => Err(stop),
    }
}

/// The links of a table.
spec fn of_links(p: Plan, table: Table) -> Family<Seq<Link>> {
    |f: World, s: Sees| |i: int| as_rows(link_at(f, p, table, i, s))
}

/// A link, to the definition, or why there is none.
spec fn to_link(r: Result<Linked, Ended>) -> Result<Seq<Link>, Ended> {
    match r {
        Ok(of) => Ok(seq![link_of(of)]),
        Err(why) => Err(why),
    }
}

/// Some links, or why there are none.
spec fn to_links(r: Result<Vec<Linked>, Ended>) -> Result<Seq<Link>, Ended> {
    match r {
        Ok(of) => Ok(links_of(of@)),
        Err(why) => Err(why),
    }
}

/// Whether every link is a row of a table with `n`.
spec fn are_linked(links: Seq<Linked>, n: int) -> bool {
    forall|i: int| 0 <= i < links.len() ==> (#[trigger] links[i]).row < n
}

/// The names of a `path`.
spec fn names_in(p: Plan) -> (Text, Text, Text) {
    match p {
        Plan::Path { first, last, hops, .. } => (first@, last@, hops@),
        _ => arbitrary(),
    }
}

/// Which chains are rows.
spec fn long_enough(links: Seq<Link>, min: nat) -> spec_fn(Seq<int>) -> bool {
    |c: Seq<int>| min <= c.len() && links[c.last()].ends
}

/// The row of a chain of rows.
spec fn row_from(table: Table, names: (Text, Text, Text), on: Seq<int>) -> Tuple {
    Tuple {
        row: with(
            over(prefixed(names.0, table[on[0]].row), prefixed(names.1, table[on.last()].row)),
            names.2,
            Means::Int(on.len() as int),
        ),
        behind: behind(those(table, on)),
    }
}

/// The rows that the links of a chain are.
spec fn rows_on(links: Seq<Link>, c: Seq<int>) -> Seq<int> {
    c.map_values(|i: int| links[i].row)
}

/// The row of a chain of links.
spec fn chain_row(table: Table, names: (Text, Text, Text), links: Seq<Link>, c: Seq<int>) -> Tuple {
    Tuple {
        row: with(
            over(
                prefixed(names.0, table[links[c[0]].row].row),
                prefixed(names.1, table[links[c.last()].row].row),
            ),
            names.2,
            Means::Int(c.len() as int),
        ),
        behind: behind(those(table, rows_on(links, c))),
    }
}

/// The rows of some chains.
spec fn chain_rows(
    table: Table,
    names: (Text, Text, Text),
    links: Seq<Link>,
    min: nat,
    all: Seq<Seq<int>>,
) -> Table {
    all.filter(long_enough(links, min)).map_values(|c: Seq<int>| chain_row(table, names, links, c))
}

/// `path`.
spec fn path_node(p: Plan) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match p {
                Plan::Path { from, to, min, max, time, start, end, .. } => nodes::path(
                    rows,
                    reading(f, term_of(from)),
                    reading(f, term_of(to)),
                    taken(f.env, limit_of(min)),
                    taken_if(f.env, limit_of_if(max)),
                    time_reads(f, p),
                    says(f, test_if(start)),
                    says(f, test_if(end)),
                    names_in(p),
                    s.part(9),
                ),
                _ => arbitrary(),
            }
}

/// The time of a link, by what it reads.
spec fn time_reads(f: World, p: Plan) -> Option<Reads> {
    match p {
        Plan::Path { time: Some(time), .. } => Some(reading(f, term_of(time))),
        _ => None,
    }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_path_node(w: Here, at: Scope, p: Plan)
    ensures
        p matches Plan::Path { link, .. } ==> is_node(
            w,
            at,
            plan_of(p),
            plan_of(*link),
            path_node(p),
        ),
{
    if let Plan::Path { link, time, .. } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal_table(
            f,
            plan_of(p),
            s,
        ) == match formal_table(f, plan_of(*link), s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => path_node(p)(rows)(f, s),
        } by {
            path_is(f, plan_of(p), s);
        }
    }
}

/// Its rows, from its links.
#[verifier::spinoff_prover]
proof fn lemma_path(f: World, p: Plan, table: Table, s: Sees)
    ensures
        p matches Plan::Path { min, max, .. } ==> path_node(p)(table)(f, s) == match each_row(
            table.len(),
            of_links(p, table)(f, s.part(9)),
        ) {
            Err(stop) => Err(stop),
            Ok(links) => Ok(
                chain_rows(
                    table,
                    names_in(p),
                    links,
                    taken(f.env, limit_of(min)),
                    first_chains(links, taken_if(f.env, limit_of_if(max)), links.len()),
                ),
            ),
        },
{
    reveal(nodes::path);
    broadcast use each_row_same;

    if let Plan::Path { from, to, min, max, time, start, end, .. } = p {
        let at = s.part(9);
        let (min, max) = (taken(f.env, limit_of(min)), taken_if(f.env, limit_of_if(max)));
        let (from, to) = (reading(f, term_of(from)), reading(f, term_of(to)));
        let time = time_reads(f, p);
        let (first, last) = (says(f, test_if(start)), says(f, test_if(end)));
        assert(first is None == start is None && last is None == end is None) by {
            reveal(says);
        }
        let theirs = |i: int|
            {
                let here = |n: nat| at.part(n).on(i as nat, table[i].row);
                match formal_both(
                    formal_both(from(here(0)), to(here(1))),
                    formal_both(
                        match time {
                            Some(time) => time(here(2)),
                            None => Ok(Means::Missing),
                        },
                        formal_both(
                            holds_on(first, table, i, at.part(3)),
                            holds_on(last, table, i, at.part(4)),
                        ),
                    ),
                ) {
                    Err(stop) => Err(stop),
                    Ok(((f, t), (when, (starts, ends)))) => Ok(
                        seq![
                            Link {
                                row: i,
                                from: key(f),
                                to: key(t),
                                time: match time {
                                    Some(_) => Some(key(when)),
                                    None => None,
                                },
                                starts: starts || first is None,
                                ends: ends || last is None,
                            },
                        ],
                    ),
                }
            };
        let ours = of_links(p, table)(f, at);
        assert forall|i: int| 0 <= i < table.len() implies #[trigger] theirs(i) == ours(i) by {}
        assert(each_row(table.len(), theirs) == each_row(table.len(), ours));
        if let Ok(links) = each_row(table.len(), ours) {
            lemma_rows(table, names_in(p), links, min, max);
        }
    }
}

/// The rows of the chains, as the definition writes them.
#[verifier::spinoff_prover]
proof fn lemma_rows(
    table: Table,
    names: (Text, Text, Text),
    links: Seq<Link>,
    min: nat,
    max: Option<nat>,
)
    ensures
        ({
            let all = Seq::new(links.len(), |i: int| i).filter(
                |i: int| links[i].starts && max != Some(0nat),
            ).map_values(|i: int| chains(links, seq![i], max, links.len())).flatten();
            all.filter(|c: Seq<int>| min <= c.len() && links[c.last()].ends).map_values(
                |c: Seq<int>|
                    Tuple {
                        row: with(
                            over(
                                prefixed(names.0, table[links[c[0]].row].row),
                                prefixed(names.1, table[links[c.last()].row].row),
                            ),
                            names.2,
                            Means::Int(c.len() as int),
                        ),
                        behind: behind(those(table, c.map_values(|i: int| links[i].row))),
                    },
            )
        }) == chain_rows(table, names, links, min, first_chains(links, max, links.len())),
{
    let starts = |i: int| links[i].starts && max != Some(0nat);
    assert(starts =~= may_start(links, max));
    let each = |i: int| chains(links, seq![i], max, links.len());
    assert(each =~= started(links, max));
    let long = |c: Seq<int>| min <= c.len() && links[c.last()].ends;
    assert(long =~= long_enough(links, min));
    let row = |c: Seq<int>|
        Tuple {
            row: with(
                over(
                    prefixed(names.0, table[links[c[0]].row].row),
                    prefixed(names.1, table[links[c.last()].row].row),
                ),
                names.2,
                Means::Int(c.len() as int),
            ),
            behind: behind(those(table, c.map_values(|i: int| links[i].row))),
        };
    assert forall|c: Seq<int>| #[trigger] row(c) == chain_row(table, names, links, c) by {
        assert(c.map_values(|i: int| links[i].row) =~= rows_on(links, c));
    }
    assert(row =~= |c: Seq<int>| chain_row(table, names, links, c));
}

} // verus!

/// A column's name under another.
#[verus_spec(r =>
    ensures
        r@ == under(prefix@, name@),
)]
pub(crate) fn name_under(prefix: &str, name: &str) -> String {
    let all = characters(name);
    let own = !all.is_empty() && all[0] == '$' && !(all.len() > 1 && all[1] == '$');
    let mut out = String::new();
    if own {
        out.push('$');
    }
    out.push_str(prefix);
    out.push('.');
    let mut i: usize = if own { 1 } else { 0 };
    proof_decl! {
        let ghost front = if own {
            seq!['$'] + prefix@ + seq!['.']
        } else {
            prefix@ + seq!['.']
        };
        let ghost from = i as int;
    }
    proof! { assert(out@ =~= front + name@.subrange(from, from)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= from <= i <= all@.len(),
            all@ == name@,
            out@ == front + name@.subrange(from, i as int),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        out.push(all[i]);
        proof! {
            assert(name@.subrange(from, i + 1) =~= name@.subrange(from, i as int).push(
                name@[i as int]));
            assert(out@ =~= front + name@.subrange(from, i + 1));
        }
        i += 1;
    }
    proof! {
        assert(name@.subrange(from, i as int) =~= name@.skip(from));
        assert(name@.skip(0) =~= name@);
        assert(own == is_own(name@));
    }
    out
}

/// A row's columns under a name.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        record_of(r) == prefixed(prefix@, record_of(*row)),
)]
pub(crate) fn row_under(prefix: &str, row: &Row) -> Row {
    let mut out: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = record_of(*row).map_values(
            |c: (Text, Means)| (under(prefix@, c.0), c.1));
    }
    proof! {
        assert(record_of(out) =~= Seq::empty());
        assert(all.take(0).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
            all == record_of(*row).map_values(|c: (Text, Means)| (under(prefix@, c.0), c.1)),
            all.len() == row@.len(),
            record_of(out) == over(Seq::empty(), all.take(i as int)),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(record_of(*row)[i as int] == (row@[i as int].0@, value_of(row@[i as int].1)));
            assert(all.take(i + 1).last() == (
                under(prefix@, row@[i as int].0@), value_of(row@[i as int].1)));
        }
        set(
            &mut out,
            name_under(prefix, row[i].0.as_str()),
            again(&row[i].1),
        );
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

verus! {

/// The time of a link as it was found, to the definition.
spec fn to_when(r: Result<Option<Value>, Ended>) -> Result<Means, Ended> {
    match r {
        Ok(Some(when)) => Ok(value_of(when)),
        Ok(None) => Ok(Means::Missing),
        Err(why) => Err(why),
    }
}

} // verus!

/// The link a row is.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Path,
        i < rows@.len(),
    ensures
        gives(*w, at, of_links(*p, lines_of(rows@)), i as int, to_link(r)),
        r matches Ok(r) ==> r.row == i,
    decreases w.left, *p, 1nat,
)]
fn link(
    w: &Here<'_>,
    p: &Plan,
    rows: &Vec<Line>,
    i: usize,
    at: Scope<'_>,
) -> Result<Linked, Ended> {
    let Plan::Path {
        from,
        to,
        time,
        start,
        end,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        let m = module_of(*w.module);
        lemma_plan(m, *p);
        lemma_well_formed(m, plan(plan_of(*p)));
        lemma_maybe_predicate(m, *start);
        lemma_maybe_predicate(m, *end);
    }
    let on = Scope {
        row: &rows[i].row,
        ..at
    };
    proof_decl! { let ghost lines = lines_of(rows@); }
    proof! {
        assert(lines[i as int] == line_of(rows@[i as int]));
        assert forall|f: World, s: Sees, n: nat|
            #![trigger is_here(*w, at, f, s), s.part(n)]
            is_here(*w, at, f, s) implies is_here(
            *w,
            on,
            f,
            s.part(n).on(i as nat, lines[i as int].row),
        ) && is_here(*w, at, f, s.part(n)) by {}
    }
    let left = term(w, from, on);
    let right = term(w, to, on);
    let when = match time {
        Some(time) => match term(w, time, on) {
            Ok(when) => Ok(Some(when)),
            Err(why) => Err(why),
        },
        None => Ok(None),
    };
    let opens = holds(w, start, rows, i, at);
    let closes = holds(w, end, rows, i, at);
    proof_decl! {
        let ghost (x, y, z) = (to_value(left), to_value(right), to_when(when));
        let ghost (s0, e0) = (opens, closes);
    }
    let found = both(both(left, right), both(when, both(opens, closes)));
    let r = match found {
        Err(why) => Err(why),
        Ok(((from, to), (time, (starts, ends)))) => Ok(Linked {
            row: i,
            from,
            to,
            time,
            starts: starts || start.is_none(),
            ends: ends || end.is_none(),
        }),
    };
    proof! {
        reveal(says);
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_link(r),
            of_links(*p, lines)(f, s)(i as int),
        ) by {
            let row = lines[i as int].row;
            assert(is_here(*w, at, f, s.part(0)));
            assert(is_here(*w, at, f, s.part(1)));
            assert(is_here(*w, at, f, s.part(2)));
            assert(is_here(*w, at, f, s.part(3)));
            assert(is_here(*w, at, f, s.part(4)));
            let fx = formal_term(f, term_of(*from), s.part(0).on(i as nat, row));
            let fy = formal_term(f, term_of(*to), s.part(1).on(i as nat, row));
            let fz = match *time {
                Some(time) => formal_term(f, term_of(time), s.part(2).on(i as nat, row)),
                None => Ok(Means::Missing),
            };
            let fs = holds_on(says(f, test_if(*start)), lines, i as int, s.part(3));
            let fe = holds_on(says(f, test_if(*end)), lines, i as int, s.part(4));
            assert(agrees(*w, x, fx));
            assert(agrees(*w, y, fy));
            assert(agrees(*w, z, fz));
            assert(agrees(*w, s0, fs));
            assert(agrees(*w, e0, fe));
            lemma_joined(*w, x, y, fx, fy);
            lemma_joined(*w, s0, e0, fs, fe);
            lemma_joined(*w, z, joined(s0, e0), fz, formal_both(fs, fe));
            lemma_joined(
                *w,
                joined(x, y),
                joined(z, joined(s0, e0)),
                formal_both(fx, fy),
                formal_both(fz, formal_both(fs, fe)),
            );
        }
    }
    r
}

/// The links the rows of a table are.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Path,
    ensures
        rows_give(*w, at, of_links(*p, lines_of(rows@)), rows@.len(), to_links(r)),
        r matches Ok(r) ==> are_linked(r@, rows@.len() as int),
    decreases w.left, *p, 2nat,
)]
fn all_links(
    w: &Here<'_>,
    p: &Plan,
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Linked>, Ended> {
    let mut out: Vec<Linked> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_links(*p, lines_of(rows@)); }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(links_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            p is Path,
            each_one == of_links(*p, lines_of(rows@)),
            are_linked(out@, rows@.len() as int),
            rows_give(*w, at, each_one, i as nat, Ok(links_of(out@))),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let found = link(w, p, rows, i, at);
        proof_decl! { let ghost before = links_of(out@); }
        proof! { lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), before, to_link(found)); }
        match found {
            Ok(one) => {
                out.push(one);
                proof! { assert(links_of(out@) =~= before + seq![link_of(one)]); }
            }
            Err(Ended::Row) => {}
            Err(why) => return Err(why),
        }
        i += 1;
    }
    Ok(out)
}

/// The rows that the links of a chain are.
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>,
    requires
        are_rows(chain@, links@.len() as int),
        are_linked(links@, n),
    ensures
        ints_of(r@) == rows_on(links_of(links@), ints_of(chain@)),
        are_rows(r@, n),
)]
fn on_rows(links: &Vec<Linked>, chain: &Vec<usize>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(chain.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chain@.len(),
            out@.len() == i,
            are_rows(chain@, links@.len() as int),
            are_linked(links@, n),
            are_rows(out@, n),
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == links@[chain@[k] as int].row,
        decreases chain@.len() - i,
    ))]
    while i < chain.len() {
        out.push(links[chain[i]].row);
        i += 1;
    }
    proof! { assert(ints_of(out@) =~= rows_on(links_of(links@), ints_of(chain@))); }
    out
}

/// The row of a chain.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        p is Path,
        chain@.len() > 0,
        are_rows(chain@, rows@.len() as int),
    ensures
        match r {
            Ok(r) => line_of(r) == row_from(lines_of(rows@), names_in(*p), ints_of(chain@)),
            Err(why) => why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Budget),
        },
)]
fn row_of(p: &Plan, rows: &Vec<Line>, chain: &Vec<usize>, budget: &Budget) -> Result<Line, Ended> {
    let Plan::Path {
        first, last, hops, ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let (from, to) = (chain[0], chain[chain.len() - 1]);
    proof! {
        let c = ints_of(chain@);
        assert(c[0] == from && c.last() == to);
        assert(lines_of(rows@)[from as int] == line_of(rows@[from as int]));
        assert(lines_of(rows@)[to as int] == line_of(rows@[to as int]));
    }
    let start = row_under(first.as_str(), &rows[from].row);
    let end = row_under(last.as_str(), &rows[to].row);
    let mut row = row_over(&start, &end);
    set(&mut row, hops.clone(), how_many(chain.len())?);
    Ok(Line::new(row, events_behind(rows, chain, budget)?))
}

/// The rows of the chains that are long enough.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        p is Path,
        are_linked(links@, rows@.len() as int),
        are_chains(all@, links@.len() as int),
    ensures
        match r {
            Ok(r) => lines_of(r@) == chain_rows(
                lines_of(rows@),
                names_in(*p),
                links_of(links@),
                min as nat,
                all_matches(all@),
            ),
            Err(why) => why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
        },
)]
fn told(
    budget: &Budget,
    p: &Plan,
    rows: &Vec<Line>,
    links: &Vec<Linked>,
    min: u64,
    all: &Vec<Vec<usize>>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(rows@);
        let ghost names = names_in(*p);
        let ghost of = links_of(links@);
        let ghost every = all_matches(all@);
    }
    proof! {
        reveal(Seq::filter);
        assert(lines_of(out@) =~= chain_rows(lines, names, of, min as nat, every.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            p is Path,
            are_linked(links@, rows@.len() as int),
            are_chains(all@, links@.len() as int),
            lines == lines_of(rows@),
            names == names_in(*p),
            of == links_of(links@),
            every == all_matches(all@),
            lines_of(out@) == chain_rows(lines, names, of, min as nat, every.take(i as int)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let chain = &all[i];
        proof_decl! {
            let ghost was = lines_of(out@);
            let ghost own = ints_of(chain@);
            let ghost some = every.take(i as int).filter(long_enough(of, min as nat));
            let ghost row = |c: Seq<int>| chain_row(lines, names, of, c);
        }
        proof! {
            reveal(Seq::filter);
            assert(every[i as int] == own);
            assert(every.take(i + 1).drop_last() =~= every.take(i as int));
            assert(every.take(i + 1).last() == own);
            assert(some.push(own).map_values(row) =~= some.map_values(row).push(row(own)));
        }
        let last = chain[chain.len() - 1];
        proof! {
            assert(own.last() == last);
            assert(of[last as int] == link_of(links@[last as int]));
        }
        if min <= chain.len() as u64 && links[last].ends {
            let (start, end) = (links[chain[0]].row, links[last].row);
            hold_line(budget, &rows[start], 1)?;
            hold_line(budget, &rows[end], 1)?;
            budget.hold((chain.len() as u64).saturating_mul(16))?;
            let wide = (rows[start].row.len() as u64).saturating_add(4);
            let next = &rows[end].row;
            lay_columns(budget, wide, next.len() as u64, widths(next))?;
            budget.spend(chain.len() as u64)?;
            proof_with! { Ghost(rows@.len() as int) }
            let on = on_rows(links, chain);
            proof! {
                assert(on@.len() == ints_of(on@).len());
                assert(ints_of(on@)[0] == of[own[0]].row);
                assert(ints_of(on@).last() == of[own.last()].row);
                assert(row_from(lines, names, ints_of(on@)) == row(own));
            }
            out.push(row_of(p, rows, &on, budget)?);
            proof! { assert(lines_of(out@) =~= was.push(row(own))); }
        }
        i += 1;
    }
    proof! { assert(every.take(i as int) =~= every); }
    Ok(out)
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Path,
    ensures
        makes(*w, at, path_node(*p), lines_of(rows@), r),
    decreases w.left, *p, 3nat,
)]
fn path_made(w: &Here<'_>, p: &Plan, rows: &Vec<Line>, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Path { min, max, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let min = limit(w.env, min)?;
    let max = limit_if(w.env, max)?;
    let links = all_links(w, p, rows, at);
    proof_decl! {
        let ghost given = to_links(links);
        let ghost table = lines_of(rows@);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            each_row(table.len(), of_links(*p, table)(f, s.part(9))),
        ) && extends(f.env, given_by(*w.env)) by {
            assert(is_here(*w, at, f, s.part(9)));
        }
    }
    let r = match links {
        Err(why) => Err(why),
        Ok(links) => match all_chains(&links, max, w.budget) {
            Ok(all) => told(w.budget, p, rows, &links, min, &all),
            Err(why) => Err(why),
        },
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] path_node(*p)(table)(f, s),
        ) by {
            lemma_path(f, *p, table, s);
        }
    }
    r
}

/// "One row per chain of min to max link rows."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Path,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 4nat,
)]
pub(crate) fn path(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Path { link, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_path_node(*w, at, *p); }
    let rows = match table(w, link, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(
                    *w, at, plan_of(*p), plan_of(**link), path_node(*p), Err(why), Err(why));
            }
            return Err(why);
        }
    };
    let r = path_made(w, p, &rows, at);
    proof! {
        lemma_node(*w, at, plan_of(*p), plan_of(**link), path_node(*p), Ok(rows), r);
    }
    r
}
