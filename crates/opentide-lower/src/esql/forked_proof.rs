//! What a `FORK` gives: the rows of its branches, one branch after the other, each row with
//! the name of its branch in `_fork`.
//!
//! [`lemma_gives_tagged`] is one branch, and [`lemma_gives_fork`] is the command: where each
//! branch, read from the one table that came before, gives what its commands say, the union
//! of them gives what [`fork_union`] says. Its premise on a branch is what
//! [`super::steps`] proves of a pipeline, so it is asked with no open `SORT`: a branch that
//! ends in one keeps its order in Elasticsearch, and the lowering leaves that order out.
//! Branches that know a column differently are not told of, as in a `FROM` with subqueries.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #5242
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::int_text;
use opentide_semantics::value::{Record, Text, Value, value_at, with};
use vstd::prelude::*;

use super::columns_proof::{
    apart, known_to, lemma_doubled_one, lemma_flat_reads, lemma_sort_own, lemma_unmarked_names,
    lemma_with_flat, lemma_with_unmarked, no_other, row_stands, seen, stands_for, tidy, tidy_row,
};
use super::evaluated_proof::{lemma_map_names, lemma_map_rows};
use super::fits::{named_type, said_single, singles_hold};
use super::meaning::{Columns, read, stored};
use super::staged::{How, gives, gives_so, is_read, singles, then};
use super::stages::{
    Flow, all_rows, asked, branch_rows, fork_union, forked, mixed, of_events, picks, rows_of,
    set_column, union_columns,
};
use super::united_proof::{
    Part, alike, has, lemma_gives_alike, lemma_gives_union, lemma_tidy_alike, lemma_union_alike,
    of_one_shape, one_of_each, rows_of_each, told_as,
};
use super::value::{Ty, doubled};
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair, pair, says_plan, says_term};
use crate::told::{gives as term_gives, lemma_plain_gives};

verus! {

/// What `_fork` is in the rows of a branch, by its number from 0.
pub(super) open spec fn fork_tag(n: int) -> Value {
    Value::Str("fork"@ + int_text(n + 1))
}

/// The columns of a branch with `_fork`.
pub(super) open spec fn fork_columns(cols: Columns) -> Columns {
    set_column(cols, "_fork"@, Ty::Text, true)
}

/// A row of a branch with its name.
pub(super) open spec fn tagged(n: int) -> spec_fn(Tuple) -> Tuple {
    |r: Tuple| of_events(r, forked(r.row, n))
}

/// What a branch gives, with its name in each row.
pub(super) open spec fn tag_step(n: int, cols: Columns) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        before.cols == cols && after == Flow {
            cols: fork_columns(before.cols),
            rows: before.rows.map_values(tagged(n)),
            series: before.series,
        }
}

/// Whether a draft is a `map` that sets this column to the name of a branch.
pub(super) open spec fn sets_tag(node: Json, input: Json, n: int, own: String, term: Term) -> bool {
    &&& own@ == doubled("_fork"@)
    &&& forall|x: means::Term| #[trigger]
        says_term(term.formal(), x) ==> x == means::Term::Const(fork_tag(n))
    &&& is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(seq![(own, term)]))])
}

/// Whether a draft is a `map` that sets `_fork` to the name of a branch.
pub(super) open spec fn tags(node: Json, input: Json, n: int) -> bool {
    exists|own: String, term: Term| #[trigger] sets_tag(node, input, n, own, term)
}

/// A tidy row stays so with the name of its branch, and its columns hold what they held.
proof fn lemma_tagged_row(h: How, cols: Columns, n: int, row: Record)
    requires
        apart(cols),
        stored(cols, "_fork"@) == doubled("_fork"@),
        tidy_row(cols, row),
    ensures
        tidy_row(fork_columns(cols), forked(row, n)),
        singles_hold(asked(h.t, cols, row)) ==> singles_hold(
            asked(h.t, fork_columns(cols), forked(row, n)),
        ),
{
    let (fork, v) = (doubled("_fork"@), fork_tag(n));
    let (after, made) = (fork_columns(cols), forked(row, n));
    assert(made == with(row, fork, v));
    lemma_with_flat(row, fork, v);
    lemma_unmarked_names();
    lemma_with_unmarked(row, fork, v);
    assert forall|name: Text|
        !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
        made,
        #[trigger] doubled(name),
    ) is Missing by {
        lemma_with(row, fork, v, doubled(name));
        lemma_doubled_one(name, "_fork"@);
        assert(!known_to(cols, name) || stored(cols, name) != doubled(name));
    }
    if singles_hold(asked(h.t, cols, row)) {
        let (q, next) = (asked(h.t, cols, row), asked(h.t, after, made));
        assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
            next,
            name,
        ) is List) by {
            let s = stored(after, name);
            lemma_with(row, fork, v, s);
            lemma_flat_reads(row, s);
            lemma_flat_reads(made, s);
            if name != "_fork"@ {
                assert(s == stored(cols, name));
                assert(stored(cols, name) != stored(cols, "_fork"@));
                assert(!(read(q, name) is List));
            }
        }
    }
}

/// The names of the columns are apart with `_fork`.
proof fn lemma_tagged_apart(cols: Columns)
    requires
        apart(cols),
        stored(cols, "_fork"@) == doubled("_fork"@),
    ensures
        apart(fork_columns(cols)),
{
    let after = fork_columns(cols);
    assert forall|name: Text| #[trigger] stored(after, name) == stored(cols, name) by {}
    assert forall|name: Text| after.known.contains_key(name) implies (
    #[trigger] after.known[name]).stored == doubled(name) || opentide_semantics::value::own(
        after.known[name].stored,
    ) && !super::sorted_proof::is_own(after.known[name].stored) by {
        if name != "_fork"@ {
            assert(after.known[name] == cols.known[name]);
        }
    }
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        assert(stored(cols, a) == stored(cols, b));
    }
}

/// A branch, with its name in each row.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_tagged(
    input: Json,
    node: Json,
    n: int,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        tags(node, input, n),
        stored(cols, "_fork"@) == doubled("_fork"@),
        gives(input, h, cols, series, may),
        tidy(input, h, cols),
    ensures
        gives(node, h, fork_columns(cols), series, then(may, tag_step(n, cols))),
        tidy(node, h, fork_columns(cols)),
{
    reveal(gives);
    reveal(tidy);
    let (own, term) = choose|own: String, term: Term| #[trigger]
        sets_tag(node, input, n, own, term);
    let after = fork_columns(cols);
    lemma_tagged_apart(cols);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(node, p) && is_read(h, w) implies {
        &&& gives_so(p, h, w, at, after, series, then(may, tag_step(n, cols)))
        &&& forall|k: int|
            0 <= k < table(w, p, at)->Ok_0.len() ==> tidy_row(
                after,
                (#[trigger] table(w, p, at)->Ok_0[k]).row,
            )
    } by {
        let set = each_pair(seq![(own, term)]);
        lemma_map_names(input, set, node, p);
        let (q, made) = (*p->Map_input, p->Map_set);
        assert(set->List_0[0] == pair((own, term)));
        assert(made.len() == 1);
        assert(made[0].0 == own@ && says_term(term.formal(), made[0].1));
        assert(gives_so(q, h, w, at.part(0), cols, series, may));
        let rows = table(w, q, at.part(0))->Ok_0;
        let values = |row: Record| fork_tag(n);
        assert forall|k: int| 0 <= k < rows.len() implies #[trigger] term_gives(
            w,
            made[0].1,
            at.part(9).on(k as nat, rows[k].row).part(0),
            values(rows[k].row),
        ) by {
            lemma_plain_gives(
                w,
                made[0].1,
                at.part(9).on(k as nat, rows[k].row).part(0),
                fork_tag(n),
            );
        }
        lemma_map_rows(w, p, at, values);
        let out = rows.map_values(tagged(n));
        assert(table(w, p, at)->Ok_0 =~= out);
        assert forall|k: int| 0 <= k < out.len() implies tidy_row(after, (#[trigger] out[k]).row)
            && singles_hold(asked(h.t, after, out[k].row)) by {
            assert(tidy_row(cols, rows[k].row));
            assert(singles_hold(asked(h.t, cols, rows[k].row)));
            lemma_tagged_row(h, cols, n, rows[k].row);
        }
        let before = Flow { cols, rows, series };
        assert(may(before));
        assert(tag_step(n, cols)(before, Flow { cols: after, rows: out, series }));
    }
}

/// The rows of the branches are those of each, one after the other.
proof fn lemma_branch_rows(outs: Seq<Flow>, subs: Seq<Flow>)
    requires
        subs.len() == outs.len(),
        forall|i: int|
            0 <= i < outs.len() ==> tag_step(i, outs[i].cols)(outs[i], #[trigger] subs[i]),
    ensures
        rows_of(branch_rows(outs)) == all_rows(subs),
        forall|k: int|
            0 <= k < branch_rows(outs).len() ==> 0 <= (#[trigger] branch_rows(outs)[k]).0
                < outs.len(),
    decreases outs.len(),
{
    let tables = subs.map_values(|f: Flow| f.rows);
    tables.lemma_flatten_and_flatten_alt_are_equivalent();
    if outs.len() == 0 {
        assert(rows_of(branch_rows(outs)) =~= all_rows(subs));
    } else {
        let (less, fewer) = (outs.drop_last(), subs.drop_last());
        assert forall|i: int| 0 <= i < less.len() implies tag_step(i, less[i].cols)(
            less[i],
            #[trigger] fewer[i],
        ) by {
            assert(subs[i] == fewer[i]);
        }
        lemma_branch_rows(less, fewer);
        let had = fewer.map_values(|f: Flow| f.rows);
        assert(tables.drop_last() =~= had);
        had.lemma_flatten_and_flatten_alt_are_equivalent();
        let n = outs.len() - 1;
        assert(tag_step(n, outs[n].cols)(outs[n], subs[n]));
        assert(tables.last() == outs.last().rows.map_values(tagged(n)));
        assert(rows_of(branch_rows(outs)) =~= all_rows(fewer) + tables.last());
    }
}

/// Rows left as they are are mixed so.
proof fn lemma_unmixed(parts: Seq<(int, Tuple)>)
    ensures
        mixed(parts, rows_of(parts)),
{
    let places = Seq::new(parts.len(), |i: int| i);
    assert(picks(rows_of(parts), rows_of(parts), places));
}

/// The columns of the branches with `_fork` are those of their union with it.
proof fn lemma_fork_alike(all: Seq<Columns>, cols: Columns)
    requires
        of_one_shape(all),
        alike(fork_columns(all[0]), cols),
    ensures
        alike(fork_columns(union_columns(all)), cols),
{
    lemma_union_alike(all);
    lemma_fork_alike_one(union_columns(all), all[0]);
    let (a, b) = (fork_columns(union_columns(all)), fork_columns(all[0]));
    lemma_through(a, b, cols);
}

/// Columns known alike are so with `_fork`.
pub(super) proof fn lemma_fork_alike_one(a: Columns, b: Columns)
    requires
        alike(a, b),
    ensures
        alike(fork_columns(a), fork_columns(b)),
{
    let (x, y) = (fork_columns(a), fork_columns(b));
    assert(stored(a, "_fork"@) == stored(b, "_fork"@));
    assert forall|name: Text| #[trigger] has(x, name) == has(y, name) by {
        assert(has(a, name) == has(b, name));
    }
    assert forall|name: Text| #[trigger] stored(x, name) == stored(y, name) by {
        assert(stored(a, name) == stored(b, name));
    }
    assert forall|name: Text| #[trigger] named_type(x, name) == named_type(y, name) by {
        assert(named_type(a, name) == named_type(b, name));
    }
    assert forall|name: Text| #[trigger] said_single(x, name) == said_single(y, name) by {
        assert(said_single(a, name) == said_single(b, name));
    }
}

/// What is known alike to a second and to a third is so to the third.
proof fn lemma_through(a: Columns, b: Columns, c: Columns)
    requires
        alike(a, b),
        alike(b, c),
    ensures
        alike(a, c),
{
    assert forall|name: Text| #[trigger] has(a, name) == has(c, name) by {
        assert(has(b, name) == has(c, name));
    }
    assert forall|name: Text| #[trigger] stored(a, name) == stored(c, name) by {
        assert(stored(b, name) == stored(c, name));
    }
    assert forall|name: Text| #[trigger] named_type(a, name) == named_type(c, name) by {
        assert(named_type(b, name) == named_type(c, name));
    }
    assert forall|name: Text| #[trigger] said_single(a, name) == said_single(c, name) by {
        assert(said_single(b, name) == said_single(c, name));
    }
}

/// A table whose columns are known alike stands for it, where its rows are tidy.
proof fn lemma_alike_stands(a: Columns, b: Columns, rows: Table, series: bool)
    requires
        alike(a, b),
        forall|k: int| 0 <= k < rows.len() ==> tidy_row(b, (#[trigger] rows[k]).row),
    ensures
        stands_for(Flow { cols: a, rows, series }, Flow { cols: b, rows, series }),
{
    assert forall|name: Text| #[trigger] known_to(b, name) implies named_type(a, name)
        == named_type(b, name) && said_single(a, name) == said_single(b, name) by {}
    assert forall|name: Text| #[trigger] known_to(a, name) implies known_to(b, name) by {
        assert(super::united_proof::has(a, name) == super::united_proof::has(b, name));
    }
    assert forall|k: int| 0 <= k < rows.len() implies row_stands(
        a,
        (#[trigger] rows[k]).row,
        b,
        rows[k].row,
    ) by {
        assert(tidy_row(b, rows[k].row));
        assert forall|name: Text| #[trigger]
            known_to(b, name) && seen(a, rows[k].row, name) == seen(b, rows[k].row, name)
                || !known_to(b, name) && value_at(rows[k].row, doubled(name)) is Missing by {
            assert(stored(a, name) == stored(b, name));
        }
    }
}

/// What a `FORK` is asked with: what its branches are and what they are read from.
pub(super) ghost struct Forked {
    /// The draft of each branch, before it has its name.
    pub plans: Seq<Json>,
    /// The columns of each.
    pub cols: Seq<Columns>,
    /// What each makes of the table before the `FORK`.
    pub steps: Seq<spec_fn(Flow, Flow) -> bool>,
}

/// Whether the columns of each branch leave `_fork` its own name.
pub(super) open spec fn leaves_fork(cols: Seq<Columns>) -> bool {
    forall|i: int| 0 <= i < cols.len() ==> stored(#[trigger] cols[i], "_fork"@) == doubled("_fork"@)
}

/// Whether each branch gives what its step makes of a table before, and is tidy.
pub(super) open spec fn branches_give(
    of: Forked,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
) -> bool {
    &&& of.cols.len() == of.plans.len()
    &&& of.steps.len() == of.plans.len()
    &&& forall|i: int|
        0 <= i < of.plans.len() ==> gives(
            #[trigger] of.plans[i],
            h,
            of.cols[i],
            series,
            then(may, of.steps[i]),
        ) && tidy(of.plans[i], h, of.cols[i])
}

/// Whether these are what the branches make of one table.
pub(super) open spec fn outs_of(of: Forked, before: Flow, outs: Seq<Flow>) -> bool {
    &&& outs.len() == of.steps.len()
    &&& forall|i: int|
        0 <= i < outs.len() ==> (of.steps[i])(before, #[trigger] outs[i]) && outs[i].cols
            == of.cols[i]
}

/// `FORK`, as the meaning of a query says it: the branches are each run on the one table, and
/// what they give is put together.
pub(super) open spec fn fork_step(of: Forked) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|outs: Seq<Flow>| #[trigger]
            outs_of(of, before, outs) && fork_union(before, outs, after)
}

/// The draft of the whole: the union of the branches, or the one there is.
pub(super) open spec fn puts_together(r: Json, made: Seq<Plan>) -> bool {
    if made.len() == 1 {
        r == made[0].formal()
    } else {
        is_node(r, "union"@, seq![("inputs"@, each(made))])
    }
}

/// The parts that the union has.
spec fn parts_of(of: Forked, series: bool, may: spec_fn(Flow) -> bool) -> Seq<Part> {
    Seq::new(
        of.plans.len(),
        |i: int|
            Part {
                cols: fork_columns(of.cols[i]),
                series,
                may: then(then(may, of.steps[i]), tag_step(i, of.cols[i])),
            },
    )
}

/// A `FORK` gives what its branches give of the one table before it, `_fork` beside the
/// columns of each.
///
/// `may` allows one table, as a plan that is evaluated once does
/// (`named_proof::lemma_gives_once`): all branches read the same.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_fork(
    r: Json,
    made: Seq<Plan>,
    of: Forked,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        made.len() == of.plans.len(),
        made.len() > 0,
        puts_together(r, made),
        forall|i: int| 0 <= i < made.len() ==> tags((#[trigger] made[i]).formal(), of.plans[i], i),
        branches_give(of, h, series, may),
        leaves_fork(of.cols),
        of_one_shape(of.cols),
        alike(fork_columns(of.cols[0]), cols),
        forall|a: Flow, b: Flow| #[trigger] may(a) && #[trigger] may(b) ==> a == b,
        forall|a: Flow| #[trigger] may(a) ==> a.series == series,
    ensures
        gives(r, h, cols, series, then(may, super::columns_proof::standing(fork_step(of)))),
        tidy(r, h, cols),
{
    let parts = parts_of(of, series, may);
    assert forall|i: int| 0 <= i < parts.len() implies alike((#[trigger] parts[i]).cols, cols)
        && gives(made[i].formal(), h, parts[i].cols, parts[i].series, parts[i].may) && tidy(
        made[i].formal(),
        h,
        parts[i].cols,
    ) by {
        assert(tags(made[i].formal(), of.plans[i], i));
        assert(gives(of.plans[i], h, of.cols[i], series, then(may, of.steps[i])));
        assert(stored(of.cols[i], "_fork"@) == doubled("_fork"@));
        lemma_gives_tagged(
            of.plans[i],
            made[i].formal(),
            i,
            h,
            of.cols[i],
            series,
            then(may, of.steps[i]),
        );
        assert(alike(of.cols[i], of.cols[0]));
        lemma_fork_alike_one(of.cols[i], of.cols[0]);
        lemma_through(parts[i].cols, fork_columns(of.cols[0]), cols);
    }
    let put = rows_of_each(parts);
    if made.len() == 1 {
        assert(alike(parts[0].cols, cols));
        lemma_gives_alike(r, h, parts[0].cols, cols, series, parts[0].may);
        lemma_tidy_alike(r, h, parts[0].cols, cols);
        lemma_one_part(r, h, cols, series, parts);
    } else {
        lemma_gives_union(r, made, h, parts, cols, series);
        assert forall|i: int| 0 <= i < parts.len() implies tidy(
            made[i].formal(),
            h,
            (#[trigger] parts[i]).cols,
        ) by {
            assert(alike(parts[i].cols, cols));
        }
    }
    let next = then(may, super::columns_proof::standing(fork_step(of)));
    reveal(gives);
    reveal(tidy);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        next,
    ) by {
        assert(gives_so(p, h, w, at, cols, series, put));
        let rows = table(w, p, at)->Ok_0;
        lemma_fork_meant(of, cols, series, may, rows);
    }
}

/// The union of one part is the part.
proof fn lemma_one_part(r: Json, h: How, cols: Columns, series: bool, parts: Seq<Part>)
    requires
        parts.len() == 1,
        parts[0].series == series,
        gives(r, h, cols, series, told_as(parts[0].cols, parts[0].may)),
    ensures
        gives(r, h, cols, series, rows_of_each(parts)),
{
    reveal(gives);
    let (one, all) = (told_as(parts[0].cols, parts[0].may), rows_of_each(parts));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        all,
    ) by {
        assert(gives_so(p, h, w, at, cols, series, one));
        let rows = table(w, p, at)->Ok_0;
        let subs = seq![Flow { cols: parts[0].cols, rows, series }];
        assert(one_of_each(parts, subs));
        let tables = subs.map_values(|f: Flow| f.rows);
        tables.lemma_flatten_one_element();
        assert(all_rows(subs) == rows);
    }
}

/// Whether a branch gave this table, and this is it with the name of the branch.
spec fn came(of: Forked, may: spec_fn(Flow) -> bool, i: int, out: Flow, sub: Flow) -> bool {
    then(may, of.steps[i])(out) && tag_step(i, of.cols[i])(out, sub)
}

/// Whether a branch gave a table that this is with its name.
spec fn has_come(of: Forked, may: spec_fn(Flow) -> bool, i: int, sub: Flow) -> bool {
    exists|out: Flow| #[trigger] came(of, may, i, out, sub)
}

/// Rows that are those of each branch with its name are what `FORK` says.
#[verifier::spinoff_prover]
proof fn lemma_fork_meant(
    of: Forked,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    rows: Table,
)
    requires
        of.plans.len() > 0,
        of.cols.len() == of.plans.len(),
        of.steps.len() == of.plans.len(),
        of_one_shape(of.cols),
        alike(fork_columns(of.cols[0]), cols),
        forall|a: Flow, b: Flow| #[trigger] may(a) && #[trigger] may(b) ==> a == b,
        forall|a: Flow| #[trigger] may(a) ==> a.series == series,
        rows_of_each(parts_of(of, series, may))(Flow { cols, rows, series }),
        forall|k: int| 0 <= k < rows.len() ==> tidy_row(cols, (#[trigger] rows[k]).row),
    ensures
        then(may, super::columns_proof::standing(fork_step(of)))(Flow { cols, rows, series }),
{
    let parts = parts_of(of, series, may);
    let subs = choose|subs: Seq<Flow>| #[trigger]
        one_of_each(parts, subs) && rows == all_rows(subs);
    let n = of.plans.len();
    assert forall|i: int| 0 <= i < n implies has_come(of, may, i, #[trigger] subs[i]) by {
        assert((parts[i].may)(subs[i]) && subs[i].cols == parts[i].cols);
        assert(then(then(may, of.steps[i]), tag_step(i, of.cols[i]))(subs[i]));
        let out = choose|out: Flow| #[trigger]
            then(may, of.steps[i])(out) && tag_step(i, of.cols[i])(out, subs[i]);
        assert(came(of, may, i, out, subs[i]));
    }
    let outs = Seq::new(n, |i: int| choose|out: Flow| #[trigger] came(of, may, i, out, subs[i]));
    assert(subs[0].cols == parts[0].cols);
    assert(has_come(of, may, 0, subs[0]));
    assert(came(of, may, 0, outs[0], subs[0]));
    let before = choose|before: Flow| #[trigger] may(before) && (of.steps[0])(before, outs[0]);
    assert forall|i: int| 0 <= i < n implies (of.steps[i])(before, #[trigger] outs[i])
        && outs[i].cols == of.cols[i] && tag_step(i, of.cols[i])(outs[i], subs[i]) by {
        assert(subs[i].cols == parts[i].cols);
        assert(has_come(of, may, i, subs[i]));
        assert(came(of, may, i, outs[i], subs[i]));
        let own = choose|own: Flow| #[trigger] may(own) && (of.steps[i])(own, outs[i]);
        assert(own == before);
        assert(subs[i].cols == parts[i].cols);
    }
    lemma_branch_rows(outs, subs);
    lemma_unmixed(branch_rows(outs));
    let all = outs.map_values(|o: Flow| o.cols);
    assert(all =~= of.cols);
    lemma_fork_alike(of.cols, cols);
    let meant = Flow { cols: fork_columns(union_columns(of.cols)), rows, series };
    let after = Flow { cols, rows, series };
    assert(before.series == series);
    assert(fork_union(before, outs, meant));
    assert(outs_of(of, before, outs));
    assert(fork_step(of)(before, meant));
    lemma_alike_stands(meant.cols, cols, rows, series);
    assert(super::columns_proof::standing(fork_step(of))(before, after));
}

} // verus!
