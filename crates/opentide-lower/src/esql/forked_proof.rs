//! What a `FORK` gives: the rows of its branches, one branch after the other, each row with
//! the name of its branch in `_fork`.
//!
//! [`lemma_gives_tagged`] is one branch, and [`lemma_gives_fork`] is the command: where each
//! branch, read from the one table that came before, gives what its commands say, the union
//! of them gives what [`fork_union`] says. Its premise on a branch is what
//! [`super::steps`] proves of a pipeline, so it is asked with no open `SORT`: a branch that
//! ends in one keeps its order in Elasticsearch, and the lowering leaves that order out.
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
use super::expr::Env;
use super::fits::{cols_of, said_single, singles_hold};
use super::homed_proof::{lemma_unions_give, may_null, united_may};
use super::meaning::{Columns, read, stored};
use super::staged::{How, gives, gives_so, is_read, singles, then};
use super::stages::{
    self, Flow, all_united, asked, fork_union, forked, mixed, numbered, of_events, picks, rows_of,
    set_column, unites,
};
use super::united::{cols_each, plans_each, unions};
use super::united_proof::{Part, cols_in, one_of_each};
use super::value::{Ty, doubled};
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, pair, says_plan, says_term};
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

/// The rows of some tables without their numbers are those of each, one after the other.
proof fn lemma_numbered(tables: Seq<Table>)
    ensures
        rows_of(numbered(tables)) == tables.flatten(),
    decreases tables.len(),
{
    tables.lemma_flatten_and_flatten_alt_are_equivalent();
    if tables.len() == 0 {
        assert(rows_of(numbered(tables)) =~= tables.flatten());
    } else {
        let less = tables.drop_last();
        lemma_numbered(less);
        less.lemma_flatten_and_flatten_alt_are_equivalent();
        assert(rows_of(numbered(tables)) =~= less.flatten() + tables.last());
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

/// A table stands for itself, where its rows are tidy.
proof fn lemma_stands_itself(of: Flow)
    requires
        forall|k: int| 0 <= k < of.rows.len() ==> tidy_row(of.cols, (#[trigger] of.rows[k]).row),
    ensures
        stands_for(of, of),
{
    assert forall|k: int| 0 <= k < of.rows.len() implies row_stands(
        of.cols,
        (#[trigger] of.rows[k]).row,
        of.cols,
        of.rows[k].row,
    ) by {
        let row = of.rows[k].row;
        assert(tidy_row(of.cols, row));
        assert forall|name: Text| #[trigger]
            known_to(of.cols, name) && seen(of.cols, row, name) == seen(of.cols, row, name)
                || !known_to(of.cols, name) && value_at(row, doubled(name)) is Missing by {
            assert(no_other(of.cols, row));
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
    made: Seq<(Plan, Env)>,
    of: Forked,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        made.len() == of.plans.len(),
        made.len() > 0,
        unions(made, cols, false, r),
        forall|i: int|
            0 <= i < made.len() ==> tags((#[trigger] made[i]).0.formal(), of.plans[i], i)
                && cols_of(made[i].1) == fork_columns(of.cols[i]),
        branches_give(of, h, series, may),
        leaves_fork(of.cols),
        forall|a: Flow, b: Flow| #[trigger] may(a) && #[trigger] may(b) ==> a == b,
        forall|a: Flow| #[trigger] may(a) ==> a.series == series,
    ensures
        gives(r, h, cols, series, then(may, super::columns_proof::standing(fork_step(of)))),
        tidy(r, h, cols),
{
    hide(unions);
    let parts = parts_of(of, series, may);
    assert forall|i: int| 0 <= i < parts.len() implies {
        &&& (#[trigger] parts[i]).cols == cols_each(made)[i]
        &&& gives(plans_each(made)[i].formal(), h, parts[i].cols, parts[i].series, parts[i].may)
        &&& tidy(plans_each(made)[i].formal(), h, parts[i].cols)
    } by {
        assert(tags(made[i].0.formal(), of.plans[i], i));
        assert(gives(of.plans[i], h, of.cols[i], series, then(may, of.steps[i])));
        assert(stored(of.cols[i], "_fork"@) == doubled("_fork"@));
        lemma_gives_tagged(
            of.plans[i],
            made[i].0.formal(),
            i,
            h,
            of.cols[i],
            series,
            then(may, of.steps[i]),
        );
    }
    lemma_unions_give(made, cols, false, r, h, parts, series);
    let put = united_may(parts, cols, false);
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
        unites(cols_in(parts_of(of, series, may)), false, cols),
        forall|a: Flow, b: Flow| #[trigger] may(a) && #[trigger] may(b) ==> a == b,
        forall|a: Flow| #[trigger] may(a) ==> a.series == series,
        united_may(parts_of(of, series, may), cols, false)(Flow { cols, rows, series }),
        forall|k: int| 0 <= k < rows.len() ==> tidy_row(cols, (#[trigger] rows[k]).row),
    ensures
        then(may, super::columns_proof::standing(fork_step(of)))(Flow { cols, rows, series }),
{
    let parts = parts_of(of, series, may);
    let (subs, names, tables) = choose|subs: Seq<Flow>, names: Set<Text>, tables: Seq<Table>|
        {
            &&& one_of_each(parts, subs)
            &&& may_null(cols_in(parts), false, names)
            &&& #[trigger] all_united(subs, cols, names, tables)
            &&& rows == tables.flatten()
        };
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
    assert(stages::tagged(outs) =~= subs) by {
        assert forall|i: int| 0 <= i < n implies stages::tagged(outs)[i] == #[trigger] subs[i] by {
            assert(tag_step(i, of.cols[i])(outs[i], subs[i]));
            assert(stages::tagged(outs)[i].rows =~= subs[i].rows);
        }
    }
    assert(subs.map_values(|p: Flow| p.cols) =~= cols_in(parts));
    lemma_numbered(tables);
    lemma_unmixed(numbered(tables));
    let after = Flow { cols, rows, series };
    assert(before.series == series);
    assert(fork_union(before, outs, after));
    assert(outs_of(of, before, outs));
    assert(fork_step(of)(before, after));
    lemma_stands_itself(after);
    assert(super::columns_proof::standing(fork_step(of))(before, after));
}

} // verus!
