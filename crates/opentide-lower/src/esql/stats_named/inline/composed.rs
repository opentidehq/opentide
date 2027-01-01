//! What the plan that [`joined`] writes gives, where the rows and their groups are read from
//! plans that give them: the rows as [`inline_command`](super::super::super::stages) says.
//!
//! Verus: proved in #5242
//!
//! Only ghost code: a normal build has none of it.
//!
//! [`joined`]: super::joined
use opentide_esql::reading::Stats;
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, over, value_at};
use vstd::prelude::*;

use super::super::super::columns_proof::{flat, flat_row, lemma_doubled_one, lemma_over_flat};
use super::super::super::expr::Lower;
use super::super::super::fits::extends;
use super::super::super::meaning::Columns;
use super::super::super::named_proof::only_table;
use super::super::super::staged::{How, gives, gives_so, is_read, then};
use super::super::super::stages::{Flow, Told, inline_command, titles};
use super::super::super::stats_over_proof::reads_alike;
use super::super::super::stats_proof::{named_in_order, stats_step};
use super::super::super::stats_whole::{covers_stats, rows_ok};
use super::found::is_finding;
use super::given::{based, lemma_inline_rows, lemma_stats_those, reads_based, rows_asked};
use super::looked::{are_those, key_values, lemma_based_at, lemma_titles, stored_all, well_named};
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::{is_node, lemma_apply_says, lemma_map_says};
use crate::made::{Reads as _, says_plan, says_term};
use crate::told::applied::{lemma_staying_dropped, less};
use crate::told::gives as term_gives;
use crate::told::rows::{lemma_map_on, set_on};

verus! {

// What is written ------------------------------------------------------------------------
/// Whether a set has the keys at `places`, which are those that are no columns of their own,
/// each with its term.
pub(super) open spec fn sets_at(
    set: Seq<(Text, means::Term)>,
    names: Seq<Text>,
    own: Seq<bool>,
    terms: Seq<Json>,
    places: Seq<int>,
) -> bool {
    &&& places.len() == set.len()
    &&& forall|i: int, j: int|
        0 <= i < j < places.len() ==> #[trigger] places[i] < #[trigger] places[j]
    &&& forall|j: int|
        0 <= j < places.len() ==> {
            &&& 0 <= #[trigger] places[j] < names.len()
            &&& !own[places[j]]
            &&& set[j].0 == names[places[j]]
            &&& says_term(terms[places[j]], set[j].1)
        }
    &&& forall|k: int| 0 <= k < names.len() && !(#[trigger] own[k]) ==> places.contains(k)
}

/// A `map` that sets the keys that are not there yet, over the rows.
pub(super) open spec fn sets_over(
    m: means::Plan,
    rows: Json,
    names: Seq<Text>,
    own: Seq<bool>,
    terms: Seq<Json>,
) -> bool {
    m matches means::Plan::Map { input, set, keep, drop } && {
        &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
        &&& says_plan(rows, *input)
        &&& exists|places: Seq<int>| #[trigger] sets_at(set, names, own, terms, places)
    }
}

/// The plan of [`joined`](super::joined): of the rows, with their keys and without the names
/// that are given, each with what the plan of its groups finds.
pub(super) open spec fn is_joined(
    p: means::Plan,
    rows: Json,
    groups: Json,
    names: Seq<Text>,
    own: Seq<bool>,
    terms: Seq<Json>,
    given: Seq<Text>,
) -> bool {
    p matches means::Plan::Apply { input, params, plan, left, max, .. } && {
        &&& left
        &&& max is None
        &&& params == Seq::new(names.len(), |k: int| (names[k], means::Term::Field(names[k], None)))
        &&& exists|q: means::Plan| #[trigger]
            is_finding(*plan, q, names, given) && says_plan(groups, q)
        &&& *input matches means::Plan::Map { input: m, set, keep, drop } && {
            &&& set.len() == 0 && keep is None && drop.names == given && drop.like.len() == 0
            &&& if forall|k: int| 0 <= k < names.len() ==> #[trigger] own[k] {
                says_plan(rows, *m) || sets_over(*m, rows, names, own, terms)
            } else {
                sets_over(*m, rows, names, own, terms)
            }
        }
    }
}

// What the parts are read as -----------------------------------------------------------
/// The `map` of the keys.
pub(super) proof fn lemma_sets_read(
    rows: Plan,
    set: Seq<(String, Term)>,
    made: Plan,
    names: Seq<Text>,
    own: Seq<bool>,
    terms: Seq<Json>,
    places: Seq<int>,
    m: means::Plan,
)
    requires
        is_node(
            made.formal(),
            "map"@,
            seq![("input"@, rows.formal()), ("set"@, crate::made::each_pair(set))],
        ),
        places.len() == set.len(),
        forall|i: int, j: int|
            0 <= i < j < places.len() ==> #[trigger] places[i] < #[trigger] places[j],
        forall|j: int|
            0 <= j < places.len() ==> {
                &&& 0 <= #[trigger] places[j] < names.len()
                &&& !own[places[j]]
                &&& set[j].0@ == names[places[j]]
                &&& set[j].1.formal() == terms[places[j]]
            },
        forall|k: int| 0 <= k < names.len() && !(#[trigger] own[k]) ==> places.contains(k),
        says_plan(made.formal(), m),
    ensures
        sets_over(m, rows.formal(), names, own, terms),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "set"@.len() == 3 && "keep"@.len() == 4
        && "keep_like"@.len() == 9 && "drop"@.len() == 4 && "drop_like"@.len() == 9);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    reveal_with_fuel(opentide_semantics::canonical::member, 4);
    let j = made.formal();
    let n = ("node"@, Json::Str("map"@));
    let i = ("input"@, rows.formal());
    let s = ("set"@, crate::made::each_pair(set));
    let all = seq![n, i, s];
    assert(seq![n] + seq![i, s] =~= all);
    assert(all.drop_last() =~= seq![n, i]);
    assert(seq![n, i].drop_last() =~= seq![n]);
    assert(seq![n].drop_last() =~= Seq::<(Seq<char>, Json)>::empty());
    assert(opentide_semantics::canonical::get(j, "node"@) == Some(Json::Str("map"@)));
    lemma_map_says(j, m);
    let read = m->Map_set;
    let written = crate::made::each_pair(set)->List_0;
    assert(written.len() == set.len() && read.len() == set.len());
    assert forall|c: int| 0 <= c < places.len() implies {
        &&& 0 <= #[trigger] places[c] < names.len()
        &&& !own[places[c]]
        &&& read[c].0 == names[places[c]]
        &&& says_term(terms[places[c]], read[c].1)
    } by {
        assert(written[c] == Json::List(seq![Json::Str(set[c].0@), set[c].1.formal()]));
    }
    assert(sets_at(read, names, own, terms, places));
}

/// The `map` that drops the names that are given.
pub(super) proof fn lemma_drop_read(
    rows: Plan,
    gone: Seq<String>,
    made: Plan,
    given: Seq<Text>,
    m: means::Plan,
)
    requires
        is_node(
            made.formal(),
            "map"@,
            seq![
                ("input"@, rows.formal()),
                ("set"@, crate::made::each_pair(Seq::empty())),
                ("drop"@, crate::made::each(gone)),
            ],
        ),
        gone.len() == given.len(),
        forall|k: int| 0 <= k < gone.len() ==> (#[trigger] gone[k])@ == given[k],
        says_plan(made.formal(), m),
    ensures
        m matches means::Plan::Map { input, set, keep, drop } && says_plan(rows.formal(), *input)
            && set.len() == 0 && keep is None && drop.names == given && drop.like.len() == 0,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "set"@.len() == 3 && "keep"@.len() == 4
        && "keep_like"@.len() == 9 && "drop"@.len() == 4 && "drop_like"@.len() == 9);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    reveal_with_fuel(opentide_semantics::canonical::member, 5);
    let j = made.formal();
    let n = ("node"@, Json::Str("map"@));
    let i = ("input"@, rows.formal());
    let s = ("set"@, crate::made::each_pair(Seq::empty()));
    let d = ("drop"@, crate::made::each(gone));
    let all = seq![n, i, s, d];
    assert(seq![n] + seq![i, s, d] =~= all);
    assert(all.drop_last() =~= seq![n, i, s]);
    assert(seq![n, i, s].drop_last() =~= seq![n, i]);
    assert(seq![n, i].drop_last() =~= seq![n]);
    assert(seq![n].drop_last() =~= Seq::<(Seq<char>, Json)>::empty());
    assert(opentide_semantics::canonical::get(j, "node"@) == Some(Json::Str("map"@)));
    lemma_map_says(j, m);
    let drop = m->Map_drop;
    assert(crate::made::each_pair(Seq::empty())->List_0.len() == 0);
    let names = crate::made::each(gone);
    assert(opentide_semantics::form::names(names) == Some(drop.names));
    assert(drop.names =~= given);
}

/// The `apply` itself.
pub(super) proof fn lemma_apply_read(
    base: Plan,
    sent: Seq<(String, Term)>,
    finds: Plan,
    made: Plan,
    names: Seq<Text>,
    p: means::Plan,
)
    requires
        is_node(
            made.formal(),
            "apply"@,
            seq![
                ("input"@, base.formal()),
                ("params"@, crate::made::each_pair(sent)),
                ("plan"@, finds.formal()),
                ("kind"@, crate::words::JoinKind::Left.formal()),
            ],
        ),
        sent.len() == names.len(),
        forall|k: int| 0 <= k < names.len() ==> (#[trigger] sent[k]).0@ == names[k],
        forall|k: int, x: means::Term|
            0 <= k < names.len() && #[trigger] says_term(sent[k].1.formal(), x) ==> x
                == means::Term::Field(names[k], None),
        says_plan(made.formal(), p),
    ensures
        p matches means::Plan::Apply { input, params, plan, left, max, .. } && left && max is None
            && says_plan(base.formal(), *input) && says_plan(finds.formal(), *plan) && params
            == Seq::new(names.len(), |k: int| (names[k], means::Term::Field(names[k], None))),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("params");
    reveal_strlit("plan");
    reveal_strlit("kind");
    reveal_strlit("max");
    reveal_strlit("past");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "params"@.len() == 6 && "plan"@.len() == 4
        && "kind"@.len() == 4 && "max"@.len() == 3 && "past"@.len() == 4);
    assert("node"@[0] == 'n' && "plan"@[0] == 'p' && "kind"@[0] == 'k' && "past"@[1] == 'a'
        && "plan"@[1] == 'l');
    reveal_with_fuel(opentide_semantics::canonical::member, 6);
    let j = made.formal();
    let n = ("node"@, Json::Str("apply"@));
    let i = ("input"@, base.formal());
    let s = ("params"@, crate::made::each_pair(sent));
    let q = ("plan"@, finds.formal());
    let d = ("kind"@, crate::words::JoinKind::Left.formal());
    let all = seq![n, i, s, q, d];
    assert(seq![n] + seq![i, s, q, d] =~= all);
    assert(all.drop_last() =~= seq![n, i, s, q]);
    assert(seq![n, i, s, q].drop_last() =~= seq![n, i, s]);
    assert(seq![n, i, s].drop_last() =~= seq![n, i]);
    assert(seq![n, i].drop_last() =~= seq![n]);
    assert(seq![n].drop_last() =~= Seq::<(Seq<char>, Json)>::empty());
    assert(opentide_semantics::canonical::get(j, "node"@) == Some(Json::Str("apply"@)));
    lemma_apply_says(j, p);
    crate::words::JoinKind::Left.lemma_reads();
    let read = p->Apply_params;
    let written = crate::made::each_pair(sent)->List_0;
    assert(written.len() == names.len() && read.len() == names.len());
    assert forall|k: int| 0 <= k < names.len() implies #[trigger] read[k] == (
        names[k],
        means::Term::Field(names[k], None),
    ) by {
        assert(written[k] == Json::List(seq![Json::Str(sent[k].0@), sent[k].1.formal()]));
    }
    assert(read =~= Seq::new(names.len(), |k: int| (names[k], means::Term::Field(names[k], None))));
}

// What it gives ---------------------------------------------------------------------------
/// What stays of a row that is flat is flat.
proof fn lemma_less_flat(row: Record, gone: spec_fn(Text) -> bool)
    requires
        flat_row(row),
    ensures
        flat_row(less(row, gone)),
    decreases row.len(),
{
    reveal(less);
    reveal(Seq::filter);
    if row.len() > 0 {
        let rest = row.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies flat((#[trigger] rest[i]).1) by {
            assert(rest[i] == row[i]);
        }
        lemma_less_flat(rest, gone);
        assert(flat(row[row.len() - 1].1));
    }
}

/// So is a flat row that some names leave and flat values are set over.
proof fn lemma_set_flat(
    row: Record,
    set: Seq<(Text, means::Term)>,
    drop: means::Naming,
    values: Seq<Value>,
)
    requires
        flat_row(row),
        drop.like.len() == 0,
        set.len() <= values.len(),
        forall|k: int| 0 <= k < set.len() ==> flat(#[trigger] values[k]),
    ensures
        flat_row(set_on(row, set, None, drop, values)),
{
    let gone = |name: Text| drop.names.contains(name);
    lemma_staying_dropped(row, drop);
    lemma_less_flat(row, gone);
    let pairs = Seq::new(set.len(), |k: int| (set[k].0, values[k]));
    assert forall|i: int| 0 <= i < pairs.len() implies flat((#[trigger] pairs[i]).1) by {
        assert(flat(values[i]));
    }
    lemma_over_flat(less(row, gone), pairs);
}

/// The values at some places.
pub(super) open spec fn picked(values: Seq<Value>, places: Seq<int>, n: nat) -> Seq<Value> {
    Seq::new(n, |j: int| values[places[j]])
}

/// What a row that some keys were set on, and that the names then left, reads as.
#[verifier::spinoff_prover]
proof fn lemma_partly_based(
    row: Record,
    names: Seq<Text>,
    own: Seq<bool>,
    values: Seq<Value>,
    given: Seq<Text>,
    full: Seq<(Text, means::Term)>,
    set: Seq<(Text, means::Term)>,
    places: Seq<int>,
    none: Seq<(Text, means::Term)>,
    first: means::Naming,
    drop: means::Naming,
    terms: Seq<Json>,
)
    requires
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
        forall|k: int, g: int|
            0 <= k < names.len() && 0 <= g < given.len() ==> #[trigger] names[k]
                != #[trigger] given[g],
        values.len() == names.len(),
        forall|k: int|
            0 <= k < names.len() && #[trigger] own[k] ==> value_at(row, names[k]) == values[k],
        full.len() == names.len(),
        forall|k: int| 0 <= k < names.len() ==> (#[trigger] full[k]).0 == names[k],
        sets_at(set, names, own, terms, places),
        none.len() == 0,
        first.names.len() == 0 && first.like.len() == 0,
        drop.names == given && drop.like.len() == 0,
    ensures
        forall|s: Text| #[trigger]
            value_at(
                set_on(
                    set_on(row, set, None, first, picked(values, places, set.len())),
                    none,
                    None,
                    drop,
                    Seq::empty(),
                ),
                s,
            ) == value_at(set_on(row, full, None, drop, values), s),
{
    let keys = Seq::new(set.len(), |j: int| names[places[j]]);
    let some = picked(values, places, set.len());
    let mid = set_on(row, set, None, first, some);
    assert forall|i: int, j: int| 0 <= i < j < keys.len() implies #[trigger] keys[i]
        != #[trigger] keys[j] by {
        assert(places[i] < places[j]);
        assert(names[places[i]] != names[places[j]]);
    }
    assert forall|j: int| 0 <= j < keys.len() implies (#[trigger] set[j]).0 == keys[j] by {
        assert(0 <= places[j] < names.len());
    }
    assert(first.names =~= Seq::<Text>::empty());
    let empty = Seq::<Text>::empty();
    let nothing = Seq::<Value>::empty();
    assert forall|s: Text| #[trigger]
        value_at(set_on(mid, none, None, drop, nothing), s) == value_at(
            set_on(row, full, None, drop, values),
            s,
        ) by {
        lemma_based_at(row, names, values, given, full, drop, s);
        lemma_based_at(row, keys, some, empty, set, first, s);
        lemma_based_at(mid, empty, nothing, given, none, drop, s);
        if exists|k: int| 0 <= k < names.len() && #[trigger] names[k] == s {
            let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == s;
            assert(!given.contains(s)) by {
                if given.contains(s) {
                    let g = choose|g: int| 0 <= g < given.len() && given[g] == s;
                    assert(names[k] != given[g]);
                }
            }
            if own[k] {
                assert forall|j: int| 0 <= j < keys.len() implies #[trigger] keys[j] != s by {
                    let c = places[j];
                    assert(0 <= c < names.len() && !own[c]);
                    assert(c != k);
                    if c < k {
                        assert(names[c] != names[k]);
                    } else {
                        assert(names[k] != names[c]);
                    }
                }
            } else {
                assert(places.contains(k));
                let j = choose|j: int| 0 <= j < places.len() && places[j] == k;
                assert(keys[j] == s);
                assert(some[j] == values[k]);
            }
        } else {
            assert forall|j: int| 0 <= j < keys.len() implies #[trigger] keys[j] != s by {
                let c = places[j];
                assert(0 <= c < names.len());
                assert(names[c] != s);
            }
        }
    }
}

/// The plan of [`joined`](super::joined) gives the rows that may come in, each as
/// [`inline_command`] says, where the plans of the rows and of the groups give the one table of
/// the rows and what the proven `STATS` makes of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_rows(
    of: Stats,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    rows: Table,
    grouped_cols: Columns,
    grouped: Table,
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    rows_plan: Json,
    groups_plan: Json,
    own: Seq<bool>,
    terms: Seq<Json>,
)
    requires
        of.by@.len() > 0,
        well_named(h.t, of),
        rows_asked(h.t, cols, rows, of),
        forall|i: int| 0 <= i < rows.len() ==> flat_row((#[trigger] rows[i]).row),
        is_read(h, w),
        gives(rows_plan, h, cols, series, only_table(cols, rows, series, may)),
        gives(
            groups_plan,
            h,
            grouped_cols,
            false,
            only_table(
                grouped_cols,
                grouped,
                false,
                then(only_table(cols, rows, series, may), stats_step(h.t, of)),
            ),
        ),
        is_joined(
            p,
            rows_plan,
            groups_plan,
            stored_all(titles(h.t, of.by@)),
            own,
            terms,
            stored_all(titles(h.t, of.gives@)),
        ),
        own.len() == of.by@.len(),
        // A key that is set is worth on each row what the meaning says of it.
        forall|k: int, x: means::Term, here: Scope, i: int|
            0 <= k < of.by@.len() && !own[k] && 0 <= i < rows.len() && here.row == (
            #[trigger] rows[i]).row && #[trigger] says_term(terms[k], x) ==> #[trigger] term_gives(
                w,
                x,
                here,
                key_values(h.t, cols, of.by@, here.row)[k],
            ),
        // A key that is a column of its own is what the row has under its name.
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < of.by@.len() && own[k] ==> value_at(
                (#[trigger] rows[i]).row,
                #[trigger] stored_all(titles(h.t, of.by@))[k],
            ) == key_values(h.t, cols, of.by@, rows[i].row)[k],
    ensures
// The rows are rows that may come in.

        may(Flow { cols, rows, series }),
        table(w, p, at) matches Ok(out) && exists|bare: Flow|
            {
                &&& #[trigger] inline_command(
                    h.t,
                    of.by@,
                    of.gives@,
                    Flow { cols, rows, series },
                    bare,
                )
                &&& out.len() == bare.rows.len()
                &&& forall|i: int|
                    0 <= i < out.len() ==> reads_alike(
                        (#[trigger] out[i]).row,
                        bare.rows[i].row,
                        Seq::empty(),
                    ) && out[i].behind == bare.rows[i].behind
            },
{
    hide(rows_asked);
    hide(are_those);
    hide(reads_alike);
    reveal(gives);
    let t = h.t;
    let before = Flow { cols, rows, series };
    let names = stored_all(titles(t, of.by@));
    let given = stored_all(titles(t, of.gives@));
    lemma_titles(t, of);
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        lemma_doubled_one(titles(t, of.by@)[i], titles(t, of.by@)[j]);
    }
    assert forall|k: int, g: int|
        0 <= k < names.len() && 0 <= g < given.len() implies #[trigger] names[k]
        != #[trigger] given[g] by {
        lemma_doubled_one(titles(t, of.by@)[k], titles(t, of.gives@)[g]);
    }
    // The groups.
    let q = choose|q: means::Plan| #[trigger]
        is_finding(*p->Apply_plan, q, names, given) && says_plan(groups_plan, q);
    let after = Flow { cols: grouped_cols, rows: grouped, series: false };
    assert forall|there: Scope| #[trigger] table(w, q, there) == Ok::<Table, Stop>(grouped) by {
        assert(gives_so(
            q,
            h,
            w,
            there,
            grouped_cols,
            false,
            only_table(
                grouped_cols,
                grouped,
                false,
                then(only_table(cols, rows, series, may), stats_step(t, of)),
            ),
        ));
    }
    assert(then(only_table(cols, rows, series, may), stats_step(t, of))(after)) by {
        assert(gives_so(
            q,
            h,
            w,
            at,
            grouped_cols,
            false,
            only_table(
                grouped_cols,
                grouped,
                false,
                then(only_table(cols, rows, series, may), stats_step(t, of)),
            ),
        ));
    }
    let b = choose|b: Flow| #[trigger]
        only_table(cols, rows, series, may)(b) && stats_step(t, of)(b, after);
    assert(b == before);
    assert(may(before));
    assert(named_in_order(grouped));
    assert forall|g: int| 0 <= g < grouped.len() implies flat_row((#[trigger] grouped[g]).row) by {
        assert(super::super::super::columns_proof::tidy_row(after.cols, after.rows[g].row));
    }
    lemma_stats_those(t, cols, of, before, after);
    let (groups, said) = choose|groups: Seq<opentide_semantics::keys::Group>, said: Seq<Seq<Value>>|
     #[trigger]
        are_those(t, cols, rows, of, groups, said, grouped);
    // The rows with their keys.
    let input = *p->Apply_input;
    let m = *input->Map_input;
    let drop = input->Map_drop;
    let none = input->Map_set;
    let full = Seq::new(of.by@.len(), |k: int| (names[k], means::Term::Field(names[k], None)));
    let values = |r: Record| key_values(t, cols, of.by@, r);
    let good = |r: Record| exists|i: int| 0 <= i < rows.len() && r == (#[trigger] rows[i]).row;
    let nothing = |r: Record| Seq::<Value>::empty();
    let under = at.part(0);
    let below = under.part(0).part(0);
    assert forall|i: int, k: int| 0 <= i < rows.len() && 0 <= k < of.by@.len() implies flat(
        #[trigger] key_values(t, cols, of.by@, rows[i].row)[k],
    ) by {
        reveal(rows_asked);
    }
    let base: Table;
    if sets_over(m, rows_plan, names, own, terms) {
        let set = m->Map_set;
        let first = m->Map_drop;
        let q0 = *m->Map_input;
        let places = choose|places: Seq<int>| #[trigger] sets_at(set, names, own, terms, places);
        assert(table(w, q0, under.part(0).part(0)) == Ok::<Table, Stop>(rows)) by {
            assert(gives_so(
                q0,
                h,
                w,
                under.part(0).part(0),
                cols,
                series,
                only_table(cols, rows, series, may),
            ));
        }
        let some = |r: Record| picked(values(r), places, set.len());
        assert forall|here: Scope, j: int|
            crate::told::rows::within(here, under.part(0)) && good(here.row) && 0 <= j
                < set.len() implies #[trigger] term_gives(w, set[j].1, here, some(here.row)[j]) by {
            let i = choose|i: int| 0 <= i < rows.len() && here.row == (#[trigger] rows[i]).row;
            let k = places[j];
            assert(0 <= k < names.len() && !own[k] && says_term(terms[k], set[j].1));
            assert(term_gives(w, set[j].1, here, key_values(t, cols, of.by@, here.row)[k]));
        }
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
        lemma_map_on(w, m, under.part(0), some, good);
        let middle = rows.map_values(
            |r: Tuple| Tuple { row: set_on(r.row, set, None, first, some(r.row)), ..r },
        );
        assert(table(w, m, under.part(0)) == Ok::<Table, Stop>(middle));
        lemma_map_on(w, input, under, nothing, |r: Record| true);
        base =
        middle.map_values(
            |r: Tuple| Tuple { row: set_on(r.row, none, None, drop, nothing(r.row)), ..r },
        );
        assert(table(w, input, under) == Ok::<Table, Stop>(base));
        assert forall|i: int| 0 <= i < base.len() implies flat_row((#[trigger] base[i]).row)
            && reads_based(base[i], based(t, cols, rows, of, full, drop)[i]) by {
            let r = rows[i].row;
            assert(flat_row(r));
            let v = values(r);
            assert forall|k: int| 0 <= k < names.len() && #[trigger] own[k] implies value_at(
                r,
                names[k],
            ) == v[k] by {
                assert(value_at(rows[i].row, names[k]) == v[k]);
            }
            lemma_partly_based(
                r,
                names,
                own,
                v,
                given,
                full,
                set,
                places,
                none,
                first,
                drop,
                terms,
            );
            assert(picked(v, places, set.len()) == some(r));
            assert forall|j: int| 0 <= j < set.len() implies flat(#[trigger] some(r)[j]) by {
                let k = places[j];
                assert(0 <= k < names.len());
                assert(flat(key_values(t, cols, of.by@, rows[i].row)[k]));
            }
            lemma_set_flat(r, set, first, some(r));
            lemma_set_flat(set_on(r, set, None, first, some(r)), none, drop, nothing(r));
        }
    } else {
        assert(says_plan(rows_plan, m));
        assert(table(w, m, under.part(0)) == Ok::<Table, Stop>(rows)) by {
            assert(gives_so(
                m,
                h,
                w,
                under.part(0),
                cols,
                series,
                only_table(cols, rows, series, may),
            ));
        }
        lemma_map_on(w, input, under, nothing, |r: Record| true);
        base =
        rows.map_values(
            |r: Tuple| Tuple { row: set_on(r.row, none, None, drop, nothing(r.row)), ..r },
        );
        assert(table(w, input, under) == Ok::<Table, Stop>(base));
        assert forall|i: int| 0 <= i < base.len() implies flat_row((#[trigger] base[i]).row)
            && reads_based(base[i], based(t, cols, rows, of, full, drop)[i]) by {
            let r = rows[i].row;
            assert(flat_row(r));
            let v = values(r);
            let empty = Seq::<Text>::empty();
            assert forall|s: Text| #[trigger]
                value_at(set_on(r, none, None, drop, nothing(r)), s) == value_at(
                    set_on(r, full, None, drop, v),
                    s,
                ) by {
                lemma_based_at(r, names, v, given, full, drop, s);
                lemma_based_at(r, empty, nothing(r), given, none, drop, s);
                if exists|k: int| 0 <= k < names.len() && #[trigger] names[k] == s {
                    let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == s;
                    assert(own[k]);
                    assert(value_at(rows[i].row, names[k]) == v[k]);
                    assert(!given.contains(s)) by {
                        if given.contains(s) {
                            let g = choose|g: int| 0 <= g < given.len() && given[g] == s;
                            assert(names[k] != given[g]);
                        }
                    }
                }
            }
            lemma_set_flat(r, none, drop, nothing(r));
        }
    }
    lemma_inline_rows(t, of, before, groups, said, grouped, w, p, at, full, drop, base);
}

// The two plans that are evaluated once ---------------------------------------------------
/// The plan of a `ref` to the rows covers what the `STATS` asks, where the one table that it
/// has does.
pub(super) proof fn lemma_once_covers(
    j: Json,
    h: How,
    of: Stats,
    cols: Columns,
    rows: Table,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, only_table(cols, rows, series, may)),
        rows_ok(h.t, cols, of, rows),
    ensures
        covers_stats(j, h, cols, of),
{
    reveal(gives);
    reveal(covers_stats);
    assert forall|p: means::Plan, w: World, at: Scope| says_plan(j, p) && is_read(h, w) implies (
    #[trigger] table(w, p, at) matches Ok(found) ==> rows_ok(h.t, cols, of, found)) by {
        assert(gives_so(p, h, w, at, cols, series, only_table(cols, rows, series, may)));
    }
}

/// The plans that an `INLINE STATS` names stand after those that had names, the rows first
/// and the groups last.
pub(super) proof fn lemma_extends_through(
    start: Lower<'_>,
    pushed: Lower<'_>,
    split: Lower<'_>,
    end: Lower<'_>,
    first: Text,
    second: Text,
    input: Json,
    grouped: Json,
)
    requires
        pushed.s.named() == start.s.named().push((first, input)),
        pushed.names == start.names,
        extends(pushed, split),
        end.s.named() == split.s.named().push((second, grouped)),
        end.names == split.names,
    ensures
        extends(start, end),
        end.s.named()[start.s.named().len() as int] == (first, input),
        end.s.named().last() == (second, grouped),
{
    let n = start.s.named().len() as int;
    assert(split.s.named().subrange(0, pushed.s.named().len() as int) == pushed.s.named());
    assert(split.s.named()[n] == split.s.named().subrange(0, n + 1)[n]);
    assert forall|i: int| 0 <= i < n implies #[trigger] end.s.named()[i] == start.s.named()[i] by {
        assert(split.s.named()[i] == split.s.named().subrange(0, n + 1)[i]);
    }
    assert(end.s.named().subrange(0, n) =~= start.s.named());
}

/// The same up to the groups.
pub(super) proof fn lemma_extends_split(
    start: Lower<'_>,
    pushed: Lower<'_>,
    split: Lower<'_>,
    first: Text,
    input: Json,
)
    requires
        pushed.s.named() == start.s.named().push((first, input)),
        pushed.names == start.names,
        extends(pushed, split),
    ensures
        extends(start, split),
{
    let n = start.s.named().len() as int;
    assert(split.s.named().subrange(0, pushed.s.named().len() as int) == pushed.s.named());
    assert forall|i: int| 0 <= i < n implies #[trigger] split.s.named()[i]
        == start.s.named()[i] by {
        assert(split.s.named()[i] == split.s.named().subrange(0, n + 1)[i]);
    }
    assert(split.s.named().subrange(0, n) =~= start.s.named());
}

} // verus!
