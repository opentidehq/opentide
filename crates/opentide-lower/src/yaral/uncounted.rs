//! The rows of a query whose `condition` counts events, as its plan returns them.
//!
//! `#b >= 0` needs a column for the number of `$b` in each group, which no one asked to see: the
//! last step of the plan takes it away. What is proved ([`lemma_counts_gone`]): where the rows
//! below that step are ones that the meaning allows (`allowed::rows_allowed`), so are those that
//! the plan gives, as no variable of `match` or `outcome` is read from a column that goes. Of a
//! variable whose name starts with a `$` that could be wrong; the reader leaves the `$` out of each
//! name, which is a premise ([`names_bare`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, below, column, one, over};
use vstd::prelude::*;

use super::Ctx;
use super::Lowering;
use super::allowed::{are_met, found_gives, met_by, rows_allowed};
use super::fits::{fits, result_column};
use super::found_groups::{ends_free, has_ends, is_row_of, is_row_of_some, rows_ended};
use super::meaning::asked::Asked;
use super::meaning::held;
use super::meaning::stages::after::{Found, shown};
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::{Group, Span, window_of};
use super::page::rows_fit;
use super::plans::{are_behind, are_steps};
use super::shows::lemma_stays;
use super::steps::{is_over, just, lemma_map_read, nothing, texts_of};
use super::tail::After;
use super::whole::of_count;
use crate::form::Term;
use crate::made::says_plan;
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{alike, gives, lemma_plain_gives};

verus! {

/// Whether no variable that is read from a column of the groups starts with a `$`.
pub(super) open spec fn names_bare(l: Lowering) -> bool {
    forall|name: Text| #[trigger] result_column(l, name, Ctx::Grouped) ==> !of_count(name)
}

/// Columns that go with a `$` before their name are in no other that stays.
proof fn lemma_below_stays(row: Record, gone: Seq<Text>, name: Text, most: nat)
    requires
        forall|k: int| 0 <= k < gone.len() ==> of_count(#[trigger] gone[k]),
        !of_count(name),
        most <= name.len(),
    ensures
        below(Value::Map(staying(row, None, just(gone))), name, most) == below(
            Value::Map(row),
            name,
            most,
        ),
    decreases most,
{
    if most > 1 {
        let at = most - 1;
        let first = name.take(at);
        let left = staying(row, None, just(gone));
        lemma_below_stays(row, gone, name, at as nat);
        lemma_stays(row, None, just(gone), first);
        opentide_semantics::demand::lemma_place(row, first);
        opentide_semantics::demand::lemma_place(left, first);
        assert(first[0] == name[0]);
        assert(!gone.contains(first));
    }
}

/// So a column that is read has the value it had.
proof fn lemma_reads_stay(w: World, gone: Seq<Text>, name: Text, s: Scope, here: Scope, was: Value)
    requires
        forall|k: int| 0 <= k < gone.len() ==> of_count(#[trigger] gone[k]),
        !of_count(name),
        here.row == staying(s.row, None, just(gone)),
        gives(w, means::Term::Field(name, None), s, was),
    ensures
        gives(w, means::Term::Field(name, None), here, was),
{
    let of = means::Term::Field(name, None);
    assert(one(column(Value::Map(s.row), name)) == was) by {
        reveal(gives);
        broadcast use opentide_semantics::spelled::lemma_field;

        assert(alike(s, s));
    }
    assert(column(Value::Map(here.row), name) == column(Value::Map(s.row), name)) by {
        reveal(column);
        lemma_stays(s.row, None, just(gone), name);
        lemma_below_stays(s.row, gone, name, name.len());
        assert(!gone.contains(name));
    }
    lemma_plain_gives(w, of, here, was);
}

/// A row of a group without the columns of the counts fits what is asked of the group but for the
/// counts.
proof fn lemma_fits_uncounted(
    l: Lowering,
    bare: Lowering,
    q: Asked,
    w: World,
    gone: Seq<Text>,
    s: Scope,
    here: Scope,
)
    requires
        fits(l, Ctx::Grouped, q, w, s),
        bare == (Lowering { counts: bare.counts, ..l }),
        bare.counts@.len() == 0,
        names_bare(l),
        forall|k: int| 0 <= k < gone.len() ==> of_count(#[trigger] gone[k]),
        here.row == staying(s.row, None, just(gone)),
    ensures
        fits(bare, Ctx::Grouped, q, w, here),
{
    assert forall|name: Text| #[trigger] result_column(bare, name, Ctx::Grouped) implies gives(
        w,
        means::Term::Field(name, None),
        here,
        held(q, name),
    ) by {
        assert(result_column(l, name, Ctx::Grouped));
        lemma_reads_stay(w, gone, name, s, here, held(q, name));
    }
}

/// A row without the columns of the counts has the same ends of its window.
#[verifier::spinoff_prover]
proof fn lemma_ends_stay(row: Record, gone: Seq<Text>, span: Option<Span>)
    requires
        forall|k: int| 0 <= k < gone.len() ==> of_count(#[trigger] gone[k]),
        has_ends(row, span),
    ensures
        has_ends(staying(row, None, just(gone)), span),
{
    reveal_strlit("window_start");
    reveal_strlit("window_end");
    assert(!gone.contains("window_start"@) && !gone.contains("window_end"@)) by {
        assert("window_start"@[0] == 'w' && "window_end"@[0] == 'w');
    }
    lemma_stays(row, None, just(gone), "window_start"@);
    lemma_stays(row, None, just(gone), "window_end"@);
}

/// The step that takes the columns of the counts away leaves rows that the meaning allows, where
/// those below it are.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_counts_gone(
    l: Lowering,
    bare: Lowering,
    then: Lowering,
    ctx: Pages,
    j: formal::Json,
    mid: formal::Json,
    steps: Seq<(After, ByteSpan)>,
    counted: Seq<String>,
    w: World,
    at: Scope,
    p: means::Plan,
) -> (q: means::Plan)
    requires
        are_steps(then, steps, false, Seq::empty(), counted),
        are_behind(j, mid, steps),
        counted.len() > 0,
        forall|k: int| 0 <= k < counted.len() ==> of_count((#[trigger] counted[k])@),
        bare == (Lowering { counts: bare.counts, ..l }),
        bare.counts@.len() == 0,
        names_bare(l),
        says_plan(j, p),
    ensures
        says_plan(mid, q),
        table(w, q, at.part(0)) matches Ok(rows) ==> (table(w, p, at) matches Ok(out) && out.len()
            == rows.len() && (rows_allowed(l, ctx, w, at.part(0), rows) ==> rows_allowed(
            bare,
            ctx,
            w,
            at,
            out,
        ))),
{
    hide(fits);
    hide(names_bare);
    let (kept, dropped) = choose|kept: Seq<(After, ByteSpan)>, dropped: Seq<(After, ByteSpan)>|
        steps == #[trigger] (kept + Seq::<(After, ByteSpan)>::empty() + dropped) && kept.len() == 0
            && dropped.len() == 1 && (dropped[0].0 matches After::Unselect(names) && names@
            == counted);
    assert(steps =~= dropped);
    let m = choose|m: formal::Json| #[trigger]
        is_over(j, steps.last().0, m) && are_behind(m, mid, steps.drop_last());
    assert(steps.drop_last().len() == 0);
    assert(m == mid);
    let gone = texts_of(counted);
    assert forall|k: int| 0 <= k < gone.len() implies of_count(#[trigger] gone[k]) by {
        assert(gone[k] == counted[k]@);
    }
    let none = Seq::<(String, Term)>::empty();
    lemma_map_read(j, mid, none, false, gone, p);
    let xs = p->Map_set;
    let q = *p->Map_input;
    assert(xs.len() == 0);
    let values = |row: Record| Seq::<Value>::empty();
    lemma_map_on(w, p, at, values, |row: Record| true);
    if let Ok(rows) = table(w, q, at.part(0)) {
        let out = table(w, p, at)->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] out[i]).row == staying(
            rows[i].row,
            None,
            just(gone),
        ) by {
            let row = rows[i].row;
            let more = Seq::new(xs.len(), |k: int| (xs[k].0, values(row)[k]));
            assert(more =~= Seq::<(Text, Value)>::empty());
            assert(out[i].row == over(staying(row, None, just(gone)), more));
        }
        if rows_allowed(l, ctx, w, at.part(0), rows) {
            let (groups, totals) = choose|groups: Seq<Group>, totals: Seq<Map<ByteSpan, Value>>|
             #[trigger]
                are_met(ctx, groups, totals) && rows_fit(
                    l,
                    Ctx::Grouped,
                    w,
                    at.part(0),
                    rows,
                    met_by(ctx, groups, totals),
                ) && found_gives(
                    ctx,
                    met_by(ctx, groups, totals).map_values(|f: Found| shown(ctx, f)),
                ) && rows_ended(ctx, rows, met_by(ctx, groups, totals), groups, totals);
            let found = met_by(ctx, groups, totals);
            assert forall|i: int, here: Scope|
                #![trigger fits(bare, Ctx::Grouped, found[i].asked, w, here)]
                0 <= i < out.len() && within(here, at) && here.row == out[i].row implies fits(
                bare,
                Ctx::Grouped,
                found[i].asked,
                w,
                here,
            ) by {
                let s = Scope { row: rows[i].row, ..here };
                assert(fits(l, Ctx::Grouped, found[i].asked, w, s));
                lemma_fits_uncounted(l, bare, found[i].asked, w, gone, s, here);
            }
            assert(rows_fit(bare, Ctx::Grouped, w, at, out, found));
            assert(rows_ended(ctx, out, found, groups, totals)) by {
                if window_of(ctx.query) is Some && ends_free(ctx.query) {
                    assert forall|i: int|
                        #![trigger found[i]]
                        0 <= i < out.len() implies is_row_of_some(
                        ctx,
                        found[i],
                        out[i].row,
                        groups,
                        totals,
                    ) by {
                        assert(is_row_of_some(ctx, found[i], rows[i].row, groups, totals));
                        let n = choose|n: int|
                            0 <= n < groups.len() && #[trigger] is_row_of(
                                ctx,
                                found[i],
                                rows[i].row,
                                groups[n],
                                totals[n],
                            );
                        lemma_ends_stay(rows[i].row, gone, groups[n].key.span);
                        assert(is_row_of(ctx, found[i], out[i].row, groups[n], totals[n]));
                    }
                }
            }
        }
    }
    q
}

} // verus!
