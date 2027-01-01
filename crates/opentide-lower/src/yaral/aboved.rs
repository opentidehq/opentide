//! Each joined row of several inputs reads what `match` lists (`row_keys::read_matches`) where it
//! fits, by `yaral::above`, what is asked of its events ([`lemma_joined_matches`]). What stays a
//! premise is [`rows_read`]: it is of the lowering that has read `match` and has all the columns
//! that the joins read ([`widest`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::above::{lemma_matched_fit, own_columns, place_given, placeholders_there};
#[cfg(verus_keep_ghost)]
use super::by_window::all_panes;
#[cfg(verus_keep_ghost)]
use super::entire::own_in;
#[cfg(verus_keep_ghost)]
use super::expr::ready;
#[cfg(verus_keep_ghost)]
use super::fits::{fits, input_grows, lemma_fits_fewer, widens};
#[cfg(verus_keep_ghost)]
use super::group_row::{lemma_before_on, lemma_steps_before};
#[cfg(verus_keep_ghost)]
use super::joint::{named_apart, rows_apart};
#[cfg(verus_keep_ghost)]
use super::lines::Steps;
#[cfg(verus_keep_ghost)]
use super::linked::inputs_at;
#[cfg(verus_keep_ghost)]
use super::match_held::{is_valued, lists_names};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Ctx as Pages, asked_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::match_by;
#[cfg(verus_keep_ghost)]
use super::ordinary::{Made as Lines, rows_fit};
#[cfg(verus_keep_ghost)]
use super::paired::vars_of;
#[cfg(verus_keep_ghost)]
use super::query::Window;
#[cfg(verus_keep_ghost)]
use super::row_keys::{is_of, read_matches, reads_match};
#[cfg(verus_keep_ghost)]
use super::ruled::{Given, inputs_stored, is_fed_joined};
#[cfg(verus_keep_ghost)]
use super::tied::{are_tied, feds_made};
#[cfg(verus_keep_ghost)]
use super::whole::{Joining, Made, Whole};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Part, Window as Matched};

verus! {

/// The lowering that has read `match`, with every column that the inputs of the joins have.
pub(super) open spec fn widest<'a, 's>(made: Made<'a, 's>, join: Joining) -> Lowering<'a, 's> {
    Lowering { inputs: join.l.inputs, rows: false, ..made.first }
}

/// What is asked of the joined rows of several inputs. Of the world: that each row of an input
/// fits what is asked of its event with all those columns (`ordinary::rows_fit`). Of the lowering:
/// that no column of an input is named as that of a placeholder or of a window. Of each joined
/// row: its columns of the placeholders have what they hold, and the parts of `match` are ready and
/// have a value.
pub(super) open spec fn rows_read(
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    made: Made,
    lines: Lines,
    join: Joining,
) -> bool {
    let feds = feds_made(lines, ctx, join, f.given);
    let (l, wide) = (Lowering { rows: false, ..made.first }, widest(made, join));
    let by = match_by(ctx.query);
    &&& forall|i: int| 0 <= i < join.l.inputs@.len() ==> #[trigger] own_columns(wide, i)
    &&& forall|a: int|
        0 <= a < feds.len() ==> rows_fit(
            Lines { l: wide, ..lines },
            ctx,
            join.chain[a].0 as int,
            (#[trigger] feds[a]).reads,
        )
    &&& forall|here: Scope, span, m|
        within(here, at) && #[trigger] is_of(
            ctx,
            own_in(ctx, vars_of(join.links), feds, f.panes),
            here.row,
            span,
            m,
        ) ==> {
            &&& placeholders_there(wide, asked_of(ctx, m), w, here)
            &&& forall|k: int|
                0 <= k < by.len() ==> ready(
                    l,
                    super::Ctx::Above,
                    asked_of(ctx, m),
                    #[trigger] by[k],
                    0,
                )
            &&& lists_names(ctx.query) || is_valued(ctx, span, m)
        }
}

/// So each reads what `match` lists.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_matches(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_fed_joined(f, ctx, w, asked, window, lines, join),
        1 < join.links.len(),
        vars_of(join.links).no_duplicates(),
        named_apart(inputs_at(join.l, join.chain)),
        rows_apart(
            inputs_at(join.l, join.chain),
            all_panes(feds_made(lines, ctx, join, f.given), f.panes),
        ),
        rows_read(f, ctx, w, at, made, lines, join),
    ensures
        read_matches(
            Lowering { rows: false, ..made.first },
            ctx,
            w,
            at,
            super::ruled::own_of(f, ctx, lines, join),
        ),
{
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    let (l, wide) = (Lowering { rows: false, ..made.first }, widest(made, join));
    let m = Lines { l: wide, ..lines };
    let len = join.l.inputs@.len() as int;
    assert(feds.len() == f.given.len());
    assert(join.chain.len() == len && join.links.len() == len);
    assert(lines.was.inputs@.len() == len);
    let inputs = inputs_at(join.l, join.chain);
    assert forall|a: int, b: int| 0 <= a < len && 0 <= b < len && a != b implies (
    #[trigger] join.chain[a]).0 != (#[trigger] join.chain[b]).0 by {
        assert(inputs[a].shown@ != inputs[b].shown@);
    }
    assert forall|a: int| 0 <= a < len implies #[trigger] place_given(
        m,
        ctx,
        join.chain,
        vars,
        feds,
        w,
        a,
    ) by {
        assert(feds.len() == join.links.len());
        assert(join.chain[a].0 < len);
        let i = join.chain[a].0 as int;
        let one = feds[a];
        assert(vars[a] == super::ordinary::var_of(lines, i));
        assert(join.l.inputs@[i].var == lines.was.inputs@[i].var);
        assert(one.reads.world == w && one.reads.input == super::linked::input_at(
            join.l,
            join.chain,
            a,
        ));
        assert(super::fed::input_right(ctx, vars[a], one.reads));
        assert(own_columns(wide, i));
        assert(rows_fit(m, ctx, i, one.reads));
    }
    assert(super::above::inputs_given(m, ctx, join.chain, vars, feds, w));
    assert(inputs_at(m.l, join.chain) =~= inputs);
    let n = ctx.query.outcome@.len() as int;
    lemma_steps_before(steps, ctx.query.outcome@, made.by, made.grouped, 0, n);
    assert(widens(l, wide)) by {
        lemma_before_on(made.first, steps.at[n], made.last);
        assert(wide.inputs@.len() == l.inputs@.len());
        assert forall|i: int| 0 <= i < l.inputs@.len() implies input_grows(
            l.inputs@[i],
            #[trigger] wide.inputs@[i],
        ) by {
            assert(input_grows(made.first.inputs@[i], made.last.inputs@[i]));
            assert(input_grows(made.last.inputs@[i], join.l.inputs@[i]));
        }
    }
    let own = super::ruled::own_of(f, ctx, lines, join);
    assert forall|here: Scope, span, mem|
        within(here, at) && #[trigger] is_of(ctx, own, here.row, span, mem) implies reads_match(
        l,
        ctx,
        w,
        here,
        span,
        mem,
    ) by {
        assert(own == own_in(ctx, vars, feds, f.panes));
        lemma_matched_fit(m, ctx, join.chain, vars, feds, f.panes, w, here, span, mem);
        lemma_fits_fewer(l, wide, super::Ctx::Above, asked_of(ctx, mem), w, here);
    }
}

} // verus!
