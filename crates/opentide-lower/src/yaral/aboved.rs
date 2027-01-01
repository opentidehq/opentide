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
use super::by_window::{lemma_paned_held, one_pane};
#[cfg(verus_keep_ghost)]
use super::carried::above;
#[cfg(verus_keep_ghost)]
use super::chosen::{all_picks, lemma_picks_named};
#[cfg(verus_keep_ghost)]
use super::entire::{joins_right, lemma_all_spans};
#[cfg(verus_keep_ghost)]
use super::fits::{placeholder_column, placeholder_input, read_term};
#[cfg(verus_keep_ghost)]
use super::joint::of_placeholder;
#[cfg(verus_keep_ghost)]
use super::joint::{first_there, lemma_joint_rows, row_of_pick, rows_of_picks};
#[cfg(verus_keep_ghost)]
use super::linked::{agree, given_to, held_of, lemma_column_at, mark, placed};
#[cfg(verus_keep_ghost)]
use super::match_held::lemma_joined_from;
#[cfg(verus_keep_ghost)]
use super::meaning::held;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::conditions::may_lack;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::copies::groups_read;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Bound, Member, Picks, joined};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{Span, keeps, spans, spans_of, window_of};
#[cfg(verus_keep_ghost)]
use super::members::stands;
#[cfg(verus_keep_ghost)]
use super::members::{member_of, options_of};
#[cfg(verus_keep_ghost)]
use super::named::lemma_at_there;
#[cfg(verus_keep_ghost)]
use super::ordinary::{is_choice, lemma_handed, lemma_picked_choice, lines_from, ordinary_lines};
#[cfg(verus_keep_ghost)]
use super::paired::joint;
#[cfg(verus_keep_ghost)]
use super::stood::{
    all_given, assigns, defines, given_by, gives_at, holds_of, keeps_case, lemma_lines_hold,
    one_value, plain_lines, plain_query, type_by,
};
#[cfg(verus_keep_ghost)]
use super::windowed::{paned_in_some, paned_row};
#[cfg(verus_keep_ghost)]
use super::zero::lemma_agree_same;
#[cfg(verus_keep_ghost)]
use super::zeroed::{lemma_has_event, values_plain, values_typed};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Tuple;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, holds, one, value_at};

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
use super::ruled::{Given, inputs_stored, is_fed_joined, zeros_of};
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
/// that no column of an input is named as that of a placeholder or of a window, and that each of
/// its placeholders is one that a line assigns. Of each joined row: the parts of `match` are ready
/// and have a value.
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
    &&& forall|name: Text| #[trigger]
        wide.placeholders.at(name) is Some ==> assigns(ctx.query, name)
    &&& forall|here: Scope, span, m|
        within(here, at) && #[trigger] is_of(
            ctx,
            own_in(ctx, vars_of(join.links), feds, f.panes),
            here.row,
            span,
            m,
        ) ==> {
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

/// What is first there of some rows is what one of them has, and none has more where none is.
proof fn lemma_first_of(rows: Seq<Tuple>, name: Text)
    ensures
        first_there(rows, name) is Missing ==> forall|a: int|
            0 <= a < rows.len() ==> value_at((#[trigger] rows[a]).row, name) is Missing,
        !(first_there(rows, name) is Missing) ==> exists|a: int|
            0 <= a < rows.len() && value_at((#[trigger] rows[a]).row, name) == first_there(
                rows,
                name,
            ),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let less = rows.drop_last();
        lemma_first_of(less, name);
        assert forall|a: int| 0 <= a < less.len() implies #[trigger] rows[a] == less[a] by {}
        if first_there(rows, name) is Missing {
            assert forall|a: int| 0 <= a < rows.len() implies value_at(
                (#[trigger] rows[a]).row,
                name,
            ) is Missing by {
                if a < less.len() {
                    assert(value_at(less[a].row, name) is Missing);
                }
            }
        } else if !(first_there(less, name) is Missing) {
            let a = choose|a: int|
                0 <= a < less.len() && value_at((#[trigger] less[a]).row, name) == first_there(
                    less,
                    name,
                );
            assert(rows[a] == less[a]);
        } else {
            assert(rows[rows.len() - 1] == rows.last());
        }
    }
}

/// Where the lines hold, what one line of a placeholder gives is, as a column has it, what any
/// other gives.
#[verifier::spinoff_prover]
proof fn lemma_same_value(ctx: Pages, p: Picks, y: Text, j: int, c: int)
    requires
        defines(ctx.query, j, y),
        defines(ctx.query, c, y),
        all_given(ctx, p),
        is_choice(ctx, p),
        one_value(ctx, p, y),
        values_plain(ctx),
        values_typed(ctx),
    ensures
        one(given_by(ctx, p, j)) == given_by(ctx, p, j),
        given_by(ctx, p, j) == given_by(ctx, p, c),
        !(given_by(ctx, p, j) is Missing),
{
    lemma_has_event(ctx, p, j, y);
    lemma_has_event(ctx, p, c, y);
    let (v, u) = (given_by(ctx, p, j), given_by(ctx, p, c));
    assert(!(one(v) is Missing) && !(one(u) is Missing));
    assert(!(v is List) && !(u is List));
    if c != j {
        assert(agree(v, u));
        assert(type_by(ctx, p, j) == type_by(ctx, p, c));
        lemma_agree_same(v, u, type_by(ctx, p, j));
    }
}

/// A joined row of several inputs has in the column of each placeholder what its events hold, where
/// each placeholder of the lowering is one that a line assigns.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_row_placeholders(
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
    wide: Lowering,
    here: Scope,
    span: Option<Span>,
    m: Member,
)
    requires
        joins_right(
            lines,
            join.l,
            window,
            join.chain,
            w,
            f.s,
            f.x,
            ctx,
            asked,
            f.lie,
            join.links,
            feds_made(lines, ctx, join, f.given),
            zeros_of(lines, join.chain),
            f.panes,
        ),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        window_of(ctx.query) == Some(asked),
        values_plain(ctx),
        values_typed(ctx),
        1 < join.links.len(),
        vars_of(join.links).no_duplicates(),
        named_apart(inputs_at(join.l, join.chain)),
        wide.placeholders == join.l.placeholders,
        !wide.rows,
        forall|name: Text| #[trigger]
            wide.placeholders.at(name) is Some ==> assigns(ctx.query, name),
        is_of(
            ctx,
            own_in(ctx, vars_of(join.links), feds_made(lines, ctx, join, f.given), f.panes),
            here.row,
            span,
            m,
        ),
    ensures
        placeholders_there(wide, asked_of(ctx, m), w, here),
{
    hide(plain_query);
    hide(ordinary_lines);
    hide(values_plain);
    hide(values_typed);
    let l = join.l;
    let chain = join.chain;
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    let zeros = zeros_of(lines, chain);
    let len = chain.len() as int;
    let keep = keeps(ctx, span);
    assert(plain_lines(ctx.query) && keeps_case(ctx)) by {
        reveal(plain_query);
    }
    lemma_joined_from(ctx, keep, vars, m);
    let p = m.picks;
    lemma_all_spans(ctx, asked);
    let sp = span->0;
    assert(span == Some(sp) && spans_of(ctx, asked).contains(sp));
    assert(all_given(ctx, p));
    let every = all_picks(vars, options_of(ctx, keep));
    let k = choose|k: int| 0 <= k < every.len() && every[k] == p;
    lemma_picks_named(vars, options_of(ctx, keep), k);
    lemma_picked_choice(ctx, vars, keep, k);
    assert forall|a: int| 0 <= a < vars.len() implies p.contains_key(#[trigger] vars[a]) by {
        assert(vars.to_set().contains(vars[a]));
        assert(p.dom().contains(vars[a]));
    }
    lemma_handed(lines, ctx, l, chain, vars, feds, zeros, f.x, p);
    let of = lines_from(lines, l, chain, zeros);
    lemma_lines_hold(ctx, p);
    let inputs = inputs_at(l, chain);
    assert forall|a: int| 0 <= a < feds.len() implies placed(l, chain, a, #[trigger] feds[a]) by {}
    lemma_paned_held(l, chain, feds, f.panes, f.x);
    let start = sp.start;
    let own = one_pane(feds, f.panes, start);
    let all = all_panes(feds, f.panes);
    let t = choose|t: Tuple|
        t.row == here.row && #[trigger] own_in(ctx, vars, feds, f.panes)(span)(t, m);
    assert(joint(vars, own, vars.len() as int)(t, p));
    assert forall|i: int, u: Tuple, b: Bound| #[trigger] own(i, u, b) implies all(i, u, b) by {
        assert(paned_row(feds[i], f.panes[i], start, u, b));
        assert(paned_in_some(feds[i], f.panes[i], u, b));
    }
    assert(rows_apart(inputs, own)) by {
        assert forall|i: int, u: Tuple, b: Bound, name: Text|
            #![trigger own(i, u, b), holds(u.row, name)]
            0 <= i < inputs.len() && own(i, u, b) && holds(u.row, name) implies of_placeholder(name)
            || exists|of: Text| name == #[trigger] above(inputs[i], of) by {
            assert(all(i, u, b));
        }
    }
    let rows = lemma_joint_rows(inputs, vars, own, len, t, p);
    let q = asked_of(ctx, m);
    assert forall|name: Text| #[trigger]
        placeholder_column(wide, name, super::Ctx::Above) implies gives(
        w,
        read_term(
            wide,
            placeholder_input(wide.placeholders.at(name)->0, super::Ctx::Above),
            "$ph."@ + name,
            super::Ctx::Above,
        ),
        here,
        held(q, name),
    ) by {
        let full = "$ph."@ + name;
        lemma_at_there(l.placeholders, name);
        let n = choose|n: int|
            0 <= n < l.placeholders.entries().len() && (#[trigger] l.placeholders.entries()[n]).0@
                == name;
        assert(mark(l, n) == full);
        assert("$ph."@.is_prefix_of(full));
        assert(of_placeholder(full));
        assert(value_at(t.row, full) == first_there(rows, full));
        // Some line assigns it, so some input has it.
        assert(assigns(ctx.query, name));
        let i = choose|i: int| #[trigger] defines(ctx.query, i, name);
        let (other, a) = choose|other: int, a: int| #[trigger]
            gives_at(l, chain, feds, of, i, name, other, a);
        assert(l.placeholders.entries()[other].0@ == l.placeholders.entries()[n].0@);
        assert(other == n);
        assert(given_to(l, chain, n, a));
        assert(row_of_pick(vars, own, rows, p, a));
        assert(all(a, rows[a], p[vars[a]]));
        assert(!(value_at(rows[a].row, mark(l, n)) is Missing));
        lemma_first_of(rows, full);
        let b = choose|b: int|
            0 <= b < rows.len() && value_at((#[trigger] rows[b]).row, full) == first_there(
                rows,
                full,
            );
        assert(row_of_pick(vars, own, rows, p, b));
        assert(all(b, rows[b], p[vars[b]]));
        assert(given_to(l, chain, n, b));
        let j = (of.gives)(n, b);
        assert(defines(ctx.query, j, name));
        assert(value_at(t.row, full) == one(given_by(ctx, p, j)));
        // Its line and the one that the events hold give one value.
        let h = member_of(ctx, p).held;
        assert(h.values.contains_key(name));
        let c = choose|c: int| #[trigger] holds_of(ctx, p, h, name, c);
        assert(q.held == h.values);
        assert(held(q, name) == given_by(ctx, p, c));
        lemma_has_event(ctx, p, j, name);
        lemma_has_event(ctx, p, c, name);
        lemma_same_value(ctx, p, name, j, c);
        let v = given_by(ctx, p, j);
        lemma_column_at(here.row, full);
        lemma_plain_gives(w, means::Term::Field(full, None), here, v);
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
        joins_right(
            lines,
            join.l,
            window,
            join.chain,
            w,
            f.s,
            f.x,
            ctx,
            asked,
            f.lie,
            join.links,
            feds_made(lines, ctx, join, f.given),
            zeros_of(lines, join.chain),
            f.panes,
        ),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        window_of(ctx.query) == Some(asked),
        values_plain(ctx),
        values_typed(ctx),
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
        assert(wide.placeholders == join.l.placeholders);
        lemma_row_placeholders(f, ctx, w, asked, window, lines, join, wide, here, span, mem);
        lemma_matched_fit(m, ctx, join.chain, vars, feds, f.panes, w, here, span, mem);
        lemma_fits_fewer(l, wide, super::Ctx::Above, asked_of(ctx, mem), w, here);
    }
}

} // verus!
