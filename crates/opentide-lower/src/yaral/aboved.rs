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
use super::fed::Fed;
#[cfg(verus_keep_ghost)]
use super::fits::{placeholder_column, placeholder_input, read_term};
#[cfg(verus_keep_ghost)]
use super::handing::lemma_all_assigned;
#[cfg(verus_keep_ghost)]
use super::joins::joined_as;
#[cfg(verus_keep_ghost)]
use super::joint::of_placeholder;
#[cfg(verus_keep_ghost)]
use super::joint::{first_there, has_all, lemma_joint_rows, row_of_pick, rows_of_picks};
#[cfg(verus_keep_ghost)]
use super::linked::all_told;
#[cfg(verus_keep_ghost)]
use super::linked::{Chained, Said};
#[cfg(verus_keep_ghost)]
use super::linked::{agree, given_to, held_of, held_told, lemma_column_at, mark, placed};
#[cfg(verus_keep_ghost)]
use super::match_held::lemma_joined_from;
#[cfg(verus_keep_ghost)]
use super::meaning::held;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::conditions::may_lack;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::copies::groups_read;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Bound, Member, Picks, joined, lines_hold};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{Span, keeps, spans, spans_of, window_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::variables;
#[cfg(verus_keep_ghost)]
use super::members::stands;
#[cfg(verus_keep_ghost)]
use super::members::{member_of, options_of};
#[cfg(verus_keep_ghost)]
use super::named::lemma_at_there;
#[cfg(verus_keep_ghost)]
use super::ordinary::{finds_inputs, joins_all, made_right, zeros_right};
#[cfg(verus_keep_ghost)]
use super::ordinary::{inputs_right, paned_else};
#[cfg(verus_keep_ghost)]
use super::ordinary::{is_choice, lemma_handed, lemma_picked_choice, lines_from, ordinary_lines};
#[cfg(verus_keep_ghost)]
use super::paired::Link;
#[cfg(verus_keep_ghost)]
use super::paired::joint;
#[cfg(verus_keep_ghost)]
use super::spans::Lie;
#[cfg(verus_keep_ghost)]
use super::stood::{
    all_given, assigns, defines, given_by, gives_at, handed, holds_of, keeps_case,
    lemma_lines_hold, one_value, pair_agrees, plain_lines, plain_query, says_line, sifts_so,
    type_by,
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
use super::fits::{comes_from, fits, input_grows, lemma_fits_fewer, widens};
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
use super::meaning::stages::reads::{from_of, match_by};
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
use super::totalled::rows_fitted;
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

/// Whether no number of the query was too large for the module.
pub(super) open spec fn none_too_large(l: Lowering) -> bool {
    l.session.large().len() == 0
}

/// The lowering by which the aggregates and the keys of the `group` are read on the joined rows:
/// with every column that an input has in the end, and what was too large by then.
pub(super) open spec fn read_below<'a, 's>(
    made: Made<'a, 's>,
    join: Joining<'a, 's, '_>,
) -> Lowering<'a, 's> {
    Lowering { session: join.l.session, ..widest(made, join) }
}

/// What is asked of the joined rows of several inputs. Of the world: that each row of an input
/// fits what is asked of its event with all those columns (`ordinary::rows_fit`). Of each joined row:
/// the parts of `match` are ready and have a value.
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

/// The column of a placeholder in a joined row has what one of its lines gives, where `rows` are
/// those of the events, one of each input.
#[verifier::spinoff_prover]
proof fn lemma_placeholder_line(
    lines: Lines,
    ctx: Pages,
    l: Lowering,
    chain: Chained,
    zeros: spec_fn(int, int) -> Text,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    p: Picks,
    all: spec_fn(int, Tuple, Bound) -> bool,
    rows: Seq<Tuple>,
    t: Tuple,
    name: Text,
) -> (j: int)
    requires
        handed(l, lines.last, ctx, chain, vars, feds, x, lines_from(lines, l, chain, zeros), p),
        l.placeholders.at(name) is Some,
        assigns(ctx.query, name),
        rows.len() == chain.len(),
        rows_of_picks(vars, all, rows, p),
        has_all(inputs_at(l, chain), rows, t),
        held_told(l, chain, all, x),
    ensures
        defines(ctx.query, j, name),
        value_at(t.row, "$ph."@ + name) == one(given_by(ctx, p, j)),
{
    hide(sifts_so);
    hide(says_line);
    hide(pair_agrees);
    let of = lines_from(lines, l, chain, zeros);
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
    let i = choose|i: int| #[trigger] defines(ctx.query, i, name);
    let (other, a) = choose|other: int, a: int| #[trigger]
        gives_at(l, chain, feds, of, i, name, other, a);
    assert(l.placeholders.entries()[other].0@ == l.placeholders.entries()[n].0@);
    assert(other == n);
    assert(given_to(l, chain, n, a));
    assert(row_of_pick(vars, all, rows, p, a));
    assert(!(value_at(rows[a].row, mark(l, n)) is Missing));
    lemma_first_of(rows, full);
    let b = choose|b: int|
        0 <= b < rows.len() && value_at((#[trigger] rows[b]).row, full) == first_there(rows, full);
    assert(row_of_pick(vars, all, rows, p, b));
    assert(given_to(l, chain, n, b));
    let j = (of.gives)(n, b);
    assert(defines(ctx.query, j, name));
    assert(value_at(t.row, full) == one(given_by(ctx, p, j)));
    j
}

/// A column that has what one line of a placeholder gives has what the events hold.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_placeholder_held(
    ctx: Pages,
    w: World,
    p: Picks,
    wide: Lowering,
    here: Scope,
    name: Text,
    j: int,
)
    requires
        plain_lines(ctx.query),
        keeps_case(ctx),
        all_given(ctx, p),
        is_choice(ctx, p),
        lines_hold(ctx, member_of(ctx, p)),
        values_plain(ctx),
        values_typed(ctx),
        !wide.rows,
        placeholder_column(wide, name, super::Ctx::Above),
        defines(ctx.query, j, name),
        value_at(here.row, "$ph."@ + name) == one(given_by(ctx, p, j)),
    ensures
        gives(
            w,
            read_term(
                wide,
                placeholder_input(wide.placeholders.at(name)->0, super::Ctx::Above),
                "$ph."@ + name,
                super::Ctx::Above,
            ),
            here,
            held(asked_of(ctx, member_of(ctx, p)), name),
        ),
{
    hide(values_plain);
    hide(values_typed);
    let q = asked_of(ctx, member_of(ctx, p));
    let full = "$ph."@ + name;
    lemma_lines_hold(ctx, p);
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

/// A joined row is of picks that meet the section, one event of each variable.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_picks(ctx: Pages, vars: Seq<Text>, span: Option<Span>, m: Member)
    requires
        plain_query(ctx),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars.no_duplicates(),
        vars.to_set() == variables(ctx.query).to_set(),
        joined(ctx, keeps(ctx, span)).contains(m),
    ensures
        plain_lines(ctx.query),
        keeps_case(ctx),
        m == member_of(ctx, m.picks),
        all_picks(vars, options_of(ctx, keeps(ctx, span))).contains(m.picks),
        is_choice(ctx, m.picks),
        lines_hold(ctx, member_of(ctx, m.picks)),
        forall|a: int| 0 <= a < vars.len() ==> m.picks.contains_key(#[trigger] vars[a]),
{
    hide(plain_query);
    let keep = keeps(ctx, span);
    assert(plain_lines(ctx.query) && keeps_case(ctx)) by {
        reveal(plain_query);
    }
    lemma_joined_from(ctx, keep, vars, m);
    let p = m.picks;
    let every = all_picks(vars, options_of(ctx, keep));
    let k = choose|k: int| 0 <= k < every.len() && every[k] == p;
    lemma_picks_named(vars, options_of(ctx, keep), k);
    lemma_picked_choice(ctx, vars, keep, k);
    assert forall|a: int| 0 <= a < vars.len() implies p.contains_key(#[trigger] vars[a]) by {
        assert(vars.to_set().contains(vars[a]));
        assert(p.dom().contains(vars[a]));
    }
}

/// The picks of a joined row are given a value by each line, as those of each window are.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_given(
    ctx: Pages,
    asked: Matched,
    vars: Seq<Text>,
    span: Option<Span>,
    p: Picks,
)
    requires
        window_of(ctx.query) == Some(asked),
        spans(ctx).contains(span),
        all_picks(vars, options_of(ctx, keeps(ctx, span))).contains(p),
        forall|sp: Span, q: Picks|
            #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
            spans_of(ctx, asked).contains(sp) && all_picks(
                vars,
                options_of(ctx, keeps(ctx, Some(sp))),
            ).contains(q) ==> all_given(ctx, q),
    ensures
        span is Some,
        all_given(ctx, p),
{
    hide(spans_of);
    hide(all_given);
    lemma_all_spans(ctx, asked);
    let sp = span->0;
    assert(span == Some(sp) && spans_of(ctx, asked).contains(sp));
}

/// Each input of the joins has the columns of the placeholders that the lines give it.
#[verifier::spinoff_prover]
proof fn lemma_row_placed(
    ctx: Pages,
    lines: Lines,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
)
    requires
        joins_all(lines, ctx, l, chain, vars, feds),
    ensures
        vars.len() == chain.len(),
        feds.len() == chain.len(),
        forall|a: int| 0 <= a < feds.len() ==> placed(l, chain, a, #[trigger] feds[a]),
{
    assert forall|a: int| 0 <= a < feds.len() implies placed(l, chain, a, #[trigger] feds[a]) by {}
}

/// What the joins being right says of the inputs and of the lines that they have.
#[verifier::spinoff_prover]
proof fn lemma_row_joins(
    lines: Lines,
    l: Lowering,
    window: Window,
    chain: Chained,
    w: World,
    at: Scope,
    x: Said,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    panes: Seq<Option<Lie>>,
)
    requires
        joins_right(lines, l, window, chain, w, at, x, ctx, asked, lie, links, feds, zeros, panes),
    ensures
        made_right(lines, ctx.query),
        finds_inputs(lines.was, ctx.query),
        zeros_right(lines, ctx, chain, vars_of(links), feds, zeros),
        joins_all(lines, ctx, l, chain, vars_of(links), feds),
        forall|sp: Span, q: Picks|
            #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
            spans_of(ctx, asked).contains(sp) && all_picks(
                vars_of(links),
                options_of(ctx, keeps(ctx, Some(sp))),
            ).contains(q) ==> all_given(ctx, q),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        feds.len() == chain.len(),
        vars_of(links).len() == chain.len(),
        chain.len() == links.len(),
        forall|a: int| 0 <= a < feds.len() ==> placed(l, chain, a, #[trigger] feds[a]),
        x.held == held_of(l, feds),
{
    hide(paned_else);
    hide(joined_as);
    hide(all_told);
    hide(made_right);
    hide(finds_inputs);
    hide(zeros_right);
    hide(inputs_right);
    hide(spans_of);
    hide(all_given);
    hide(placed);
    hide(joins_all);
    lemma_row_placed(ctx, lines, l, chain, vars_of(links), feds);
}

/// The events of a joined row are picks that meet the section, and the lines were handed on to the
/// joins for them.
#[verifier::spinoff_prover]
proof fn lemma_row_events(
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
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
        vars_of(join.links).no_duplicates(),
        spans(ctx).contains(span),
        joined(ctx, keeps(ctx, span)).contains(m),
    ensures
        span is Some,
        plain_lines(ctx.query),
        keeps_case(ctx),
        m == member_of(ctx, m.picks),
        all_given(ctx, m.picks),
        is_choice(ctx, m.picks),
        lines_hold(ctx, member_of(ctx, m.picks)),
        handed(
            join.l,
            lines.last,
            ctx,
            join.chain,
            vars_of(join.links),
            feds_made(lines, ctx, join, f.given),
            f.x,
            lines_from(lines, join.l, join.chain, zeros_of(lines, join.chain)),
            m.picks,
        ),
        feds_made(lines, ctx, join, f.given).len() == join.chain.len(),
        vars_of(join.links).len() == join.chain.len(),
        join.chain.len() == join.links.len(),
        forall|a: int|
            0 <= a < feds_made(lines, ctx, join, f.given).len() ==> placed(
                join.l,
                join.chain,
                a,
                #[trigger] feds_made(lines, ctx, join, f.given)[a],
            ),
        f.x.held == held_of(join.l, feds_made(lines, ctx, join, f.given)),
{
    hide(plain_query);
    hide(ordinary_lines);
    hide(handed);
    hide(joins_right);
    hide(made_right);
    hide(finds_inputs);
    hide(zeros_right);
    hide(joins_all);
    lemma_row_joins(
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
    );
    let l = join.l;
    let chain = join.chain;
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    let zeros = zeros_of(lines, chain);
    let p = m.picks;
    lemma_row_picks(ctx, vars, span, m);
    lemma_row_given(ctx, asked, vars, span, p);
    lemma_handed(lines, ctx, l, chain, vars, feds, zeros, f.x, p);
}

/// A joined row has the columns of rows of these events, one of each input, each with what its
/// input holds.
#[verifier::spinoff_prover]
proof fn lemma_row_inputs(
    ctx: Pages,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    x: Said,
    here: Scope,
    span: Option<Span>,
    m: Member,
) -> (r: (Seq<Tuple>, Tuple))
    requires
        feds.len() == chain.len(),
        vars.len() == chain.len(),
        1 < chain.len(),
        span is Some,
        forall|a: int| 0 <= a < feds.len() ==> placed(l, chain, a, #[trigger] feds[a]),
        x.held == held_of(l, feds),
        vars.no_duplicates(),
        named_apart(inputs_at(l, chain)),
        is_of(ctx, own_in(ctx, vars, feds, panes), here.row, span, m),
    ensures
        r.1.row == here.row,
        r.0.len() == chain.len(),
        rows_of_picks(vars, all_panes(feds, panes), r.0, m.picks),
        has_all(inputs_at(l, chain), r.0, r.1),
        held_told(l, chain, all_panes(feds, panes), x),
{
    let len = chain.len() as int;
    let p = m.picks;
    let sp = span->0;
    let inputs = inputs_at(l, chain);
    lemma_paned_held(l, chain, feds, panes, x);
    let start = sp.start;
    let own = one_pane(feds, panes, start);
    let all = all_panes(feds, panes);
    let t = choose|t: Tuple|
        t.row == here.row && #[trigger] own_in(ctx, vars, feds, panes)(span)(t, m);
    assert(joint(vars, own, vars.len() as int)(t, p));
    assert forall|i: int, u: Tuple, b: Bound| #[trigger] own(i, u, b) implies all(i, u, b) by {
        assert(paned_row(feds[i], panes[i], start, u, b));
        assert(paned_in_some(feds[i], panes[i], u, b));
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
    assert(rows_of_picks(vars, all, rows, p)) by {
        assert forall|a: int| 0 <= a < rows.len() implies #[trigger] row_of_pick(
            vars,
            all,
            rows,
            p,
            a,
        ) by {
            assert(row_of_pick(vars, own, rows, p, a));
        }
    }
    (rows, t)
}

/// So each column of a placeholder has what the events hold.
#[verifier::spinoff_prover]
proof fn lemma_row_columns(
    lines: Lines,
    ctx: Pages,
    w: World,
    l: Lowering,
    chain: Chained,
    zeros: spec_fn(int, int) -> Text,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    p: Picks,
    all: spec_fn(int, Tuple, Bound) -> bool,
    rows: Seq<Tuple>,
    t: Tuple,
    wide: Lowering,
    here: Scope,
)
    requires
        handed(l, lines.last, ctx, chain, vars, feds, x, lines_from(lines, l, chain, zeros), p),
        plain_lines(ctx.query),
        keeps_case(ctx),
        all_given(ctx, p),
        is_choice(ctx, p),
        lines_hold(ctx, member_of(ctx, p)),
        values_plain(ctx),
        values_typed(ctx),
        wide.placeholders == l.placeholders,
        !wide.rows,
        forall|name: Text| #[trigger]
            wide.placeholders.at(name) is Some ==> assigns(ctx.query, name),
        t.row == here.row,
        rows.len() == chain.len(),
        rows_of_picks(vars, all, rows, p),
        has_all(inputs_at(l, chain), rows, t),
        held_told(l, chain, all, x),
    ensures
        placeholders_there(wide, asked_of(ctx, member_of(ctx, p)), w, here),
{
    hide(values_plain);
    hide(values_typed);
    hide(handed);
    hide(held_told);
    hide(lines_hold);
    let m = member_of(ctx, p);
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
        assert(wide.placeholders.at(name) is Some);
        let j = lemma_placeholder_line(
            lines,
            ctx,
            l,
            chain,
            zeros,
            vars,
            feds,
            x,
            p,
            all,
            rows,
            t,
            name,
        );
        lemma_placeholder_held(ctx, w, p, wide, here, name, j);
    }
}

/// A joined row of several inputs has in the column of each placeholder what its events hold, where
/// each placeholder of the lowering is one that a line assigns.
#[verifier::spinoff_prover]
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
    hide(handed);
    hide(held_told);
    hide(lines_hold);
    hide(joins_right);
    hide(is_of);
    let l = join.l;
    let chain = join.chain;
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    let zeros = zeros_of(lines, chain);
    let p = m.picks;
    let all = all_panes(feds, f.panes);
    assert(spans(ctx).contains(span) && joined(ctx, keeps(ctx, span)).contains(m)) by {
        reveal(is_of);
    }
    lemma_row_events(f, ctx, w, asked, window, lines, join, span, m);
    let (rows, t) = lemma_row_inputs(ctx, l, chain, vars, feds, f.panes, f.x, here, span, m);
    lemma_row_columns(lines, ctx, w, l, chain, zeros, vars, feds, f.x, p, all, rows, t, wide, here);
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
        none_too_large(join.l) ==> rows_fitted(
            read_below(made, join),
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
        assert(own_columns(wide, i)) by {
            assert(comes_from(
                join.l.inputs@[i].source,
                from_of(ctx.query, Set::empty(), join.l.inputs@[i].var@),
            ));
            assert(!(join.l.inputs@[i].source is Stage));
            assert(wide.inputs@[i] == join.l.inputs@[i]);
        }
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
    assert forall|name: Text| #[trigger] wide.placeholders.at(name) is Some implies assigns(
        ctx.query,
        name,
    ) by {
        lemma_all_assigned(
            lines.was,
            lines.mid,
            lines.is,
            ctx.query,
            lines.lines,
            lines.at,
            lines.used,
            lines.none,
            lines.had,
            lines.sides,
            lines.steps,
            lines.by,
            name,
        );
    }
    assert(none_too_large(join.l) ==> widens(read_below(made, join), wide)) by {
        lemma_before_on(made.first, steps.at[n], made.last);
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
    ) && (none_too_large(join.l) ==> fits(
        read_below(made, join),
        super::Ctx::Above,
        asked_of(ctx, mem),
        w,
        here,
    )) by {
        assert(own == own_in(ctx, vars, feds, f.panes));
        assert(wide.placeholders == join.l.placeholders);
        lemma_row_placeholders(f, ctx, w, asked, window, lines, join, wide, here, span, mem);
        lemma_matched_fit(m, ctx, join.chain, vars, feds, f.panes, w, here, span, mem);
        lemma_fits_fewer(l, wide, super::Ctx::Above, asked_of(ctx, mem), w, here);
        if none_too_large(join.l) {
            let below = read_below(made, join);
            lemma_fits_fewer(below, wide, super::Ctx::Above, asked_of(ctx, mem), w, here);
        }
    }
}

} // verus!
