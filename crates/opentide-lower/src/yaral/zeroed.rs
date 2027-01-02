//! The filters of the zero values of `match` say what they should (`ordinary::zeros_right`,
//! [`lemma_zeros_right`]), with [`zero_hold`] for what a filter holds for: where what the line of
//! its placeholder gives of the event is no zero value.
//!
//! In a query whose lines are plain, each side that a line has is a field
//! ([`lemma_sides_fields`]), so the zero values that the lowering finds are those of fields
//! (`variables::zeros_known`). The filter that is put is true on a row just where it holds
//! (`lemma_zero_row`), and that holds for a choice of events where what the placeholder holds there
//! is no zero value (`lemma_zero_meant`). Each placeholder that `match` asks a zero value of, and
//! that a line assigns, has a filter ([`lemma_asked_filtered`]). Asked for them are the query
//! ([`zeros_plain`]) and the events ([`zeros_typed`]), of the choices that a rule has
//! ([`is_choice`]) only.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Text, Value, column, one, over};
use opentide_yaral::reading::{Kind, Line, Part, Query, Says};
use vstd::prelude::*;

use super::Lowering;
use super::event_rows::laid;
use super::fed::{input_right, source_right, source_told};
use super::fits::{fits, lemma_input_named, read_typing};
use super::given::{Side, gives_field, says_side, side_right};
use super::handing::{lemma_given_own, lemma_side_defines, own_value};
use super::laid::{layout_of, lemma_input_meant, message_at};
use super::linked::Chained;
use super::marked::lemma_line_marked;
use super::meaning::asked::Typing;
use super::meaning::fields::path_type;
use super::meaning::stages::copies::{Copy, copies_of, unnested};
use super::meaning::stages::data::{Source, is_zero};
use super::meaning::stages::events::Bound;
use super::meaning::stages::events::{Ctx, Picks, events_of, source_of};
use super::meaning::stages::groups::{filters_zero, from_function, gives_call};
use super::meaning::stages::reads::{match_by, parts_of, sides, variables};
use super::members::member_of;
use super::members::options_of;
use super::node_rows::{copies_by, made_as};
use super::ordinary::{
    Made, cols_of, fed_of, inputs_right, is_choice, joins_all, lemma_col_named, lemma_in_flat,
    lemma_options_wider, lemma_own_held, lemma_same_sizes, lemma_sorted_sizes, lemma_step_line,
    made_right, only, own_ask, own_held, rows_fit, var_of, zero_told, zeros_right,
};
use super::own::names_only;
use super::own::zero_is;
use super::plans::{has_zero_filter, zeros_kept, zeros_put};
use super::query::Events;
use super::read_rows::{Reads, all_bounds, lemma_options, made_for, made_of};
use super::read_rows::{bare_row, row_is};
use super::sifted::pairs_with;
use super::spelled::{below_root, without_graph};
use super::started::{in_match, keys_said, names_field};
use super::stood::{
    all_given, asks_zero, assigns, bare_ask, defined, defines, holds_of, is_joined, is_line,
    is_test, keeps_case, lemma_defined, lemma_lines_hold, line_at, one_each, one_value,
    plain_lines, sorts_query, type_by, zero_held,
};
use super::variables::{all_fields, from_side, read_below, zeros_known};
use super::windowed::any_row;
use super::zero::{
    is_typed, lemma_agree_zero, lemma_filter_names, lemma_put_zero_true, lemma_zero_is_named,
    lemma_zero_named, zero_name,
};
use crate::form::{Predicate, Value as _};
use crate::told::{alike, gives, true_when};

verus! {

/// Each expression of some lines is that of one of them.
proof fn lemma_part_line(lines: Seq<Line>, k: int) -> (e: int)
    requires
        0 <= k < parts_of(lines).len(),
    ensures
        0 <= e < lines.len(),
        lines[e].says == Says::Part(parts_of(lines)[k]),
    decreases lines.len(),
{
    let before = lines.drop_last();
    if k < parts_of(before).len() {
        let e = lemma_part_line(before, k);
        assert(parts_of(lines)[k] == parts_of(before)[k]);
        e
    } else {
        lines.len() - 1
    }
}

/// In a query whose lines are plain no placeholder is assigned what a function gives.
proof fn lemma_no_function(query: Query, y: Text)
    requires
        plain_lines(query),
    ensures
        !from_function(query, y),
{
    let parts = parts_of(query.events@);
    if from_function(query, y) {
        let k = choose|k: int| 0 <= k < parts.len() && gives_call(#[trigger] parts[k], y);
        let e = lemma_part_line(query.events@, k);
        assert(is_line(query, e) && line_at(query, e) == parts[k]);
        if is_test(query, e) {
            assert(sides(parts[k]).len() == 0);
        } else {
            lemma_defined(parts[k]);
        }
    }
}

/// The events of the variables have that of each of them, from its source.
proof fn lemma_event_there(ctx: Ctx, vars: Seq<Text>, p: Picks, v: Text)
    requires
        vars.contains(v),
    ensures
        events_of(ctx, vars, p).contains_key(v),
        events_of(ctx, vars, p)[v].from == source_of(ctx, v),
    decreases vars.len(),
{
    if vars.last() != v {
        let k = choose|k: int| 0 <= k < vars.len() && vars[k] == v;
        assert(vars.drop_last()[k] == v);
        lemma_event_there(ctx, vars.drop_last(), p, v);
    }
}

/// Whether each input is read from what the meaning reads its variable from, which is one of the
/// query.
pub(super) open spec fn sources_meant(m: Made, ctx: Ctx) -> bool {
    forall|i: int|
        0 <= i < m.was.inputs@.len() ==> super::fits::comes_from(
            (#[trigger] m.was.inputs@[i]).source,
            source_of(ctx, var_of(m, i)),
        ) && variables(ctx.query).contains(var_of(m, i))
}

/// What a line that assigns gives has the type that the schema gives what the lowering reads.
proof fn lemma_line_typed(m: Made, ctx: Ctx, e: int, y: Text, p: Picks)
    requires
        made_right(m, ctx.query),
        sources_meant(m, ctx),
        zeros_plain(ctx),
        defines(ctx.query, e, y),
        in_match(ctx.query, y),
        p.contains_key(path_of(ctx.query, e).of@),
        super::fits::input_of(m.mid, path_of(ctx.query, e).of@) is Some,
    ensures
        read_typing(m.mid, path_of(ctx.query, e)) == type_by(ctx, p, e),
        !(type_by(ctx, p, e) is Message),
        !(type_by(ctx, p, e) is Unknown),
        names_only(
            read_below(m.mid, path_of(ctx.query, e)).map_values(
                |step: opentide_yaral::reading::Step| super::meaning::fields::step_of(step),
            ),
        ),
{
    let path = path_of(ctx.query, e);
    let q = bare_ask(ctx, p);
    assert(typed_line(ctx, p, e, y));
    assert(plain_path(path));
    lemma_input_named(m.mid, path.of@);
    assert(m.mid.inputs == m.was.inputs);
    let i = super::fits::input_of(m.mid, path.of@)->0;
    assert(m.was.inputs@[i].var@ == path.of@);
    assert(var_of(m, i) == path.of@);
    lemma_event_there(ctx, variables(ctx.query), p, path.of@);
    assert(super::meaning::fields::seen(q, path.of@).from == source_of(ctx, path.of@));
    lemma_read_typed(m.mid, q, path);
    assert(read_below(m.mid, path) == below_root(path.steps@));
    let to = |step: opentide_yaral::reading::Step| super::meaning::fields::step_of(step);
    let under = below_root(path.steps@).map_values(to);
    let whole = super::meaning::fields::steps_of(path);
    assert forall|h: int| 0 <= h < under.len() implies (#[trigger] under[h]) is Name by {
        assert(under[h] == whole[h] || under[h] == whole[h + 1]);
    }
}

/// A placeholder of `match` that a line assigns is made by no function, and its zero value is that
/// of the type of a field, which is no message.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zero_found(m: Made, ctx: Ctx, l: Lowering, y: Text)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        sources_meant(m, ctx),
        zeros_plain(ctx),
        l.placeholders == m.mid.placeholders,
        in_match(ctx.query, y),
        assigns(ctx.query, y),
    ensures
        has_zero_filter(l, y),
        super::marked::had_by(l.placeholders.at(y)->Some_0, m.was.inputs@.len() as int),
{
    broadcast use vstd::std_specs::vec::axiom_spec_len;

    let query = ctx.query;
    // A line that assigns it, and the input of its event.
    let c0 = choose|c: int| #[trigger] defines(query, c, y);
    assert(is_line(query, c0));
    assert(m.at.contains(c0));
    let c = choose|c: int| 0 <= c < m.at.len() && m.at[c] == c0;
    assert(line_at(query, m.at[c]) == *m.lines[c]);
    let path = path_of(query, c0);
    assert(one_each(m.was, query));
    let input = super::fits::input_of(m.was, path.of@)->Some_0 as usize;
    lemma_defined(line_at(query, c0));
    let other = match line_at(query, c0).is {
        Kind::Compare(a, _, b, _) => if a.is == Kind::Field(path) {
            *a
        } else {
            *b
        },
        _ => arbitrary(),
    };
    assert(says_side(*m.lines[c], y, other));
    assert(gives_field(m.was, *m.lines[c], y, input));
    lemma_input_named(m.was, path.of@);
    let a = lemma_line_marked(
        m.was,
        m.mid,
        m.is,
        m.lines,
        m.none,
        m.had,
        m.sides,
        m.steps,
        m.by,
        c as usize,
        y,
        input,
    );
    // Its placeholder, which is made by no function.
    let all = m.mid.placeholders.entries();
    super::named::lemma_at_some(m.mid.placeholders, a);
    super::named::lemma_at_there(m.mid.placeholders, y);
    let found = m.mid.placeholders.at(y)->Some_0;
    let n = choose|n: int| 0 <= n < all.len() && (#[trigger] all[n]).1 == found && all[n].0@ == y;
    assert(super::marked::marks(all, m.sides, m.steps, m.steps.len() as int));
    assert(n == a);
    assert(super::marked::all_had(all, m.was.inputs@.len() as int));
    assert(super::marked::had_by(all[a].1, m.was.inputs@.len() as int));
    lemma_sides_fields(m.was, query, m.lines, m.at, m.used, m.sides);
    assert(zeros_known(m.mid, m.sides));
    assert(!found.made);
    // The side of that line, whose field is found.
    assert(super::given::has_sides(m.was, m.lines, m.sides, m.lines.len() as int));
    let k = choose|k: int|
        0 <= k < m.sides.len() && (#[trigger] m.sides[k]).condition == c && m.sides[k].name@ == y
            && super::given::is_ready(m.sides[k], input);
    assert(side_right(m.was, m.lines, m.sides[k]));
    lemma_side_field(*m.lines[c], m.sides[k].name@, *m.sides[k].other);
    assert(m.mid.inputs == m.was.inputs);
    assert(super::variables::located_side(m.mid, m.sides[k]));
    assert(found.zero is Some);
    let zero = found.zero->Some_0;
    // It is that of the type of a line, which is no message.
    assert(from_side(m.mid, m.sides, y, zero));
    let j = choose|j: int|
        0 <= j < m.sides.len() && (#[trigger] m.sides[j]).name@ == y && (
        m.sides[j].other.is matches Kind::Field(from) && super::variables::zero_typed(
            m.mid,
            from,
            zero,
        ));
    let side = m.sides[j];
    assert(side_right(m.was, m.lines, side));
    let e = m.at[side.condition as int];
    assert(is_line(query, e) && line_at(query, e) == *m.lines[side.condition as int]);
    lemma_side_defines(query, e, side.name@, *side.other);
    assert(defines(query, e, y));
    let from = path_of(query, e);
    lemma_defined(line_at(query, e));
    lemma_side_field(line_at(query, e), side.name@, *side.other);
    lemma_input_named(m.mid, from.of@);
    let p = only(from.of@, arbitrary());
    lemma_line_typed(m, ctx, e, y, p);
    assert(zero_is(zero, type_by(ctx, p, e)));
}

/// Each placeholder that `match` asks a zero value of, and that a line assigns, has a filter.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_asked_filtered(m: Made, ctx: Ctx, l: Lowering, y: Text) -> (r: (int, int))
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        sources_meant(m, ctx),
        zeros_plain(ctx),
        !l.search,
        zeros_put(l, ctx.query, m.now, m.last),
        keys_said(l, ctx.query),
        l.placeholders == m.mid.placeholders,
        m.now.filters@.len() == m.was.inputs@.len(),
        asks_zero(ctx, y),
        assigns(ctx.query, y),
    ensures
        0 <= r.0 < m.was.inputs@.len(),
        m.now.filters@[r.0]@.len() <= r.1 < m.last.filters@[r.0]@.len(),
        zero_name(m.last.filters@[r.0]@[r.1]) == y,
{
    broadcast use vstd::std_specs::vec::axiom_spec_len;

    let query = ctx.query;
    assert(in_match(query, y));
    assert(l.keys.has(y));
    assert(query.matched@.len() > 0);
    assert(!zeros_kept(query));
    lemma_zero_found(m, ctx, l, y);
    let found = l.placeholders.at(y)->Some_0;
    assert(has_zero_filter(l, y));
    assert forall|h: usize| #[trigger] l.placeholders.at(y)->Some_0.inputs@.contains(h) implies h
        < m.now.filters@.len() by {
        assert(found.inputs@.contains(h));
    }
    assert(l.placeholders.at(y)->Some_0.inputs@.len() > 0);
    lemma_zero_is_named(l, query, m.now, m.last, y);
    let (k, g) = choose|k: int, g: int|
        #![trigger m.last.filters@[k]@[g]]
        0 <= k < m.now.filters@.len() && m.now.filters@[k]@.len() <= g < m.last.filters@[k]@.len()
            && zero_name(m.last.filters@[k]@[g]) == y;
    (k, g)
}

/// Each side of a query whose lines are plain is a field: a line that is no definition has none.
pub(super) proof fn lemma_sides_fields(
    l: Lowering,
    query: Query,
    lines: Seq<&Part>,
    at: Seq<int>,
    used: Seq<bool>,
    found: Seq<Side>,
)
    requires
        plain_lines(query),
        sorts_query(query, lines, at, used),
        forall|n: int| 0 <= n < found.len() ==> side_right(l, lines, #[trigger] found[n]),
    ensures
        all_fields(found),
{
    assert forall|n: int| 0 <= n < found.len() implies (#[trigger] found[n]).other.is is Field by {
        let side = found[n];
        assert(side_right(l, lines, side));
        let c = side.condition as int;
        let e = at[c];
        let line = line_at(query, e);
        assert(line == *lines[c]);
        assert(says_side(line, side.name@, *side.other));
        let (name, other) = (side.name@, *side.other);
        let all = sides(line);
        let here = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == (name, other);
        assert(0 <= here < all.len() && all[here] == (name, other)) by {
            if let Kind::Compare(a, sign, b, nocase) = line.is {
                if a.is matches Kind::Variable(x) && x@ == name && *b == other {
                    assert(all[0] == (name, other));
                } else {
                    assert(all[all.len() - 1] == (name, other));
                }
            }
        }
        if is_test(query, e) {
            assert(sides(line).len() == 0);
        } else {
            assert(defined(line) is Some);
            lemma_defined(line);
        }
    }
}

/// What the line of column `c` gives of the event of `v` is a zero value of a type just where
/// what the placeholder holds for the choice of events is, and that is of the type.
pub(super) proof fn lemma_zero_one_event(ctx: Ctx, p: Picks, v: Text, y: Text, c: int, of: Typing)
    requires
        plain_lines(ctx.query),
        keeps_case(ctx),
        all_given(ctx, p),
        p.contains_key(v),
        one_value(ctx, p, y),
        defines(ctx.query, c, y),
        defined(line_at(ctx.query, c))->Some_0.1.of@ == v,
        forall|j: int| #[trigger]
            defines(ctx.query, j, y) ==> type_by(ctx, p, j) == of && !(super::stood::given_by(
                ctx,
                p,
                j,
            ) is List),
    ensures
        member_of(ctx, p).held.values.contains_key(y),
        member_of(ctx, p).held.typed.contains_key(y),
        member_of(ctx, p).held.typed[y] == of,
        is_zero(own_value(ctx, v, p[v], c), of) == is_zero(member_of(ctx, p).held.values[y], of),
{
    lemma_lines_hold(ctx, p);
    let h = member_of(ctx, p).held;
    assert(h.values.contains_key(y));
    let j = choose|j: int| #[trigger] holds_of(ctx, p, h, y, j);
    assert(defines(ctx.query, j, y));
    lemma_given_own(ctx, p, v, c);
    lemma_agree_zero(super::stood::given_by(ctx, p, c), h.values[y], of);
}

/// What a line that assigns reads of its variable.
pub(super) open spec fn path_of(query: Query, i: int) -> opentide_yaral::reading::Path {
    defined(line_at(query, i))->Some_0.1
}

/// Whether a path is of names alone, with no second `graph.` behind its source's name.
pub(super) open spec fn plain_path(path: opentide_yaral::reading::Path) -> bool {
    &&& names_only(super::meaning::fields::steps_of(path))
    &&& without_graph(true, below_root(path.steps@)) == below_root(path.steps@)
}

/// What is asked of a query and its pages so that the filters of the zero values of `match` say
/// what they should: it is a rule, `options` keeps zero values just where the pages do
/// (opentide#6025), no field that `match` lists has the name of a placeholder that a line assigns,
/// and the lines of a placeholder of `match` read fields by plain paths ([`plain_path`]), of one
/// type that the schema has and that is no message.
pub(super) open spec fn zeros_plain(ctx: Ctx) -> bool {
    &&& super::meaning::stages::groups::allows_zero(ctx.query) == zeros_kept(ctx.query)
    &&& !ctx.base.search
    &&& forall|y: Text, a: int| #[trigger] defines(ctx.query, a, y) ==> !names_field(ctx.query, y)
    &&& forall|y: Text, a: int| #[trigger]
        defines(ctx.query, a, y) && in_match(ctx.query, y) ==> path_of(ctx.query, a).known
            && plain_path(path_of(ctx.query, a))
    &&& forall|y: Text, a: int, p: Picks| #[trigger]
        typed_line(ctx, p, a, y) ==> !(type_by(ctx, p, a) is Message) && !(type_by(
            ctx,
            p,
            a,
        ) is Unknown)
    &&& forall|y: Text, a: int, b: int, p: Picks, q: Picks|
        #![trigger typed_line(ctx, p, a, y), typed_line(ctx, q, b, y)]
        typed_line(ctx, p, a, y) && typed_line(ctx, q, b, y) ==> type_by(ctx, p, a) == type_by(
            ctx,
            q,
            b,
        )
}

/// A line of a placeholder of `match`, with a choice of events to type it by.
pub(super) open spec fn typed_line(ctx: Ctx, p: Picks, a: int, y: Text) -> bool {
    defines(ctx.query, a, y) && in_match(ctx.query, y) && p.contains_key(path_of(ctx.query, a).of@)
}

/// What is asked of the events: a field of a placeholder of `match` has a value of the type that
/// the schema says, or none.
pub(super) open spec fn zeros_typed(ctx: Ctx) -> bool {
    forall|y: Text, a: int, p: Picks|
        #![trigger typed_line(ctx, p, a, y)]
        typed_line(ctx, p, a, y) && is_choice(ctx, p) ==> is_typed(
            super::stood::given_by(ctx, p, a),
            type_by(ctx, p, a),
        )
}

/// What is asked of the query for the columns of the placeholders in the joined rows: the fields of
/// two lines that define one placeholder are of one type by the schema, and no double. A column
/// has the value of one of those lines and the meaning that of some line: they are one key, and of
/// such a type the same value. A placeholder that one line defines needs nothing of this.
pub(super) open spec fn values_plain(ctx: Ctx) -> bool {
    forall|y: Text, a: int, b: int, p: Picks|
        #![trigger defines(ctx.query, a, y), defines(ctx.query, b, y), is_choice(ctx, p)]
        defines(ctx.query, a, y) && defines(ctx.query, b, y) && a != b && is_choice(ctx, p)
            && p.contains_key(path_of(ctx.query, a).of@) && p.contains_key(
            path_of(ctx.query, b).of@,
        ) ==> type_by(ctx, p, a) == type_by(ctx, p, b) && !(type_by(ctx, p, a) is Real)
}

/// The same of the events: no field of a placeholder is a list, and where two lines define one, each
/// field has a value of its type or none.
pub(super) open spec fn values_typed(ctx: Ctx) -> bool {
    forall|y: Text, a: int, p: Picks|
        #![trigger defines(ctx.query, a, y), is_choice(ctx, p)]
        defines(ctx.query, a, y) && is_choice(ctx, p) && p.contains_key(path_of(ctx.query, a).of@)
            ==> !(super::stood::given_by(ctx, p, a) is List) && ((exists|b: int|
            b != a && #[trigger] defines(ctx.query, b, y)) ==> is_typed(
            super::stood::given_by(ctx, p, a),
            type_by(ctx, p, a),
        ))
}

/// What the filter of a zero value that is put holds for: where what the line of its placeholder
/// gives of the event is none.
pub(super) open spec fn zero_hold(m: Made, ctx: Ctx, i: int, v: Text, g: int, b: Bound) -> bool {
    !zero_held(
        own_held(ctx, v, b, cols_of(m, i), cols_of(m, i).len() as int),
        zero_name(m.last.filters@[i]@[g]),
    )
}

/// The same of a choice of events: it holds where what the placeholder holds there is none.
pub(super) proof fn lemma_zero_meant(ctx: Ctx, p: Picks, v: Text, y: Text, cols: Seq<int>, g: int)
    requires
        plain_lines(ctx.query),
        keeps_case(ctx),
        zeros_plain(ctx),
        zeros_typed(ctx),
        in_match(ctx.query, y),
        forall|k: int|
            0 <= k < cols.len() ==> defined(line_at(ctx.query, #[trigger] cols[k])) is Some
                && is_line(ctx.query, cols[k]) && path_of(ctx.query, cols[k]).of@ == v,
        0 <= g < cols.len(),
        defines(ctx.query, cols[g], y),
        all_given(ctx, p),
        p.contains_key(v),
        is_choice(ctx, p),
        one_value(ctx, p, y),
    ensures
        zero_held(own_held(ctx, v, p[v], cols, cols.len() as int), y) == zero_held(
            member_of(ctx, p).held,
            y,
        ),
{
    let b = p[v];
    let len = cols.len() as int;
    let held = own_held(ctx, v, b, cols, len);
    lemma_own_held(ctx, v, b, cols, len);
    assert(defined(line_at(ctx.query, cols[g]))->Some_0.0 == y);
    assert(held.values.contains_key(y));
    let k = choose|k: int|
        0 <= k < len && defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0 == y
            && held.values[y] == own_value(ctx, v, b, cols[k]) && held.typed.contains_key(y)
            && held.typed[y] == type_by(ctx, only(v, b), cols[k]);
    let c = cols[k];
    assert(defines(ctx.query, c, y));
    let of = type_by(ctx, p, c);
    lemma_has_event(ctx, p, c, y);
    assert(path_of(ctx.query, c).of@ == v);
    assert(typed_line(ctx, p, c, y) && typed_line(ctx, only(v, b), c, y));
    assert(type_by(ctx, only(v, b), c) == of);
    assert forall|j: int| #[trigger] defines(ctx.query, j, y) implies type_by(ctx, p, j) == of && !(
    super::stood::given_by(ctx, p, j) is List) by {
        lemma_has_event(ctx, p, j, y);
        assert(typed_line(ctx, p, j, y) && typed_line(ctx, p, c, y));
    }
    lemma_zero_one_event(ctx, p, v, y, c, of);
}

/// Where each variable of a line has an event, so has that of the field that it assigns.
pub(super) proof fn lemma_has_event(ctx: Ctx, p: Picks, j: int, y: Text)
    requires
        all_given(ctx, p),
        defines(ctx.query, j, y),
    ensures
        p.contains_key(path_of(ctx.query, j).of@),
{
    let part = line_at(ctx.query, j);
    lemma_defined(part);
    assert(is_line(ctx.query, j));
    let read = super::meaning::stages::reads::uses(part, false);
    assert(super::meaning::stages::events::present(p, read));
    let k = choose|k: int|
        0 <= k < read.len() && (#[trigger] read[k]).var == path_of(ctx.query, j).of@;
}

/// The column of an input for a placeholder that stands on it.
#[verifier::spinoff_prover]
proof fn lemma_zero_column(
    m: Made,
    ctx: Ctx,
    i: int,
    f: super::fed::Fed,
    y: Text,
    found: super::Placeholder,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
        m.mid.placeholders.at(y) == Some(found),
        found.inputs@.contains(i as usize),
    ensures
        exists|g: int|
            0 <= g < cols_of(m, i).len() && #[trigger] defines(ctx.query, cols_of(m, i)[g], y),
{
    super::named::lemma_at_there(m.mid.placeholders, y);
    let all = m.mid.placeholders.entries();
    let n = choose|n: int| 0 <= n < all.len() && (#[trigger] all[n]).1 == found && all[n].0@ == y;
    assert(super::marked::marks(all, m.sides, m.steps, m.steps.len() as int));
    assert(super::joins::kept_well(all[n].1));
    assert(found.inputs@.to_set().contains(i as usize));
    assert(all[n].1.by@.contains_key(i as usize));
    assert(super::marked::given_up_to(
        m.sides,
        m.steps,
        m.steps.len() as int,
        all[n].0@,
        i as usize,
        all[n].1.by@[i as usize],
    ));
    let k = choose|k: int|
        k < m.steps.len() && #[trigger] super::marked::gives_to(m.sides, m.steps, k, y, i as usize)
            && super::marked::condition_of(m.sides, m.steps, k) == all[n].1.by@[i as usize];
    let wrote = m.by.bound[i];
    assert(super::sorting::just_those(
        wrote,
        m.steps.len() as int,
        super::marked::column_on(m.steps, i),
    ));
    assert(m.was.inputs@.len() == m.was.inputs.len());
    assert((i as usize) as int == i);
    assert(super::marked::column_on(m.steps, i)(k));
    assert(wrote.contains(k));
    let g = choose|g: int| 0 <= g < wrote.len() && wrote[g] == k;
    assert(cols_of(m, i).len() == wrote.len());
    lemma_col_named(m, ctx, i, f, g);
    lemma_step_line(m, ctx.query, k);
    let side = m.sides[m.steps[k].side as int];
    assert(side.name@ == y);
    let c = cols_of(m, i)[g];
    assert(c == m.at[super::marked::condition_of(m.sides, m.steps, k) as int]);
    assert(side_right(m.was, m.lines, side));
    assert(is_line(ctx.query, c) && line_at(ctx.query, c) == *m.lines[side.condition as int]);
    lemma_side_defines(ctx.query, c, side.name@, *side.other);
    assert(defines(ctx.query, cols_of(m, i)[g], y));
}

/// The zero value that the lowering keeps of a placeholder is that of the type of its line.
#[verifier::spinoff_prover]
proof fn lemma_zero_of(
    m: Made,
    ctx: Ctx,
    i: int,
    v: Text,
    b: Bound,
    q: super::meaning::asked::Asked,
    world: opentide_semantics::meaning::World,
    s: Scope,
    y: Text,
    c: int,
    p: Map<Text, Bound>,
    of: Typing,
    found: super::Placeholder,
    zero: super::fields::Zero,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        zeros_plain(ctx),
        zeros_typed(ctx),
        0 <= i < m.was.inputs@.len(),
        in_match(ctx.query, y),
        defines(ctx.query, c, y),
        p == only(v, b),
        is_choice(ctx, p),
        typed_line(ctx, p, c, y),
        of == type_by(ctx, p, c),
        p.contains_key(path_of(ctx.query, c).of@),
        q == own_ask(ctx, v, b, cols_of(m, i), cols_of(m, i).len() as int),
        fits(m.l, super::Ctx::Below(i as usize), q, world, s),
        m.mid.placeholders.at(y) == Some(found),
        found.zero == Some(zero),
    ensures
        zero_is(zero, of),
{
    // The zero value is that of the type of a line, which is this one.
    super::named::lemma_at_there(m.mid.placeholders, y);
    let all = m.mid.placeholders.entries();
    let n = choose|n: int| 0 <= n < all.len() && (#[trigger] all[n]).1 == found && all[n].0@ == y;
    lemma_sides_fields(m.was, ctx.query, m.lines, m.at, m.used, m.sides);
    assert(zeros_known(m.mid, m.sides));
    assert(from_side(m.mid, m.sides, y, zero));
    let j = choose|j: int|
        0 <= j < m.sides.len() && (#[trigger] m.sides[j]).name@ == y && (
        m.sides[j].other.is matches Kind::Field(path) && super::variables::zero_typed(
            m.mid,
            path,
            zero,
        ));
    let side = m.sides[j];
    assert(side_right(m.was, m.lines, side));
    let e = m.at[side.condition as int];
    assert(is_line(ctx.query, e) && line_at(ctx.query, e) == *m.lines[side.condition as int]);
    lemma_side_defines(ctx.query, e, side.name@, *side.other);
    assert(defines(ctx.query, e, y));
    let path = path_of(ctx.query, e);
    lemma_defined(line_at(ctx.query, e));
    assert(side.other.is == Kind::Field(path)) by {
        lemma_side_field(line_at(ctx.query, e), side.name@, *side.other);
    }
    let p2 = only(path.of@, b);
    assert(typed_line(ctx, p2, e, y));
    assert(plain_path(path));
    lemma_type_free(ctx, p, p2, path);
    assert(type_by(ctx, p2, e) == of);
    assert(type_by(ctx, p, e) == of);
    assert(path_type(q, path) == type_by(ctx, p, e));
    assert(super::fits::input_of(m.was, path.of@) is Some);
    super::boxes::lemma_grows_on(m.mid, m.is, m.l);
    assert(m.mid.inputs == m.was.inputs);
    assert forall|h: int| 0 <= h < m.mid.inputs@.len() implies (#[trigger] m.l.inputs@[h]).var
        == m.mid.inputs@[h].var && m.l.inputs@[h].source == m.mid.inputs@[h].source by {
        assert(super::fits::input_grows(m.mid.inputs@[h], m.l.inputs@[h]));
    }
    super::fits::lemma_same_input(m.mid.inputs@, m.l.inputs@, path.of@, 0);
    lemma_input_named(m.mid, path.of@);
    lemma_input_named(m.l, path.of@);
    let at = super::fits::input_of(m.l, path.of@)->0;
    assert(super::fits::comes_from(
        m.l.inputs@[at].source,
        super::meaning::fields::seen(q, m.l.inputs@[at].var@).from,
    ));
    lemma_read_typed(m.l, q, path);
    assert(read_typing(m.mid, path) == read_typing(m.l, path));
    assert(read_below(m.mid, path) == below_root(path.steps@));
    let to = |step: opentide_yaral::reading::Step| super::meaning::fields::step_of(step);
    assert(names_only(below_root(path.steps@).map_values(to))) by {
        let under = below_root(path.steps@).map_values(to);
        let whole = super::meaning::fields::steps_of(path);
        assert forall|h: int| 0 <= h < under.len() implies (#[trigger] under[h]) is Name by {
            assert(under[h] == whole[h] || under[h] == whole[h + 1]);
        }
    }
    assert(zero_is(zero, of));
}

/// A filter of a zero value that is put names a placeholder of `match`, and is true on a row of
/// its input just where what the line of that placeholder gives of the event is none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zero_row(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    i: int,
    f: super::fed::Fed,
    keep: spec_fn(Text, Source) -> bool,
    g: int,
    t: Tuple,
    b: Bound,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        zeros_plain(ctx),
        zeros_typed(ctx),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
        rows_fit(m, ctx, i, f.reads),
        zeros_put(l, ctx.query, m.now, m.last),
        l.placeholders == m.mid.placeholders,
        l.profile == m.l.profile,
        keys_said(l, ctx.query),
        0 <= i < m.now.filters@.len(),
        m.now.filters@[i]@.len() <= g < m.last.filters@[i]@.len(),
        row_is(f.reads, t, b),
        source_told(ctx, keep, var_of(m, i), f.reads),
        input_right(ctx, var_of(m, i), f.reads),
    ensures
        true_when(
            f.reads.world,
            m.last.filters@[i]@[g],
            Scope { row: t.row, ..f.reads.at },
            zero_hold(m, ctx, i, var_of(m, i), g, b),
        ),
{
    broadcast use vstd::std_specs::vec::axiom_spec_len;

    let (cols, v) = (cols_of(m, i), var_of(m, i));
    let len = cols.len() as int;
    let r = f.reads;
    let said = m.last.filters@[i]@[g];
    let y = zero_name(said);
    assert(m.now.filters@.len() == m.now.filters.len());
    lemma_filter_names(l, ctx.query, m.now, m.last, i, g);
    let found = l.placeholders.at(y)->Some_0;
    let zero = found.zero->Some_0;
    assert(found.inputs@.contains(i as usize));
    // The column of the placeholder, and the row that has all the columns.
    lemma_zero_column(m, ctx, i, f, y, found);
    let c0 = choose|c: int| 0 <= c < len && #[trigger] defines(ctx.query, cols[c], y);
    assert(defines(ctx.query, cols[c0], y));
    assert(l.keys.has(y));
    assert(in_match(ctx.query, y));
    assert forall|k: int| 0 <= k < len implies defined(
        line_at(ctx.query, #[trigger] cols[k]),
    ) is Some by {
        lemma_col_named(m, ctx, i, f, k);
    }
    lemma_col_named(m, ctx, i, f, c0);
    let bare = choose|bare: Tuple| #[trigger]
        bare_row(r, bare, b) && t == (Tuple {
            row: over(bare.row, pairs_with(r.bound, (r.values)(b))),
            ..bare
        });
    assert(r.bound.len() == len);
    assert(pairs_with(r.bound, (r.values)(b)).take(len) =~= pairs_with(r.bound, (r.values)(b)));
    let q = own_ask(ctx, v, b, cols, len);
    let s = super::ordinary::row_at(r, bare, b, len);
    assert(fits(m.l, super::Ctx::Below(i as usize), q, r.world, s));
    assert(s == Scope { row: t.row, ..r.at });
    // What the column holds.
    let held = own_held(ctx, v, b, cols, len);
    lemma_own_held(ctx, v, b, cols, len);
    assert(defined(line_at(ctx.query, cols[c0]))->Some_0.0 == y);
    assert(held.values.contains_key(y));
    let k = choose|k: int|
        0 <= k < len && defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0 == y
            && held.values[y] == own_value(ctx, v, b, cols[k]) && held.typed.contains_key(y)
            && held.typed[y] == type_by(ctx, only(v, b), cols[k]);
    let c = cols[k];
    lemma_col_named(m, ctx, i, f, k);
    assert(defines(ctx.query, c, y));
    let p = only(v, b);
    assert(typed_line(ctx, p, c, y));
    let of = type_by(ctx, p, c);
    assert(p.contains_key(path_of(ctx.query, c).of@));
    lemma_row_choice(ctx, keep, v, r, t, b);
    assert(is_choice(ctx, p));
    lemma_given_own(ctx, p, v, c);
    let value = own_value(ctx, v, b, c);
    assert(is_typed(value, of));
    lemma_zero_of(m, ctx, i, v, b, q, r.world, s, y, c, p, of, found, zero);
    // The column of the row.
    let name = "$ph."@ + y;
    assert(super::fits::placeholder_column(m.l, y, super::Ctx::Below(i as usize))) by {
        assert(!m.was.outcomes.has(y));
        assert(m.l.outcomes == m.mid.outcomes);
    }
    let term = super::fits::read_term(m.l, i, name, super::Ctx::Below(i as usize));
    assert(super::fits::placeholder_input(found, super::Ctx::Below(i as usize)) == i);
    assert(gives(r.world, term, s, held.values[y]));
    let there = one(column(Value::Map(s.row), name));
    crate::told::lemma_plain_gives(r.world, term, s, there);
    assert(there == held.values[y]) by {
        reveal(gives);
        assert(alike(s, s));
    }
    // The filter.
    super::zero::lemma_filter_is_zeros(l, ctx.query, m.now, m.last, i, g);
    let (other, filter) = choose|other: Text, filter: (Vec<usize>, Predicate)|
        #![trigger super::plans::is_zero_filter(l, other, filter)]
        l.keys.has(other) && super::plans::is_zero_filter(l, other, filter) && filter.0@.contains(
            i as usize,
        ) && said.formal() == filter.1.formal();
    lemma_zero_named(l, other, filter, said);
    assert(zero is Text || zero is Int || zero is Real || zero is Bool || zero is Enum
        || zero is EnumOpen);
    lemma_put_zero_true(l, y, of, filter, said, r.world, s, value);
}

/// So the filters of the zero values of `match` say what they should, where each filter behind
/// those of its lines holds as [`zero_hold`] says.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_zeros_right(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    joined: Lowering,
    keep: spec_fn(Text, Source) -> bool,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<super::fed::Fed>,
    zeros: spec_fn(int, int) -> Text,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        keeps_case(ctx),
        joins_all(m, ctx, joined, chain, vars, feds),
        inputs_right(m, ctx, keep, chain, vars, feds),
        vars.to_set() == variables(ctx.query).to_set(),
        forall|a: int|
            0 <= a < chain.len() ==> super::fits::comes_from(
                m.was.inputs@[chain[a].0 as int].source,
                source_of(ctx, #[trigger] vars[a]),
            ),
        forall|a: int, g: int, b: Bound|
            0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g ==> #[trigger] (
            feds[a].hold)(g, b) == zero_hold(m, ctx, chain[a].0 as int, vars[a], g, b),
        forall|a: int, g: int| #[trigger]
            zeros(a, g) == zero_name(m.last.filters@[chain[a].0 as int]@[g]),
        zeros_put(l, ctx.query, m.now, m.last),
        keys_said(l, ctx.query),
        l.placeholders == m.mid.placeholders,
        l.profile == m.l.profile,
        match_by(ctx.query).len() > 0 ==> !l.search && zeros_plain(ctx) && zeros_typed(ctx),
    ensures
        zeros_right(m, ctx, chain, vars, feds, zeros),
{
    broadcast use vstd::std_specs::vec::axiom_spec_len;

    lemma_same_sizes(m);
    lemma_sorted_sizes(m);
    assert(m.now.filters@.len() == m.now.filters.len());
    assert(m.was.inputs@.len() == m.was.inputs.len());
    assert forall|a: int, g: int|
        #![trigger zeros(a, g)]
        0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g
            < feds[a].tests.len() implies asks_zero(ctx, zeros(a, g)) && assigns(
        ctx.query,
        zeros(a, g),
    ) && zero_told(ctx, vars[a], feds[a], g, zeros(a, g)) by {
        let i = chain[a].0 as int;
        assert(chain[a].0 < m.was.inputs@.len() && vars[a] == var_of(m, i) && fed_of(
            m,
            ctx,
            i,
            feds[a],
        ));
        assert(source_right(ctx, keep, vars[a], feds[a].reads, feds[a].base));
        lemma_filter_told(m, ctx, l, i, feds[a], keep, g);
        assert(zeros(a, g) == zero_name(m.last.filters@[i]@[g]));
        let y = zeros(a, g);
        assert forall|t: Tuple, b: Bound| #[trigger] row_is(feds[a].reads, t, b) implies true_when(
            feds[a].reads.world,
            feds[a].tests[g],
            Scope { row: t.row, ..feds[a].reads.at },
            (feds[a].hold)(g, b),
        ) by {
            lemma_zero_row(m, ctx, l, i, feds[a], keep, g, t, b);
        }
        assert forall|p: Picks| #[trigger]
            all_given(ctx, p) && p.contains_key(vars[a]) && is_choice(ctx, p) && one_value(
                ctx,
                p,
                y,
            ) implies (feds[a].hold)(g, p[vars[a]]) == !zero_held(member_of(ctx, p).held, y) by {
            lemma_filter_meant(m, ctx, l, i, feds[a], g, p);
        }
    }
    assert forall|y: Text| #[trigger] asks_zero(ctx, y) && assigns(ctx.query, y) implies exists|
        a: int,
        g: int,
    |
        0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g < feds[a].tests.len()
            && #[trigger] zeros(a, g) == y by {
        assert forall|i: int| 0 <= i < m.was.inputs@.len() implies super::fits::comes_from(
            (#[trigger] m.was.inputs@[i]).source,
            source_of(ctx, var_of(m, i)),
        ) && variables(ctx.query).contains(var_of(m, i)) by {
            assert(is_joined(chain, i as usize));
            let a = choose|a: int| 0 <= a < chain.len() && (#[trigger] chain[a]).0 == i as usize;
            assert(vars[a] == var_of(m, i));
            assert(vars.to_set().contains(vars[a]));
        }
        assert(sources_meant(m, ctx));
        let (k, g) = lemma_asked_filtered(m, ctx, l, y);
        assert(is_joined(chain, k as usize));
        let a = choose|a: int| 0 <= a < chain.len() && (#[trigger] chain[a]).0 == k as usize;
        assert(fed_of(m, ctx, chain[a].0 as int, feds[a]));
        assert(zeros(a, g) == y);
    }
}

/// A filter of a zero value that is put is of a placeholder that `match` asks one of.
#[verifier::spinoff_prover]
proof fn lemma_filter_told(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    i: int,
    f: super::fed::Fed,
    keep: spec_fn(Text, Source) -> bool,
    g: int,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
        m.now.filters@.len() == m.was.inputs@.len(),
        m.now.filters@[i]@.len() <= g < m.last.filters@[i]@.len(),
        zeros_put(l, ctx.query, m.now, m.last),
        keys_said(l, ctx.query),
        l.placeholders == m.mid.placeholders,
        match_by(ctx.query).len() > 0 ==> zeros_plain(ctx),
    ensures
        asks_zero(ctx, zero_name(m.last.filters@[i]@[g])),
        assigns(ctx.query, zero_name(m.last.filters@[i]@[g])),
        match_by(ctx.query).len() > 0,
{
    broadcast use vstd::std_specs::vec::axiom_spec_len;

    let query = ctx.query;
    assert(m.now.filters@.len() == m.now.filters.len());
    lemma_filter_names(l, query, m.now, m.last, i, g);
    let y = zero_name(m.last.filters@[i]@[g]);
    let found = l.placeholders.at(y)->Some_0;
    lemma_zero_column(m, ctx, i, f, y, found);
    let c = choose|c: int|
        0 <= c < cols_of(m, i).len() && #[trigger] defines(query, cols_of(m, i)[c], y);
    assert(!names_field(query, y));
    assert(in_match(query, y));
    assert(!zeros_kept(query));
    lemma_no_function(query, y);
}

/// And holds for a choice of events where what the placeholder holds there is no zero value.
#[verifier::spinoff_prover]
proof fn lemma_filter_meant(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    i: int,
    f: super::fed::Fed,
    g: int,
    p: Picks,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        keeps_case(ctx),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
        m.now.filters@.len() == m.was.inputs@.len(),
        m.now.filters@[i]@.len() <= g < m.last.filters@[i]@.len(),
        zeros_put(l, ctx.query, m.now, m.last),
        keys_said(l, ctx.query),
        l.placeholders == m.mid.placeholders,
        match_by(ctx.query).len() > 0 ==> zeros_plain(ctx) && zeros_typed(ctx),
        all_given(ctx, p),
        p.contains_key(var_of(m, i)),
        is_choice(ctx, p),
        one_value(ctx, p, zero_name(m.last.filters@[i]@[g])),
    ensures
        zero_hold(m, ctx, i, var_of(m, i), g, p[var_of(m, i)]) == !zero_held(
            member_of(ctx, p).held,
            zero_name(m.last.filters@[i]@[g]),
        ),
{
    broadcast use vstd::std_specs::vec::axiom_spec_len;

    let (cols, v) = (cols_of(m, i), var_of(m, i));
    let query = ctx.query;
    let y = zero_name(m.last.filters@[i]@[g]);
    assert(m.now.filters@.len() == m.now.filters.len());
    lemma_filter_names(l, query, m.now, m.last, i, g);
    let found = l.placeholders.at(y)->Some_0;
    lemma_zero_column(m, ctx, i, f, y, found);
    let c0 = choose|c: int| 0 <= c < cols.len() && #[trigger] defines(query, cols[c], y);
    assert(!names_field(query, y));
    assert(in_match(query, y));
    assert forall|k: int| 0 <= k < cols.len() implies defined(
        line_at(query, #[trigger] cols[k]),
    ) is Some && is_line(query, cols[k]) && path_of(query, cols[k]).of@ == v by {
        lemma_col_named(m, ctx, i, f, k);
        let wrote = m.by.bound[i];
        assert(super::sorting::just_those(
            wrote,
            m.steps.len() as int,
            super::marked::column_on(m.steps, i),
        ));
        assert(super::marked::column_on(m.steps, i)(wrote[k]));
        lemma_step_line(m, query, wrote[k]);
    }
    lemma_zero_meant(ctx, p, v, y, cols, c0);
}

/// The type of a path does not depend on the choice of events.
proof fn lemma_type_free(ctx: Ctx, p: Picks, q: Picks, path: opentide_yaral::reading::Path)
    ensures
        path_type(bare_ask(ctx, p), path) == path_type(bare_ask(ctx, q), path),
{
    lemma_from_free(ctx, variables(ctx.query), p, q, path.of@);
}

/// Nor does the source of a variable.
proof fn lemma_from_free(ctx: Ctx, vars: Seq<Text>, p: Picks, q: Picks, v: Text)
    ensures
        events_of(ctx, vars, p).contains_key(v) == events_of(ctx, vars, q).contains_key(v),
        events_of(ctx, vars, p).contains_key(v) ==> events_of(ctx, vars, p)[v].from == events_of(
            ctx,
            vars,
            q,
        )[v].from,
    decreases vars.len(),
{
    if vars.len() > 0 {
        lemma_from_free(ctx, vars.drop_last(), p, q, v);
    }
}

/// The event and copy of a row of an input is a choice for its variable.
pub(super) proof fn lemma_row_choice(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    v: Text,
    r: Reads,
    t: Tuple,
    b: Bound,
)
    requires
        source_told(ctx, keep, v, r),
        input_right(ctx, v, r),
        row_is(r, t, b),
    ensures
        is_choice(ctx, only(v, b)),
{
    let bare = choose|bare: Tuple| #[trigger]
        bare_row(r, bare, b) && t == (Tuple {
            row: over(bare.row, pairs_with(r.bound, (r.values)(b))),
            ..bare
        });
    let read = unnested(ctx.query, v);
    let e = r.events[b.row as int];
    let l = layout_of(r.input);
    assert(made_for(r, bare, e, b.copy));
    let i = choose|i: int|
        0 <= i < made_of(r, e).len() && i < copies_by(l, e.row).len() && #[trigger] made_of(r, e)[i]
            == bare && copies_by(l, e.row)[i] == b.copy;
    assert(l.of == message_at(r.input.source) && laid(l) && made_as(r.input.depths@, l));
    lemma_input_meant(r.input, r.came, read, e.row);
    assert(copies_by(l, e.row).contains(b.copy));
    copies_by(l, e.row).to_multiset_ensures();
    copies_of(r.came, e.row, read).to_multiset_ensures();
    assert(copies_by(l, e.row).to_multiset().count(b.copy) > 0);
    assert(copies_of(r.came, e.row, read).to_multiset().count(b.copy) > 0);
    assert(copies_of(r.came, e.row, read).contains(b.copy));
    lemma_options(ctx, v, r.events, keep);
    let each = Seq::new(
        r.events.len(),
        |k: int|
            copies_of(r.came, r.events[k].row, read).map_values(
                |c: Copy| Bound { row: k as nat, copy: c },
            ),
    );
    assert(all_bounds(r.came, r.events, read) =~= each.flatten());
    let n = b.row as int;
    let h = choose|h: int|
        0 <= h < copies_of(r.came, e.row, read).len() && copies_of(r.came, e.row, read)[h]
            == b.copy;
    assert(each[n][h] == b);
    assert(each[n].contains(b));
    lemma_in_flat(each, b);
    assert(options_of(ctx, keep)(v).contains(b));
    lemma_options_wider(ctx, v, keep, b);
    assert forall|x: Text| #[trigger] only(v, b).dom().contains(x) implies options_of(
        ctx,
        any_row(),
    )(x).contains(only(v, b)[x]) by {
        assert(x == v);
    }
}

/// What a side of a line that assigns has for its other part is the field.
proof fn lemma_side_field(line: Part, name: Text, other: Part)
    requires
        defined(line) is Some,
        says_side(line, name, other),
    ensures
        other.is == Kind::Field(defined(line)->Some_0.1),
{
    lemma_defined(line);
}

/// The type that the schema gives what the lowering reads of a path is the meaning's, where its
/// input is read from what the meaning reads the variable from.
proof fn lemma_read_typed(
    l: Lowering,
    q: super::meaning::asked::Asked,
    path: opentide_yaral::reading::Path,
)
    requires
        super::fits::input_of(l, path.of@) matches Some(i) && super::fits::comes_from(
            l.inputs@[i].source,
            super::meaning::fields::seen(q, path.of@).from,
        ),
        !(path_type(q, path) is Unknown),
        without_graph(true, below_root(path.steps@)) == below_root(path.steps@),
    ensures
        read_typing(l, path) == path_type(q, path),
{
    let to = |step: opentide_yaral::reading::Step| super::meaning::fields::step_of(step);
    assert(path.steps@.map_values(to) =~= super::meaning::fields::steps_of(path));
    assert(below_root(path.steps@).map_values(to) =~= super::meaning::fields::rootless(
        super::meaning::fields::steps_of(path),
    ));
}

} // verus!
