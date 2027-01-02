//! When a choice of events meets the lines of `events`, where every variable has to be there.
//!
//! What is proved, in two steps. The first is of the meaning alone ([`lemma_lines_hold`]): where
//! each line assigns a placeholder from one field (`$e1.principal.ip = $ip`) or is a test
//! ([`plain_lines`]), all lines hold of some events exactly where every test holds and the fields
//! that one placeholder is assigned from are one key, whatever the order of the lines. The
//! second ([`lemma_stood`]) turns this into what the joins ask (`linked::agreed` and the filters
//! of each input): `members::stands` is no premise any more where the lines were handed on
//! ([`handed`]): each filter, key and condition of the joins, and each placeholder that an input
//! has, is of a line and says what it does, and no line is left out. A line that names a
//! placeholder is asked for only where that is one value (`says_line`). [`lemma_linked_lines`] and
//! [`lemma_window_lines`] are the theorems of `linked` and `by_window` with that.
//!
//! That no test is left out follows from how `Lowering::sort_lines` sorts the lines
//! ([`lemma_sorted_lines`]), and `definitions` used just the lines that assign a placeholder
//! ([`lemma_events_sorted`]).
//!
//! Of [`handed`], that no line is left out ([`has_lines`]) is proved of the lowering in
//! `yaral::handing`, but for the zero values; and so is what [`says_lines`] says of the
//! placeholders, where each column holds what its line gives of one event. For a query whose lines
//! each assign a placeholder from a field or compare one field with a literal, all of it is
//! (`yaral::ordinary`). Not proved: the rest of [`says_lines`] for other lines, that a filter, a
//! key and a condition are worth what their lines say of the events. Left out: a line that is an
//! `and` (`$e1.a = "x" and $e1.b = "y"`; the same on two
//! lines is in); a placeholder that is assigned from a function, a data table's column, another
//! placeholder, or a field without a variable; a search whose setting ignores case; a field that
//! has no value; entities, which their intervals hold (`times_fit`); one event for two variables
//! where the environment forbids it (`apart`); and the window of a pivot.
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, key, one, value_at};
use opentide_semantics::words::Case;
use opentide_yaral::reading::{Kind, Part, Path, Query, Says, Sign, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::by_window::{all_panes, all_start, lemma_window_rows, one_pane, paned_right};
use super::carried::above;
use super::chosen::{all_picks, lemma_picks_named, narrowed};
use super::fed::{Fed, fed_right, feeds, held_by, own_hold, own_of_feds};
use super::fits::input_of;
use super::given::{gives_field, says_side};
use super::joins::{joined_as, pivot_of};
use super::linked::{
    Chained, Said, agree, agreed, all_told, at_places, given_to, input_at, lemma_linked_rows,
};
use super::matched::matched;
use super::meaning::asked::{Asked, Typing, untyped};
use super::meaning::fields::{field_value, path_type};
use super::meaning::functions::letter_case;
use super::meaning::holds;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::{Source, is_zero};
use super::meaning::stages::events::{
    Bound, Ctx, Held, Picks, apart, asked_at, asked_of, bind_lines, bind_rounds, bind_ways,
    bindings, joined, known, lines_hold, none_held, present, source_of, times_fit,
};
use super::meaning::stages::groups::{Span, filters_zero, keeps, passes_zero, spans_of};
use super::meaning::stages::reads::{match_by, named, sides, uses, variables};
use super::members::{each_holds, lemma_key_equal, member_of, options_of, row_of_member, stands};
use super::paired::{Link, spine, vars_of};
use super::parts::pointed;
use super::query::{Events, Window, all_conjuncts, are_sorted, sorted_from};
use super::sorting::{Place, Sorting, among, filters_on, is_sorted, sorts};
use super::sourced::sources_plain;
use super::spans::Lie;
use super::windowed::starts_some;
use crate::made::says_plan;
use crate::told::rows::within;
use crate::told::second;

verus! {

// ---- The lines
/// Whether a path is a field of an event variable that the vendor's lists have.
pub(super) open spec fn of_event(path: Path) -> bool {
    path.known && path.of@.len() > 0
}

/// The placeholder that a line assigns from one field, and the field.
pub(super) open spec fn defined(part: Part) -> Option<(Text, Path)> {
    match part.is {
        Kind::Compare(a, sign, b, nocase) => if sign is Eq && !nocase {
            match (a.is, b.is) {
                (Kind::Variable(x), Kind::Field(path)) if of_event(path) => Some((x@, path)),
                (Kind::Field(path), Kind::Variable(x)) if of_event(path) => Some((x@, path)),
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a line of `events` is an expression.
pub(super) open spec fn is_line(query: Query, i: int) -> bool {
    0 <= i < query.events@.len() && query.events@[i].says is Part
}

/// The expression.
pub(super) open spec fn line_at(query: Query, i: int) -> Part {
    match query.events@[i].says {
        Says::Part(part) => part,
        _ => arbitrary(),
    }
}

/// Whether a line assigns a placeholder from one field.
pub(super) open spec fn defines(query: Query, i: int, x: Text) -> bool {
    is_line(query, i) && (defined(line_at(query, i)) matches Some(d) && d.0 == x)
}

/// Whether a line is a test, which assigns nothing.
pub(super) open spec fn is_test(query: Query, i: int) -> bool {
    is_line(query, i) && defined(line_at(query, i)) is None
}

/// Whether each line assigns a placeholder from one field, or assigns nothing and names only
/// placeholders that such a line assigns. A line that is an `and` is neither: the lowering makes
/// one test of each side of it (`expr::conjuncts_of`), and [`handed`] asks one of each line.
pub(super) open spec fn plain_lines(query: Query) -> bool {
    forall|i: int| #[trigger]
        is_test(query, i) ==> {
            &&& !(line_at(query, i).is is And)
            &&& sides(line_at(query, i)).len() == 0
            &&& forall|k: int|
                0 <= k < named(line_at(query, i)).len() ==> assigns(
                    query,
                    #[trigger] named(line_at(query, i))[k],
                )
        }
}

/// Whether some line assigns a placeholder.
pub(super) open spec fn assigns(query: Query, x: Text) -> bool {
    exists|j: int| #[trigger] defines(query, j, x)
}

/// What some events are asked with before any placeholder is assigned.
pub(super) open spec fn bare_ask(ctx: Ctx, p: Picks) -> Asked {
    asked_at(ctx, p, Map::empty(), none_held())
}

/// The value of the field that a line assigns.
pub(super) open spec fn given_by(ctx: Ctx, p: Picks, i: int) -> Value {
    field_value(bare_ask(ctx, p), defined(line_at(ctx.query, i))->Some_0.1)
}

/// Its type.
pub(super) open spec fn type_by(ctx: Ctx, p: Picks, i: int) -> Typing {
    path_type(bare_ask(ctx, p), defined(line_at(ctx.query, i))->Some_0.1)
}

/// Whether a text is compared as it is written: no search whose setting ignores case.
pub(super) open spec fn keeps_case(ctx: Ctx) -> bool {
    !(ctx.base.search && second(ctx.base.env, "yaral:search_case"@))
}

/// Whether the events have a variable of each line, and each field that is assigned a value.
pub(super) open spec fn all_given(ctx: Ctx, p: Picks) -> bool {
    &&& forall|i: int| #[trigger]
        is_line(ctx.query, i) ==> present(p, uses(line_at(ctx.query, i), false))
    &&& forall|i: int, x: Text| #[trigger]
        defines(ctx.query, i, x) ==> !(one(given_by(ctx, p, i)) is Missing)
}

/// Whether the fields that a placeholder is assigned from are one key.
pub(super) open spec fn one_value(ctx: Ctx, p: Picks, x: Text) -> bool {
    forall|i: int, j: int| #[trigger]
        defines(ctx.query, i, x) && #[trigger] defines(ctx.query, j, x) ==> agree(
            given_by(ctx, p, i),
            given_by(ctx, p, j),
        )
}

/// What a line that assigns is, as the meaning reads it.
pub(super) proof fn lemma_defined(part: Part)
    requires
        defined(part) is Some,
    ensures
        sides(part).len() == 1,
        sides(part)[0].0 == defined(part)->Some_0.0,
        sides(part)[0].1.is == Kind::Field(defined(part)->Some_0.1),
        named(sides(part)[0].1).len() == 0,
        uses(sides(part)[0].1, false).len() == 1,
        uses(sides(part)[0].1, false)[0].var == defined(part)->Some_0.1.of@,
        exists|k: int|
            0 <= k < uses(part, false).len() && (#[trigger] uses(part, false)[k]).var == defined(
                part,
            )->Some_0.1.of@,
        named(part) =~= seq![defined(part)->Some_0.0],
{
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(sign == Sign::Eq);
        assert(uses(part, false) == uses(*a, false) + uses(*b, false));
        assert(named(part) == named(*a) + named(*b));
        match (a.is, b.is) {
            (Kind::Variable(x), Kind::Field(path)) => {
                assert(sides(part) =~= seq![(x@, *b)]);
                assert(uses(*a, false) =~= Seq::empty());
                assert(uses(*b, false).len() == 1);
                assert(uses(part, false)[0].var == path.of@);
            },
            (Kind::Field(path), Kind::Variable(x)) => {
                assert(sides(part) =~= seq![(x@, *a)]);
                assert(uses(*a, false).len() == 1);
                assert(uses(part, false)[0].var == path.of@);
            },
            _ => {},
        }
    }
}

/// A field has its value and its type whatever the placeholders hold.
pub(super) proof fn lemma_aside(ctx: Ctx, p: Picks, h: Held, path: Path)
    ensures
        field_value(asked_at(ctx, p, Map::empty(), h), path) == field_value(bare_ask(ctx, p), path),
        path_type(asked_at(ctx, p, Map::empty(), h), path) == path_type(bare_ask(ctx, p), path),
{
    let (q, r) = (bare_ask(ctx, p), asked_at(ctx, p, Map::empty(), h));
    assert(r.of == q.of && r.env == q.env && r.said == q.said);
}

// ---- What the placeholders hold
/// Whether a placeholder holds what a line assigns it.
pub(super) open spec fn holds_of(ctx: Ctx, p: Picks, h: Held, x: Text, i: int) -> bool {
    &&& defines(ctx.query, i, x)
    &&& h.by.contains(i)
    &&& h.values.contains_key(x) && h.values[x] == given_by(ctx, p, i)
    &&& h.typed.contains_key(x) && h.typed[x] == type_by(ctx, p, i)
}

/// Whether the placeholders of the first `n` lines, and no other, hold what one of them assigns.
spec fn bound_upto(ctx: Ctx, p: Picks, h: Held, n: int) -> bool {
    &&& forall|x: Text| #[trigger]
        h.values.contains_key(x) ==> exists|i: int|
            0 <= i < n && #[trigger] holds_of(ctx, p, h, x, i)
    &&& forall|i: int, x: Text|
        0 <= i < n && #[trigger] defines(ctx.query, i, x) ==> h.values.contains_key(x)
    &&& forall|i: int| #[trigger]
        h.by.contains(i) ==> 0 <= i < n && exists|x: Text| #[trigger] holds_of(ctx, p, h, x, i)
}

/// One line more.
#[verifier::spinoff_prover]
proof fn lemma_bind_step(ctx: Ctx, p: Picks, h: Held, n: int) -> (then: Held)
    requires
        bound_upto(ctx, p, h, n),
        all_given(ctx, p),
        plain_lines(ctx.query),
        0 <= n < ctx.query.events@.len(),
    ensures
        bound_upto(ctx, p, then, n + 1),
        then == match ctx.query.events@[n].says {
            Says::Part(part) => bind_ways(ctx, p, Map::empty(), h, n, sides(part)),
            _ => h,
        },
{
    if !is_line(ctx.query, n) {
        assert(bound_upto(ctx, p, h, n + 1)) by {
            assert forall|i: int, x: Text|
                0 <= i < n + 1 && #[trigger] defines(ctx.query, i, x) implies h.values.contains_key(
                x,
            ) by {}
        }
        return h;
    }
    let part = line_at(ctx.query, n);
    let ways = sides(part);
    let then = bind_ways(ctx, p, Map::empty(), h, n, ways);
    reveal_with_fuel(bind_ways, 3);
    if defined(part) is None {
        assert(is_test(ctx.query, n));
        assert(then == h);
        assert forall|i: int, x: Text|
            0 <= i < n + 1 && #[trigger] defines(ctx.query, i, x) implies h.values.contains_key(
            x,
        ) by {}
        return h;
    }
    lemma_defined(part);
    let (x, path) = defined(part)->0;
    assert(defines(ctx.query, n, x));
    let other = ways[0].1;
    if h.values.contains_key(x) {
        assert(ways.skip(1).len() == 0);
        assert(then == h);
        assert forall|i: int, y: Text|
            0 <= i < n + 1 && #[trigger] defines(ctx.query, i, y) implies h.values.contains_key(
            y,
        ) by {
            if i == n {
                assert(y == x);
            }
        }
    } else {
        assert(!h.by.contains(n));
        assert(present(p, uses(part, false)));
        let k = choose|k: int|
            0 <= k < uses(part, false).len() && (#[trigger] uses(part, false)[k]).var == path.of@;
        assert(p.contains_key(path.of@));
        assert(super::meaning::stages::events::ready(p, h, other));
        lemma_aside(ctx, p, h, path);
        let q = asked_at(ctx, p, Map::empty(), h);
        assert(super::meaning::value(q, other, 0) == field_value(q, path)) by {
            lemma_field_worth(q, other, path, 0);
        }
        assert(holds_of(ctx, p, then, x, n));
        assert forall|y: Text| #[trigger] then.values.contains_key(y) implies exists|i: int|
            0 <= i < n + 1 && #[trigger] holds_of(ctx, p, then, y, i) by {
            if y != x {
                assert(h.values.contains_key(y));
                let i = choose|i: int| 0 <= i < n && #[trigger] holds_of(ctx, p, h, y, i);
                assert(holds_of(ctx, p, then, y, i));
            }
        }
        assert forall|i: int, y: Text|
            0 <= i < n + 1 && #[trigger] defines(ctx.query, i, y) implies then.values.contains_key(
            y,
        ) by {
            if i == n {
                assert(y == x);
            }
        }
        assert forall|i: int| #[trigger] then.by.contains(i) implies 0 <= i < n + 1 && exists|
            y: Text,
        | #[trigger]
            holds_of(ctx, p, then, y, i) by {
            if i != n {
                assert(h.by.contains(i));
                let y = choose|y: Text| #[trigger] holds_of(ctx, p, h, y, i);
                assert(y != x);
                assert(holds_of(ctx, p, then, y, i));
            }
        }
    }
    then
}

/// A part that is a field is worth the field's value.
pub(super) proof fn lemma_field_worth(q: Asked, part: Part, path: Path, depth: nat)
    requires
        part.is == Kind::Field(path),
        of_event(path),
        depth < super::meaning::depth_limit(),
        q.fields == Map::<_, Value>::empty(),
        !q.grouped,
        q.totals == Map::<_, Value>::empty(),
    ensures
        super::meaning::value(q, part, depth) == field_value(q, path),
{
}

/// The lines below `n` once.
proof fn lemma_bind_once(ctx: Ctx, p: Picks, n: nat)
    requires
        all_given(ctx, p),
        plain_lines(ctx.query),
        n <= ctx.query.events@.len(),
    ensures
        bound_upto(ctx, p, bind_lines(ctx, p, Map::empty(), none_held(), n), n as int),
    decreases n,
{
    if n > 0 {
        lemma_bind_once(ctx, p, (n - 1) as nat);
        let h = bind_lines(ctx, p, Map::empty(), none_held(), (n - 1) as nat);
        let then = lemma_bind_step(ctx, p, h, n - 1);
    }
}

/// The lines once more change nothing.
proof fn lemma_bind_again(ctx: Ctx, p: Picks, h: Held, n: nat)
    requires
        bound_upto(ctx, p, h, ctx.query.events@.len() as int),
        plain_lines(ctx.query),
        n <= ctx.query.events@.len(),
    ensures
        bind_lines(ctx, p, Map::empty(), h, n) == h,
    decreases n,
{
    if n > 0 {
        lemma_bind_again(ctx, p, h, (n - 1) as nat);
        let i = n - 1;
        if is_line(ctx.query, i) {
            let part = line_at(ctx.query, i);
            reveal_with_fuel(bind_ways, 3);
            if defined(part) is Some {
                lemma_defined(part);
                assert(defines(ctx.query, i, defined(part)->Some_0.0));
                assert(sides(part).skip(1).len() == 0);
            } else {
                assert(is_test(ctx.query, i));
            }
        }
    }
}

/// What the placeholders hold for some events: each that a line assigns has the value that one
/// of its lines gives.
proof fn lemma_bindings(ctx: Ctx, p: Picks, rounds: nat)
    requires
        all_given(ctx, p),
        plain_lines(ctx.query),
        1 <= rounds,
    ensures
        bound_upto(
            ctx,
            p,
            bind_rounds(ctx, p, Map::empty(), rounds),
            ctx.query.events@.len() as int,
        ),
    decreases rounds,
{
    let n = ctx.query.events@.len();
    if rounds == 1 {
        assert(bind_rounds(ctx, p, Map::empty(), 0) == none_held());
        lemma_bind_once(ctx, p, n);
    } else {
        lemma_bindings(ctx, p, (rounds - 1) as nat);
        lemma_bind_again(ctx, p, bind_rounds(ctx, p, Map::empty(), (rounds - 1) as nat), n);
    }
}

/// A line that assigns holds, as a test, exactly where the field is one key with what the
/// placeholder holds.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_again(ctx: Ctx, p: Picks, h: Held, i: int, x: Text)
    requires
        defines(ctx.query, i, x),
        keeps_case(ctx),
        h.values.contains_key(x),
        !(one(h.values[x]) is Missing),
    ensures
        holds(asked_at(ctx, p, Map::empty(), h), line_at(ctx.query, i), 0) == agree(
            h.values[x],
            given_by(ctx, p, i),
        ),
{
    use super::meaning::{
        atom,
        case_of_sides,
        eaches_of,
        grouped_side,
        held,
        leaf,
        same,
        tested,
        typing,
        value_in,
    };
    use opentide_semantics::keys::as_keys;

    let q = asked_at(ctx, p, Map::empty(), h);
    let part = line_at(ctx.query, i);
    let path = defined(part)->Some_0.1;
    lemma_aside(ctx, p, h, path);
    let (v, u) = (h.values[x], given_by(ctx, p, i));
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(sign == Sign::Eq);
        assert(eaches_of(part) =~= Seq::empty());
        assert(grouped_side(q, *a) is None && grouped_side(q, *b) is None);
        let enums = typing(q, *a) is Enum && typing(q, *b) is Enum;
        assert(letter_case(q, false) == Case::Exact);
        assert(case_of_sides(q, false, typing(q, *a), typing(q, *b)) == Case::Exact);
        lemma_key_equal(enums, v, u);
        lemma_key_equal(enums, u, v);
        assert(as_keys(seq![v])[0] == key(v) && as_keys(seq![u])[0] == key(u));
        if key(v) == key(u) {
            assert(as_keys(seq![v]) =~= as_keys(seq![u]));
        }
        assert(as_keys(seq![v]) == as_keys(seq![u]) ==> key(v) == key(u));
        assert(tested(q, part, 0) == atom(q, part, 0, None));
        assert(holds(q, part, 0) == tested(q, part, 0));
        if a.is is Field {
            lemma_field_worth(q, *a, path, 1);
            assert(value_in(q, *a, 1, None) == u);
            assert(leaf(q, *b, 1, None) == held(q, x));
            assert(value_in(q, *b, 1, None) == v);
            assert(atom(q, part, 0, None) == same(enums, u, v, Case::Exact));
        } else {
            lemma_field_worth(q, *b, path, 1);
            assert(value_in(q, *b, 1, None) == u);
            assert(leaf(q, *a, 1, None) == held(q, x));
            assert(value_in(q, *a, 1, None) == v);
            assert(atom(q, part, 0, None) == same(enums, v, u, Case::Exact));
        }
    }
}

/// All lines hold of some events exactly where each test does and the fields that a placeholder
/// is assigned from are one key.
pub(super) proof fn lemma_lines_hold(ctx: Ctx, p: Picks)
    requires
        plain_lines(ctx.query),
        all_given(ctx, p),
        keeps_case(ctx),
    ensures
        lines_hold(ctx, member_of(ctx, p)) <==> {
            &&& forall|i: int| #[trigger]
                is_test(ctx.query, i) ==> holds(
                    asked_of(ctx, member_of(ctx, p)),
                    line_at(ctx.query, i),
                    0,
                )
            &&& forall|x: Text| #[trigger] one_value(ctx, p, x)
        },
        forall|x: Text| #[trigger]
            member_of(ctx, p).held.values.contains_key(x) ==> exists|i: int| #[trigger]
                holds_of(ctx, p, member_of(ctx, p).held, x, i),
        forall|i: int, x: Text| #[trigger]
            defines(ctx.query, i, x) ==> member_of(ctx, p).held.values.contains_key(x),
{
    let m = member_of(ctx, p);
    let n = ctx.query.events@.len();
    let h = m.held;
    if n == 0 {
        assert(forall|x: Text| #[trigger] one_value(ctx, p, x));
        return;
    }
    lemma_bindings(ctx, p, n);
    assert(asked_of(ctx, m) == asked_at(ctx, p, Map::empty(), h));
    assert forall|i: int, x: Text| #[trigger]
        defines(ctx.query, i, x) implies h.values.contains_key(x) && known(
        h,
        named(line_at(ctx.query, i)),
    ) && present(p, uses(line_at(ctx.query, i), false)) && holds(
        asked_of(ctx, m),
        line_at(ctx.query, i),
        0,
    ) == agree(h.values[x], given_by(ctx, p, i)) by {
        lemma_defined(line_at(ctx.query, i));
        assert(is_line(ctx.query, i));
        let j = choose|j: int| 0 <= j < n && #[trigger] holds_of(ctx, p, h, x, j);
        lemma_again(ctx, p, h, i, x);
    }
    assert forall|i: int| #[trigger] is_test(ctx.query, i) implies known(
        h,
        named(line_at(ctx.query, i)),
    ) && present(p, uses(line_at(ctx.query, i), false)) && !h.by.contains(i) by {
        assert(is_line(ctx.query, i));
        let names = named(line_at(ctx.query, i));
        assert forall|k: int| 0 <= k < names.len() implies h.values.contains_key(
            #[trigger] names[k],
        ) by {
            let j = choose|j: int| #[trigger] defines(ctx.query, j, names[k]);
        }
    }
    if lines_hold(ctx, m) {
        assert forall|x: Text| #[trigger] one_value(ctx, p, x) by {
            assert forall|i: int, j: int| #[trigger]
                defines(ctx.query, i, x) && #[trigger] defines(ctx.query, j, x) implies agree(
                given_by(ctx, p, i),
                given_by(ctx, p, j),
            ) by {
                lemma_as_held(ctx, p, i, x);
                lemma_as_held(ctx, p, j, x);
            }
        }
        assert forall|i: int| #[trigger] is_test(ctx.query, i) implies holds(
            asked_of(ctx, m),
            line_at(ctx.query, i),
            0,
        ) by {
            assert(ctx.query.events@[i].says is Part);
        }
    }
    if (forall|i: int| #[trigger]
        is_test(ctx.query, i) ==> holds(asked_of(ctx, m), line_at(ctx.query, i), 0)) && (forall|
        x: Text,
    | #[trigger]
        one_value(ctx, p, x)) {
        assert forall|i: int|
            0 <= i < n && (#[trigger] ctx.query.events@[i]).says is Part && !h.by.contains(
                i,
            ) implies holds(asked_of(ctx, m), line_at(ctx.query, i), 0) by {
            assert(is_line(ctx.query, i));
            if defined(line_at(ctx.query, i)) is None {
                assert(is_test(ctx.query, i));
            } else {
                let x = defined(line_at(ctx.query, i))->Some_0.0;
                assert(defines(ctx.query, i, x));
                let j = choose|j: int| 0 <= j < n && #[trigger] holds_of(ctx, p, h, x, j);
                assert(one_value(ctx, p, x));
                assert(defines(ctx.query, j, x));
            }
        }
    }
}

/// Where the lines hold, a line that assigns a placeholder gives what it holds.
proof fn lemma_as_held(ctx: Ctx, p: Picks, i: int, x: Text)
    requires
        plain_lines(ctx.query),
        all_given(ctx, p),
        keeps_case(ctx),
        lines_hold(ctx, member_of(ctx, p)),
        defines(ctx.query, i, x),
    ensures
        agree(member_of(ctx, p).held.values[x], given_by(ctx, p, i)),
{
    let m = member_of(ctx, p);
    let h = m.held;
    let n = ctx.query.events@.len();
    lemma_bindings(ctx, p, n);
    let part = line_at(ctx.query, i);
    lemma_defined(part);
    assert(is_line(ctx.query, i));
    assert(ctx.query.events@[i].says is Part);
    assert(asked_of(ctx, m) == asked_at(ctx, p, Map::empty(), h));
    assert(h.values.contains_key(x));
    let j = choose|j: int| 0 <= j < n && #[trigger] holds_of(ctx, p, h, x, j);
    assert(defines(ctx.query, j, x));
    if h.by.contains(i) {
        let y = choose|y: Text| #[trigger] holds_of(ctx, p, h, y, i);
        assert(y == x);
    } else {
        assert(known(h, named(part)));
        lemma_again(ctx, p, h, i, x);
    }
}

/// A placeholder that a line assigns holds a value.
pub(super) proof fn lemma_held_there(ctx: Ctx, p: Picks, x: Text)
    requires
        plain_lines(ctx.query),
        all_given(ctx, p),
        assigns(ctx.query, x),
    ensures
        member_of(ctx, p).held.values.contains_key(x),
        !(one(member_of(ctx, p).held.values[x]) is Missing),
{
    let h = member_of(ctx, p).held;
    let n = ctx.query.events@.len();
    let i = choose|i: int| #[trigger] defines(ctx.query, i, x);
    lemma_bindings(ctx, p, n);
    assert(h.values.contains_key(x));
    let j = choose|j: int| 0 <= j < n && #[trigger] holds_of(ctx, p, h, x, j);
    assert(defines(ctx.query, j, x));
}

// ---- What the lowering makes of the lines
/// What a filter of an input is of.
pub(super) ghost enum Sifts {
    /// A line that is a test.
    Line(int),
    /// A line that assigns a placeholder which the input has by another line.
    Again(int),
    /// The zero values of a placeholder of `match`.
    Zero(Text),
}

/// Which line each thing that the joins ask is of: the filters, by the place of the input and of
/// the filter; the keys; the conditions, by the place of the join and of it; and what gives an
/// input a placeholder, by the place of the placeholder and of the input.
pub(super) ghost struct Lines {
    pub(super) filters: spec_fn(int, int) -> Sifts,
    pub(super) pairs: spec_fn(int) -> int,
    pub(super) wheres: spec_fn(int, int) -> int,
    pub(super) gives: spec_fn(int, int) -> int,
}

/// Whether a placeholder of `match` is asked for its zero value.
pub(super) open spec fn asks_zero(ctx: Ctx, x: Text) -> bool {
    filters_zero(ctx, x) && exists|i: int|
        0 <= i < match_by(ctx.query).len() && ((#[trigger] match_by(
            ctx.query,
        )[i]).is matches Kind::Variable(y) && y@ == x)
}

/// Whether what a placeholder holds is its zero value.
pub(super) open spec fn zero_held(h: Held, x: Text) -> bool {
    is_zero(
        h.values[x],
        if h.typed.contains_key(x) {
            h.typed[x]
        } else {
            untyped()
        },
    )
}

/// Whether a test of the query holds of some events.
pub(super) open spec fn line_holds(ctx: Ctx, p: Picks, i: int) -> bool {
    holds(asked_of(ctx, member_of(ctx, p)), line_at(ctx.query, i), 0)
}

/// Whether something holds of some events where a test does, if each placeholder that the test
/// names is one value: where it is not, no line has to say which value was read.
pub(super) open spec fn says_line(ctx: Ctx, p: Picks, i: int, hold: bool) -> bool {
    &&& is_test(ctx.query, i)
    &&& (forall|k: int|
        0 <= k < named(line_at(ctx.query, i)).len() ==> one_value(
            ctx,
            p,
            #[trigger] named(line_at(ctx.query, i))[k],
        )) ==> hold == line_holds(ctx, p, i)
}

/// Whether the sides of a key are one.
pub(super) open spec fn pair_agrees(
    events: Events,
    chain: Chained,
    vars: Seq<Text>,
    x: Said,
    p: Picks,
    m: int,
) -> bool {
    forall|a: int, b: int| #[trigger]
        at_places(events.pairs@[m], chain, a, b) ==> agree(
            (x.side)(m, true, p[vars[a]]),
            (x.side)(m, false, p[vars[b]]),
        )
}

/// Whether what a filter says of some events is what its line does.
pub(super) open spec fn sifts_so(
    l: Lowering,
    ctx: Ctx,
    chain: Chained,
    of: Lines,
    p: Picks,
    a: int,
    what: Sifts,
    hold: bool,
) -> bool {
    match what {
        Sifts::Line(i) => says_line(ctx, p, i, hold),
        Sifts::Again(i) => exists|n: int| #[trigger] again_so(l, ctx, chain, of, p, a, i, hold, n),
        Sifts::Zero(y) => asks_zero(ctx, y) && assigns(ctx.query, y) && (one_value(ctx, p, y)
            ==> hold == !zero_held(member_of(ctx, p).held, y)),
    }
}

/// Whether a filter compares the field of a line with what the input has of a placeholder that
/// the line assigns.
pub(super) open spec fn again_so(
    l: Lowering,
    ctx: Ctx,
    chain: Chained,
    of: Lines,
    p: Picks,
    a: int,
    i: int,
    hold: bool,
    n: int,
) -> bool {
    &&& 0 <= n < l.placeholders.entries().len()
    &&& given_to(l, chain, n, a)
    &&& defines(ctx.query, i, l.placeholders.entries()[n].0@)
    &&& hold == agree(given_by(ctx, p, (of.gives)(n, a)), given_by(ctx, p, i))
}

/// Whether each thing that the joins ask of some events is of a line and says what it does.
pub(super) open spec fn says_lines(
    l: Lowering,
    events: Events,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    of: Lines,
    p: Picks,
) -> bool {
    let len = chain.len() as int;
    let names = l.placeholders.entries();
    &&& forall|a: int, k: int|
        0 <= a < len && 0 <= k < feds[a].tests.len() ==> sifts_so(
            l,
            ctx,
            chain,
            of,
            p,
            a,
            (of.filters)(a, k),
            #[trigger] (feds[a].hold)(k, p[vars[a]]),
        )
    &&& forall|n: int, a: int|
        0 <= n < names.len() && 0 <= a < len && #[trigger] given_to(l, chain, n, a) ==> defines(
            ctx.query,
            (of.gives)(n, a),
            names[n].0@,
        ) && (x.held)(n, a, p[vars[a]]) == given_by(ctx, p, (of.gives)(n, a))
    &&& forall|m: int|
        0 <= m < events.pairs@.len() ==> says_line(
            ctx,
            p,
            #[trigger] (of.pairs)(m),
            pair_agrees(events, chain, vars, x, p, m),
        )
    &&& forall|i: int, g: int|
        0 < i < len && 0 <= g < chain[i].1@.len() ==> says_line(
            ctx,
            p,
            #[trigger] (of.wheres)(i, g),
            (x.wheres)(i, g, narrowed(p, vars, i + 1)),
        )
}

/// Whether a line is a filter of some input, by what the filter is.
pub(super) open spec fn sifted_by(feds: Seq<Fed>, of: Lines, what: Sifts) -> bool {
    exists|a: int, k: int|
        0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k) == what
}

/// Whether a line gives an input a placeholder, or is a filter of one that has it by another line.
pub(super) open spec fn gives_at(
    l: Lowering,
    chain: Chained,
    feds: Seq<Fed>,
    of: Lines,
    i: int,
    y: Text,
    n: int,
    a: int,
) -> bool {
    &&& 0 <= n < l.placeholders.entries().len()
    &&& 0 <= a < chain.len()
    &&& l.placeholders.entries()[n].0@ == y
    &&& given_to(l, chain, n, a)
    &&& (of.gives)(n, a) == i || exists|k: int|
        0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k) == Sifts::Again(i)
}

/// Whether no line and no zero value of `match` is left out: each test is a filter, a key or a
/// condition of a join, and each line that assigns a placeholder gives it to an input or is a
/// filter of one that has it.
pub(super) open spec fn has_lines(
    l: Lowering,
    events: Events,
    ctx: Ctx,
    chain: Chained,
    feds: Seq<Fed>,
    of: Lines,
) -> bool {
    let len = chain.len() as int;
    let names = l.placeholders.entries();
    &&& forall|n: int, m: int|
        0 <= n < names.len() && 0 <= m < names.len() && (#[trigger] names[n]).0@ == (
        #[trigger] names[m]).0@ ==> n == m
    &&& forall|i: int| #[trigger]
        is_test(ctx.query, i) ==> {
            ||| sifted_by(feds, of, Sifts::Line(i))
            ||| exists|m: int| 0 <= m < events.pairs@.len() && #[trigger] (of.pairs)(m) == i
            ||| exists|k: int, g: int|
                0 < k < len && 0 <= g < chain[k].1@.len() && #[trigger] (of.wheres)(k, g) == i
        }
    &&& forall|i: int, y: Text| #[trigger]
        defines(ctx.query, i, y) ==> exists|n: int, a: int| #[trigger]
            gives_at(l, chain, feds, of, i, y, n, a)
    &&& forall|y: Text| #[trigger]
        asks_zero(ctx, y) && assigns(ctx.query, y) ==> sifted_by(feds, of, Sifts::Zero(y))
}

/// Whether the lines of the query were handed on to the joins, for some events.
pub(super) open spec fn handed(
    l: Lowering,
    events: Events,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    of: Lines,
    p: Picks,
) -> bool {
    says_lines(l, events, ctx, chain, vars, feds, x, of, p) && has_lines(
        l,
        events,
        ctx,
        chain,
        feds,
        of,
    )
}

/// Whether the query is one that the theorem is of: no line but the plain ones, the letters of a
/// text as they are, no entity, and one event for two variables let be.
pub(super) open spec fn plain_query(ctx: Ctx) -> bool {
    &&& plain_lines(ctx.query)
    &&& sources_plain(ctx.query)
    &&& ctx.data.stages.dom() == Set::<Text>::empty()
    &&& keeps_case(ctx)
    &&& !second(ctx.base.env, "yaral:same_event"@)
    &&& forall|v: Text| #[trigger]
        variables(ctx.query).contains(v) ==> !(source_of(ctx, v) is Graph)
}

/// The filters of all inputs hold where each does.
proof fn lemma_filters(vars: Seq<Text>, feds: Seq<Fed>, p: Picks)
    requires
        vars.len() == feds.len(),
    ensures
        each_holds(vars, held_by(vars, feds))(p) <==> forall|a: int, k: int|
            0 <= a < feds.len() && 0 <= k < feds[a].tests.len() ==> #[trigger] (feds[a].hold)(
                k,
                p[vars[a]],
            ),
{
    let hold = held_by(vars, feds);
    if each_holds(vars, hold)(p) {
        assert forall|a: int, k: int| 0 <= a < feds.len() && 0 <= k < feds[a].tests.len() implies (
        #[trigger] (feds[a].hold)(k, p[vars[a]])) by {
            assert(hold(vars[a], p[vars[a]]));
            assert(own_hold(feds[a])(p[vars[a]]));
        }
    }
    if forall|a: int, k: int|
        0 <= a < feds.len() && 0 <= k < feds[a].tests.len() ==> #[trigger] (feds[a].hold)(
            k,
            p[vars[a]],
        ) {
        assert forall|j: int| 0 <= j < vars.len() implies hold(#[trigger] vars[j], p[vars[j]]) by {
            assert forall|i: int| 0 <= i < vars.len() && #[trigger] vars[i] == vars[j] implies (
            own_hold(feds[i])(p[vars[j]])) by {
                assert(p[vars[i]] == p[vars[j]]);
            }
        }
    }
}

/// The zero values of `match` pass where no placeholder that is asked for its own holds it.
pub(super) proof fn lemma_zeros(ctx: Ctx, h: Held)
    ensures
        passes_zero(ctx, h) <==> forall|y: Text| #[trigger]
            asks_zero(ctx, y) && h.values.contains_key(y) ==> !zero_held(h, y),
{
    let by = match_by(ctx.query);
    if passes_zero(ctx, h) {
        assert forall|y: Text| #[trigger] asks_zero(ctx, y) && h.values.contains_key(y) implies (
        !zero_held(h, y)) by {
            let i = choose|i: int|
                0 <= i < by.len() && ((#[trigger] by[i]).is matches Kind::Variable(z) && z@ == y);
            assert(by[i].is is Variable);
        }
    }
    if forall|y: Text| #[trigger]
        asks_zero(ctx, y) && h.values.contains_key(y) ==> !zero_held(h, y) {
        assert forall|i: int| 0 <= i < by.len() implies match (#[trigger] by[i]).is {
            Kind::Variable(x) => filters_zero(ctx, x@) && h.values.contains_key(x@) ==> !zero_held(
                h,
                x@,
            ),
            _ => true,
        } by {
            if let Kind::Variable(x) = by[i].is {
                if filters_zero(ctx, x@) {
                    assert(asks_zero(ctx, x@));
                }
            }
        }
    }
}

/// What the section asks of some events: every test holds, a placeholder is one value, and none
/// that `match` asks for its zero value holds it.
spec fn meets_lines(ctx: Ctx, p: Picks) -> bool {
    &&& forall|i: int| #[trigger] is_test(ctx.query, i) ==> line_holds(ctx, p, i)
    &&& forall|y: Text| #[trigger] one_value(ctx, p, y)
    &&& forall|y: Text| #[trigger]
        asks_zero(ctx, y) && assigns(ctx.query, y) ==> !zero_held(member_of(ctx, p).held, y)
}

/// A choice of events is a member of the section exactly where they meet that.
#[verifier::spinoff_prover]
proof fn lemma_meets(ctx: Ctx, p: Picks)
    requires
        plain_query(ctx),
        all_given(ctx, p),
        p != Map::<Text, Bound>::empty(),
    ensures
        stands(ctx, member_of(ctx, p)) == meets_lines(ctx, p),
{
    hide(asks_zero);
    hide(zero_held);
    let m = member_of(ctx, p);
    lemma_lines_hold(ctx, p);
    lemma_zeros(ctx, m.held);
    assert(apart(ctx, p));
    assert(times_fit(ctx, p)) by {
        let all = variables(ctx.query);
        assert forall|g: int| 0 <= g < all.len() implies !(source_of(
            ctx,
            #[trigger] all[g],
        ) is Graph) by {
            assert(all.contains(all[g]));
        }
    }
    assert forall|y: Text| m.held.values.contains_key(y) == #[trigger] assigns(ctx.query, y) by {
        if m.held.values.contains_key(y) {
            let i = choose|i: int| #[trigger] holds_of(ctx, p, m.held, y, i);
            assert(defines(ctx.query, i, y));
        }
    }
    assert(passes_zero(ctx, m.held) == forall|y: Text| #[trigger]
        asks_zero(ctx, y) && assigns(ctx.query, y) ==> !zero_held(m.held, y));
    assert((forall|i: int| #[trigger] is_test(ctx.query, i) ==> line_holds(ctx, p, i)) == (forall|
        i: int,
    | #[trigger]
        is_test(ctx.query, i) ==> holds(asked_of(ctx, m), line_at(ctx.query, i), 0)));
}

/// Where the filters hold and the joins let some events stand together, they meet the section.
#[verifier::spinoff_prover]
proof fn lemma_stood_joined(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    x: Said,
    of: Lines,
    p: Picks,
)
    requires
        plain_query(ctx),
        all_given(ctx, p),
        handed(l, events, ctx, chain, vars, feds, x, of, p),
        window matches Some(has) ==> pivot_of(has.kind) is None,
        vars.len() == chain.len(),
        feds.len() == chain.len(),
        p != Map::<Text, Bound>::empty(),
        each_holds(vars, held_by(vars, feds))(p) && agreed(l, events, window, chain, vars, w, x, p),
    ensures
        stands(ctx, member_of(ctx, p)),
{
    hide(line_holds);
    hide(given_by);
    hide(zero_held);
    hide(asks_zero);
    hide(is_test);
    hide(defines);
    hide(stands);
    hide(all_given);
    hide(plain_query);
    hide(member_of);
    hide(given_to);
    hide(at_places);
    let m = member_of(ctx, p);
    let names = l.placeholders.entries();
    let len = chain.len() as int;
    lemma_filters(vars, feds, p);
    lemma_meets(ctx, p);
    assert forall|y: Text| #[trigger] one_value(ctx, p, y) by {
        assert forall|i: int, j: int| #[trigger]
            defines(ctx.query, i, y) && #[trigger] defines(ctx.query, j, y) implies agree(
            given_by(ctx, p, i),
            given_by(ctx, p, j),
        ) by {
            let (n, a) = lemma_has_line(l, events, ctx, chain, vars, feds, x, of, p, i, y);
            let (o, b) = lemma_has_line(l, events, ctx, chain, vars, feds, x, of, p, j, y);
            assert(names[n].0@ == names[o].0@);
            assert(n == o);
            assert(given_to(l, chain, n, a) && given_to(l, chain, n, b));
            assert(agree((x.held)(n, a, p[vars[a]]), (x.held)(n, b, p[vars[b]])));
        }
    }
    assert forall|i: int| #[trigger] is_test(ctx.query, i) implies line_holds(ctx, p, i) by {
        if sifted_by(feds, of, Sifts::Line(i)) {
            let (a, k) = choose|a: int, k: int|
                0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k)
                    == Sifts::Line(i);
            assert((feds[a].hold)(k, p[vars[a]]));
        } else if exists|m: int| 0 <= m < events.pairs@.len() && #[trigger] (of.pairs)(m) == i {
            let m = choose|m: int| 0 <= m < events.pairs@.len() && #[trigger] (of.pairs)(m) == i;
            assert(pair_agrees(events, chain, vars, x, p, m));
        } else {
            let (k, g) = choose|k: int, g: int|
                0 < k < len && 0 <= g < chain[k].1@.len() && #[trigger] (of.wheres)(k, g) == i;
            assert((x.wheres)(k, g, narrowed(p, vars, k + 1)));
        }
    }
    assert forall|y: Text| #[trigger] asks_zero(ctx, y) && assigns(ctx.query, y) implies !zero_held(
        m.held,
        y,
    ) by {
        let (a, k) = choose|a: int, k: int|
            0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k)
                == Sifts::Zero(y);
        assert(one_value(ctx, p, y));
        assert((feds[a].hold)(k, p[vars[a]]));
    }
    assert(meets_lines(ctx, p));
}

/// Where some events meet the section, the filters hold and the joins let them stand together.
#[verifier::spinoff_prover]
proof fn lemma_stood_member(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    x: Said,
    of: Lines,
    p: Picks,
)
    requires
        plain_query(ctx),
        all_given(ctx, p),
        handed(l, events, ctx, chain, vars, feds, x, of, p),
        window matches Some(has) ==> pivot_of(has.kind) is None,
        vars.len() == chain.len(),
        feds.len() == chain.len(),
        p != Map::<Text, Bound>::empty(),
        stands(ctx, member_of(ctx, p)),
    ensures
        each_holds(vars, held_by(vars, feds))(p) && agreed(l, events, window, chain, vars, w, x, p),
{
    hide(line_holds);
    hide(given_by);
    hide(zero_held);
    hide(asks_zero);
    hide(is_test);
    hide(defines);
    hide(stands);
    hide(all_given);
    hide(plain_query);
    hide(member_of);
    hide(given_to);
    hide(at_places);
    let m = member_of(ctx, p);
    let names = l.placeholders.entries();
    let len = chain.len() as int;
    lemma_filters(vars, feds, p);
    lemma_meets(ctx, p);
    assert(meets_lines(ctx, p));
    assert forall|a: int, k: int| 0 <= a < feds.len() && 0 <= k < feds[a].tests.len() implies (
    #[trigger] (feds[a].hold)(k, p[vars[a]])) by {
        assert(sifts_so(
            l,
            ctx,
            chain,
            of,
            p,
            a,
            (of.filters)(a, k),
            (feds[a].hold)(k, p[vars[a]]),
        ));
        match (of.filters)(a, k) {
            Sifts::Line(i) => {
                assert(is_test(ctx.query, i));
            },
            Sifts::Again(i) => {
                let hold = (feds[a].hold)(k, p[vars[a]]);
                let n = choose|n: int| #[trigger] again_so(l, ctx, chain, of, p, a, i, hold, n);
                assert(one_value(ctx, p, names[n].0@));
                assert(defines(ctx.query, (of.gives)(n, a), names[n].0@));
            },
            Sifts::Zero(y) => {
                assert(one_value(ctx, p, y));
                assert(asks_zero(ctx, y));
            },
        }
    }
    assert forall|n: int, a: int, b: int|
        0 <= n < names.len() && 0 <= a < len && 0 <= b < len && #[trigger] given_to(l, chain, n, a)
            && #[trigger] given_to(l, chain, n, b) implies agree(
        (x.held)(n, a, p[vars[a]]),
        (x.held)(n, b, p[vars[b]]),
    ) by {
        assert(one_value(ctx, p, names[n].0@));
        assert(defines(ctx.query, (of.gives)(n, a), names[n].0@));
        assert(defines(ctx.query, (of.gives)(n, b), names[n].0@));
    }
    assert forall|m: int, a: int, b: int|
        0 <= m < events.pairs@.len() && #[trigger] at_places(
            events.pairs@[m],
            chain,
            a,
            b,
        ) implies agree((x.side)(m, true, p[vars[a]]), (x.side)(m, false, p[vars[b]])) by {
        assert(is_test(ctx.query, (of.pairs)(m)));
        assert(pair_agrees(events, chain, vars, x, p, m));
    }
    assert forall|i: int, g: int| 0 < i < len && 0 <= g < chain[i].1@.len() implies #[trigger] (
    x.wheres)(i, g, narrowed(p, vars, i + 1)) by {
        assert(is_test(ctx.query, (of.wheres)(i, g)));
    }
}

/// Some events meet the section exactly where the filters hold of each and the joins let them
/// stand together, where the lines were handed on.
pub(super) proof fn lemma_stood(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    x: Said,
    of: Lines,
    p: Picks,
)
    requires
        plain_query(ctx),
        all_given(ctx, p),
        handed(l, events, ctx, chain, vars, feds, x, of, p),
        window matches Some(has) ==> pivot_of(has.kind) is None,
        vars.len() == chain.len(),
        feds.len() == chain.len(),
        p != Map::<Text, Bound>::empty(),
    ensures
        (each_holds(vars, held_by(vars, feds))(p) && agreed(
            l,
            events,
            window,
            chain,
            vars,
            w,
            x,
            p,
        )) == stands(ctx, member_of(ctx, p)),
{
    if each_holds(vars, held_by(vars, feds))(p) && agreed(l, events, window, chain, vars, w, x, p) {
        lemma_stood_joined(l, events, window, ctx, chain, vars, feds, w, x, of, p);
    }
    if stands(ctx, member_of(ctx, p)) {
        lemma_stood_member(l, events, window, ctx, chain, vars, feds, w, x, of, p);
    }
}

/// A line assigns one placeholder.
proof fn lemma_one_name(query: Query, i: int, x: Text, y: Text)
    requires
        defines(query, i, x),
        defines(query, i, y),
    ensures
        x == y,
{
}

/// A line that assigns a placeholder gives, where the filters hold, what an input has of it.
#[verifier::spinoff_prover]
proof fn lemma_has_line(
    l: Lowering,
    events: Events,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    of: Lines,
    p: Picks,
    i: int,
    y: Text,
) -> (at: (int, int))
    requires
        handed(l, events, ctx, chain, vars, feds, x, of, p),
        vars.len() == chain.len(),
        feds.len() == chain.len(),
        each_holds(vars, held_by(vars, feds))(p),
        defines(ctx.query, i, y),
    ensures
        0 <= at.0 < l.placeholders.entries().len(),
        0 <= at.1 < chain.len(),
        l.placeholders.entries()[at.0].0@ == y,
        given_to(l, chain, at.0, at.1),
        agree((x.held)(at.0, at.1, p[vars[at.1]]), given_by(ctx, p, i)),
{
    hide(line_holds);
    hide(given_by);
    hide(zero_held);
    hide(asks_zero);
    hide(is_test);
    hide(defines);
    hide(member_of);
    hide(given_to);
    hide(one_value);
    let names = l.placeholders.entries();
    lemma_filters(vars, feds, p);
    let (n, a) = choose|n: int, a: int| #[trigger] gives_at(l, chain, feds, of, i, y, n, a);
    if (of.gives)(n, a) != i {
        let k = choose|k: int|
            0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k) == Sifts::Again(i);
        assert((feds[a].hold)(k, p[vars[a]]));
        assert(sifts_so(l, ctx, chain, of, p, a, (of.filters)(a, k), true));
        let o = choose|o: int| #[trigger] again_so(l, ctx, chain, of, p, a, i, true, o);
        assert(names[o].0@ == names[n].0@) by {
            lemma_one_name(ctx.query, i, names[o].0@, y);
        }
        assert(o == n);
    }
    (n, a)
}

/// Whether the lines were handed on to the joins for each choice of events.
pub(super) open spec fn handed_all(
    l: Lowering,
    events: Events,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    of: Lines,
) -> bool {
    forall|q: Picks| #[trigger]
        all_picks(vars, options_of(ctx, keep)).contains(q) ==> all_given(ctx, q) && handed(
            l,
            events,
            ctx,
            chain,
            vars,
            feds,
            x,
            of,
            q,
        )
}

/// The premise of the theorems of `linked` and `by_window`, from the lines.
pub(super) proof fn lemma_all_stood(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    x: Said,
    of: Lines,
)
    requires
        plain_query(ctx),
        handed_all(l, events, ctx, keep, chain, vars, feds, x, of),
        window matches Some(has) ==> pivot_of(has.kind) is None,
        0 < vars.len(),
        vars.len() == chain.len(),
        feds.len() == chain.len(),
    ensures
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> (each_holds(
                vars,
                held_by(vars, feds),
            )(q) && agreed(l, events, window, chain, vars, w, x, q)) == stands(
                ctx,
                member_of(ctx, q),
            ),
{
    let every = all_picks(vars, options_of(ctx, keep));
    assert forall|q: Picks| #[trigger] every.contains(q) implies (each_holds(
        vars,
        held_by(vars, feds),
    )(q) && agreed(l, events, window, chain, vars, w, x, q)) == stands(ctx, member_of(ctx, q)) by {
        let k = choose|k: int| 0 <= k < every.len() && every[k] == q;
        lemma_picks_named(vars, options_of(ctx, keep), k);
        assert(vars.to_set().contains(vars[0]));
        assert(q.dom().contains(vars[0]));
        lemma_stood(l, events, window, ctx, chain, vars, feds, w, x, of, q);
    }
}

/// The rows of the joins are the members of the section, with no premise about what holds of
/// them but that the lines were handed on ([`handed`]).
pub(super) proof fn lemma_linked_lines(
    l: Lowering,
    events: Events,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    of: Lines,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    links: Seq<Link>,
    feds: Seq<Fed>,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        0 < links.len(),
        chain.len() == links.len(),
        feds.len() == links.len(),
        forall|i: int|
            0 <= i < links.len() ==> feeds(#[trigger] feds[i], links[i].plan) && fed_right(
                ctx,
                keep,
                links[i].var,
                feds[i],
            ) && feds[i].reads.world == w && feds[i].reads.at == s,
        joined_as(l, events, None, chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        all_told(l, events, None, chain, vars_of(links), w, s, own_of_feds(feds), x),
        plain_query(ctx),
        handed_all(l, events, ctx, keep, chain, vars_of(links), feds, x, of),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_member(ctx, vars_of(links), own_of_feds(feds)),
        ),
{
    lemma_all_stood(l, events, None, ctx, keep, chain, vars_of(links), feds, w, x, of);
    lemma_linked_rows(l, events, chain, w, s, x, ctx, keep, links, feds, j, p, at);
}

/// The same with a tumbling or hopping window in `match`: the rows of each window are the members
/// for it.
pub(super) proof fn lemma_window_lines(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    of: Lines,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    sp: Span,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        0 < links.len(),
        chain.len() == links.len(),
        feds.len() == links.len(),
        pivot_of(window.kind) is None,
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        spans_of(ctx, asked).contains(sp),
        joined_as(l, events, Some(window), chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
        plain_query(ctx),
        handed_all(l, events, ctx, keeps(ctx, Some(sp)), chain, vars_of(links), feds, x, of),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows.filter(|t: Tuple| all_start(feds, panes, sp.start)(links.len() as int, t)),
            joined(ctx, keeps(ctx, Some(sp))),
            row_of_member(ctx, vars_of(links), one_pane(feds, panes, sp.start)),
        ) && forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < links.len() && #[trigger] panes[k] is Some
                ==> all_start(feds, panes, sp.start)(links.len() as int, #[trigger] rows[i]) == (
            value_at(rows[i].row, above(input_at(l, chain, k), "$ws"@)) == Value::Time(sp.start))
                && starts_some(
                ctx,
                asked,
                value_at(rows[i].row, above(input_at(l, chain, k), "$ws"@)),
            ),
{
    let keep = keeps(ctx, Some(sp));
    lemma_all_stood(l, events, Some(window), ctx, keep, chain, vars_of(links), feds, w, x, of);
    lemma_window_rows(
        l,
        events,
        window,
        chain,
        w,
        s,
        x,
        ctx,
        asked,
        lie,
        sp,
        links,
        feds,
        panes,
        j,
        p,
        at,
    );
}

/// Whether an input is one of the joins.
pub(super) open spec fn is_joined(chain: Chained, k: usize) -> bool {
    exists|a: int| 0 <= a < chain.len() && (#[trigger] chain[a]).0 == k
}

/// Which line of the query each filter, key and condition of the joins is of, from how
/// `Lowering::sort_lines` sorted the lines: `at` is the place in the query of each line it was
/// given, `had` what `definitions` had made.
pub(super) open spec fn lines_of(
    of: Lines,
    by: Sorting,
    at: Seq<int>,
    chain: Chained,
    feds: Seq<Fed>,
    had: Events,
    now: Events,
) -> bool {
    let filters = |a: int| had.filters@[chain[a].0 as int]@.len() as int;
    &&& forall|a: int, g: int|
        0 <= a < chain.len() && 0 <= g < by.filters[chain[a].0 as int].len() ==> filters(a) + g
            < feds[a].tests.len() && (of.filters)(a, filters(a) + g) == Sifts::Line(
            at[#[trigger] by.filters[chain[a].0 as int][g]],
        )
    &&& forall|g: int|
        0 <= g < by.pairs.len() ==> (of.pairs)(had.pairs@.len() + g) == at[#[trigger] by.pairs[g]]
    &&& forall|g: int|
        0 <= g < by.wheres.len() ==> exists|k: int, h: int|
            0 < k < chain.len() && 0 <= h < chain[k].1@.len() && #[trigger] (of.wheres)(k, h)
                == at[#[trigger] by.wheres[g]]
}

/// No test of the query is left out, where `Lowering::sort_lines` sorted the lines and
/// `definitions` used those that assign a placeholder: each is a filter, a key or a condition.
pub(super) proof fn lemma_sorted_lines(
    ctx: Ctx,
    lines: Seq<&Part>,
    at: Seq<int>,
    used: Seq<bool>,
    had: Events,
    now: Events,
    by: Sorting,
    chain: Chained,
    feds: Seq<Fed>,
    of: Lines,
    i: int,
)
    requires
        sorts(lines, used, lines.len() as int, had, now, by),
        at.len() == lines.len(),
        forall|e: int| #[trigger] is_line(ctx.query, e) ==> at.contains(e),
        forall|n: int| 0 <= n < at.len() ==> used[n] == !is_test(ctx.query, #[trigger] at[n]),
        forall|n: int|
            0 <= n < lines.len() ==> (#[trigger] by.places[n] matches Place::Below(on) ==> on.len()
                > 0 && on[0] < had.filters@.len()),
        forall|k: usize| k < had.filters@.len() ==> #[trigger] is_joined(chain, k),
        feds.len() == chain.len(),
        lines_of(of, by, at, chain, feds, had, now),
        is_test(ctx.query, i),
    ensures
        sifted_by(feds, of, Sifts::Line(i)) || (exists|m: int|
            0 <= m < now.pairs@.len() && #[trigger] (of.pairs)(m) == i) || exists|k: int, g: int|
            0 < k < chain.len() && 0 <= g < chain[k].1@.len() && #[trigger] (of.wheres)(k, g) == i,
{
    assert(is_line(ctx.query, i));
    let n = choose|n: int| 0 <= n < at.len() && at[n] == i;
    assert(!used[n]);
    match by.places[n] {
        Place::Used => {},
        Place::Below(on) => {
            let k = on[0];
            assert(among(on, k as int));
            assert(is_joined(chain, k));
            assert(filters_on(by.places, k as int)(n));
            assert(by.filters[k as int].contains(n));
            let g = choose|g: int|
                0 <= g < by.filters[k as int].len() && by.filters[k as int][g] == n;
            let a = choose|a: int| 0 <= a < chain.len() && (#[trigger] chain[a]).0 == k;
            let h = had.filters@[k as int]@.len() as int + g;
            assert(at[by.filters[chain[a].0 as int][g]] == i);
            assert((of.filters)(a, h) == Sifts::Line(i));
        },
        Place::Key => {
            let key = |i: int| by.places[i] is Key;
            assert(key(n));
            let g = choose|g: int| 0 <= g < by.pairs.len() && by.pairs[g] == n;
            assert((of.pairs)(had.pairs@.len() + g) == i);
        },
        Place::Where => {
            let other = |i: int| by.places[i] is Where;
            assert(other(n));
            let g = choose|g: int| 0 <= g < by.wheres.len() && by.wheres[g] == n;
            assert(at[by.wheres[g]] == i);
        },
    }
}

/// Whether a query is one of which each line is one condition: none is an `and`, and the field
/// that a line assigns is of an event variable, and what it assigns is a placeholder.
pub(super) open spec fn one_each(l: Lowering, query: Query) -> bool {
    &&& forall|i: int| #[trigger] is_line(query, i) ==> !(line_at(query, i).is is And)
    &&& forall|i: int, x: Text| #[trigger]
        defines(query, i, x) ==> input_of(l, x) is None && !l.outcomes.has(x) && (input_of(
            l,
            defined(line_at(query, i))->Some_0.1.of@,
        ) matches Some(n) && 0 <= n <= usize::MAX)
}

/// The place in the query of each line of the first `n`.
spec fn places_of(query: Query, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if is_line(query, n - 1) {
        places_of(query, n - 1).push(n - 1)
    } else {
        places_of(query, n - 1)
    }
}

proof fn lemma_places(query: Query, n: int)
    requires
        0 <= n <= query.events@.len(),
        forall|i: int| #[trigger] is_line(query, i) ==> !(line_at(query, i).is is And),
    ensures
        places_of(query, n).len() == all_conjuncts(query.events@, n).len(),
        forall|k: int|
            0 <= k < places_of(query, n).len() ==> is_line(query, #[trigger] places_of(query, n)[k])
                && line_at(query, places_of(query, n)[k]) == all_conjuncts(query.events@, n)[k],
        forall|e: int| #[trigger] is_line(query, e) && e < n ==> places_of(query, n).contains(e),
        forall|k: int| 0 <= k < places_of(query, n).len() ==> #[trigger] places_of(query, n)[k] < n,
        places_of(query, n).no_duplicates(),
    decreases n,
{
    if n > 0 {
        lemma_places(query, n - 1);
        let (less, all) = (places_of(query, n - 1), places_of(query, n));
        assert forall|e: int| #[trigger] is_line(query, e) && e < n implies all.contains(e) by {
            if e < n - 1 {
                let k = choose|k: int| 0 <= k < less.len() && less[k] == e;
                assert(all[k] == e);
            } else {
                assert(all[less.len() as int] == e);
            }
        }
    }
}

/// Whether the lines that were sorted are those of the query: `at` is the place there of each,
/// each line of the query is among them, and those that were not sorted for being used as a
/// definition are just those that assign a placeholder.
pub(super) open spec fn sorts_query(
    query: Query,
    lines: Seq<&Part>,
    at: Seq<int>,
    used: Seq<bool>,
) -> bool {
    &&& at.len() == lines.len()
    &&& used.len() == lines.len()
    &&& forall|n: int|
        0 <= n < at.len() ==> is_line(query, #[trigger] at[n]) && line_at(query, at[n]) == *lines[n]
    &&& forall|e: int| #[trigger] is_line(query, e) ==> at.contains(e)
    &&& forall|n: int| 0 <= n < at.len() ==> used[n] == !is_test(query, #[trigger] at[n])
}

/// What `Lowering::events` returns is of the lines of the query so: its filters, keys and
/// conditions are the tests of it, sorted (`sorting::is_sorted`), and `definitions` used just the
/// lines that assign a placeholder. This is what [`lemma_sorted_lines`] asks.
pub(super) proof fn lemma_events_sorted(l: Lowering, is: Lowering, query: Query, r: Events)
    requires
        are_sorted(l, is, query.events@, query.condition@, r),
        plain_lines(query),
        one_each(l, query),
    ensures
        exists|mid: Lowering, lines: Seq<&Part>, used: Seq<bool>, had: Events, at: Seq<int>|
         #[trigger]
            is_sorted(mid, is, lines, used, had, r) && #[trigger] sorts_query(
                query,
                lines,
                at,
                used,
            ),
{
    let (mid, lines, used, had) = choose|
        mid: Lowering,
        lines: Seq<&Part>,
        used: Seq<bool>,
        had: Events,
    | #[trigger]
        sorted_from(l, mid, is, query.events@, query.condition@, lines, used, had, r);
    let at = lemma_sorted_query(l, mid, is, query, lines, used, had, r);
    assert(sorts_query(query, lines, at, used));
}

/// The lines are those of the query, and `definitions` used just those that assign a placeholder.
pub(super) proof fn lemma_sorted_query(
    l: Lowering,
    mid: Lowering,
    is: Lowering,
    query: Query,
    lines: Seq<&Part>,
    used: Seq<bool>,
    had: Events,
    r: Events,
) -> (at: Seq<int>)
    requires
        sorted_from(l, mid, is, query.events@, query.condition@, lines, used, had, r),
        plain_lines(query),
        one_each(l, query),
    ensures
        sorts_query(query, lines, at, used),
        at.no_duplicates(),
{
    let n = query.events@.len() as int;
    let at = places_of(query, n);
    lemma_places(query, n);
    assert forall|k: int| 0 <= k < at.len() implies is_line(query, #[trigger] at[k]) && line_at(
        query,
        at[k],
    ) == *lines[k] && used[k] == !is_test(query, at[k]) by {
        assert(pointed(lines)[k] == *lines[k]);
        let part = *lines[k];
        if is_test(query, at[k]) {
            if used[k] {
                let (name, other) = choose|name: Text, other: Part| #[trigger]
                    says_side(part, name, other);
                assert(sides(part).len() > 0);
            }
        } else {
            let (x, path) = defined(part)->Some_0;
            assert(defines(query, at[k], x));
            let input = input_of(l, path.of@)->Some_0 as usize;
            if let Kind::Compare(a, _, b, _) = part.is {
                let other = if a.is is Variable {
                    *b
                } else {
                    *a
                };
                assert(says_side(part, x, other));
            }
            assert(gives_field(l, *lines[k], x, input));
        }
    }
    at
}

/// The lines of such a rule are plain ones, and the third alone is a test.
pub(super) proof fn lemma_two_plain(query: Query, a: Path, b: Path, login: Part, ip: Text)
    requires
        query.events@.len() == 3,
        forall|i: int| 0 <= i < 3 ==> (#[trigger] query.events@[i]).says is Part,
        defined(line_at(query, 0)) == Some((ip, a)),
        defined(line_at(query, 1)) == Some((ip, b)),
        line_at(query, 2) == login,
        login.is matches Kind::Compare(left, Sign::Eq, right, false) && left.is is Field
            && right.is is Text,
    ensures
        plain_lines(query),
        assigns(query, ip),
        forall|i: int| #[trigger] is_test(query, i) <==> i == 2,
{
    assert(defines(query, 0, ip));
    assert(defined(login) is None);
    assert forall|i: int| #[trigger] is_test(query, i) implies i == 2 by {}
    assert(is_test(query, 2));
    if let Kind::Compare(left, _, right, _) = login.is {
        assert(named(login) =~= named(*left) + named(*right));
        assert(named(*left).len() == 0 && named(*right).len() == 0);
        assert(sides(login).len() == 0);
    }
}

/// The rule of two events that share an address, one of them a login: `$e1.principal.ip = $ip`,
/// `$e2.principal.ip = $ip` and a test of `$e1.metadata.event_type`, in this order. What is shown
/// is only that it meets what is asked of the lines themselves: each is plain ([`plain_lines`])
/// and one condition ([`one_each`]), where the two events are inputs and `$ip` is neither an input
/// nor an outcome, and the third alone is a test. The other premises of the theorems, [`handed`]
/// first, are not shown of it.
pub(super) proof fn lemma_ordinary(
    l: Lowering,
    query: Query,
    a: Path,
    b: Path,
    login: Part,
    ip: Text,
)
    requires
        query.events@.len() == 3,
        forall|i: int| 0 <= i < 3 ==> (#[trigger] query.events@[i]).says is Part,
        defined(line_at(query, 0)) == Some((ip, a)),
        defined(line_at(query, 1)) == Some((ip, b)),
        line_at(query, 2) == login,
        login.is matches Kind::Compare(left, Sign::Eq, right, false) && left.is is Field
            && right.is is Text,
        input_of(l, a.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, b.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, ip) is None,
        !l.outcomes.has(ip),
    ensures
        plain_lines(query),
        one_each(l, query),
        assigns(query, ip),
        forall|i: int| #[trigger] is_test(query, i) <==> i == 2,
{
    lemma_two_plain(query, a, b, login, ip);
}

} // verus!
