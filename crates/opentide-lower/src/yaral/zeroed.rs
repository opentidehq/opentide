//! Steps towards the filters of the zero values of `match` saying what they should
//! (`ordinary::zeros_right`, still a premise of the theorems of whole rules).
//!
//! What is proved: in a query whose lines are plain, each side that a line has is a field
//! ([`lemma_sides_fields`]), so the zero values that the lowering finds are those of fields
//! (`variables::zeros_known`). And what an event's own line gives of a placeholder is a zero value
//! just where what the placeholder holds for the choice of events is ([`lemma_zero_one_event`]),
//! where the fields have one type and neither value is a list.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::{Kind, Part, Query};
use vstd::prelude::*;

use super::Lowering;
use super::given::{Side, says_side, side_right};
use super::handing::{lemma_given_own, own_value};
use super::meaning::stages::data::is_zero;
use super::meaning::stages::events::{Ctx, Picks};
use super::meaning::stages::reads::sides;
use super::members::member_of;
use super::stood::{
    all_given, defined, defines, holds_of, is_test, keeps_case, lemma_defined, lemma_lines_hold,
    line_at, one_value, plain_lines, sorts_query, type_by,
};
use super::variables::all_fields;
use super::zero::lemma_agree_zero;

verus! {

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
pub(super) proof fn lemma_zero_one_event(
    ctx: Ctx,
    p: Picks,
    v: Text,
    y: Text,
    c: int,
    of: super::meaning::asked::Typing,
)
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

} // verus!
