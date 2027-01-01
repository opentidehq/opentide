//! When a choice of events meets the lines of `events`, where some variables have none.
//!
//! What is proved, of a query whose lines each assign a placeholder from a field or compare one
//! field with a literal (`ordinary::ordinary_lines`): a line about a variable with no event asks
//! nothing and assigns nothing ([`lemma_lines_there`]), so some events meet the section exactly
//! where the filters hold of each that is there and each two of them that have a placeholder hold
//! one key ([`lemma_partly`]). That is `together::stands_there`, of which `together` makes what
//! the left joins ask of a query.
//!
//! What is asked: that the lines were handed on to the inputs, each to that of its variable
//! ([`handed_there`]); that each field that is assigned has a value, as `stood` asks; and that the
//! filter of a zero value of `match` stands on an event that is there.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::{Text, one};
use opentide_yaral::reading::{Kind, Part, Query, Says};
use vstd::prelude::*;

use super::Lowering;
use super::fed::{Fed, held_by, own_hold};
use super::linked::{Chained, Said, agree, given_to};
use super::meaning::asked::Asked;
use super::meaning::holds;
use super::meaning::stages::events::{
    Bound, Ctx, Held, Picks, apart, asked_at, asked_of, bind_lines, bind_rounds, bind_ways, known,
    lines_hold, none_held, present, times_fit,
};
use super::meaning::stages::groups::passes_zero;
use super::meaning::stages::reads::{named, sides, uses, variables};
use super::members::{member_of, stands};
use super::ordinary::{compared, ordinary_lines};
use super::query::Events;
use super::stood::{
    Lines, Sifts, again_so, asks_zero, assigns, defined, defines, given_by, gives_at, has_lines,
    holds_of, is_line, is_test, keeps_case, lemma_again, lemma_aside, lemma_defined,
    lemma_field_worth, lemma_zeros, line_at, line_holds, plain_lines, plain_query, sifted_by,
    sifts_so, zero_held,
};
use super::together::{agreed_there, holds_there};

verus! {

// ---- The lines that ask something
/// The variable that a line is about.
pub(super) open spec fn about(query: Query, i: int) -> Text {
    match defined(line_at(query, i)) {
        Some(d) => d.1.of@,
        None => compared(line_at(query, i))->Some_0.of@,
    }
}

/// Whether a line is about a variable that has an event.
pub(super) open spec fn is_there(query: Query, p: Picks, i: int) -> bool {
    is_line(query, i) && p.contains_key(about(query, i))
}

/// Whether each field that is assigned has a value, of the events that are there.
pub(super) open spec fn given_there(ctx: Ctx, p: Picks) -> bool {
    forall|i: int, x: Text| #[trigger]
        defines(ctx.query, i, x) && is_there(ctx.query, p, i) ==> !(one(
            given_by(ctx, p, i),
        ) is Missing)
}

/// Whether the fields that a placeholder is assigned from are one key, of those that are there.
pub(super) open spec fn one_there(ctx: Ctx, p: Picks, x: Text) -> bool {
    forall|i: int, j: int| #[trigger]
        defines(ctx.query, i, x) && #[trigger] defines(ctx.query, j, x) && is_there(ctx.query, p, i)
            && is_there(ctx.query, p, j) ==> agree(given_by(ctx, p, i), given_by(ctx, p, j))
}

/// A line reads its variable alone, and a test names no placeholder.
proof fn lemma_reads_about(query: Query, p: Picks, i: int)
    requires
        ordinary_lines(query),
        is_line(query, i),
    ensures
        present(p, uses(line_at(query, i), false)) == is_there(query, p, i),
        is_test(query, i) ==> named(line_at(query, i)).len() == 0 && sides(line_at(query, i)).len()
            == 0,
        defined(line_at(query, i)) is Some ==> present(
            p,
            uses(sides(line_at(query, i))[0].1, false),
        ) == is_there(query, p, i),
{
    let part = line_at(query, i);
    let read = uses(part, false);
    let var = about(query, i);
    if defined(part) is Some {
        lemma_defined(part);
    } else {
        assert(is_test(query, i));
    }
    if defined(part) is None {
        let path = compared(part)->Some_0;
        assert(super::lone::own_line(part, path));
        super::lone::lemma_own_uses(part, var);
        if p.contains_key(var) {
            assert forall|k: int| 0 <= k < read.len() implies p.contains_key(
                (#[trigger] read[k]).var,
            ) by {}
        }
        if present(p, read) {
            assert(p.contains_key(read[0].var));
        }
    } else if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(read == uses(*a, false) + uses(*b, false));
        assert(named(part) == named(*a) + named(*b));
        match (a.is, b.is) {
            (Kind::Variable(x), Kind::Field(path)) => {
                assert(uses(*a, false) =~= Seq::empty());
                assert(uses(*b, false).len() == 1 && uses(*b, false)[0].var == path.of@);
                assert(read.len() == 1 && read[0].var == var);
            },
            _ => {
                assert(a.is is Field);
                assert(uses(*a, false).len() == 1 && uses(*a, false)[0].var == var);
                assert(uses(*b, false) =~= Seq::empty());
                assert(named(*a) =~= Seq::empty());
                assert(read.len() == 1 && read[0].var == var);
                if is_test(query, i) {
                    assert(named(*b) =~= Seq::empty());
                }
            },
        }
        if p.contains_key(var) {
            assert forall|k: int| 0 <= k < read.len() implies p.contains_key(
                (#[trigger] read[k]).var,
            ) by {}
        }
        if present(p, read) {
            assert(p.contains_key(read[0].var));
        }
        if defined(part) is Some {
            let other = uses(sides(part)[0].1, false);
            if present(p, other) {
                assert(p.contains_key(other[0].var));
            }
            if p.contains_key(var) {
                assert forall|k: int| 0 <= k < other.len() implies p.contains_key(
                    (#[trigger] other[k]).var,
                ) by {}
            }
        }
    }
}

// ---- What the placeholders hold
/// Whether the placeholders of the first `n` lines that are there, and no other, hold what one of
/// them assigns.
spec fn bound_there(ctx: Ctx, p: Picks, h: Held, n: int) -> bool {
    &&& forall|x: Text| #[trigger]
        h.values.contains_key(x) ==> exists|i: int|
            0 <= i < n && is_there(ctx.query, p, i) && #[trigger] holds_of(ctx, p, h, x, i)
    &&& forall|i: int, x: Text|
        0 <= i < n && #[trigger] defines(ctx.query, i, x) && is_there(ctx.query, p, i)
            ==> h.values.contains_key(x)
    &&& forall|i: int| #[trigger]
        h.by.contains(i) ==> 0 <= i < n && is_there(ctx.query, p, i) && exists|x: Text| #[trigger]
            holds_of(ctx, p, h, x, i)
}

/// One line more.
#[verifier::spinoff_prover]
proof fn lemma_there_step(ctx: Ctx, p: Picks, h: Held, n: int) -> (then: Held)
    requires
        bound_there(ctx, p, h, n),
        ordinary_lines(ctx.query),
        0 <= n < ctx.query.events@.len(),
    ensures
        bound_there(ctx, p, then, n + 1),
        then == match ctx.query.events@[n].says {
            Says::Part(part) => bind_ways(ctx, p, Map::empty(), h, n, sides(part)),
            _ => h,
        },
{
    if !is_line(ctx.query, n) {
        return h;
    }
    let part = line_at(ctx.query, n);
    let ways = sides(part);
    let then = bind_ways(ctx, p, Map::empty(), h, n, ways);
    reveal_with_fuel(bind_ways, 3);
    lemma_reads_about(ctx.query, p, n);
    if defined(part) is None {
        assert(is_test(ctx.query, n));
        assert(then == h);
        return h;
    }
    lemma_defined(part);
    let (x, path) = defined(part)->0;
    assert(defines(ctx.query, n, x));
    let other = ways[0].1;
    assert(ways.skip(1).len() == 0);
    if !is_there(ctx.query, p, n) {
        assert(!super::meaning::stages::events::ready(p, h, other));
        assert(then == h);
    } else if h.values.contains_key(x) {
        assert(then == h);
        assert forall|i: int, y: Text|
            0 <= i < n + 1 && #[trigger] defines(ctx.query, i, y) && is_there(
                ctx.query,
                p,
                i,
            ) implies h.values.contains_key(y) by {
            if i == n {
                assert(y == x);
            }
        }
    } else {
        assert(!h.by.contains(n));
        assert(super::meaning::stages::events::ready(p, h, other));
        lemma_aside(ctx, p, h, path);
        let q = asked_at(ctx, p, Map::empty(), h);
        assert(super::meaning::value(q, other, 0) == super::meaning::fields::field_value(q, path))
            by {
            lemma_field_worth(q, other, path, 0);
        }
        assert(holds_of(ctx, p, then, x, n));
        assert forall|y: Text| #[trigger] then.values.contains_key(y) implies exists|i: int|
            0 <= i < n + 1 && is_there(ctx.query, p, i) && #[trigger] holds_of(
                ctx,
                p,
                then,
                y,
                i,
            ) by {
            if y != x {
                assert(h.values.contains_key(y));
                let i = choose|i: int|
                    0 <= i < n && is_there(ctx.query, p, i) && #[trigger] holds_of(ctx, p, h, y, i);
                assert(holds_of(ctx, p, then, y, i));
            }
        }
        assert forall|i: int, y: Text|
            0 <= i < n + 1 && #[trigger] defines(ctx.query, i, y) && is_there(
                ctx.query,
                p,
                i,
            ) implies then.values.contains_key(y) by {
            if i == n {
                assert(y == x);
            }
        }
        assert forall|i: int| #[trigger] then.by.contains(i) implies 0 <= i < n + 1 && is_there(
            ctx.query,
            p,
            i,
        ) && exists|y: Text| #[trigger] holds_of(ctx, p, then, y, i) by {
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

/// The lines below `n` once.
proof fn lemma_there_once(ctx: Ctx, p: Picks, n: nat)
    requires
        ordinary_lines(ctx.query),
        n <= ctx.query.events@.len(),
    ensures
        bound_there(ctx, p, bind_lines(ctx, p, Map::empty(), none_held(), n), n as int),
    decreases n,
{
    if n > 0 {
        lemma_there_once(ctx, p, (n - 1) as nat);
        let h = bind_lines(ctx, p, Map::empty(), none_held(), (n - 1) as nat);
        let then = lemma_there_step(ctx, p, h, n - 1);
    }
}

/// The lines once more change nothing.
proof fn lemma_there_again(ctx: Ctx, p: Picks, h: Held, n: nat)
    requires
        bound_there(ctx, p, h, ctx.query.events@.len() as int),
        ordinary_lines(ctx.query),
        n <= ctx.query.events@.len(),
    ensures
        bind_lines(ctx, p, Map::empty(), h, n) == h,
    decreases n,
{
    if n > 0 {
        lemma_there_again(ctx, p, h, (n - 1) as nat);
        let i = n - 1;
        if is_line(ctx.query, i) {
            let part = line_at(ctx.query, i);
            reveal_with_fuel(bind_ways, 3);
            lemma_reads_about(ctx.query, p, i);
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

/// What the placeholders hold for some events.
proof fn lemma_there_bound(ctx: Ctx, p: Picks, rounds: nat)
    requires
        ordinary_lines(ctx.query),
        1 <= rounds,
    ensures
        bound_there(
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
        lemma_there_once(ctx, p, n);
    } else {
        lemma_there_bound(ctx, p, (rounds - 1) as nat);
        lemma_there_again(ctx, p, bind_rounds(ctx, p, Map::empty(), (rounds - 1) as nat), n);
    }
}

/// All lines hold of some events exactly where each test does that is about one of them, and the
/// fields of them that a placeholder is assigned from are one key.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lines_there(ctx: Ctx, p: Picks)
    requires
        ordinary_lines(ctx.query),
        given_there(ctx, p),
        keeps_case(ctx),
    ensures
        lines_hold(ctx, member_of(ctx, p)) <==> {
            &&& forall|i: int| #[trigger]
                is_test(ctx.query, i) && is_there(ctx.query, p, i) ==> line_holds(ctx, p, i)
            &&& forall|x: Text| #[trigger] one_there(ctx, p, x)
        },
        forall|x: Text| #[trigger]
            member_of(ctx, p).held.values.contains_key(x) ==> exists|i: int|
                is_there(ctx.query, p, i) && #[trigger] holds_of(
                    ctx,
                    p,
                    member_of(ctx, p).held,
                    x,
                    i,
                ),
        forall|i: int, x: Text| #[trigger]
            defines(ctx.query, i, x) && is_there(ctx.query, p, i) ==> member_of(
                ctx,
                p,
            ).held.values.contains_key(x),
{
    hide(holds);
    hide(given_by);
    hide(defined);
    hide(compared);
    let m = member_of(ctx, p);
    let n = ctx.query.events@.len();
    let h = m.held;
    if n == 0 {
        assert(forall|x: Text| #[trigger] one_there(ctx, p, x));
        assert(h == none_held());
        return;
    }
    lemma_there_bound(ctx, p, n);
    assert(asked_of(ctx, m) == asked_at(ctx, p, Map::empty(), h));
    assert forall|i: int, x: Text| #[trigger]
        defines(ctx.query, i, x) && is_there(ctx.query, p, i) implies h.values.contains_key(x)
        && known(h, named(line_at(ctx.query, i))) && present(p, uses(line_at(ctx.query, i), false))
        && line_holds(ctx, p, i) == agree(h.values[x], given_by(ctx, p, i)) by {
        lemma_defined(line_at(ctx.query, i));
        lemma_reads_about(ctx.query, p, i);
        let j = choose|j: int|
            0 <= j < n && is_there(ctx.query, p, j) && #[trigger] holds_of(ctx, p, h, x, j);
        assert(defines(ctx.query, j, x));
        lemma_again(ctx, p, h, i, x);
    }
    assert forall|i: int| #[trigger] is_test(ctx.query, i) implies known(
        h,
        named(line_at(ctx.query, i)),
    ) && present(p, uses(line_at(ctx.query, i), false)) == is_there(ctx.query, p, i)
        && !h.by.contains(i) by {
        lemma_reads_about(ctx.query, p, i);
        if h.by.contains(i) {
            let x = choose|x: Text| #[trigger] holds_of(ctx, p, h, x, i);
            assert(defines(ctx.query, i, x));
        }
    }
    if lines_hold(ctx, m) {
        assert forall|i: int, x: Text| #[trigger]
            defines(ctx.query, i, x) && is_there(ctx.query, p, i) implies agree(
            h.values[x],
            given_by(ctx, p, i),
        ) by {
            assert(ctx.query.events@[i].says is Part);
            if h.by.contains(i) {
                let y = choose|y: Text| #[trigger] holds_of(ctx, p, h, y, i);
                assert(defines(ctx.query, i, y));
                assert(y == x);
            } else {
                assert(line_holds(ctx, p, i));
            }
        }
        assert forall|i: int| #[trigger]
            is_test(ctx.query, i) && is_there(ctx.query, p, i) implies line_holds(ctx, p, i) by {
            assert(ctx.query.events@[i].says is Part);
        }
        assert forall|x: Text| #[trigger] one_there(ctx, p, x) by {}
    }
    if (forall|i: int| #[trigger]
        is_test(ctx.query, i) && is_there(ctx.query, p, i) ==> line_holds(ctx, p, i)) && (forall|
        x: Text,
    | #[trigger]
        one_there(ctx, p, x)) {
        assert forall|i: int|
            0 <= i < n && (#[trigger] ctx.query.events@[i]).says is Part && !h.by.contains(i)
                && present(p, uses(line_at(ctx.query, i), false)) implies holds(
            asked_of(ctx, m),
            line_at(ctx.query, i),
            0,
        ) by {
            assert(is_line(ctx.query, i));
            lemma_reads_about(ctx.query, p, i);
            if defined(line_at(ctx.query, i)) is None {
                assert(is_test(ctx.query, i));
            } else {
                let x = defined(line_at(ctx.query, i))->Some_0.0;
                assert(defines(ctx.query, i, x));
                let j = choose|j: int|
                    0 <= j < n && is_there(ctx.query, p, j) && #[trigger] holds_of(ctx, p, h, x, j);
                assert(one_there(ctx, p, x));
                assert(defines(ctx.query, j, x));
            }
            assert(line_holds(ctx, p, i));
        }
    }
}

// ---- What the joins ask
/// Whether the lines were handed on to the inputs, for the events that are there: each filter and
/// placeholder of an input is of a line about its variable and says what the line does, and the
/// filter of a zero value stands on an event that is there.
pub(super) open spec fn handed_there(
    l: Lowering,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    of: Lines,
    p: Picks,
) -> bool {
    let names = l.placeholders.entries();
    &&& forall|a: int, k: int|
        #![trigger (of.filters)(a, k)]
        0 <= a < chain.len() && 0 <= k < feds[a].tests.len() ==> match (of.filters)(a, k) {
            Sifts::Line(i) | Sifts::Again(i) => about(ctx.query, i) == vars[a] && (p.contains_key(
                vars[a],
            ) ==> sifts_so(
                l,
                ctx,
                chain,
                of,
                p,
                a,
                (of.filters)(a, k),
                (feds[a].hold)(k, p[vars[a]]),
            )),
            Sifts::Zero(y) => asks_zero(ctx, y) && p.contains_key(vars[a]) && (one_there(ctx, p, y)
                ==> (feds[a].hold)(k, p[vars[a]]) == !zero_held(member_of(ctx, p).held, y))
                && exists|i: int| is_there(ctx.query, p, i) && #[trigger] defines(ctx.query, i, y),
        }
    &&& forall|n: int, a: int|
        0 <= n < names.len() && 0 <= a < chain.len() && #[trigger] given_to(l, chain, n, a)
            ==> defines(ctx.query, (of.gives)(n, a), names[n].0@) && about(
            ctx.query,
            (of.gives)(n, a),
        ) == vars[a] && (p.contains_key(vars[a]) ==> (x.held)(n, a, p[vars[a]]) == given_by(
            ctx,
            p,
            (of.gives)(n, a),
        ))
}

/// Some events meet the section where their lines hold and no placeholder of `match` has its zero
/// value: no two are one event, and there is no entity.
proof fn lemma_meets_there(ctx: Ctx, p: Picks)
    requires
        plain_query(ctx),
        p != Map::<Text, Bound>::empty(),
    ensures
        stands(ctx, member_of(ctx, p)) == (lines_hold(ctx, member_of(ctx, p)) && forall|y: Text|
         #[trigger]
            asks_zero(ctx, y) && member_of(ctx, p).held.values.contains_key(y) ==> !zero_held(
                member_of(ctx, p).held,
                y,
            )),
{
    hide(asks_zero);
    hide(zero_held);
    hide(lines_hold);
    let m = member_of(ctx, p);
    lemma_zeros(ctx, m.held);
    assert(apart(ctx, p));
    assert(times_fit(ctx, p)) by {
        let all = variables(ctx.query);
        assert forall|g: int| 0 <= g < all.len() implies !(
        super::meaning::stages::events::source_of(ctx, #[trigger] all[g]) is Graph) by {
            assert(all.contains(all[g]));
        }
    }
}

/// Some events, with or without those that may be absent, meet the section exactly where the
/// filters of each hold and each two of them agree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_partly(
    l: Lowering,
    events: Events,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    of: Lines,
    p: Picks,
)
    requires
        plain_query(ctx),
        ordinary_lines(ctx.query),
        given_there(ctx, p),
        p != Map::<Text, Bound>::empty(),
        vars.len() == chain.len(),
        feds.len() == chain.len(),
        vars.no_duplicates(),
        events.pairs@.len() == 0,
        forall|k: int| 0 < k < chain.len() ==> (#[trigger] chain[k]).1@.len() == 0,
        has_lines(l, events, ctx, chain, feds, of),
        handed_there(l, ctx, chain, vars, feds, x, of, p),
    ensures
        stands(ctx, member_of(ctx, p)) == (holds_there(vars, held_by(vars, feds), p)
            && agreed_there(l, events, chain, vars, x, p)),
{
    hide(line_holds);
    hide(given_by);
    hide(zero_held);
    hide(asks_zero);
    hide(stands);
    hide(plain_query);
    hide(member_of);
    hide(given_to);
    hide(lines_hold);
    hide(given_there);
    hide(ordinary_lines);
    hide(defined);
    hide(compared);
    let m = member_of(ctx, p);
    let names = l.placeholders.entries();
    let hold = held_by(vars, feds);
    assert(keeps_case(ctx)) by {
        reveal(plain_query);
    }
    lemma_meets_there(ctx, p);
    lemma_lines_there(ctx, p);
    assert forall|i: int| #[trigger] is_test(ctx.query, i) implies named(
        line_at(ctx.query, i),
    ).len() == 0 by {
        lemma_reads_about(ctx.query, p, i);
    }
    let sifted = forall|a: int, k: int|
        0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && p.contains_key(vars[a])
            ==> #[trigger] (feds[a].hold)(k, p[vars[a]]);
    assert(holds_there(vars, hold, p) == sifted) by {
        if holds_there(vars, hold, p) {
            assert forall|a: int, k: int|
                0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && p.contains_key(
                    vars[a],
                ) implies #[trigger] (feds[a].hold)(k, p[vars[a]]) by {
                assert(hold(vars[a], p[vars[a]]));
                assert(own_hold(feds[a])(p[vars[a]]));
            }
        }
        if sifted {
            assert forall|j: int|
                0 <= j < vars.len() && p.dom().contains(#[trigger] vars[j]) implies hold(
                vars[j],
                p[vars[j]],
            ) by {
                assert forall|i: int| 0 <= i < vars.len() && #[trigger] vars[i] == vars[j] implies (
                own_hold(feds[i])(p[vars[j]])) by {
                    assert(p.contains_key(vars[i]));
                }
            }
        }
    }
    if stands(ctx, m) {
        assert forall|a: int, k: int|
            0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && p.contains_key(
                vars[a],
            ) implies #[trigger] (feds[a].hold)(k, p[vars[a]]) by {
            match (of.filters)(a, k) {
                Sifts::Line(i) => {
                    assert(is_test(ctx.query, i));
                },
                Sifts::Again(i) => {
                    let h = (feds[a].hold)(k, p[vars[a]]);
                    let n = choose|n: int| #[trigger] again_so(l, ctx, chain, of, p, a, i, h, n);
                    assert(given_to(l, chain, n, a));
                    assert(one_there(ctx, p, names[n].0@));
                    assert(defines(ctx.query, (of.gives)(n, a), names[n].0@));
                },
                Sifts::Zero(y) => {
                    assert(one_there(ctx, p, y));
                    assert(asks_zero(ctx, y));
                },
            }
        }
        assert forall|n: int, a: int, b: int|
            0 <= n < names.len() && 0 <= a < chain.len() && 0 <= b < chain.len()
                && #[trigger] given_to(l, chain, n, a) && #[trigger] given_to(l, chain, n, b)
                && p.dom().contains(vars[a]) && p.dom().contains(vars[b]) implies agree(
            (x.held)(n, a, p[vars[a]]),
            (x.held)(n, b, p[vars[b]]),
        ) by {
            assert(one_there(ctx, p, names[n].0@));
            assert(defines(ctx.query, (of.gives)(n, a), names[n].0@));
            assert(defines(ctx.query, (of.gives)(n, b), names[n].0@));
        }
    }
    if sifted && agreed_there(l, events, chain, vars, x, p) {
        assert forall|i: int| #[trigger]
            is_test(ctx.query, i) && is_there(ctx.query, p, i) implies line_holds(ctx, p, i) by {
            assert(sifted_by(feds, of, Sifts::Line(i)));
            let (a, k) = choose|a: int, k: int|
                0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k)
                    == Sifts::Line(i);
            assert((feds[a].hold)(k, p[vars[a]]));
        }
        assert forall|y: Text| #[trigger] one_there(ctx, p, y) by {
            assert forall|i: int, j: int| #[trigger]
                defines(ctx.query, i, y) && #[trigger] defines(ctx.query, j, y) && is_there(
                    ctx.query,
                    p,
                    i,
                ) && is_there(ctx.query, p, j) implies agree(
                given_by(ctx, p, i),
                given_by(ctx, p, j),
            ) by {
                let (n, a) = lemma_line_given(l, ctx, chain, vars, feds, x, of, p, i, y);
                let (o, b) = lemma_line_given(l, ctx, chain, vars, feds, x, of, p, j, y);
                assert(n == o) by {
                    assert(names[n].0@ == names[o].0@);
                }
                assert(given_to(l, chain, n, a) && given_to(l, chain, n, b));
                assert(agree((x.held)(n, a, p[vars[a]]), (x.held)(n, b, p[vars[b]])));
            }
        }
        assert forall|y: Text| #[trigger]
            asks_zero(ctx, y) && m.held.values.contains_key(y) implies !zero_held(m.held, y) by {
            let i = choose|i: int|
                is_there(ctx.query, p, i) && #[trigger] holds_of(ctx, p, m.held, y, i);
            assert(defines(ctx.query, i, y));
            assert(assigns(ctx.query, y));
            assert(sifted_by(feds, of, Sifts::Zero(y)));
            let (a, k) = choose|a: int, k: int|
                0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k)
                    == Sifts::Zero(y);
            assert(one_there(ctx, p, y));
            assert((feds[a].hold)(k, p[vars[a]]));
        }
    }
}

/// A line that assigns a placeholder gives what an input of its variable holds of it, where the
/// filters hold.
#[verifier::spinoff_prover]
proof fn lemma_line_given(
    l: Lowering,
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
        vars.len() == chain.len(),
        feds.len() == chain.len(),
        defines(ctx.query, i, y),
        is_there(ctx.query, p, i),
        handed_there(l, ctx, chain, vars, feds, x, of, p),
        exists|n: int, a: int| #[trigger] gives_at(l, chain, feds, of, i, y, n, a),
        forall|n: int, m: int|
            0 <= n < l.placeholders.entries().len() && 0 <= m < l.placeholders.entries().len() && (
            #[trigger] l.placeholders.entries()[n]).0@ == (
            #[trigger] l.placeholders.entries()[m]).0@ ==> n == m,
        forall|a: int, k: int|
            0 <= a < feds.len() && 0 <= k < feds[a].tests.len() && p.contains_key(vars[a])
                ==> #[trigger] (feds[a].hold)(k, p[vars[a]]),
    ensures
        0 <= at.0 < l.placeholders.entries().len(),
        0 <= at.1 < chain.len(),
        l.placeholders.entries()[at.0].0@ == y,
        given_to(l, chain, at.0, at.1),
        p.contains_key(vars[at.1]),
        agree((x.held)(at.0, at.1, p[vars[at.1]]), given_by(ctx, p, i)),
{
    hide(given_by);
    hide(given_to);
    hide(defined);
    hide(compared);
    hide(zero_held);
    hide(member_of);
    hide(asks_zero);
    let names = l.placeholders.entries();
    let (n, a) = choose|n: int, a: int| #[trigger] gives_at(l, chain, feds, of, i, y, n, a);
    if (of.gives)(n, a) != i {
        let k = choose|k: int|
            0 <= k < feds[a].tests.len() && #[trigger] (of.filters)(a, k) == Sifts::Again(i);
        assert((feds[a].hold)(k, p[vars[a]]));
        assert(sifts_so(l, ctx, chain, of, p, a, (of.filters)(a, k), true));
        let o = choose|o: int| #[trigger] again_so(l, ctx, chain, of, p, a, i, true, o);
        assert(names[o].0@ == names[n].0@) by {
            reveal(defined);
        }
        assert(o == n);
    }
    (n, a)
}

} // verus!
