//! The lines that say something of the event of one variable alone.
//!
//! Such a line compares a field of one event variable with a literal or a regular expression by
//! `=` or `!=`, or is `or` or `not` of such ([`reads_only`], [`own_line`]). What it says is the
//! same whatever the other events are ([`lemma_own_holds`]).
//!
//! Ghost only.

use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::{Kind, Part, Path, Sign};
use vstd::prelude::*;

use super::boxed::told_each;
use super::expr::plain_literal;
use super::marked::names_in;
use super::meaning::asked::{Asked, Typing};
use super::meaning::fields::{field_value, path_type, seen};
use super::meaning::stages::events::{Bound, Ctx, Held, Picks, asked_at};
use super::meaning::stages::reads::{Use, named, sides, uses, variables};
use super::meaning::{
    atom, case_of_sides, eaches, eaches_of, grouped_side, holds, leaf, literal_found, pattern_of,
    same, tested, told, typing, value_in,
};
use super::parts::{children, lemma_child_below, lemma_preorder, preorder, preorders};
use super::sorting::line_covered;
use super::stood::{lemma_field_worth, of_event};

verus! {

/// Whether a part, for all but the parts in it, reads nothing but the event of a variable.
pub(super) open spec fn node_reads(part: Part, v: Text) -> bool {
    match part.is {
        Kind::Field(path) => of_event(path) && path.of@ == v,
        Kind::Text(_) | Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) | Kind::Bool(_) => true,
        Kind::Or(_) | Kind::Not(_) => true,
        Kind::Compare(a, sign, b, _) => a.is is Field && plain_literal(*b) && (sign is Eq
            || sign is Ne),
        _ => false,
    }
}

/// Whether a part and each part in it does.
pub(super) open spec fn reads_only(part: Part, v: Text) -> bool
    decreases part,
{
    &&& node_reads(part, v)
    &&& forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> reads_only(
            #[trigger] children(part)[i],
            v,
        )
}

proof fn lemma_child_reads(part: Part, v: Text, i: int)
    requires
        reads_only(part, v),
        0 <= i < children(part).len(),
    ensures
        reads_only(children(part)[i], v),
        is_smaller_than(children(part)[i], part),
{
    lemma_child_below(part, i);
}

/// So does each part of its preorder.
pub(super) proof fn lemma_nodes_read(part: Part, v: Text)
    requires
        reads_only(part, v),
    ensures
        forall|k: int|
            0 <= k < preorder(part).len() ==> node_reads(#[trigger] preorder(part)[k], v),
    decreases part, 1nat, 0nat,
{
    lemma_preorder(part);
    lemma_under_read(part, v, children(part).len());
    assert(children(part).take(children(part).len() as int) =~= children(part));
}

proof fn lemma_under_read(part: Part, v: Text, n: nat)
    requires
        reads_only(part, v),
        n <= children(part).len(),
    ensures
        forall|k: int|
            0 <= k < preorders(children(part).take(n as int)).len() ==> node_reads(
                #[trigger] preorders(children(part).take(n as int))[k],
                v,
            ),
    decreases part, 0nat, n,
{
    let some = children(part).take(n as int);
    if n > 0 {
        lemma_under_read(part, v, (n - 1) as nat);
        lemma_child_reads(part, v, n - 1);
        lemma_nodes_read(children(part)[n - 1], v);
        assert(some.drop_last() =~= children(part).take(n - 1));
        assert(some.last() == children(part)[n - 1]);
        let less = preorders(children(part).take(n - 1));
        let last = preorder(children(part)[n - 1]);
        assert(preorders(some) == less + last);
        assert forall|k: int| 0 <= k < preorders(some).len() implies node_reads(
            #[trigger] preorders(some)[k],
            v,
        ) by {
            if k < less.len() {
                assert(preorders(some)[k] == less[k]);
            } else {
                assert(preorders(some)[k] == last[k - less.len()]);
            }
        }
    }
}

/// Whether a line is a test of the event of a field's variable alone, of a kind that is proved.
pub(super) open spec fn own_line(part: Part, path: Path) -> bool {
    &&& part.is is Compare || part.is is Or || part.is is Not
    &&& reads_only(part, path.of@)
    &&& uses(part, false).len() > 0
    &&& exists|k: int|
        0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is == Kind::Field(path)
    &&& of_event(path)
    &&& line_covered(part)
}

/// The field by which a line of one variable is known.
pub(super) open spec fn field_of(part: Part) -> Option<Path> {
    if exists|path: Path| own_line(part, path) {
        Some(choose|path: Path| own_line(part, path))
    } else {
        None
    }
}

/// A test reads its variable, names no placeholder and assigns none.
pub(super) proof fn lemma_own_uses(part: Part, v: Text)
    requires
        reads_only(part, v),
        part.is is Compare || part.is is Or || part.is is Not,
    ensures
        forall|k: int|
            0 <= k < uses(part, false).len() ==> (#[trigger] uses(part, false)[k]).var == v,
        named(part) =~= Seq::empty(),
        sides(part) =~= Seq::empty(),
    decreases part,
{
    match part.is {
        Kind::Compare(a, sign, b, _) => {
            assert(children(part)[0] == *a && children(part)[1] == *b);
            lemma_child_reads(part, v, 0);
            lemma_child_reads(part, v, 1);
            assert(uses(*a, false).len() == 1 && uses(*a, false)[0].var == v);
            assert(uses(*b, false) =~= Seq::empty());
            assert(named(*a) =~= Seq::empty());
            assert(named(*b) =~= Seq::empty());
        },
        Kind::Not(of) => {
            assert(children(part)[0] == *of);
            lemma_child_reads(part, v, 0);
            if of.is is Compare || of.is is Or || of.is is Not {
                lemma_own_uses(*of, v);
            } else {
                lemma_leaf_uses(*of, v);
            }
        },
        Kind::Or(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies all_of(
                uses(#[trigger] parts@[i], false),
                v,
            ) && named(parts@[i]) == Seq::<Text>::empty() by {
                lemma_child_reads(part, v, i);
                let of = parts@[i];
                if of.is is Compare || of.is is Or || of.is is Not {
                    lemma_own_uses(of, v);
                    assert(named(of) =~= Seq::<Text>::empty());
                } else {
                    lemma_leaf_uses(of, v);
                    assert(named(of) =~= Seq::<Text>::empty());
                }
            }
            lemma_or_uses(parts@, v);
        },
        _ => {},
    }
}

proof fn lemma_leaf_uses(part: Part, v: Text)
    requires
        reads_only(part, v),
        !(part.is is Compare || part.is is Or || part.is is Not),
    ensures
        forall|k: int|
            0 <= k < uses(part, false).len() ==> (#[trigger] uses(part, false)[k]).var == v,
        named(part) =~= Seq::empty(),
{
}

spec fn all_of(read: Seq<Use>, v: Text) -> bool {
    forall|k: int| 0 <= k < read.len() ==> (#[trigger] read[k]).var == v
}

proof fn lemma_flat_of(each: Seq<Seq<Use>>, v: Text)
    requires
        forall|i: int| 0 <= i < each.len() ==> all_of(#[trigger] each[i], v),
    ensures
        all_of(each.flatten(), v),
    decreases each.len(),
{
    if each.len() > 0 {
        assert(all_of(each.first(), v)) by {
            assert(each.first() == each[0]);
        }
        assert forall|i: int| 0 <= i < each.drop_first().len() implies all_of(
            #[trigger] each.drop_first()[i],
            v,
        ) by {
            assert(each.drop_first()[i] == each[i + 1]);
        }
        lemma_flat_of(each.drop_first(), v);
        assert(each.flatten() == each.first() + each.drop_first().flatten());
    }
}

broadcast proof fn lemma_flat_var(each: Seq<Seq<Use>>, v: Text)
    requires
        forall|i: int| 0 <= i < each.len() ==> all_of(#[trigger] each[i], v),
    ensures
        #[trigger] all_of(each.flatten(), v),
{
    lemma_flat_of(each, v);
}

broadcast proof fn lemma_flat_empty<A>(each: Seq<Seq<A>>)
    requires
        forall|i: int| 0 <= i < each.len() ==> #[trigger] each[i] == Seq::<A>::empty(),
    ensures
        #[trigger] each.flatten() == Seq::<A>::empty(),
    decreases each.len(),
{
    if each.len() > 0 {
        assert(each.first() == Seq::<A>::empty());
        lemma_flat_empty(each.drop_first());
        assert(each.flatten() =~= Seq::<A>::empty());
    }
}

proof fn lemma_or_uses(parts: Seq<Part>, v: Text)
    requires
        forall|i: int|
            0 <= i < parts.len() ==> all_of(uses(#[trigger] parts[i], false), v) && named(parts[i])
                == Seq::<Text>::empty(),
    ensures
        all_of(super::meaning::stages::reads::uses_list(parts, false), v),
        super::meaning::stages::reads::named_list(parts) =~= Seq::empty(),
{
    broadcast use {lemma_flat_var, lemma_flat_empty};

    assert(all_of(super::meaning::stages::reads::uses_list(parts, false), v));
    assert(super::meaning::stages::reads::named_list(parts) =~= Seq::empty());
}

/// No part of it names a placeholder.
pub(super) proof fn lemma_no_names(all: Seq<Part>)
    requires
        forall|k: int| 0 <= k < all.len() ==> !((#[trigger] all[k]).is is Variable),
    ensures
        names_in(all).len() == 0,
    decreases all.len(),
{
    if all.len() > 0 {
        assert(all.last() == all[all.len() - 1]);
        assert forall|k: int| 0 <= k < all.drop_last().len() implies !((
        #[trigger] all.drop_last()[k]).is is Variable) by {
            assert(all.drop_last()[k] == all[k]);
        }
        lemma_no_names(all.drop_last());
    }
}

/// Whether two askings differ only in what other variables are.
spec fn alike(q: Asked, u: Asked, v: Text) -> bool {
    &&& u == (Asked { of: u.of, held: u.held, typed: u.typed, ..q })
    &&& seen(q, v) == seen(u, v)
    &&& !q.grouped
    &&& q.totals == Map::<opentide_core::ByteSpan, Value>::empty()
}

/// A box is told the same of such a part.
#[verifier::spinoff_prover]
proof fn lemma_own_told(q: Asked, u: Asked, part: Part, v: Text)
    requires
        alike(q, u, v),
        reads_only(part, v),
    ensures
        told(q, part) == told(u, part),
    decreases part, 1nat, 0int,
{
    hide(field_value);
    match part.is {
        Kind::Field(path) => {
            assert(!super::meaning::bare_beside_events(q, path));
            assert(!super::meaning::bare_beside_events(u, path));
            assert(field_value(q, path) == field_value(u, path)) by {
                reveal(field_value);
            }
        },
        Kind::Or(parts) => {
            lemma_list_told(q, u, part, v, parts@.len() as int);
            assert(parts@.take(parts@.len() as int) =~= parts@);
            lemma_listed(q, parts@);
            lemma_listed(u, parts@);
        },
        Kind::Not(of) => {
            assert(children(part)[0] == *of);
            lemma_child_reads(part, v, 0);
            lemma_own_told(q, u, *of, v);
        },
        Kind::Compare(a, _, b, _) => {
            assert(children(part)[0] == *a && children(part)[1] == *b);
            lemma_child_reads(part, v, 0);
            lemma_child_reads(part, v, 1);
            lemma_own_told(q, u, *a, v);
            lemma_own_told(q, u, *b, v);
        },
        _ => {},
    }
}

proof fn lemma_list_told(q: Asked, u: Asked, part: Part, v: Text, n: int)
    requires
        alike(q, u, v),
        reads_only(part, v),
        0 <= n <= children(part).len(),
    ensures
        told_each(q, children(part).take(n)) == told_each(u, children(part).take(n)),
    decreases part, 0nat, n,
{
    if n > 0 {
        let parts = children(part);
        lemma_list_told(q, u, part, v, n - 1);
        lemma_child_reads(part, v, n - 1);
        lemma_own_told(q, u, parts[n - 1], v);
        assert(parts.take(n).drop_last() =~= parts.take(n - 1));
        assert(parts.take(n).last() == parts[n - 1]);
    }
}

/// A list of parts is told what each of them is.
proof fn lemma_listed(q: Asked, parts: Seq<Part>)
    ensures
        super::meaning::told_list(q, parts) == told_each(q, parts),
{
    broadcast use super::boxed::lemma_flat;

    assert(super::meaning::told_list(q, parts) =~= told_each(q, parts));
}

/// A field or a literal has one value to both.
#[verifier::spinoff_prover]
proof fn lemma_own_value(q: Asked, u: Asked, part: Part, v: Text, depth: nat)
    requires
        alike(q, u, v),
        reads_only(part, v),
        !(part.is is Compare || part.is is Or || part.is is Not),
    ensures
        holds(q, part, depth) == holds(u, part, depth),
        value_in(q, part, depth, None) == value_in(u, part, depth, None),
        typing(q, part) == typing(u, part),
{
    hide(told);
    lemma_own_told(q, u, part, v);
    if let Kind::Field(path) = part.is {
        assert(!super::meaning::bare_beside_events(q, path));
        assert(!super::meaning::bare_beside_events(u, path));
        assert(field_value(q, path) == field_value(u, path));
        assert(path_type(q, path) == path_type(u, path));
    }
}

/// What `=` or `!=` of a field and a literal or a regular expression is.
spec fn verdict(q: Asked, a: Part, sign: Sign, b: Part, nocase: bool, depth: nat) -> bool {
    let x = value_in(q, a, depth + 1, None);
    let y = value_in(q, b, depth + 1, None);
    let types = (typing(q, a), typing(q, b));
    let case = case_of_sides(q, nocase, types.0, types.1);
    let found = if b.is is Regex {
        literal_found(pattern_of(b), x, case)
    } else {
        same(types.0 is Enum && types.1 is Enum, x, y, case)
    };
    if sign == Sign::Eq {
        found
    } else {
        !found
    }
}

/// A comparison holds where it does as a test.
#[verifier::spinoff_prover]
proof fn lemma_holds_tested(q: Asked, part: Part, depth: nat)
    requires
        part.is is Compare,
        depth < super::meaning::depth_limit(),
    ensures
        holds(q, part, depth) == tested(q, part, depth),
{
}

/// A test without `any` and `all` is one test.
#[verifier::spinoff_prover]
proof fn lemma_tested_atom(q: Asked, part: Part, depth: nat)
    requires
        eaches_of(part).len() == 0,
    ensures
        tested(q, part, depth) == atom(q, part, depth, None),
{
}

/// That test of a field and a literal by `=` or `!=`.
#[verifier::spinoff_prover]
proof fn lemma_atom_verdict(q: Asked, part: Part, depth: nat)
    requires
        part.is matches Kind::Compare(a, sign, b, _) && a.is is Field && plain_literal(*b) && (
        sign is Eq || sign is Ne),
    ensures
        part.is matches Kind::Compare(a, sign, b, nocase) && atom(q, part, depth, None) == verdict(
            q,
            *a,
            sign,
            *b,
            nocase,
            depth,
        ),
{
    hide(typing);
    hide(same);
    hide(literal_found);
    hide(case_of_sides);
    hide(pattern_of);
    hide(super::meaning::ordered);
    hide(super::meaning::grouped_holds);
    hide(super::meaning::instant);
    hide(super::meaning::boxed_as_at);
}

#[verifier::spinoff_prover]
proof fn lemma_verdict(q: Asked, part: Part, v: Text, depth: nat)
    requires
        reads_only(part, v),
        part.is is Compare,
        depth < super::meaning::depth_limit(),
    ensures
        part.is matches Kind::Compare(a, sign, b, nocase) && holds(q, part, depth) == verdict(
            q,
            *a,
            sign,
            *b,
            nocase,
            depth,
        ),
{
    hide(verdict);
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(eaches(*a) =~= Seq::empty());
        assert(eaches(*b) =~= Seq::empty());
        assert(eaches_of(part) =~= Seq::empty());
        lemma_holds_tested(q, part, depth);
        lemma_tested_atom(q, part, depth);
        lemma_atom_verdict(q, part, depth);
    }
}

/// A comparison of such a field with a literal holds of both or of neither.
#[verifier::spinoff_prover]
proof fn lemma_own_compare(q: Asked, u: Asked, part: Part, v: Text, depth: nat)
    requires
        alike(q, u, v),
        reads_only(part, v),
        part.is is Compare,
        depth < super::meaning::depth_limit(),
    ensures
        holds(q, part, depth) == holds(u, part, depth),
{
    hide(holds);
    hide(value_in);
    hide(typing);
    lemma_verdict(q, part, v, depth);
    lemma_verdict(u, part, v, depth);
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(children(part)[0] == *a && children(part)[1] == *b);
        lemma_child_reads(part, v, 0);
        lemma_child_reads(part, v, 1);
        lemma_own_value(q, u, *a, v, depth + 1);
        lemma_own_value(q, u, *b, v, depth + 1);
    }
}

/// So a line says of the choice what it says of the event of its variable.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_own_holds(
    ctx: Ctx,
    p: Picks,
    h: Held,
    r: Picks,
    g: Held,
    part: Part,
    v: Text,
    depth: nat,
)
    requires
        reads_only(part, v),
        part.is is Compare || part.is is Or || part.is is Not,
        p.contains_key(v),
        r.contains_key(v),
        p[v] == r[v],
    ensures
        holds(asked_at(ctx, p, Map::empty(), h), part, depth) == holds(
            asked_at(ctx, r, Map::empty(), g),
            part,
            depth,
        ),
    decreases part,
{
    let q = asked_at(ctx, p, Map::empty(), h);
    let u = asked_at(ctx, r, Map::empty(), g);
    super::handing::lemma_seen_own(ctx, variables(ctx.query), p, r, v);
    assert(seen(q, v) == seen(u, v));
    if depth >= super::meaning::depth_limit() {
        lemma_own_told(q, u, part, v);
    } else {
        match part.is {
            Kind::Compare(_, _, _, _) => {
                lemma_own_compare(q, u, part, v, depth);
            },
            Kind::Not(of) => {
                assert(children(part)[0] == *of);
                lemma_child_reads(part, v, 0);
                if of.is is Compare || of.is is Or || of.is is Not {
                    lemma_own_holds(ctx, p, h, r, g, *of, v, depth + 1);
                } else {
                    lemma_own_value(q, u, *of, v, depth + 1);
                }
            },
            Kind::Or(parts) => {
                assert forall|i: int| 0 <= i < parts@.len() implies holds(q, parts@[i], depth + 1)
                    == holds(u, #[trigger] parts@[i], depth + 1) by {
                    lemma_child_reads(part, v, i);
                    let of = parts@[i];
                    if of.is is Compare || of.is is Or || of.is is Not {
                        lemma_own_holds(ctx, p, h, r, g, of, v, depth + 1);
                    } else {
                        lemma_own_value(q, u, of, v, depth + 1);
                    }
                }
            },
            _ => {},
        }
    }
}

} // verus!
