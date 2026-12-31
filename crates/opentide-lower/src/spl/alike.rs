//! Rows that differ in nothing an expression reads: each column holds the same in both, and a box
//! is given the same row. A module's row keeps a column that was set to nothing, and the meaning's
//! has it no more (`stages::rows::put`), so what a later part of the same stage asks is asked of
//! two such rows.
//!
//! What is proved: an expression gives the same on both ([`lemma_alike_made`]), and is within what
//! is proved on both or on neither ([`lemma_alike_reach`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::text::{digits_value, joined, leading, read_number, split};
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::cells::lemma_same_filter;
use super::expression::reach::{chain_reached, in_reach, operands_reached, told_reach};
use super::expression::{told_made, told_truth};
use super::meaning::calls;
use super::meaning::calls::times;
use super::meaning::terms::{Unit, ahead_at, moved, run, steady};
use super::meaning::values::operators::{
    among, chained, compared, concatenated, holds, joined_by, negated, nothing,
};
use super::meaning::values::typing::{checked, known};
use super::meaning::values::{
    Made, Ty, boxed, call_made, call_of, element_name, first_type, flattened, gathered, inside,
    macro_args, macro_name, made, mapped, name_made, named, one_field, parts_made, pointed,
    read_values, settled, truth, unread_box, values_of,
};
use super::meaning::{On, field, place_of, plain as as_splunk_has, read, whole_row, zone_of};
use super::pins::is_read;
use super::plain::{Expr, Join, Read, Says};

verus! {

/// Whether two rows, asked the same, are one to every expression.
#[verifier::opaque]
pub(in crate::spl) open spec fn alike(a: On, b: On) -> bool {
    &&& b == (On { row: b.row, ..a })
    &&& forall|n: Text| #[trigger] read(a, place_of(a.cols, n)) == read(b, place_of(a.cols, n))
    &&& whole_row(a) == whole_row(b)
}

/// Two rows that hold the same in every column that a search may read are.
pub(in crate::spl) proof fn lemma_alike(a: On, b: On)
    requires
        b == (On { row: b.row, ..a }),
        forall|n: Text| is_read(n) ==> #[trigger] read(a, n) == read(b, n),
        whole_row(a) == whole_row(b),
    ensures
        alike(a, b),
{
    reveal(alike);
    super::pins::lemma_places_read(a.cols);
}

proof fn lemma_alike_fields(a: On, b: On)
    requires
        alike(a, b),
    ensures
        forall|n: Text| #[trigger] field(a, n) == field(b, n),
        a.env == b.env,
        a.own == b.own,
        a.now == b.now,
        a.zone == b.zone,
        a.cols == b.cols,
        a.held == b.held,
        whole_row(a) == whole_row(b),
{
    reveal(alike);
    assert forall|n: Text| #[trigger] field(a, n) == field(b, n) by {
        assert(read(a, place_of(a.cols, n)) == read(b, place_of(a.cols, n)));
    }
}

proof fn lemma_alike_inside(a: On, b: On, name: Text, v: Value)
    requires
        alike(a, b),
    ensures
        alike(inside(a, name, v), inside(b, name, v)),
{
    reveal(alike);
    let (x, y) = (inside(a, name, v), inside(b, name, v));
    assert forall|n: Text| #[trigger]
        read(x, place_of(x.cols, n)) == read(y, place_of(x.cols, n)) by {
        assert(place_of(x.cols, n) == place_of(a.cols, n));
        assert(read(a, place_of(a.cols, n)) == read(b, place_of(a.cols, n)));
    }
}

proof fn lemma_alike_pointed(a: On, b: On, so_far: Made, rest: Seq<Text>)
    requires
        alike(a, b),
    ensures
        pointed(a, so_far, rest) == pointed(b, so_far, rest),
    decreases rest.len(),
{
    hide(field);
    hide(concatenated);
    hide(read_number);
    hide(joined);
    lemma_alike_fields(a, b);
    if rest.len() > 0 {
        assert(field(a, rest[0]) == field(b, rest[0]));
        let next = concatenated(so_far, Made { v: field(a, rest[0]), ty: Ty::Field });
        lemma_alike_pointed(a, b, next, rest.skip(1));
    }
}

proof fn lemma_alike_reads(a: On, b: On, reads: Seq<Read>, n: nat)
    requires
        alike(a, b),
    ensures
        read_values(a, reads, n) == read_values(b, reads, n),
    decreases n,
{
    hide(field);
    lemma_alike_fields(a, b);
    if 0 < n <= reads.len() {
        lemma_alike_reads(a, b, reads, (n - 1) as nat);
        if let Read::Name(name) = reads[n - 1] {
            assert(field(a, name@) == field(b, name@));
        }
    }
}

proof fn lemma_alike_unread(a: On, b: On, name: Text, reads: Seq<Read>)
    requires
        alike(a, b),
    ensures
        unread_box(a, name, reads) == unread_box(b, name, reads),
{
    lemma_alike_fields(a, b);
    lemma_alike_reads(a, b, reads, reads.len());
}

proof fn lemma_alike_name(a: On, b: On, name: Text)
    requires
        alike(a, b),
    ensures
        name_made(a, name) == name_made(b, name),
{
    hide(field);
    lemma_alike_fields(a, b);
    let parts = split(name, "."@);
    assert(field(a, name) == field(b, name));
    assert(field(a, parts[0]) == field(b, parts[0]));
    lemma_alike_pointed(a, b, Made { v: field(a, parts[0]), ty: Ty::Field }, parts.skip(1));
}

proof fn lemma_alike_dates(a: On, b: On, values: Seq<Value>, format: Text)
    requires
        alike(a, b),
    ensures
        times::date_texts(a, values, format) == times::date_texts(b, values, format),
    decreases values.len(),
{
    lemma_alike_fields(a, b);
    if values.len() > 0 {
        lemma_alike_dates(a, b, values.skip(1), format);
    }
}

/// Moving an instant asks a row for nothing but the user's clocks.
proof fn lemma_alike_moved(a: On, b: On, at: int, by: Unit, many: int)
    requires
        zone_of(a) == zone_of(b),
    ensures
        moved(a, at, by, many) == moved(b, at, by, many),
{
    assert forall|x: int| #[trigger] ahead_at(a, x) == ahead_at(b, x) by {}
    assert forall|one: int, other: int| #[trigger]
        steady(a, one, other) == steady(b, one, other) by {
        assert forall|x: int| #[trigger] ahead_at(a, x) == ahead_at(b, x) by {}
        if steady(a, one, other) {
            assert forall|x: int|
                one <= x <= other || other <= x <= one implies #[trigger] ahead_at(b, x)
                == ahead_at(b, one) by {
                assert(ahead_at(a, x) == ahead_at(a, one));
            }
        }
        if steady(b, one, other) {
            assert forall|x: int|
                one <= x <= other || other <= x <= one implies #[trigger] ahead_at(a, x)
                == ahead_at(a, one) by {
                assert(ahead_at(b, x) == ahead_at(b, one));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_alike_modified(a: On, b: On, s: Text, at: int)
    requires
        alike(a, b),
    ensures
        times::modified(a, s, at) == times::modified(b, s, at),
    decreases s.len(),
{
    hide(moved);
    hide(times::years_on);
    hide(super::meaning::terms::snapped);
    hide(super::meaning::terms::unit);
    lemma_alike_fields(a, b);
    assert(zone_of(a) == zone_of(b));
    assert forall|by: Unit, many: int| #[trigger]
        moved(a, at, by, many) == moved(b, at, by, many) by {
        lemma_alike_moved(a, b, at, by, many);
    }
    assert forall|many: int| #[trigger]
        times::years_on(a, at, many) == times::years_on(b, at, many) by {
        reveal(times::years_on);
    }
    if s.len() > 0 {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let signed = if s[0] == '-' {
            -many
        } else {
            many
        };
        let length = run(body.skip(digits)) as int;
        let by = super::meaning::terms::unit(body.skip(digits).take(length));
        let rest = body.skip(digits + length);
        let next = match by {
            Some(Unit::Months(size)) if size == 12 => Some(times::years_on(a, at, signed)),
            Some(by) => moved(a, at, by, signed),
            None => None,
        };
        if next is Some && rest.len() < s.len() {
            lemma_alike_modified(a, b, rest, next->0);
        }
        let length = run(body) as int;
        let rest = body.skip(length);
        let next = super::meaning::terms::snapped(zone_of(a), at, body.take(length));
        if next is Some && rest.len() < s.len() {
            lemma_alike_modified(a, b, rest, next->0);
        }
    }
}

/// A call whose arguments give the same.
proof fn lemma_alike_given(a: On, b: On, name: Text, args: Seq<Made>, written: Seq<Expr>)
    requires
        alike(a, b),
    ensures
        calls::given(a, name, args, written) == calls::given(b, name, args, written),
        call_made(a, name, args, written) == call_made(b, name, args, written),
{
    lemma_alike_fields(a, b);
    assert(times::given(a, name, args, written) == times::given(b, name, args, written)) by {
        if args.len() == 2 {
            assert forall|format: Text| #[trigger]
                times::dated(a, args[0], format) == times::dated(b, args[0], format) by {
                lemma_alike_dates(a, b, calls::items(args[0]), format);
            }
            assert forall|by: Text| #[trigger]
                times::shifted(a, args[0], by) == times::shifted(b, args[0], by) by {
                assert forall|from: int| #[trigger]
                    times::modified(a, by, from) == times::modified(b, by, from) by {
                    lemma_alike_modified(a, b, by, from);
                }
            }
        }
    }
    reveal(calls::given);
}

/// Whether an expression gives the same on both, kept apart so that a proof that puts parts
/// together does not unfold it.
#[verifier::opaque]
spec fn same(a: On, b: On, of: Expr) -> bool {
    made(a, of) == made(b, of)
}

/// An expression gives the same on both.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_alike_made(a: On, b: On, of: Expr)
    requires
        alike(a, b),
    ensures
        made(a, of) == made(b, of),
{
    lemma_alike_same(a, b, of);
    reveal(same);
}

#[verifier::spinoff_prover]
proof fn lemma_alike_same(a: On, b: On, of: Expr)
    requires
        alike(a, b),
    ensures
        same(a, b, of),
    decreases of,
{
    match of.says {
        Says::All(parts) | Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies same(
                a,
                b,
                #[trigger] parts@[i],
            ) by {
                lemma_alike_same(a, b, parts@[i]);
            }
            lemma_same_all(a, b, of, parts@);
        },
        Says::Xor(x, y) | Says::Compare(_, _, x, y) | Says::Like(x, y) => {
            lemma_alike_same(a, b, *x);
            lemma_alike_same(a, b, *y);
            lemma_same_two(a, b, of, *x, *y);
        },
        Says::Not(x) | Says::Minus(x) | Says::Plus(x) | Says::AmongMacro(x, _) => {
            lemma_alike_same(a, b, *x);
            lemma_same_one(a, b, of, *x);
        },
        Says::Among(x, parts) => {
            lemma_alike_same(a, b, *x);
            assert forall|i: int| 0 <= i < parts@.len() implies same(
                a,
                b,
                #[trigger] parts@[i],
            ) by {
                lemma_alike_same(a, b, parts@[i]);
            }
            lemma_same_among(a, b, of, *x, parts@);
        },
        Says::Chain(first, rest) => {
            lemma_alike_same(a, b, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies same(
                a,
                b,
                (#[trigger] rest@[i]).1,
            ) by {
                lemma_alike_same(a, b, rest@[i].1);
            }
            lemma_same_chain(a, b, of, *first, rest@);
        },
        Says::Call(name, parts) => {
            assert forall|i: int, x: On, y: On|
                0 <= i < parts@.len() && alike(x, y) implies #[trigger] same(x, y, parts@[i]) by {
                lemma_alike_same(x, y, parts@[i]);
            }
            lemma_same_call(a, b, of, name@, parts@);
        },
        _ => {
            lemma_same_alone(a, b, of);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_same_all(a: On, b: On, of: Expr, parts: Seq<Expr>)
    requires
        match of.says {
            Says::All(all) | Says::Any(all) => all@ == parts,
            _ => false,
        },
        forall|i: int| 0 <= i < parts.len() ==> same(a, b, #[trigger] parts[i]),
    ensures
        same(a, b, of),
{
    let (x, y) = (|e: Expr| made(a, e), |e: Expr| made(b, e));
    assert forall|i: int| 0 <= i < parts.len() implies x(#[trigger] parts[i]) == y(parts[i]) by {
        reveal(same);
        assert(same(a, b, parts[i]));
    }
    reveal(same);
}

#[verifier::spinoff_prover]
proof fn lemma_same_two(a: On, b: On, of: Expr, x: Expr, y: Expr)
    requires
        alike(a, b),
        match of.says {
            Says::Xor(p, q) | Says::Compare(_, _, p, q) | Says::Like(p, q) => *p == x && *q == y,
            _ => false,
        },
        same(a, b, x),
        same(a, b, y),
    ensures
        same(a, b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    reveal(same);
    if of.says is Like {
        lemma_alike_fields(a, b);
        lemma_alike_given(a, b, "like"@, seq![made(a, x), made(a, y)], seq![x, y]);
        lemma_alike_boxed(a, b);
    }
}

proof fn lemma_alike_boxed(a: On, b: On)
    requires
        alike(a, b),
    ensures
        forall|name: Text, args: Seq<Value>, c: bool| #[trigger]
            boxed(a, name, args, c) == boxed(b, name, args, c),
        forall|of: super::plain::Called| #[trigger] macro_args(a, of) == macro_args(b, of),
{
    lemma_alike_fields(a, b);
}

#[verifier::spinoff_prover]
proof fn lemma_same_one(a: On, b: On, of: Expr, x: Expr)
    requires
        alike(a, b),
        match of.says {
            Says::Not(p) | Says::Minus(p) | Says::Plus(p) | Says::AmongMacro(p, _) => *p == x,
            _ => false,
        },
        same(a, b, x),
    ensures
        same(a, b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    reveal(same);
    lemma_alike_boxed(a, b);
}

/// The parts of a list or of a call give the same.
#[verifier::spinoff_prover]
proof fn lemma_same_parts(a: On, b: On, of: Expr, parts: Seq<Expr>)
    requires
        match of.says {
            Says::Call(_, all) | Says::Among(_, all) => all@ == parts,
            _ => false,
        },
        forall|i: int| 0 <= i < parts.len() ==> same(a, b, #[trigger] parts[i]),
    ensures
        parts_made(a, of) == parts_made(b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    let (x, y) = (parts_made(a, of), parts_made(b, of));
    assert(x.len() == parts.len() && y.len() == parts.len());
    assert forall|i: int| 0 <= i < parts.len() implies x[i] == y[i] by {
        reveal(same);
        assert(same(a, b, parts[i]));
        assert(x[i] == made(a, parts[i]));
        assert(y[i] == made(b, parts[i]));
    }
    assert(x =~= y);
}

#[verifier::spinoff_prover]
proof fn lemma_same_among(a: On, b: On, of: Expr, x: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Among(p, all) && *p == x && all@ == parts,
        same(a, b, x),
        forall|i: int| 0 <= i < parts.len() ==> same(a, b, #[trigger] parts[i]),
    ensures
        same(a, b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    lemma_same_parts(a, b, of, parts);
    reveal(same);
}

#[verifier::spinoff_prover]
proof fn lemma_same_chain(a: On, b: On, of: Expr, first: Expr, rest: Seq<(Join, Expr)>)
    requires
        alike(a, b),
        of.says matches Says::Chain(p, all) && *p == first && all@ == rest,
        same(a, b, first),
        forall|i: int| 0 <= i < rest.len() ==> same(a, b, (#[trigger] rest[i]).1),
    ensures
        same(a, b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    hide(parts_made);
    lemma_alike_fields(a, b);
    let u = Seq::new(
        rest.len(),
        |i: int|
            if 0 <= i < rest.len() {
                (rest[i].0, made(a, rest[i].1))
            } else {
                (Join::Point, nothing())
            },
    );
    let by = |join: Join, x: Made, y: Made| joined_by(join, x, y);
    assert forall|i: int| 0 <= i < rest.len() implies made(a, (#[trigger] rest[i]).1) == made(
        b,
        rest[i].1,
    ) by {
        reveal(same);
        assert(same(a, b, rest[i].1));
    }
    reveal(same);
    assert(made(a, first) == made(b, first));
    lemma_one_chain(made(a, first), u, by);
}

/// Two chains whose parts and joins are the same are the same, whatever each is written as.
proof fn lemma_one_chain(y: Made, u: Seq<(Join, Made)>, other: spec_fn(Join, Made, Made) -> Made)
    ensures
        forall|v: Seq<(Join, Made)>, by: spec_fn(Join, Made, Made) -> Made|
            v =~= u && by =~= other ==> #[trigger] chained(y, v, by) == chained(y, u, other),
{
}

/// Two conditions that say the same keep the same.
proof fn lemma_one_filter(s: Seq<Value>)
    ensures
        forall|f: spec_fn(Value) -> bool, g: spec_fn(Value) -> bool|
            #![trigger s.filter(f), s.filter(g)]
            (forall|x: Value| #[trigger] f(x) == g(x)) ==> s.filter(f) == s.filter(g),
{
    assert forall|f: spec_fn(Value) -> bool, g: spec_fn(Value) -> bool|
        #![trigger s.filter(f), s.filter(g)]
        (forall|x: Value| #[trigger] f(x) == g(x)) implies s.filter(f) == s.filter(g) by {
        lemma_same_filter(s, f, g);
    }
}

/// So does a call, whose list functions ask the same of each value of one list.
#[verifier::spinoff_prover]
proof fn lemma_same_call(a: On, b: On, of: Expr, name: Text, parts: Seq<Expr>)
    requires
        alike(a, b),
        of.says matches Says::Call(n, all) && n@ == name && all@ == parts,
        forall|i: int, x: On, y: On|
            0 <= i < parts.len() && alike(x, y) ==> #[trigger] same(x, y, parts[i]),
    ensures
        same(a, b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    lemma_alike_fields(a, b);
    assert(call_of(a, of) == call_of(b, of)) by {
        if name == "mvfilter"@ && parts.len() == 1 && one_field(parts[0]) is Some {
            lemma_same_filtered(a, b, of, one_field(parts[0])->0, parts[0]);
        } else if name == "mvmap"@ && parts.len() == 2 && named(parts[0]) is Some {
            lemma_same_mapped(a, b, of, named(parts[0])->0, parts[1]);
        } else {
            assert forall|i: int| 0 <= i < parts.len() implies same(a, b, #[trigger] parts[i]) by {}
            lemma_same_parts(a, b, of, parts);
            lemma_alike_given(a, b, name, parts_made(a, of), parts);
            lemma_plain_call(a, of, name, parts);
            lemma_plain_call(b, of, name, parts);
        }
    }
    reveal(same);
}

/// A call that goes through no list is asked of the values of its arguments.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_plain_call(on: On, of: Expr, name: Text, parts: Seq<Expr>)
    requires
        of.says matches Says::Call(n, all) && n@ == name && all@ == parts,
        !(name == "mvfilter"@ && parts.len() == 1 && one_field(parts[0]) is Some),
        !(name == "mvmap"@ && parts.len() == 2 && named(parts[0]) is Some),
    ensures
        call_of(on, of) == call_made(on, name, parts_made(on, of), parts),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);

}

#[verifier::spinoff_prover]
proof fn lemma_same_filtered(a: On, b: On, of: Expr, list: Text, part: Expr)
    requires
        alike(a, b),
        of.says matches Says::Call(n, all) && n@ == "mvfilter"@ && all@.len() == 1 && all@[0]
            == part,
        one_field(part) == Some(list),
        forall|x: On, y: On| alike(x, y) ==> #[trigger] same(x, y, part),
    ensures
        call_of(a, of) == call_of(b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    hide(parts_made);
    hide(as_splunk_has);
    hide(holds);
    lemma_alike_fields(a, b);
    assert(field(a, list) == field(b, list));
    assert forall|x: Value|
        holds(made(inside(a, list, #[trigger] as_splunk_has(x)), part)) == holds(
            made(inside(b, list, as_splunk_has(x)), part),
        ) by {
        lemma_alike_inside(a, b, list, as_splunk_has(x));
        reveal(same);
        assert(same(inside(a, list, as_splunk_has(x)), inside(b, list, as_splunk_has(x)), part));
    }
    lemma_one_filter(values_of(a, list));
}

#[verifier::spinoff_prover]
proof fn lemma_same_mapped(a: On, b: On, of: Expr, list: Text, part: Expr)
    requires
        alike(a, b),
        of.says matches Says::Call(n, all) && n@ == "mvmap"@ && all@.len() == 2 && all@[1] == part
            && named(all@[0]) == Some(list),
        forall|x: On, y: On| alike(x, y) ==> #[trigger] same(x, y, part),
    ensures
        call_of(a, of) == call_of(b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    lemma_alike_fields(a, b);
    assert(field(a, list) == field(b, list));
    let items = values_of(a, list);
    let (x, y) = (mapped(a, of, list), mapped(b, of, list));
    assert(x.len() == items.len() && y.len() == items.len());
    assert forall|i: int| 0 <= i < items.len() implies x[i] == y[i] by {
        let v = as_splunk_has(items[i]);
        lemma_alike_inside(a, b, list, v);
        reveal(same);
        assert(same(inside(a, list, v), inside(b, list, v), part));
        assert(x[i] == made(inside(a, list, v), part));
        assert(y[i] == made(inside(b, list, v), part));
    }
    assert(x =~= y);
    reveal_strlit("mvmap");
    reveal_strlit("mvfilter");
    assert("mvmap"@ != "mvfilter"@);
}

/// What is written, a field, a macro and what is not read.
#[verifier::spinoff_prover]
proof fn lemma_same_alone(a: On, b: On, of: Expr)
    requires
        alike(a, b),
        match of.says {
            Says::Name(_)
            | Says::Field(_)
            | Says::Number(_)
            | Says::Text(_)
            | Says::Macro(_)
            | Says::Unread(..) => true,
            _ => false,
        },
    ensures
        same(a, b, of),
{
    hide(macro_name);
    hide(macro_args);
    hide(unread_box);
    hide(read_values);
    hide(boxed);
    hide(name_made);
    hide(compared);
    hide(among);
    hide(chained);
    hide(negated);
    hide(element_name);
    hide(known);
    hide(checked);
    hide(settled);
    hide(call_made);
    hide(one_field);
    hide(named);
    hide(values_of);
    hide(inside);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(mapped);
    lemma_alike_fields(a, b);
    lemma_alike_boxed(a, b);
    match of.says {
        Says::Name(name) => lemma_alike_name(a, b, name@),
        Says::Unread(name, parts) => lemma_alike_unread(a, b, name@, parts@),
        Says::Field(name) => {
            assert(field(a, name@) == field(b, name@));
        },
        _ => {},
    }
    reveal(same);
}

/// The same, of what the proofs of the expressions keep apart.
pub(in crate::spl) proof fn lemma_alike_told(a: On, b: On, of: Expr)
    requires
        alike(a, b),
    ensures
        told_made(a, of) == told_made(b, of),
        told_truth(a, of) == told_truth(b, of),
        told_reach(a, of) == told_reach(b, of),
{
    reveal(told_made);
    reveal(told_truth);
    reveal(told_reach);
    lemma_alike_made(a, b, of);
    assert(truth(a, of) == truth(b, of));
    lemma_alike_reach(a, b, of);
}

/// An expression is within what is proved on both or on neither.
#[verifier::spinoff_prover]
proof fn lemma_alike_reach(a: On, b: On, of: Expr)
    requires
        alike(a, b),
    ensures
        in_reach(a, of) == in_reach(b, of),
    decreases of,
{
    assert forall|x: Expr| #[trigger] told_made(a, x) == told_made(b, x) by {
        reveal(told_made);
        lemma_alike_made(a, b, x);
    }
    match of.says {
        Says::All(parts) | Says::Any(parts) | Says::Call(_, parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies in_reach(a, #[trigger] parts@[i])
                == in_reach(b, parts@[i]) by {
                lemma_alike_reach(a, b, parts@[i]);
            }
        },
        Says::Not(x) | Says::Plus(x) | Says::Minus(x) | Says::AmongMacro(x, _) => {
            lemma_alike_reach(a, b, *x);
        },
        Says::Xor(x, y) | Says::Compare(_, _, x, y) | Says::Like(x, y) => {
            lemma_alike_reach(a, b, *x);
            lemma_alike_reach(a, b, *y);
        },
        Says::Among(x, items) => {
            lemma_alike_reach(a, b, *x);
            assert forall|i: int| 0 <= i < items@.len() implies in_reach(a, #[trigger] items@[i])
                == in_reach(b, items@[i]) by {
                lemma_alike_reach(a, b, items@[i]);
            }
        },
        Says::Chain(first, rest) => {
            lemma_alike_reach(a, b, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies in_reach(a, (#[trigger] rest@[i]).1)
                == in_reach(b, rest@[i].1) by {
                lemma_alike_reach(a, b, rest@[i].1);
            }
            assert(operands_reached(a, rest@) =~= operands_reached(b, rest@));
            reveal(chain_reached);
        },
        _ => {},
    }
}

} // verus!
