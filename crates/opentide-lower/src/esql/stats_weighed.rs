//! `WEIGHTED_AVG(x, w)`: written as `TO_DOUBLE(SUM(x * w)) / SUM(w)`, as Elasticsearch does
//! before it plans a `STATS` (`surrogate` of `WeightedAvg.java`).
//!
//! Verus: proved in #5242
//!
//! So each product is what `*` gives, null past the type of the two, and the quotient is that
//! of `/`. The `STATS` is then one of sums, which `stats_over` splits. A weight that is a
//! constant stays: `stats_made` has the mean for it. That what is written says what the query
//! does is `stats_weighed_proof`'s.
use opentide_core::ByteSpan;
use opentide_esql::reading::{Call, Expr, Field, Kind, Says, Sign};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::stages::is_aggregate_call;
use super::stats_over::{is_aggregate, is_counting, is_steady, same_expr, same_field};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::spine::{around, placed, spread, steady};
#[cfg(verus_keep_ghost)]
use super::stats_weighed_proof::{
    Swaps, cases, dated, field_out, is_out_all, is_out_rest, lemma_join, lemma_join_rest,
    lemma_join_sides, lemma_one_swap, lemma_out_more, lemma_places_all, lemma_places_rest,
    lemma_value_cast, out_all, out_rest, parts_of, places, places_all, places_rest, plain_call,
    quotient_of, reads_row, rewrote, swapped, unlike, value_cast, weighs, weighs_in, written_out,
};

/// Whether an expression names a column that it computes of.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == reads_row(*of),
)]
fn names_column(of: &Expr) -> bool {
    match &of.says {
        Says::Name(Some(_)) => true,
        Says::Minus(x) | Says::Cast(x, _) => names_column(x),
        Says::Chain(first, rest) => {
            if names_column(first) {
                return true;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says matches Says::Chain(_, parts) && parts == *rest,
                    i <= rest@.len(),
                    forall|j: int| 0 <= j < i ==> !reads_row((#[trigger] rest@[j]).1),
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                if names_column(&rest[i].1) {
                    proof! { assert(reads_row(rest@[i as int].1)); }
                    return true;
                }
                i += 1;
            }
            false
        }
        Says::Call(c) => {
            if matches!(c.kind, Kind::Aggregate) {
                return false;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says matches Says::Call(d) && d == *c && !(c.kind is Aggregate),
                    i <= c.args@.len(),
                    forall|j: int| 0 <= j < i ==> !reads_row(#[trigger] c.args@[j]),
                decreases c.args@.len() - i,
            ))]
            while i < c.args.len() {
                if names_column(&c.args[i]) {
                    proof! { assert(reads_row(c.args@[i as int])); }
                    return true;
                }
                i += 1;
            }
            false
        }
        _ => false,
    }
}

/// Whether an expression is a `WEIGHTED_AVG` of two that read the row.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == weighs(*of),
)]
fn is_weighing(of: &Expr) -> bool {
    match &of.says {
        Says::Call(c) => {
            matches!(c.kind, Kind::Aggregate)
                && c.name.as_str() == "weighted_avg"
                && c.args.len() == 2
                && names_column(&c.args[0])
                && names_column(&c.args[1])
        }
        _ => false,
    }
}

/// A call of one argument.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.at == at && r.outer == at,
        r.says matches Says::Call(c) && c.name@ == name@ && c.kind == kind && c.args@ == seq![of],
)]
fn call_one(name: &str, kind: Kind, of: Expr, at: ByteSpan) -> Expr {
    let has_parameter = of.has_parameter;
    let has_name = of.has_name;
    let args = vec![of];
    let mut written = String::new();
    written.push_str(name);
    proof! {
        assert(written@ =~= name@);
        assert(args@ =~= seq![args@[0]]);
    }
    Expr {
        at,
        outer: at,
        has_parameter,
        has_name,
        says: Says::Call(Call {
            name: written,
            kind,
            is_quoted: false,
            args,
        }),
    }
}

/// `first`, a sign and another.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.at == of.at && r.outer == of.outer && r.has_parameter == of.has_parameter && r.has_name,
        r.says matches Says::Chain(a, rest) && *a == first && rest@ == seq![(sign, next)],
)]
fn chain_two(of: &Expr, first: Expr, sign: Sign, next: Expr) -> Expr {
    let rest = vec![(sign, next)];
    proof! { assert(rest@ =~= seq![(sign, rest@[0].1)]); }
    Expr {
        at: of.at,
        outer: of.outer,
        has_parameter: of.has_parameter,
        has_name: true,
        says: Says::Chain(Box::new(first), rest),
    }
}

/// `TO_DOUBLE(SUM(x * w)) / SUM(w)`, in the place of `WEIGHTED_AVG(x, w)`.
#[verus_verify]
#[verus_spec(r =>
    requires
        weighs(*of),
        of.says == Says::Call(*c),
    ensures
        quotient_of(*of, r),
)]
fn quotient(of: &Expr, c: &Call) -> Expr {
    let product = chain_two(
        of,
        same_expr(&c.args[0]),
        Sign::Times,
        same_expr(&c.args[1]),
    );
    let above = call_one("sum", Kind::Aggregate, product, of.at);
    let below = call_one("sum", Kind::Aggregate, same_expr(&c.args[1]), of.at);
    let first = call_one("to_double", Kind::Scalar, above, of.at);
    chain_two(of, first, Sign::Over, below)
}

/// Whether one of these is a place that was seen.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < seen@.len() && #[trigger] seen@[i] == at,
)]
fn is_seen(seen: &[usize], at: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= seen@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] seen@[j] != at,
        decreases seen@.len() - i,
    ))]
    while i < seen.len() {
        if seen[i] == at {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether what a function gives depends on no more than the values of its arguments, of those
/// that are proved.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == spread(name@),
)]
fn is_spread(name: &str) -> bool {
    name == "coalesce"
        || name == "concat"
        || name == "length"
        || name == "pow"
        || name == "sqrt"
        || name == "log10"
        || name == "exp"
        || name == "signum"
        || name == "mv_append"
        || name == "mv_first"
        || name == "mv_last"
        || name == "to_string"
        || name == "to_long"
        || name == "to_integer"
        || name == "to_double"
        || name == "to_boolean"
}

/// The same but for what the query writes after the first argument.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == around(name@),
)]
fn is_around(name: &str) -> bool {
    name == "round"
        || name == "mv_slice"
        || name == "mv_dedupe"
        || name == "mv_concat"
        || name == "ceil"
        || name == "floor"
        || name == "abs"
        || name == "mv_count"
        || name == "mv_sum"
        || name == "mv_avg"
}

/// Whether a type is one of a span of time, which is read as the query writes it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == !value_cast(name@),
)]
fn is_period(name: &str) -> bool {
    proof! { lemma_value_cast(name@); }
    name == "date_period"
        || name == "time_duration"
        || name == "dateperiod"
        || name == "timeduration"
}

/// Whether the arguments of a call may be written otherwise.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == plain_call(*of),
)]
fn is_plain(of: &Call) -> bool {
    if !matches!(of.kind, Kind::Scalar) {
        return false;
    }
    if is_spread(&of.name) {
        return true;
    }
    if !is_around(&of.name) {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            of.kind is Scalar && !spread(of.name@),
            forall|j: int| 1 <= j < i && j < of.args@.len() ==> steady(#[trigger] of.args@[j]),
        decreases of.args@.len() - i,
    ))]
    while i < of.args.len() {
        if !is_steady(&of.args[i]) {
            proof! { assert(!steady(of.args@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether an expression is a call of a function of letter case, which a comparison reads past.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == cases(*of),
)]
fn is_cased(of: &Expr) -> bool {
    match &of.says {
        Says::Call(c) => c.name.as_str() == "to_lower" || c.name.as_str() == "to_upper",
        _ => false,
    }
}

/// An expression with a quotient in the place of each `WEIGHTED_AVG` of two columns; `None`
/// where one stands in what is not followed. `seen` is where those stand that were found.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        unlike(old(seen)@),
    ensures
        unlike(final(seen)@),
        old(seen)@.len() <= final(seen)@.len(),
        forall|i: int| 0 <= i < old(seen)@.len() ==> #[trigger] final(seen)@[i] == old(seen)@[i],
        r is Some == places(*of, old(seen)@) is Some,
        r is Some ==> places(*of, old(seen)@) == Some(final(seen)@),
        r matches Some(to) ==> exists|f: Swaps| #[trigger] rewrote(*of, to, f)
            && swapped(f, to) && dated(f, final(seen)@, old(seen)@.len() as int),
)]
fn out(of: &Expr, seen: &mut Vec<usize>) -> Option<Expr> {
    proof_decl! { let ghost start = seen@; }
    if is_steady(of) {
        let to = same_expr(of);
        proof! {
            let none: Swaps = Map::empty();
            assert(!is_aggregate_call(*of));
            assert(rewrote(*of, to, none) && swapped(none, to) && dated(none, seen@, start.len() as int));
        }
        return Some(to);
    }
    if is_aggregate(of) {
        if !is_weighing(of) {
            let to = same_expr(of);
            proof! {
                let none: Swaps = Map::empty();
                assert(rewrote(*of, to, none) && swapped(none, to) && dated(none, seen@, start.len() as int));
            }
            return Some(to);
        }
        let Says::Call(c) = &of.says else {
            return None;
        };
        if is_seen(seen, of.at.start) {
            return None;
        }
        seen.push(of.at.start);
        let to = quotient(of, c);
        proof! { lemma_one_swap(*of, to, start, seen@); }
        return Some(to);
    }
    if !is_counting(of) {
        return None;
    }
    let says = match &of.says {
        Says::Call(call) => {
            if !is_plain(call) {
                return None;
            }
            let args = all(&call.args, seen)?;
            proof_decl! { let ghost parts = args@; }
            let says = Says::Call(Call {
                name: call.name.clone(),
                kind: call.kind,
                is_quoted: call.is_quoted,
                args,
            });
            proof! {
                let f = choose|f: Swaps| #[trigger] out_all(call.args@, parts, f, seen@, start.len() as int);
                lemma_out_more(*of, says, f, seen@, start.len() as int);
            }
            says
        }
        Says::Chain(first, rest) => {
            let a = out(first, seen)?;
            proof_decl! { let ghost mid = seen@; }
            let more = others(rest, seen)?;
            proof_decl! { let ghost parts = more@; }
            let says = Says::Chain(Box::new(a), more);
            proof! {
                let f = choose|f: Swaps| #[trigger] rewrote(**first, a, f) && swapped(f, a)
                    && dated(f, mid, start.len() as int);
                let g = choose|g: Swaps| #[trigger] out_rest(rest@, parts, g, seen@, mid.len() as int);
                lemma_join_rest(*of, says, f, g, start.len() as int, mid, seen@);
            }
            says
        }
        Says::Minus(x) => {
            let y = out(x, seen)?;
            let says = Says::Minus(Box::new(y));
            proof! {
                let f = choose|f: Swaps| #[trigger] rewrote(**x, y, f) && swapped(f, y)
                    && dated(f, seen@, start.len() as int);
                lemma_out_more(*of, says, f, seen@, start.len() as int);
            }
            says
        }
        Says::Cast(x, name) => {
            if is_period(name) {
                return None;
            }
            let y = out(x, seen)?;
            let says = Says::Cast(Box::new(y), name.clone());
            proof! {
                let f = choose|f: Swaps| #[trigger] rewrote(**x, y, f) && swapped(f, y)
                    && dated(f, seen@, start.len() as int);
                lemma_out_more(*of, says, f, seen@, start.len() as int);
            }
            says
        }
        Says::Compare(op, left, right) => {
            if is_cased(left) || is_cased(right) {
                return None;
            }
            let a = out(left, seen)?;
            proof_decl! { let ghost mid = seen@; }
            let b = out(right, seen)?;
            let says = Says::Compare(*op, Box::new(a), Box::new(b));
            proof! {
                let f = choose|f: Swaps| #[trigger] rewrote(**left, a, f) && swapped(f, a)
                    && dated(f, mid, start.len() as int);
                let g = choose|g: Swaps| #[trigger] rewrote(**right, b, g) && swapped(g, b)
                    && dated(g, seen@, mid.len() as int);
                lemma_join_sides(*of, says, f, g, start.len() as int, mid, seen@);
            }
            says
        }
        _ => return None,
    };
    let to = Expr {
        at: of.at,
        outer: of.outer,
        has_parameter: of.has_parameter,
        has_name: true,
        says,
    };
    proof! {
        assert(placed(*of, to));
        assert(exists|f: Swaps| #[trigger] rewrote(*of, to, f) && swapped(f, to)
            && dated(f, seen@, start.len() as int));
    }
    Some(to)
}

/// The same of each of these.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        unlike(old(seen)@),
    ensures
        unlike(final(seen)@),
        old(seen)@.len() <= final(seen)@.len(),
        forall|i: int| 0 <= i < old(seen)@.len() ==> #[trigger] final(seen)@[i] == old(seen)@[i],
        r is Some == places_all(of@, of@.len(), old(seen)@) is Some,
        r is Some ==> places_all(of@, of@.len(), old(seen)@) == Some(final(seen)@),
        r matches Some(to) ==> is_out_all(of@, to@, final(seen)@, old(seen)@.len() as int),
)]
fn all(of: &[Expr], seen: &mut Vec<usize>) -> Option<Vec<Expr>> {
    proof_decl! {
        let ghost start = seen@;
        let ghost mut f: Swaps = Map::empty();
    }
    let mut made: Vec<Expr> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            start == old(seen)@,
            unlike(seen@),
            start.len() <= seen@.len(),
            forall|k: int| 0 <= k < start.len() ==> #[trigger] seen@[k] == start[k],
            places_all(of@, i as nat, start) == Some(seen@),
            out_all(of@.take(i as int), made@, f, seen@, start.len() as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! {
            let ghost mid = seen@;
            let ghost had = made@;
        }
        proof! { lemma_places_all(of@, (i + 1) as nat, start); }
        let to = out(&of[i], seen)?;
        made.push(to);
        proof! {
            let g = choose|g: Swaps| #[trigger] rewrote(of@[i as int], to, g) && swapped(g, to)
                && dated(g, seen@, mid.len() as int);
            lemma_join(of@.take(i as int), had, f, of@[i as int], to, g, start.len() as int, mid, seen@);
            f = f.union_prefer_right(g);
            assert(of@.take(i + 1) =~= of@.take(i as int).push(of@[i as int]));
        }
        i += 1;
    }
    proof! {
        assert(of@.take(i as int) =~= of@);
        assert(out_all(of@, made@, f, seen@, start.len() as int));
        assert(is_out_all(of@, made@, seen@, start.len() as int));
    }
    Some(made)
}

/// The same of the parts of a chain after the first.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        unlike(old(seen)@),
    ensures
        unlike(final(seen)@),
        old(seen)@.len() <= final(seen)@.len(),
        forall|i: int| 0 <= i < old(seen)@.len() ==> #[trigger] final(seen)@[i] == old(seen)@[i],
        r is Some == places_rest(of@, of@.len(), old(seen)@) is Some,
        r is Some ==> places_rest(of@, of@.len(), old(seen)@) == Some(final(seen)@),
        r matches Some(to) ==> is_out_rest(of@, to@, final(seen)@, old(seen)@.len() as int),
)]
fn others(of: &[(Sign, Expr)], seen: &mut Vec<usize>) -> Option<Vec<(Sign, Expr)>> {
    proof_decl! {
        let ghost start = seen@;
        let ghost mut f: Swaps = Map::empty();
    }
    let mut made: Vec<(Sign, Expr)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            start == old(seen)@,
            unlike(seen@),
            start.len() <= seen@.len(),
            forall|k: int| 0 <= k < start.len() ==> #[trigger] seen@[k] == start[k],
            places_rest(of@, i as nat, start) == Some(seen@),
            out_rest(of@.take(i as int), made@, f, seen@, start.len() as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! {
            let ghost mid = seen@;
            let ghost had = made@;
        }
        proof! { lemma_places_rest(of@, (i + 1) as nat, start); }
        let to = out(&of[i].1, seen)?;
        made.push((of[i].0, to));
        proof! {
            let g = choose|g: Swaps| #[trigger] rewrote(of@[i as int].1, to, g) && swapped(g, to)
                && dated(g, seen@, mid.len() as int);
            lemma_join(
                parts_of(of@.take(i as int)), parts_of(had), f, of@[i as int].1, to, g,
                start.len() as int, mid, seen@,
            );
            f = f.union_prefer_right(g);
            assert(of@.take(i + 1) =~= of@.take(i as int).push(of@[i as int]));
            assert(parts_of(of@.take(i + 1)) =~= parts_of(of@.take(i as int)).push(of@[i as int].1));
            assert(parts_of(made@) =~= parts_of(had).push(to));
        }
        i += 1;
    }
    proof! {
        assert(of@.take(i as int) =~= of@);
        assert(out_rest(of@, made@, f, seen@, start.len() as int));
        assert(is_out_rest(of@, made@, seen@, start.len() as int));
    }
    Some(made)
}

/// Whether a `WEIGHTED_AVG` of two that read the row is in an expression.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == weighs_in(*of),
)]
fn has_weighing(of: &Expr) -> bool {
    if is_aggregate(of) {
        return is_weighing(of);
    }
    match &of.says {
        Says::Minus(x) | Says::Cast(x, _) => has_weighing(x),
        Says::Compare(_, left, right) => has_weighing(left) || has_weighing(right),
        Says::Chain(first, rest) => {
            let mut found = has_weighing(first);
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says matches Says::Chain(f, parts) && parts == *rest && f == *first,
                    !is_aggregate_call(*of),
                    i <= rest@.len(),
                    found ==> weighs_in(*of),
                    !found ==> !weighs_in(**first),
                    !found ==> forall|j: int| 0 <= j < i ==> !weighs_in((#[trigger] rest@[j]).1),
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                proof! { assert(weighs_in(rest@[i as int].1) ==> weighs_in(*of)); }
                found = found || has_weighing(&rest[i].1);
                i += 1;
            }
            found
        }
        Says::Call(c) => {
            let mut found = false;
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says matches Says::Call(d) && d == *c,
                    !is_aggregate_call(*of),
                    i <= c.args@.len(),
                    found ==> weighs_in(*of),
                    !found ==> forall|j: int| 0 <= j < i ==> !weighs_in(#[trigger] c.args@[j]),
                decreases c.args@.len() - i,
            ))]
            while i < c.args.len() {
                proof! { assert(weighs_in(c.args@[i as int]) ==> weighs_in(*of)); }
                found = found || has_weighing(&c.args[i]);
                i += 1;
            }
            found
        }
        _ => false,
    }
}

/// The fields of a `STATS` with a quotient in the place of each `WEIGHTED_AVG` of two columns.
/// One where it stands in what is not followed (`places`) stays as it is.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        written_out(of@, r@),
)]
pub(super) fn weighed_out(of: &[Field]) -> Vec<Field> {
    let mut made: Vec<Field> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            made@.len() == i,
            forall|k: int| 0 <= k < i ==> field_out(#[trigger] of@[k], made@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let mut one = same_field(&of[i]);
        if has_weighing(&of[i].value) {
            let mut seen: Vec<usize> = Vec::new();
            if let Some(to) = out(&of[i].value, &mut seen) {
                one = Field {
                    at: one.at,
                    name: one.name,
                    value: to,
                    only: one.only,
                    is_filter: one.is_filter,
                };
            }
        }
        proof! { assert(field_out(of@[i as int], one)); }
        made.push(one);
        i += 1;
    }
    made
}
