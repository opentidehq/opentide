//! `STATS x = SUM(a) / SUM(b)`: a field that computes with what its aggregates give.
//!
//! Verus: proved in #5242
//!
//! The first aggregate of each field is given the name of the field, and each other one a
//! column of its own (`x#`, `x##`, a name that no field has), so that the `STATS` is one node
//! (`stats_whole`). An `EVAL` of the fields computes the rest (`evaluated`), and a `DROP` takes
//! the added columns away. That these are the one `STATS` of the query is `stats_over_proof`'s.
use opentide_core::ByteSpan;
use opentide_esql::reading::{Call, Expr, Field, Kind, Pattern, Says, Sign, Stats, Title};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns::says_all;
#[cfg(verus_keep_ghost)]
use super::columns_proof::tidy;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{covers_eval, eval_given, eval_static};
use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends};
#[cfg(verus_keep_ghost)]
use super::flags_proof::{flags_fit, inv_fit, lemma_asks_given, says_flags, well};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::{
    Flow, Told, all_read, is_aggregate_call, piece_texts, projected_columns, title,
    within as part_of,
};
use super::stats_fixed::{fixed_of, is_fixed};
#[cfg(verus_keep_ghost)]
use super::stats_fixed::{fixes, is_there};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::helpers::{
    lemma_gives_left, lemma_named_left, named_fields, names_helpers,
};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::spine::{
    Leaf, counts, has_spine, lemma_leaf_more, lemma_times_chain, lemma_times_parts, spined, steady,
    times, times_all, times_rest,
};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::{alike_cols, singles_bounded};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::{
    apart_values, covers_over, each_once, field_split, held_by, is_from, is_helper, known_may,
    leaf_at, leaf_from, lemma_held_apart, lemma_held_both, lemma_held_push, lemma_known_may,
    lemma_over_covers, lemma_over_gives, lemma_over_ready, lemma_parts_alone, lemma_split_all,
    lemma_split_more, named, over_mids, over_ready, over_step, split_so, split_upto, times_fields,
    widened,
};
#[cfg(verus_keep_ghost)]
use super::stats_proof::{agg_proved, field_ready, stats_cols, stats_ready, stats_step};
use super::stats_whole::has;
#[cfg(verus_keep_ghost)]
use super::stats_whole::{covers_stats, quiet_keys};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

/// The same expression.
// unproved(no-promise): a derived `Clone`, of which Verus knows nothing.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == *of,
)]
pub(super) fn same_expr(of: &Expr) -> Expr {
    of.clone()
}

/// The same field.
// unproved(no-promise): a derived `Clone`, of which Verus knows nothing.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == *of,
)]
pub(super) fn same_field(of: &Field) -> Field {
    of.clone()
}

/// The same fields.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
fn same_fields(of: &[Field]) -> Vec<Field> {
    let mut all: Vec<Field> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@ =~= of@.take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(same_field(&of[i]));
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    all
}

/// The text of a name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@ == name@,
)]
fn written(name: &str) -> String {
    let mut of = String::new();
    of.push_str(name);
    proof! { assert(of@ =~= name@); }
    of
}

/// Whether an expression is a constant that the query writes as one: a number, a text, a
/// boolean, `null`, or `-` before a number.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == steady(*of),
)]
pub(super) fn is_steady(of: &Expr) -> bool {
    match &of.says {
        Says::Number(_) | Says::Bool(_) | Says::Text(Some(_)) | Says::Null => true,
        Says::Minus(of) => matches!(of.says, Says::Number(_)),
        _ => false,
    }
}

/// Whether some of these are so and no others.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < of@.len() ==> steady(#[trigger] of@[i]),
)]
fn all_steady(of: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> steady(#[trigger] of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !is_steady(&of[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether an expression is an aggregate.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == is_aggregate_call(*of),
)]
pub(super) fn is_aggregate(of: &Expr) -> bool {
    matches!(&of.says, Says::Call(call) if matches!(call.kind, Kind::Aggregate))
}

/// Whether an expression computes with more than constants.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == counts(*of),
)]
pub(super) fn is_counting(of: &Expr) -> bool {
    match &of.says {
        Says::Call(call) => !all_steady(&call.args),
        Says::All(parts) | Says::Any(parts) => !all_steady(parts),
        Says::Minus(x) | Says::Cast(x, _) | Says::Not(x) | Says::IsNull(x, _) => !is_steady(x),
        Says::Compare(_, left, right) => !is_steady(left) || !is_steady(right),
        Says::Chain(first, rest) => {
            if !is_steady(first) {
                return true;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= rest@.len(),
                    of.says matches Says::Chain(_, parts) && parts == *rest,
                    forall|k: int| 0 <= k < i ==> steady((#[trigger] rest@[k]).1),
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                if !is_steady(&rest[i].1) {
                    return true;
                }
                i += 1;
            }
            false
        }
        _ => false,
    }
}

/// A name that no column has yet: `name` and as many `#` as it takes.
#[expect(clippy::single_char_add_str, reason = "Verus knows `push_str`")]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < taken@.len() ==> (#[trigger] taken@[k])@ != r@,
)]
fn fresh(taken: &[String], name: &str) -> String {
    let mut of = written(name);
    loop {
        of.push_str("#");
        if !has(taken, &of) {
            return of;
        }
    }
}

/// The aggregates of the fields of one `STATS`, as they are found.
#[verus_verify]
struct Found<'a> {
    /// The field that is read, and the name of its column.
    field: &'a Field,
    name: &'a str,
    /// Its first aggregate, which its own column holds.
    own: Option<Expr>,
    /// The fields for the others, and those of the fields before.
    helpers: Vec<Field>,
    /// The names of the columns, those of the helpers last.
    taken: Vec<String>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Whether a helper holds an aggregate of the field that is read.
spec fn helps(helpers: Seq<Field>, f: Field, j: int, n: Text, a: Expr) -> bool {
    &&& 0 <= j < helpers.len()
    &&& helpers[j].name matches Title::Name(m) && m@ == n && helpers[j].value == a
        && helpers[j].only == f.only && helpers[j].is_filter == f.is_filter
}

/// The columns that hold the aggregates found.
spec fn leaf_now(f: Field, name: Text, own: Option<Expr>, helpers: Seq<Field>) -> Leaf {
    |n: Text, a: Expr|
        own == Some(a) && n == name || exists|j: int| #[trigger] helps(helpers, f, j, n, a)
}

/// How many names there are before those of the helpers.
spec fn before(of: Found<'_>) -> int {
    of.taken@.len() - of.helpers@.len()
}

/// Whether each helper has a name of its own.
spec fn apart_helpers(of: Found<'_>) -> bool {
    let base = before(of);
    &&& 0 <= base
    &&& forall|j: int|
        0 <= j < of.helpers@.len() ==> ((#[trigger] of.helpers@[j]).name matches Title::Name(m)
            && m@ == of.taken@[base + j]@) && is_aggregate_call(of.helpers@[j].value)
    &&& forall|i: int, j: int|
        0 <= i < j < of.taken@.len() && base <= j ==> (#[trigger] of.taken@[i])@ != (
        #[trigger] of.taken@[j])@
}

/// How many of the aggregates found in the field that is read and the fields before are this.
spec fn held_now(of: Found<'_>, a: Expr) -> nat {
    held_by(of.helpers@, a) + if of.own == Some(a) {
        1nat
    } else {
        0nat
    }
}

/// Whether more is found, in an expression whose parts `part` are.
spec fn finds_more(old: Found<'_>, new: Found<'_>, part: spec_fn(Expr) -> bool) -> bool {
    &&& new.field == old.field && new.name == old.name
    &&& old.own is Some ==> new.own == old.own
    &&& new.own is None ==> new == old
    &&& new.own matches Some(a) ==> is_aggregate_call(a) && (old.own is None ==> part(a))
    &&& old.helpers@.len() <= new.helpers@.len()
    &&& forall|j: int| 0 <= j < old.helpers@.len() ==> #[trigger] new.helpers@[j] == old.helpers@[j]
    &&& before(new) == before(old)
    &&& forall|j: int| 0 <= j < old.taken@.len() ==> #[trigger] new.taken@[j] == old.taken@[j]
    &&& forall|j: int|
        old.helpers@.len() <= j < new.helpers@.len() ==> part((#[trigger] new.helpers@[j]).value)
            && new.helpers@[j].only == old.field.only && new.helpers@[j].is_filter
            == old.field.is_filter
}

/// Whether an expression stands in another.
spec fn part_in(e: Expr) -> spec_fn(Expr) -> bool {
    |a: Expr| part_of(a, e)
}

/// Whether it stands in one of these.
spec fn part_in_some(of: Seq<Expr>) -> spec_fn(Expr) -> bool {
    |a: Expr| exists|i: int| 0 <= i < of.len() && part_of(a, #[trigger] of[i])
}

/// Whether it stands in the parts of a chain after the first.
spec fn part_in_rest(of: Seq<(Sign, Expr)>) -> spec_fn(Expr) -> bool {
    |a: Expr| exists|i: int| 0 <= i < of.len() && part_of(a, (#[trigger] of[i]).1)
}

/// What is found is kept: an expression over the columns stays one.
proof fn lemma_kept(old: Found<'_>, new: Found<'_>, part: spec_fn(Expr) -> bool, e: Expr, to: Expr)
    requires
        finds_more(old, new, part),
        spined(e, to, leaf_now(*old.field, old.name@, old.own, old.helpers@)),
        old.own is Some || new == old,
    ensures
        spined(e, to, leaf_now(*new.field, new.name@, new.own, new.helpers@)),
{
    let a = leaf_now(*old.field, old.name@, old.own, old.helpers@);
    let b = leaf_now(*new.field, new.name@, new.own, new.helpers@);
    assert forall|n: Text, x: Expr| #[trigger] a(n, x) implies b(n, x) by {
        if !(old.own == Some(x) && n == old.name@) {
            let j = choose|j: int| #[trigger] helps(old.helpers@, *old.field, j, n, x);
            assert(new.helpers@[j] == old.helpers@[j]);
            assert(helps(new.helpers@, *new.field, j, n, x));
        }
    }
    lemma_leaf_more(e, to, a, b);
}

/// More is found twice.
proof fn lemma_finds_twice(
    old: Found<'_>,
    mid: Found<'_>,
    new: Found<'_>,
    a: spec_fn(Expr) -> bool,
    b: spec_fn(Expr) -> bool,
    part: spec_fn(Expr) -> bool,
)
    requires
        finds_more(old, mid, a),
        finds_more(mid, new, b),
        forall|x: Expr| #[trigger] a(x) ==> part(x),
        forall|x: Expr| #[trigger] b(x) ==> part(x),
    ensures
        finds_more(old, new, part),
{
    assert forall|j: int| 0 <= j < old.helpers@.len() implies #[trigger] new.helpers@[j]
        == old.helpers@[j] by {
        assert(mid.helpers@[j] == old.helpers@[j]);
    }
    assert forall|j: int| 0 <= j < old.taken@.len() implies #[trigger] new.taken@[j]
        == old.taken@[j] by {
        assert(mid.taken@[j] == old.taken@[j]);
    }
    assert forall|j: int| old.helpers@.len() <= j < new.helpers@.len() implies part(
        (#[trigger] new.helpers@[j]).value,
    ) && new.helpers@[j].only == old.field.only && new.helpers@[j].is_filter
        == old.field.is_filter by {
        if j < mid.helpers@.len() {
            assert(new.helpers@[j] == mid.helpers@[j]);
            assert(a(mid.helpers@[j].value));
        } else {
            assert(b(new.helpers@[j].value));
        }
    }
}

/// What is found in a part is found in the whole.
proof fn lemma_finds_whole(
    old: Found<'_>,
    new: Found<'_>,
    a: spec_fn(Expr) -> bool,
    part: spec_fn(Expr) -> bool,
)
    requires
        finds_more(old, new, a),
        forall|x: Expr| #[trigger] a(x) ==> part(x),
    ensures
        finds_more(old, new, part),
{
    assert forall|j: int| old.helpers@.len() <= j < new.helpers@.len() implies part(
        (#[trigger] new.helpers@[j]).value,
    ) && new.helpers@[j].only == old.field.only && new.helpers@[j].is_filter
        == old.field.is_filter by {
        assert(a(new.helpers@[j].value));
    }
}

/// A constant holds no column.
proof fn lemma_steady_any(e: Expr, to: Expr, a: Leaf, b: Leaf)
    requires
        steady(e),
        spined(e, to, a),
    ensures
        spined(e, to, b),
{
}

/// What the columns hold once more is found.
spec fn leaf_of(of: Found<'_>) -> Leaf {
    leaf_now(*of.field, of.name@, of.own, of.helpers@)
}

/// The expression of a part.
spec fn says_part(e: Expr, to: Expr, now: Found<'_>) -> bool {
    spined(e, to, leaf_of(now)) && (now.own is None ==> steady(e))
}

} // verus!

/// The same condition.
#[expect(
    clippy::manual_map,
    clippy::ref_option,
    reason = "the forms that the proof reads"
)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == *of,
)]
fn same_only(of: &Option<Expr>) -> Option<Expr> {
    match of {
        Some(only) => Some(same_expr(only)),
        None => None,
    }
}

#[verus_verify]
impl Found<'_> {
    /// The name of the column for an aggregate: the field's own for the first.
    #[verus_spec(r =>
        requires
            apart_helpers(*old(self)),
            is_aggregate_call(*of),
            old(self).own matches Some(a) ==> is_aggregate_call(a),
        ensures
            apart_helpers(*final(self)),
            final(self).own is Some,
            finds_more(*old(self), *final(self), part_in(*of)),
            leaf_of(*final(self))(r@, *of),
            forall|a: Expr| #[trigger] held_now(*final(self), a) == held_now(*old(self), a)
                + if a == *of { 1nat } else { 0nat },
    )]
    fn column(&mut self, of: &Expr) -> String {
        proof! { assert(part_of(*of, *of)); }
        if self.own.is_none() {
            self.own = Some(same_expr(of));
            return written(self.name);
        }
        let name = fresh(&self.taken, self.name);
        self.taken.push(written(&name));
        proof_decl! { let ghost had = self.helpers@; }
        self.helpers.push(Field {
            at: of.at,
            name: Title::Name(written(&name)),
            value: same_expr(of),
            only: same_only(&self.field.only),
            is_filter: self.field.is_filter,
        });
        proof! {
            assert forall|a: Expr| #[trigger] held_by(self.helpers@, a) == held_by(had, a)
                + if *of == a { 1nat } else { 0nat } by {
                lemma_held_push(had, self.helpers@.last(), a);
            }
            let j = self.helpers@.len() - 1;
            assert(helps(self.helpers@, *self.field, j, name@, *of));
        }
        name
    }

    /// An expression with a column in the place of each aggregate; `None` where it is none
    /// that computes with aggregates and constants.
    #[cfg_attr(
        not(verus_only),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            apart_helpers(*old(self)),
            old(self).own matches Some(a) ==> is_aggregate_call(a),
        ensures
            apart_helpers(*final(self)),
            finds_more(*old(self), *final(self), part_in(*of)),
            match r {
                Some(to) => says_part(*of, to, *final(self)) && forall|a: Expr| #[trigger]
                    held_now(*final(self), a) == held_now(*old(self), a) + times(*of, a),
                None => !steady(*of) && !has_spine(*of),
            },
    )]
    fn replaced(&mut self, of: &Expr) -> Option<Expr> {
        if is_steady(of) {
            return Some(same_expr(of));
        }
        proof_decl! {
            let ghost start = *self;
            let ghost whole = part_in(*of);
        }
        let says = if is_aggregate(of) {
            let name = self.column(of);
            proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
            Says::Name(Some(name))
        } else if !is_counting(of) {
            return None;
        } else {
            match &of.says {
                Says::Call(call) if matches!(call.kind, Kind::Scalar) => {
                    let args = self.replaced_all(&call.args);
                    proof! {
                        lemma_finds_whole(start, *self, part_in_some(call.args@), whole);
                        assert forall|a: Expr| #[trigger] times_all(call.args@, call.args@.len(), a) == times(*of, a) by {
                            lemma_times_parts(*of, call.args@, call.args@.len(), a);
                        }
                    }
                    let args = args?;
                    proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
                    Says::Call(Call {
                        name: call.name.clone(),
                        kind: call.kind,
                        is_quoted: call.is_quoted,
                        args,
                    })
                }
                Says::All(parts) => {
                    let made = self.replaced_all(parts);
                    proof! {
                        lemma_finds_whole(start, *self, part_in_some(parts@), whole);
                        assert forall|a: Expr| #[trigger] times_all(parts@, parts@.len(), a) == times(*of, a) by {
                            lemma_times_parts(*of, parts@, parts@.len(), a);
                        }
                    }
                    let made = made?;
                    proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
                    Says::All(made)
                }
                Says::Any(parts) => {
                    let made = self.replaced_all(parts);
                    proof! {
                        lemma_finds_whole(start, *self, part_in_some(parts@), whole);
                        assert forall|a: Expr| #[trigger] times_all(parts@, parts@.len(), a) == times(*of, a) by {
                            lemma_times_parts(*of, parts@, parts@.len(), a);
                        }
                    }
                    let made = made?;
                    proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
                    Says::Any(made)
                }
                Says::Chain(first, rest) => {
                    let start_of = self.replaced(first);
                    proof! { lemma_finds_whole(start, *self, part_in(**first), whole); }
                    let start_of = start_of?;
                    proof_decl! { let ghost mid = *self; }
                    let more = self.replaced_rest(rest);
                    proof! {
                        lemma_finds_twice(start, mid, *self, part_in(**first), part_in_rest(rest@), whole);
                        if mid.own is Some {
                            lemma_kept(mid, *self, part_in_rest(rest@), **first, start_of);
                        } else {
                            lemma_steady_any(**first, start_of, leaf_of(mid), leaf_of(*self));
                        }
                    }
                    let more = more?;
                    proof! {
                        assert forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a) by {
                            lemma_times_chain(*of, rest@, rest@.len(), a);
                            assert(held_now(mid, a) == held_now(start, a) + times(**first, a));
                            assert(held_now(*self, a) == held_now(mid, a) + times_rest(rest@, rest@.len(), a));
                            assert(times(*of, a) == times(**first, a) + times_rest(rest@, rest@.len(), a));
                        }
                    }
                    Says::Chain(Box::new(start_of), more)
                }
                Says::Compare(op, left, right) => {
                    let a = self.replaced(left);
                    proof! { lemma_finds_whole(start, *self, part_in(**left), whole); }
                    let a = a?;
                    proof_decl! { let ghost mid = *self; }
                    let b = self.replaced(right);
                    proof! {
                        lemma_finds_twice(start, mid, *self, part_in(**left), part_in(**right), whole);
                        if mid.own is Some {
                            lemma_kept(mid, *self, part_in(**right), **left, a);
                        } else {
                            lemma_steady_any(**left, a, leaf_of(mid), leaf_of(*self));
                        }
                    }
                    let b = b?;
                    proof! {
                        assert forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a) by {
                            assert(held_now(mid, a) == held_now(start, a) + times(**left, a));
                            assert(held_now(*self, a) == held_now(mid, a) + times(**right, a));
                            assert(times(*of, a) == times(**left, a) + times(**right, a));
                        }
                    }
                    Says::Compare(*op, Box::new(a), Box::new(b))
                }
                Says::Minus(x) => {
                    let y = self.replaced(x);
                    proof! { lemma_finds_whole(start, *self, part_in(**x), whole); }
                    let y = y?;
                    proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
                    Says::Minus(Box::new(y))
                }
                Says::Cast(x, name) => {
                    let y = self.replaced(x);
                    proof! { lemma_finds_whole(start, *self, part_in(**x), whole); }
                    let y = y?;
                    proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
                    Says::Cast(Box::new(y), name.clone())
                }
                Says::Not(x) => {
                    let y = self.replaced(x);
                    proof! { lemma_finds_whole(start, *self, part_in(**x), whole); }
                    let y = y?;
                    proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
                    Says::Not(Box::new(y))
                }
                Says::IsNull(x, is_not) => {
                    let y = self.replaced(x);
                    proof! { lemma_finds_whole(start, *self, part_in(**x), whole); }
                    let y = y?;
                    proof! { assert(forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times(*of, a)); }
                    Says::IsNull(Box::new(y), *is_not)
                }
                _ => return None,
            }
        };
        Some(Expr {
            at: of.at,
            outer: of.outer,
            has_parameter: of.has_parameter,
            has_name: true,
            says,
        })
    }

    /// The same of each of these.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            apart_helpers(*old(self)),
            old(self).own matches Some(a) ==> is_aggregate_call(a),
        ensures
            apart_helpers(*final(self)),
            finds_more(*old(self), *final(self), part_in_some(of@)),
            match r {
                Some(to) => to@.len() == of@.len() && (forall|i: int| 0 <= i < of@.len()
                    ==> says_part(#[trigger] of@[i], to@[i], *final(self)))
                    && forall|a: Expr| #[trigger] held_now(*final(self), a)
                        == held_now(*old(self), a) + times_all(of@, of@.len(), a),
                None => exists|i: int| 0 <= i < of@.len() && !steady(#[trigger] of@[i])
                    && !has_spine(of@[i]),
            },
    )]
    fn replaced_all(&mut self, of: &[Expr]) -> Option<Vec<Expr>> {
        proof_decl! { let ghost start = *self; }
        let mut all: Vec<Expr> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                start == *old(self),
                all@.len() == i,
                apart_helpers(*self),
                self.own matches Some(a) ==> is_aggregate_call(a),
                finds_more(start, *self, part_in_some(of@)),
                forall|k: int| 0 <= k < i ==> says_part(#[trigger] of@[k], all@[k], *self),
                forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times_all(of@, i as nat, a),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! {
                let ghost mid = *self;
                let ghost had = all@;
            }
            let to = self.replaced(&of[i]);
            proof! {
                lemma_finds_twice(
                    start, mid, *self, part_in_some(of@), part_in(of@[i as int]), part_in_some(of@),
                );
                assert forall|k: int| 0 <= k < i implies says_part(#[trigger] of@[k], had[k], *self) by {
                    assert(says_part(of@[k], had[k], mid));
                    if mid.own is Some {
                        lemma_kept(mid, *self, part_in(of@[i as int]), of@[k], had[k]);
                    } else {
                        lemma_steady_any(of@[k], had[k], leaf_of(mid), leaf_of(*self));
                    }
                }
            }
            all.push(to?);
            i += 1;
        }
        Some(all)
    }

    /// The same of the parts of a chain after the first.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            apart_helpers(*old(self)),
            old(self).own matches Some(a) ==> is_aggregate_call(a),
        ensures
            apart_helpers(*final(self)),
            finds_more(*old(self), *final(self), part_in_rest(of@)),
            match r {
                Some(to) => to@.len() == of@.len() && (forall|i: int| 0 <= i < of@.len()
                    ==> to@[i].0 == (#[trigger] of@[i]).0 && says_part(of@[i].1, to@[i].1, *final(self)))
                    && forall|a: Expr| #[trigger] held_now(*final(self), a)
                        == held_now(*old(self), a) + times_rest(of@, of@.len(), a),
                None => exists|i: int| 0 <= i < of@.len() && !steady((#[trigger] of@[i]).1)
                    && !has_spine(of@[i].1),
            },
    )]
    fn replaced_rest(&mut self, of: &[(Sign, Expr)]) -> Option<Vec<(Sign, Expr)>> {
        proof_decl! { let ghost start = *self; }
        let mut all: Vec<(Sign, Expr)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                start == *old(self),
                all@.len() == i,
                apart_helpers(*self),
                self.own matches Some(a) ==> is_aggregate_call(a),
                finds_more(start, *self, part_in_rest(of@)),
                forall|k: int| 0 <= k < i ==> all@[k].0 == (#[trigger] of@[k]).0
                    && says_part(of@[k].1, all@[k].1, *self),
                forall|a: Expr| #[trigger] held_now(*self, a) == held_now(start, a) + times_rest(of@, i as nat, a),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! {
                let ghost mid = *self;
                let ghost had = all@;
            }
            let to = self.replaced(&of[i].1);
            proof! {
                lemma_finds_twice(
                    start, mid, *self, part_in_rest(of@), part_in(of@[i as int].1), part_in_rest(of@),
                );
                assert forall|k: int| 0 <= k < i implies had[k].0 == (#[trigger] of@[k]).0
                    && says_part(of@[k].1, had[k].1, *self) by {
                    assert(says_part(of@[k].1, had[k].1, mid));
                    if mid.own is Some {
                        lemma_kept(mid, *self, part_in(of@[i as int].1), of@[k].1, had[k].1);
                    } else {
                        lemma_steady_any(of@[k].1, had[k].1, leaf_of(mid), leaf_of(*self));
                    }
                }
            }
            all.push((of[i].0, to?));
            i += 1;
        }
        Some(all)
    }
}

/// Whether each aggregate reads rows, or counts them. One of a constant that is not written out,
/// as `1 + 1`, is worked out before a row is read, and is not lowered as a column.
#[expect(clippy::collapsible_if, reason = "Verus takes no chain of `let`")]
#[verus_verify]
#[verus_spec(r =>
    ensures
        !r ==> exists|i: int| 0 <= i < of@.len() && !agg_proved((#[trigger] of@[i]).value),
)]
fn all_read_rows(of: &[Field]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if let Says::Call(call) = &of[i].value.says {
            if !call.args.is_empty()
                && !matches!(call.args[0].says, Says::Star)
                && !call.args[0].has_name
                && fixed_of(&call.name, &call.args).is_none()
                && !(call.name.as_str() == "count"
                    && call.args.len() == 1
                    && is_fixed(&call.args[0]))
            {
                proof! {
                    assert(!fixes(*call) && !is_there(call.args@[0]) || call.args@.len() != 1
                        || call.name@ != "count"@);
                    assert(!fixes(*call));
                    assert(!agg_proved(of@[i as int].value));
                }
                return false;
            }
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lower<'_> {
    /// A `STATS` with each aggregate alone, before it the same with the fields that are added
    /// for aggregates beside others, and the fields that compute with them all; `None` where
    /// each is alone already, or a field is more than aggregates and constants.
    #[expect(clippy::question_mark, reason = "the forms that the proof reads")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[verus_spec(r =>
        ensures
            r matches Some(all) ==> widened(self.text@, *of, all.0) && exists|places: Seq<int>| #[trigger]
                split_so(self.text@, all.0, all.1, all.2@, places),
            r matches Some(all) ==> each_once(*of) ==> apart_values(all.1.gives@),
            r is Some ==> exists|i: int| 0 <= i < of.gives@.len()
                && !is_aggregate_call((#[trigger] of.gives@[i]).value),
            r is None ==> (forall|i: int| 0 <= i < of.gives@.len()
                ==> is_aggregate_call((#[trigger] of.gives@[i]).value)) || exists|i: int|
                0 <= i < of.gives@.len() && (named(self.text@, #[trigger] of.gives@[i]) is None
                    || !has_spine(of.gives@[i].value)),
    )]
    fn split(&self, of: &Stats) -> Option<(Stats, Stats, Vec<Field>)> {
        let mut taken: Vec<String> = Vec::new();
        let n = of.gives.len();
        let mut i = 0;
        let mut alone = true;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n == of.gives@.len(),
                taken@.len() == i,
                alone == forall|k: int| 0 <= k < i ==> is_aggregate_call((#[trigger] of.gives@[k]).value),
                forall|k: int| 0 <= k < i ==> named(self.text@, #[trigger] of.gives@[k]) == Some(taken@[k]@),
            decreases n - i,
        ))]
        while i < n {
            let Some(asked) = self.asked(&of.gives[i]) else {
                proof! { assert(named(self.text@, of.gives@[i as int]) is None); }
                return None;
            };
            proof! {
                let t = super::stats_over_proof::told_of(self.text@);
                assert(title(t, of.gives@[i as int]) == Some(asked.name@));
            }
            alone = alone && is_aggregate(&of.gives[i].value);
            taken.push(asked.name);
            i += 1;
        }
        if alone {
            return None;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= of.by@.len(),
                n == of.gives@.len() <= taken@.len(),
                forall|k: int| 0 <= k < n ==> named(self.text@, #[trigger] of.gives@[k]) == Some(taken@[k]@),
                forall|l: int| 0 <= l < k ==> (named(self.text@, #[trigger] of.by@[l]) matches Some(name)
                    ==> exists|i: int| 0 <= i < taken@.len() && (#[trigger] taken@[i])@ == name),
            decreases of.by@.len() - k,
        ))]
        while k < of.by.len() {
            proof_decl! { let ghost had = taken@; }
            if let Some(asked) = self.asked(&of.by[k]) {
                proof! {
                    let t = super::stats_over_proof::told_of(self.text@);
                    assert(title(t, of.by@[k as int]) == Some(asked.name@));
                }
                taken.push(asked.name);
                proof! { assert(taken@[had.len() as int]@ == asked.name@); }
            }
            proof! {
                assert forall|l: int| 0 <= l <= k implies (named(self.text@, #[trigger] of.by@[l]) matches Some(name)
                    ==> exists|i: int| 0 <= i < taken@.len() && (#[trigger] taken@[i])@ == name) by {
                    if l < k {
                        if let Some(name) = named(self.text@, of.by@[l]) {
                            let i = choose|i: int| 0 <= i < had.len() && (#[trigger] had[i])@ == name;
                            assert(taken@[i] == had[i]);
                        }
                    }
                }
            }
            k += 1;
        }
        proof_decl! {
            let ghost base = taken@;
            let ghost mut places: Seq<int> = Seq::empty();
        }
        let mut gives: Vec<Field> = Vec::new();
        let mut helpers: Vec<Field> = Vec::new();
        let mut after: Vec<Field> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n == of.gives@.len(),
                n <= base.len() <= taken@.len() == base.len() + helpers@.len(),
                forall|k: int| 0 <= k < base.len() ==> #[trigger] taken@[k] == base[k],
                forall|k: int| 0 <= k < n ==> named(self.text@, #[trigger] of.gives@[k]) == Some(base[k]@),
                forall|a: int, b: int| 0 <= a < b < taken@.len() && base.len() <= b
                    ==> (#[trigger] taken@[a])@ != (#[trigger] taken@[b])@,
                forall|j: int| 0 <= j < helpers@.len() ==> {
                    &&& (#[trigger] helpers@[j]).name matches Title::Name(m) && m@ == taken@[base.len() + j]@
                    &&& is_aggregate_call(helpers@[j].value)
                    &&& exists|p: int| 0 <= p < n && is_from(helpers@[j], #[trigger] of.gives@[p])
                },
                split_upto(self.text@, of.gives@, gives@, helpers@, after@, places, i as int),
                forall|a: Expr| #[trigger] held_by(gives@, a) + held_by(helpers@, a)
                    == times_fields(of.gives@, i as nat, a),
            decreases n - i,
        ))]
        while i < n {
            let field = &of.gives[i];
            proof_decl! {
                let ghost held = gives@;
                let ghost had = helpers@;
                let ghost computed = after@;
                let ghost at = places;
                let ghost names = taken@;
            }
            if is_aggregate(&field.value) {
                gives.push(same_field(field));
                proof! {
                    assert(part_of(field.value, field.value));
                    assert forall|a: Expr| #[trigger] held_by(gives@, a) + held_by(helpers@, a)
                        == times_fields(of.gives@, i as nat + 1, a) by {
                        lemma_held_push(held, gives@.last(), a);
                        assert(held_by(held, a) + held_by(had, a) == times_fields(of.gives@, i as nat, a));
                    }
                }
            } else {
                let name = written(&taken[i]);
                let mut found = Found {
                    field,
                    name: &name,
                    own: None,
                    helpers,
                    taken,
                };
                proof_decl! { let ghost start = found; }
                proof! { assert(apart_helpers(start)); }
                let to = found.replaced(&field.value);
                let Some(to) = to else {
                    proof! { assert(!has_spine(of.gives@[i as int].value)); }
                    return None;
                };
                let Some(own) = found.own else {
                    proof! { assert(steady(of.gives@[i as int].value)); }
                    return None;
                };
                proof_decl! { let ghost ended = found; }
                helpers = found.helpers;
                taken = found.taken;
                gives.push(Field {
                    at: field.at,
                    name: Title::Name(written(&name)),
                    value: own,
                    only: same_only(&field.only),
                    is_filter: field.is_filter,
                });
                after.push(Field {
                    at: field.at,
                    name: Title::Name(name),
                    value: to,
                    only: None,
                    is_filter: false,
                });
                proof! {
                    assert forall|a: Expr| #[trigger] held_by(gives@, a) + held_by(helpers@, a)
                        == times_fields(of.gives@, i as nat + 1, a) by {
                        lemma_held_push(held, gives@.last(), a);
                        assert(held_by(held, a) + held_by(had, a) == times_fields(of.gives@, i as nat, a));
                        assert(held_now(start, a) == held_by(had, a));
                        assert(held_now(ended, a) == held_now(start, a) + times(field.value, a));
                    }
                    places = places.push(i as int);
                    let alone = gives@[i as int];
                    let few = seq![alone] + helpers@;
                    let a = leaf_now(*field, name@, Some(own), helpers@);
                    let b = leaf_at(self.text@, few, Seq::empty(), 0);
                    assert forall|m: Text, x: Expr| #[trigger] a(m, x) implies b(m, x) by {
                        if own == x && m == name@ {
                            assert(leaf_from(self.text@, few, Seq::empty(), 0, 0, m, x));
                        } else {
                            let j = choose|j: int| #[trigger] helps(helpers@, *field, j, m, x);
                            assert(few[j + 1] == helpers@[j]);
                            assert(leaf_from(self.text@, few, Seq::empty(), 0, j + 1, m, x));
                        }
                    }
                    lemma_leaf_more(field.value, to, a, b);
                    assert(named(self.text@, of.gives@[i as int]) == Some(name@));
                    assert(field_split(self.text@, *field, alone, after@.last(), helpers@));
                    assert forall|k: int| 0 <= k < base.len() implies #[trigger] taken@[k] == base[k] by {
                        assert(names[k] == base[k]);
                    }
                    assert forall|j: int| 0 <= j < helpers@.len() implies {
                        &&& (#[trigger] helpers@[j]).name matches Title::Name(m) && m@ == taken@[base.len() + j]@
                        &&& is_aggregate_call(helpers@[j].value)
                        &&& exists|p: int| 0 <= p < n && is_from(helpers@[j], #[trigger] of.gives@[p])
                    } by {
                        if j < had.len() {
                            assert(helpers@[j] == had[j]);
                        } else {
                            assert(part_in(field.value)(helpers@[j].value));
                            assert(is_from(helpers@[j], of.gives@[i as int]));
                        }
                    }
                }
            }
            proof! {
                assert(gives@.drop_last() =~= held);
                assert(after@ == computed || after@.drop_last() =~= computed);
                lemma_split_more(
                    self.text@, of.gives@, held, gives@, had, helpers@, computed, after@, at, places, i as int,
                );
            }
            i += 1;
        }
        proof_decl! {
            let ghost firsts = gives@;
            let ghost added = helpers@;
        }
        let mut wide = same_fields(&of.gives);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= helpers@.len(),
                helpers@ == added,
                wide@ =~= of.gives@ + added.take(i as int),
                gives@ =~= firsts + added.take(i as int),
            decreases helpers@.len() - i,
        ))]
        while i < helpers.len() {
            wide.push(same_field(&helpers[i]));
            gives.push(same_field(&helpers[i]));
            i += 1;
        }
        let whole = Stats {
            is_inline: of.is_inline,
            gives: wide,
            by: same_fields(&of.by),
        };
        let alone = Stats {
            is_inline: of.is_inline,
            gives,
            by: same_fields(&of.by),
        };
        proof! {
            assert(added.take(i as int) =~= added);
            lemma_split_all(self.text@, *of, whole, alone, firsts, added, after@, places);
            assert(split_so(self.text@, whole, alone, after@, places));
            assert forall|j: int| of.gives@.len() <= j < whole.gives@.len() implies #[trigger]
                is_helper(self.text@, *of, whole.gives@, j) by {
                let one = whole.gives@[j];
                assert(one == added[j - n]);
                let b = base.len() + (j - n);
                assert(named(self.text@, one) == Some(taken@[b]@));
                assert forall|i: int| 0 <= i < n implies named(self.text@, #[trigger] of.gives@[i])
                    != named(self.text@, one) by {
                    assert(taken@[i] == base[i]);
                    assert(taken@[i]@ != taken@[b]@);
                }
                assert forall|k: int| 0 <= k < of.by@.len() implies named(self.text@, #[trigger] of.by@[k])
                    != named(self.text@, one) by {
                    if let Some(name) = named(self.text@, of.by@[k]) {
                        let i = choose|i: int| 0 <= i < base.len() && (#[trigger] base[i])@ == name;
                        assert(taken@[i] == base[i]);
                        assert(taken@[i]@ != taken@[b]@);
                    }
                }
                assert forall|i: int| n <= i < j implies named(self.text@, #[trigger] whole.gives@[i])
                    != named(self.text@, one) by {
                    assert(whole.gives@[i] == added[i - n]);
                    let a = base.len() + (i - n);
                    assert(taken@[a]@ != taken@[b]@);
                }
            }
        }
        let all = (whole, alone, after);
        proof! {
            assert forall|i: int| 0 <= i < of.gives@.len() implies #[trigger] all.0.gives@[i]
                == of.gives@[i] by {
            }
            assert(widened(self.text@, *of, all.0));
            assert(split_so(self.text@, all.0, all.1, all.2@, places));
            assert(each_once(*of) ==> apart_values(alone.gives@)) by {
                if each_once(*of) {
                    assert forall|a: Expr| #[trigger] held_by(alone.gives@, a) <= 1 by {
                        lemma_held_both(firsts, added, a);
                        assert(held_by(firsts, a) + held_by(added, a) == times_fields(of.gives@, n as nat, a));
                    }
                    lemma_held_apart(alone.gives@);
                }
            }
        }
        let r = Some(all);
        proof! {
            let one = r->Some_0;
            assert(one == all);
            assert(widened(self.text@, *of, one.0));
            assert(split_so(self.text@, one.0, one.1, one.2@, places));
            assert(exists|places: Seq<int>| #[trigger]
                split_so(self.text@, one.0, one.1, one.2@, places));
            assert(r matches Some(all) ==> widened(self.text@, *of, all.0)
                && exists|places: Seq<int>| #[trigger]
                    split_so(self.text@, all.0, all.1, all.2@, places));
        }
        r
    }

    /// The names of the columns after the first `n`, to drop them.
    #[verus_spec(r =>
        requires
            n <= wide.gives@.len(),
            forall|j: int| n <= j < wide.gives@.len() ==> (#[trigger] wide.gives@[j]).name is Name,
        ensures
            all_read(r@),
            r@.len() == wide.gives@.len() - n,
            forall|j: int| 0 <= j < r@.len() ==> {
                &&& (#[trigger] r@[j]).pieces@.len() == 1
                &&& named(self.text@, wide.gives@[n + j]) == Some(r@[j].pieces@[0]@)
            },
    )]
    fn added(&self, wide: &Stats, n: usize) -> Vec<Pattern> {
        let mut gone: Vec<Pattern> = Vec::new();
        let mut i = n;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= i <= wide.gives@.len(),
                gone@.len() == i - n,
                all_read(gone@),
                forall|j: int| n <= j < wide.gives@.len() ==> (#[trigger] wide.gives@[j]).name is Name,
                forall|j: int| 0 <= j < gone@.len() ==> {
                    &&& (#[trigger] gone@[j]).pieces@.len() == 1
                    &&& named(self.text@, wide.gives@[n + j]) == Some(gone@[j].pieces@[0]@)
                },
            decreases wide.gives@.len() - i,
        ))]
        while i < wide.gives.len() {
            let field = &wide.gives[i];
            proof! { assert(wide.gives@[i as int].name is Name); }
            if let Title::Name(name) = &field.name {
                let pieces = vec![written(name)];
                gone.push(Pattern {
                    at: field.at,
                    name: Some(written(name)),
                    pieces,
                });
            }
            i += 1;
        }
        gone
    }

    /// `STATS`: one node ([`Lower::one_stats`]), and an `EVAL` after it where fields compute
    /// with what their aggregates give.
    ///
    /// For every table that its input may give, it gives the groups of its rows and what the
    /// fields say of each: [`stages::stats_command`](super::stages::stats_command).
    #[expect(
        clippy::collapsible_if,
        clippy::question_mark,
        reason = "the forms that the proof reads"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None,
            forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may)]
                old(self).aggs is None && !old(self).env.series
                    && h.t.text == old(self).text@ && h.named == old(self).s.named()
                    && gives(plan.formal(), h, cols_of(old(self).env), series, may)
                    && stats_ready(h.t, cols_of(old(self).env), *stats)
                    && quiet_keys(h.t, cols_of(old(self).env), *stats)
                    && covers_stats(plan.formal(), h, cols_of(old(self).env), *stats)
                    ==> !final(self).env.series && r is Some && gives(
                        r->Some_0.formal(),
                        How { t: h.t, named: final(self).s.named() },
                        cols_of(final(self).env),
                        false,
                        then(may, stats_step(h.t, *stats)),
                    ) && tidy(
                        r->Some_0.formal(),
                        How { t: h.t, named: final(self).s.named() },
                        cols_of(final(self).env),
                    ) && cols_of(final(self).env) == stats_cols(h.t, cols_of(old(self).env), *stats),
            forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may)]
                old(self).aggs is None && !old(self).env.series
                    && h.t.text == old(self).text@ && h.named == old(self).s.named()
                    && gives(plan.formal(), h, cols_of(old(self).env), series, may)
                    && over_ready(h.t, cols_of(old(self).env), *stats)
                    && covers_over(plan.formal(), h, cols_of(old(self).env), *stats, may)
                    ==> !final(self).env.series && r is Some && gives(
                        r->Some_0.formal(),
                        How { t: h.t, named: final(self).s.named() },
                        cols_of(final(self).env),
                        false,
                        then(may, over_step(h.t, *stats)),
                    ) && tidy(
                        r->Some_0.formal(),
                        How { t: h.t, named: final(self).s.named() },
                        cols_of(final(self).env),
                    ) && alike_cols(
                        cols_of(final(self).env),
                        stats_cols(h.t, cols_of(old(self).env), *stats),
                    ) && singles_bounded(
                        h.t,
                        cols_of(old(self).env),
                        *stats,
                        cols_of(final(self).env),
                    ),
    )]
    pub(super) fn split_stats(&mut self, plan: Plan, stats: &Stats, at: ByteSpan) -> Option<Plan> {
        proof_decl! {
            let ghost start = *self;
            let ghost input = plan.formal();
            let ghost cols = cols_of(start.env);
        }
        let split = self.split(stats);
        if let Some((wide, alone, after)) = split {
            if self.is_one_node(&alone) && all_read_rows(&alone.gives) {
                proof_decl! {
                    let ghost places = choose|places: Seq<int>| #[trigger]
                        split_so(start.text@, wide, alone, after@, places);
                }
                let made = self.one_stats(plan, &alone, at);
                proof_decl! {
                    let ghost mid = *self;
                }
                let Some(made) = made else {
                    proof! {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, may)]
                            start.aggs is None && !start.env.series
                                && h.t.text == start.text@ && h.named == start.s.named()
                                && gives(input, h, cols, series, may)
                                && over_ready(h.t, cols, *stats)
                                && covers_over(input, h, cols, *stats, may)
                                implies false by {
                            lemma_over_ready(input, h, cols, *stats, wide, alone, after@, places, may);
                        }
                    }
                    return None;
                };
                proof_decl! {
                    let ghost made_of = made.formal();
                }
                let r = self.eval(made, at, &after, "stats");
                // What a `STATS` gives is no time series.
                self.env.series = false;
                proof_decl! {
                    let ghost r_of = r.formal();
                    let ghost then_of = *self;
                }
                proof! {
                    let flags = choose|flags: Seq<bool>| #![trigger flags.len()]
                        flags.len() == after@.len() && says_flags(mid, after@, flags) && inv_fit(mid, after@, flags, after@.len()) && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #![trigger gives(made_of, h, cols_of(mid.env), series, may), eval_static(h.t, cols_of(mid.env), after@, flags)]
                        eval_given(h, mid, after@)
                            && gives(made_of, h, cols_of(mid.env), series, may)
                            && eval_static(h.t, cols_of(mid.env), after@, flags)
                            && covers_eval(made_of, h, cols_of(mid.env), after@, flags)
                            ==> cols_of(self.env) == super::evaluated_proof::cols_at(
                                h.t, cols_of(mid.env), after@, flags, after@.len() as nat,
                            ) && gives(
                                r_of,
                                How { t: h.t, named: self.s.named() },
                                cols_of(self.env),
                                series,
                                super::evaluated_proof::chained(may, h.t, after@, flags, after@.len() as nat),
                            );
                    assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #![trigger gives(input, h, cols, series, may)]
                        start.aggs is None && !start.env.series
                            && h.t.text == start.text@ && h.named == start.s.named()
                            && gives(input, h, cols, series, may)
                            && over_ready(h.t, cols, *stats)
                            && covers_over(input, h, cols, *stats, may)
                            implies gives(
                        r_of,
                        How { t: h.t, named: self.s.named() },
                        cols_of(self.env),
                        false,
                        then(may, over_step(h.t, wide)),
                    ) && tidy(r_of, How { t: h.t, named: self.s.named() }, cols_of(self.env))
                        && alike_cols(cols_of(self.env), stats_cols(h.t, cols, wide))
                        && singles_bounded(h.t, cols, wide, cols_of(self.env))
                        && named_fields(h.t, *stats, wide) by {
                        lemma_over_ready(input, h, cols, *stats, wide, alone, after@, places, may);
                        lemma_named_left(h.t, cols, *stats, wide, alone, after@, places);
                        lemma_known_may(input, h, cols, series, may);
                        let known = known_may(may, cols);
                        assert(gives(input, h, cols, series, known));
                        let h1 = How { t: h.t, named: mid.s.named() };
                        assert(cols_of(mid.env) == stats_cols(h.t, cols, alone));
                        let step = over_mids(may, h.t, cols, alone);
                        assert(gives(made_of, h1, cols_of(mid.env), false, step));
                        assert(tidy(made_of, h1, cols_of(mid.env)));
                        lemma_over_covers(input, h, cols, wide, alone, after@, places, may);
                        assert(eval_given(h1, mid, after@));
                        assert(flags_fit(h.t, cols_of(mid.env), after@, flags));
                        lemma_asks_given(mid, made_of, h1, after@, flags, false, step);
                        assert(gives(
                            made_of, h1, cols_of(mid.env), false,
                            well(h1, cols_of(mid.env), after@, step),
                        ));
                        lemma_over_gives(
                            input, r_of, h, How { t: h.t, named: self.s.named() }, cols,
                            cols_of(self.env), wide, alone, after@, places, flags, may, h1,
                            cols_of(mid.env),
                        );
                        super::stats_over_proof::lemma_over_cols(
                            h.t, cols, wide, alone, after@, places, flags,
                        );
                        super::stats_over_proof::lemma_over_made_tidy(
                            r_of, How { t: h.t, named: self.s.named() }, cols, alone, after@,
                            flags, wide, may,
                        );
                    }
                }
                let n = stats.gives.len();
                if wide.gives.len() == n {
                    proof! { assert(wide.gives@ =~= stats.gives@); }
                    return Some(r);
                }
                proof! {
                    assert forall|j: int| n <= j < wide.gives@.len() implies (#[trigger] wide.gives@[j]).name is Name by {
                        assert(is_helper(start.text@, *stats, wide.gives@, j));
                    }
                }
                let gone = self.added(&wide, n);
                let last = self.drop_columns(r, at, &gone);
                proof! {
                    assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #![trigger gives(input, h, cols, series, may)]
                        start.aggs is None && !start.env.series
                            && h.t.text == start.text@ && h.named == start.s.named()
                            && gives(input, h, cols, series, may)
                            && over_ready(h.t, cols, *stats)
                            && covers_over(input, h, cols, *stats, may)
                            implies gives(
                        last.formal(),
                        How { t: h.t, named: self.s.named() },
                        cols_of(self.env),
                        false,
                        then(may, over_step(h.t, *stats)),
                    ) && tidy(last.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env))
                        && alike_cols(cols_of(self.env), stats_cols(h.t, cols, *stats))
                        && singles_bounded(h.t, cols, *stats, cols_of(self.env))
                        && !self.env.series by {
                        let end = cols_of(then_of.env);
                        let h1 = How { t: h.t, named: then_of.s.named() };
                        let h2 = How { t: h.t, named: self.s.named() };
                        let step = then(may, over_step(h.t, wide));
                        assert(gives(r_of, h1, end, false, step));
                        super::stats_proof::tidied::lemma_stats_apart(h.t, cols, wide);
                        assert(!end.open);
                        assert(all_read(gone@));
                        super::evaluated_proof::lemma_gives_more(r_of, h1, h2, end, false, step);
                        super::columns_proof::lemma_tidy_more(r_of, h1, h2, end);
                        assert(gives(
                            last.formal(), h2, cols_of(self.env), false,
                            then(step, super::columns_proof::dropped_step(gone@)),
                        ));
                        lemma_gives_left(
                            last.formal(), h2, cols, end, *stats, wide, gone@, may,
                        );
                    }
                }
                return Some(last);
            }
            proof! {
                let places = choose|places: Seq<int>| #[trigger]
                    split_so(start.text@, wide, alone, after@, places);
                assert forall|t: Told| t.text == start.text@ && #[trigger] over_ready(t, cols, *stats)
                    implies false by {
                    assert(widened(t.text, *stats, wide) && split_so(t.text, wide, alone, after@, places));
                    lemma_parts_alone(t, cols, *stats, wide, alone, after@, places);
                    assert forall|i: int| 0 <= i < alone.gives@.len()
                        implies agg_proved((#[trigger] alone.gives@[i]).value) by {
                        assert(field_ready(t, cols, alone, alone.gives@[i]));
                    }
                }
            }
        }
        proof! {
            assert forall|t: Told| t.text == start.text@ && #[trigger] over_ready(t, cols, *stats)
                implies false by {
                assert(split is None);
                let i = choose|i: int| 0 <= i < stats.gives@.len()
                    && !is_aggregate_call((#[trigger] stats.gives@[i]).value);
                let j = choose|j: int| 0 <= j < stats.gives@.len()
                    && (named(start.text@, #[trigger] stats.gives@[j]) is None
                    || !has_spine(stats.gives@[j].value));
                assert(title(t, stats.gives@[j]) is Some);
            }
        }
        self.one_stats(plan, stats, at)
    }
}
