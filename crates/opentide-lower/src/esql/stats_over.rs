//! `STATS x = MV_SLICE(VALUES(y), 0, 9)`: a field that computes with what its aggregate gives.
//!
//! Verus: proved in #5242
//!
//! Each aggregate is given the name of its field, so that the `STATS` is one node
//! (`stats_whole`), and an `EVAL` of the same names computes the rest (`evaluated`). That
//! these are the one `STATS` of the query is `stats_over_proof`'s.
use opentide_core::ByteSpan;
use opentide_esql::reading::{Call, Expr, Field, Kind, Says, Stats, Title};
use vstd::prelude::*;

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
use super::stages::{Flow, Told, is_aggregate_call, plain_literal, title};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::{alike_cols, singles_bounded};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::{
    around, covers_over, field_split, has_spine, known_may, lemma_known_may, lemma_no_spine,
    lemma_over_covers, lemma_over_gives, lemma_over_ready, lemma_split_more, named, over_mids,
    over_ready, over_step, spined, split_so, split_upto,
};
#[cfg(verus_keep_ghost)]
use super::stats_proof::{agg_proved, field_ready, stats_cols, stats_ready, stats_step};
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
fn same_expr(of: &Expr) -> Expr {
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

/// Whether a call is of a function that may stand around an aggregate, with constants after
/// its first argument.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (call.kind is Scalar && around(call.name@) && call.args@.len() > 0 && forall|i: int|
            1 <= i < call.args@.len() ==> plain_literal(#[trigger] call.args@[i])),
)]
fn is_around(call: &Call) -> bool {
    let name = call.name.as_str();
    let is_one = name == "mv_slice"
        || name == "mv_dedupe"
        || name == "mv_sum"
        || name == "mv_count"
        || name == "mv_avg"
        || name == "mv_concat"
        || name == "round"
        || name == "ceil"
        || name == "floor"
        || name == "abs";
    if !matches!(call.kind, Kind::Scalar) || !is_one || call.args.is_empty() {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= call.args@.len(),
            forall|k: int| 1 <= k < i ==> plain_literal(#[trigger] call.args@[k]),
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() {
        if !is_literal(&call.args[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether an expression is a number, a text or a boolean that the query writes.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == plain_literal(*of),
)]
fn is_literal(of: &Expr) -> bool {
    matches!(
        &of.says,
        Says::Number(_) | Says::Bool(_) | Says::Text(Some(_))
    )
}

/// The aggregate that an expression computes with, and the expression with a column of this
/// name in its place; `None` where there is more to it.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        match r {
            Some(two) => spined(*of, name@, two.0, two.1),
            None => !has_spine(*of),
        },
)]
fn aggregate_in(of: &Expr, name: &str) -> Option<(Expr, Expr)> {
    let (alone, says) = match &of.says {
        Says::Call(call) if matches!(call.kind, Kind::Aggregate) => {
            (same_expr(of), Says::Name(Some(written(name))))
        }
        Says::Call(call) => {
            if !is_around(call) {
                return None;
            }
            let (alone, first) = aggregate_in(&call.args[0], name)?;
            let mut args = vec![first];
            let mut i = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    1 <= i <= call.args@.len(),
                    args@.len() == i,
                    args@[0] == first,
                    forall|k: int| 1 <= k < i ==> args@[k] == #[trigger] call.args@[k],
                decreases call.args@.len() - i,
            ))]
            while i < call.args.len() {
                args.push(same_expr(&call.args[i]));
                i += 1;
            }
            let of = Call {
                name: call.name.clone(),
                kind: call.kind,
                is_quoted: call.is_quoted,
                args,
            };
            (alone, Says::Call(of))
        }
        Says::Chain(first, rest) => {
            let mut more = Vec::new();
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= rest@.len(),
                    more@ =~= rest@.take(i as int),
                    of.says matches Says::Chain(_, parts) && parts == *rest,
                    forall|k: int| 0 <= k < i ==> plain_literal((#[trigger] rest@[k]).1),
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                if !is_literal(&rest[i].1) {
                    proof! {
                        lemma_no_spine(*of, i as int);
                    }
                    return None;
                }
                more.push((rest[i].0, same_expr(&rest[i].1)));
                i += 1;
            }
            proof! { assert(rest@.take(i as int) =~= rest@); }
            let (alone, first) = aggregate_in(first, name)?;
            (alone, Says::Chain(Box::new(first), more))
        }
        _ => return None,
    };
    let computed = Expr {
        at: of.at,
        outer: of.outer,
        has_parameter: of.has_parameter,
        has_name: true,
        says,
    };
    Some((alone, computed))
}

/// Whether each aggregate reads rows, or counts them. One of a constant is worked out before
/// a row is read, and is not lowered as a column.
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
            {
                proof! { assert(!agg_proved(of@[i as int].value)); }
                return false;
            }
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lower<'_> {
    /// A `STATS` with each aggregate alone, and the fields that compute with them; `None`
    /// where each is alone already, or one of them is more than an aggregate and constants.
    #[expect(
        clippy::question_mark,
        clippy::manual_map,
        reason = "the forms that the proof reads"
    )]
    #[verus_spec(r =>
        ensures
            r matches Some(two) ==> exists|places: Seq<int>| #[trigger]
                split_so(self.text@, *of, two.0, two.1@, places),
            r is Some ==> exists|i: int| 0 <= i < of.gives@.len()
                && !is_aggregate_call((#[trigger] of.gives@[i]).value),
            r is None ==> (forall|i: int| 0 <= i < of.gives@.len()
                ==> is_aggregate_call((#[trigger] of.gives@[i]).value)) || exists|i: int|
                0 <= i < of.gives@.len() && (named(self.text@, #[trigger] of.gives@[i]) is None
                    || !has_spine(of.gives@[i].value)),
    )]
    fn split(&self, of: &Stats) -> Option<(Stats, Vec<Field>)> {
        let mut gives: Vec<Field> = Vec::new();
        let mut after: Vec<Field> = Vec::new();
        proof_decl! { let ghost mut places: Seq<int> = Seq::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.gives@.len(),
                split_upto(self.text@, of.gives@, gives@, after@, places, i as int),
                after@.len() == 0 ==> forall|k: int| 0 <= k < i
                    ==> is_aggregate_call((#[trigger] of.gives@[k]).value),
                after@.len() > 0 ==> exists|k: int| 0 <= k < i
                    && !is_aggregate_call((#[trigger] of.gives@[k]).value),
            decreases of.gives@.len() - i,
        ))]
        while i < of.gives.len() {
            let field = &of.gives[i];
            proof_decl! {
                let ghost held = gives@;
                let ghost computed = after@;
                let ghost at = places;
            }
            let Some(asked) = self.asked(field) else {
                proof! { assert(named(self.text@, of.gives@[i as int]) is None); }
                return None;
            };
            if matches!(&field.value.says, Says::Call(call) if matches!(call.kind, Kind::Aggregate))
            {
                gives.push(same_field(field));
            } else {
                let Some((alone, to)) = aggregate_in(&field.value, &asked.name) else {
                    proof! { assert(!has_spine(of.gives@[i as int].value)); }
                    return None;
                };
                let only = match &field.only {
                    Some(only) => Some(same_expr(only)),
                    None => None,
                };
                gives.push(Field {
                    at: field.at,
                    name: Title::Name(asked.name.clone()),
                    value: alone,
                    only,
                    is_filter: field.is_filter,
                });
                after.push(Field {
                    at: field.at,
                    name: Title::Name(asked.name),
                    value: to,
                    only: None,
                    is_filter: false,
                });
                proof! {
                    let t = super::stats_over_proof::told_of(self.text@);
                    assert(title(t, *field) == Some(asked.name@));
                    assert(named(self.text@, *field) == title(t, *field));
                    places = places.push(i as int);
                    assert(!is_aggregate_call(of.gives@[i as int].value));
                }
            }
            proof! {
                assert(gives@.drop_last() =~= held);
                assert(after@ == computed || after@.drop_last() =~= computed);
                lemma_split_more(
                    self.text@, of.gives@, held, gives@, computed, after@, at, places, i as int,
                );
            }
            i += 1;
        }
        if after.is_empty() {
            return None;
        }
        let alone = Stats {
            is_inline: of.is_inline,
            gives,
            by: same_fields(&of.by),
        };
        let split = Some((alone, after));
        proof! {
            reveal(split_so);
            let two = split->Some_0;
            assert(split_so(self.text@, *of, two.0, two.1@, places));
        }
        split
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
        if let Some((alone, after)) = split {
            if self.is_one_node(&alone) && all_read_rows(&alone.gives) {
                proof_decl! {
                    let ghost places = choose|places: Seq<int>| #[trigger]
                        split_so(start.text@, *stats, alone, after@, places);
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
                            lemma_over_ready(input, h, cols, *stats, alone, after@, places);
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
                                r.formal(),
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
                        r.formal(),
                        How { t: h.t, named: self.s.named() },
                        cols_of(self.env),
                        false,
                        then(may, over_step(h.t, *stats)),
                    ) && tidy(r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env))
                        && alike_cols(cols_of(self.env), stats_cols(h.t, cols, *stats))
                        && singles_bounded(h.t, cols, *stats, cols_of(self.env)) by {
                        lemma_over_ready(input, h, cols, *stats, alone, after@, places);
                        lemma_known_may(input, h, cols, series, may);
                        let known = known_may(may, cols);
                        assert(gives(input, h, cols, series, known));
                        let h1 = How { t: h.t, named: mid.s.named() };
                        assert(cols_of(mid.env) == stats_cols(h.t, cols, alone));
                        let step = over_mids(may, h.t, cols, alone);
                        assert(gives(made_of, h1, cols_of(mid.env), false, step));
                        assert(tidy(made_of, h1, cols_of(mid.env)));
                        lemma_over_covers(input, h, cols, *stats, alone, after@, places, may);
                        assert(eval_given(h1, mid, after@));
                        assert(flags_fit(h.t, cols_of(mid.env), after@, flags));
                        lemma_asks_given(mid, made_of, h1, after@, flags, false, step);
                        assert(gives(
                            made_of, h1, cols_of(mid.env), false,
                            well(h1, cols_of(mid.env), after@, step),
                        ));
                        lemma_over_gives(
                            input, r.formal(), h, How { t: h.t, named: self.s.named() }, cols,
                            cols_of(self.env), *stats, alone, after@, places, flags, may, h1,
                            cols_of(mid.env),
                        );
                        super::stats_over_proof::lemma_over_cols(
                            h.t, cols, *stats, alone, after@, places, flags,
                        );
                        super::stats_over_proof::lemma_over_made_tidy(
                            r.formal(), How { t: h.t, named: self.s.named() }, cols, alone, after@,
                            flags, *stats, may,
                        );
                    }
                }
                return Some(r);
            }
            proof! {
                let places = choose|places: Seq<int>| #[trigger]
                    split_so(start.text@, *stats, alone, after@, places);
                assert forall|t: Told| t.text == start.text@ && #[trigger] over_ready(t, cols, *stats)
                    implies false by {
                    assert(split_so(t.text, *stats, alone, after@, places));
                    assert(stats_ready(t, cols, alone));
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
