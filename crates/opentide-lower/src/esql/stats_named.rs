//! A `STATS` of which two fields give a column of one name: the later one is the column, and
//! a key is before an aggregate.
//!
//! Verus: proved in #5242
//!
//! [`Lower::stats`] lowers the fields that nothing shadows, which are those
//! [`stages::query`](super::stages) reads of a `STATS` (`last_named`, `given_fields`).
use opentide_core::ByteSpan;
use opentide_esql::reading::{Field, Stats};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::tidy;
use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, keeps};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, Told, given_fields, last_named, title};
use super::stats::REPLACED;
use super::stats_over::same_field;
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::{covers_over, named, over_ready, over_step};
#[cfg(verus_keep_ghost)]
use super::stats_proof::{stats_ready, stats_step};
#[cfg(verus_keep_ghost)]
use super::stats_whole::{covers_stats, quiet_keys};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

verus! {

broadcast use super::fits::lemma_extends_refl, super::fits::lemma_extends_trans;

/// Whether every field has a name, in a query of this text.
pub(super) open spec fn all_named(text: Seq<char>, of: Stats) -> bool {
    &&& forall|i: int| 0 <= i < of.by@.len() ==> named(text, #[trigger] of.by@[i]) is Some
    &&& forall|i: int| 0 <= i < of.gives@.len() ==> named(text, #[trigger] of.gives@[i]) is Some
}

/// What [`Lower::stats`] says of the plan it makes: `kept` are the fields that nothing
/// shadows, and it gives what `stages::stats_command` says of them. Where each is one
/// aggregate the rows are those of `stats_step`; where one computes with what its aggregate
/// gives they are those of `over_step`, and `flags` say of the fields of the `EVAL` after the
/// aggregates which hold no list, as the lowering finds. Either way they are `tidy`, which
/// the next command asks.
pub(super) open spec fn stats_lowered(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    kept: Stats,
    flags: Seq<bool>,
    r: Option<Plan>,
) -> bool {
    &&& all_named(before.text@, of) ==> kept_so(before.text@, of, kept)
    &&& forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols_of(before.env), series, may)]
        all_named(before.text@, of) && is_open_to(before, h) && gives(
            input,
            h,
            cols_of(before.env),
            series,
            may,
        ) && stats_ready(h.t, cols_of(before.env), kept) && quiet_keys(
            h.t,
            cols_of(before.env),
            kept,
        ) && covers_stats(input, h, cols_of(before.env), kept) ==> stats_given(
            after,
            h,
            then(may, stats_step(h.t, kept)),
            r,
        )
    &&& forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols_of(before.env), series, may)]
        all_named(before.text@, of) && is_open_to(before, h) && gives(
            input,
            h,
            cols_of(before.env),
            series,
            may,
        ) && over_ready(h.t, cols_of(before.env), kept) && covers_over(
            input,
            h,
            cols_of(before.env),
            kept,
            flags,
            may,
        ) ==> stats_given(after, h, then(may, over_step(h.t, kept)), r)
}

/// Whether a stage can be added to a query that is told so: no `STATS` is being read, and its
/// rows are no time series.
pub(super) open spec fn is_open_to(l: Lower<'_>, h: How) -> bool {
    &&& l.aggs is None && !l.env.series
    &&& h.t.text == l.text@ && h.named == l.s.named()
}

/// Whether there is a plan, which gives one of the tables of `may`, and they are tidy.
pub(super) open spec fn stats_given(
    after: Lower<'_>,
    h: How,
    may: spec_fn(Flow) -> bool,
    r: Option<Plan>,
) -> bool {
    let more = How { t: h.t, named: after.s.named() };
    &&& !after.env.series && r is Some
    &&& gives(r->Some_0.formal(), more, cols_of(after.env), false, may)
    &&& tidy(r->Some_0.formal(), more, cols_of(after.env))
}

/// Whether the fields of a `STATS` are those of another that nothing shadows.
#[verifier::opaque]
pub(super) open spec fn kept_so(text: Seq<char>, of: Stats, kept: Stats) -> bool {
    forall|t: Told| #[trigger]
        t.text == text ==> kept.by@ == last_named(t, of.by@) && kept.gives@ == given_fields(
            t,
            of.gives@,
            of.by@,
        )
}

/// Whether a field has a name that is none of these.
pub(super) open spec fn other_name(text: Seq<char>, names: Seq<Field>) -> spec_fn(Field) -> bool {
    |f: Field|
        !exists|k: int| 0 <= k < names.len() && named(text, #[trigger] names[k]) == named(text, f)
}

/// What stays of some fields is of them.
proof fn lemma_from(of: Seq<Field>, keep: spec_fn(Field) -> bool)
    ensures
        forall|i: int|
            0 <= i < of.filter(keep).len() ==> of.contains(#[trigger] of.filter(keep)[i]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_from(less, keep);
        assert forall|i: int| 0 <= i < of.filter(keep).len() implies of.contains(
            #[trigger] of.filter(keep)[i],
        ) by {
            if i < less.filter(keep).len() {
                let f = less.filter(keep)[i];
                assert(less.contains(f));
                let k = choose|k: int| 0 <= k < less.len() && less[k] == f;
                assert(of[k] == f);
            } else {
                assert(of[of.len() - 1] == of.last());
            }
        }
    }
}

/// The fields that nothing after them shadows, as `last_named` has them.
proof fn lemma_last_more(t: Told, fields: Seq<Field>, n: int)
    requires
        0 <= n < fields.len(),
    ensures
        last_named(t, fields.take(n + 1)) == last_named(t, fields.take(n)).filter(
            other_name(t.text, seq![fields[n]]),
        ).push(fields[n]),
{
    let less = fields.take(n + 1);
    assert(less.drop_last() =~= fields.take(n));
    assert(less.last() == fields[n]);
    let name = title(t, fields[n]);
    let one = seq![fields[n]];
    let other = other_name(t.text, one);
    let before = last_named(t, fields.take(n));
    assert forall|f: Field| #[trigger] other(f) == (title(t, f) != name) by {
        assert(named(t.text, one[0]) == name);
        assert(title(t, f) == named(t.text, f));
    }
    assert forall|g: spec_fn(Field) -> bool|
        (forall|f: Field| #[trigger]
            g(f) == (title(t, f) != name)) implies #[trigger] before.filter(g) == before.filter(
        other,
    ) by {
        assert(g =~= other);
    }
    reveal_with_fuel(last_named, 2);
}

/// The aggregates that no key shadows, as `given_fields` has them.
proof fn lemma_given_kept(t: Told, of: Stats)
    ensures
        given_fields(t, of.gives@, of.by@) == last_named(t, of.gives@).filter(
            other_name(t.text, of.by@),
        ),
{
    let other = other_name(t.text, of.by@);
    let before = last_named(t, of.gives@);
    let by = of.by@;
    assert forall|g: spec_fn(Field) -> bool|
        (forall|f: Field| #[trigger]
            g(f) == !exists|k: int|
                0 <= k < by.len() && title(t, #[trigger] by[k]) == title(
                    t,
                    f,
                )) implies #[trigger] before.filter(g) == before.filter(other) by {
        assert forall|f: Field| #[trigger] g(f) == other(f) by {
            assert(forall|h: Field| #[trigger] title(t, h) == named(t.text, h));
            assert(forall|k: int|
                0 <= k < by.len() ==> title(t, #[trigger] by[k]) == named(t.text, by[k]));
        }
        assert(g =~= other);
    }
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// The fields whose name is none of these.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < of@.len() ==> named(self.text@, #[trigger] of@[i]) is Some,
            forall|i: int| 0 <= i < names@.len() ==> named(self.text@, #[trigger] names@[i]) is Some,
        ensures
            r@ == of@.filter(other_name(self.text@, names@)),
    )]
    fn others(&self, of: &[Field], names: &[Field]) -> Vec<Field> {
        let mut kept: Vec<Field> = Vec::new();
        let mut i = 0;
        proof! { reveal(Seq::filter); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                forall|i: int| 0 <= i < of@.len() ==> named(self.text@, #[trigger] of@[i]) is Some,
                forall|i: int| 0 <= i < names@.len() ==> named(self.text@, #[trigger] names@[i]) is Some,
                kept@ == of@.take(i as int).filter(other_name(self.text@, names@)),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let mut is_other = true;
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < of@.len(),
                    k <= names@.len(),
                    is_other == !exists|n: int| 0 <= n < k
                        && named(self.text@, #[trigger] names@[n]) == named(self.text@, of@[i as int]),
                    forall|i: int| 0 <= i < of@.len() ==> named(self.text@, #[trigger] of@[i]) is Some,
                    forall|i: int| 0 <= i < names@.len() ==> named(self.text@, #[trigger] names@[i]) is Some,
                decreases names@.len() - k,
            ))]
            while k < names.len() {
                if self.is_same_name(&names[k], &of[i]) {
                    is_other = false;
                }
                k += 1;
            }
            if is_other {
                kept.push(same_field(&of[i]));
            }
            proof! {
                reveal(Seq::filter);
                assert(of@.take(i + 1).drop_last() =~= of@.take(i as int));
                assert(of@.take(i + 1).last() == of@[i as int]);
            }
            i += 1;
        }
        proof! { assert(of@.take(i as int) =~= of@); }
        kept
    }

    /// Whether two fields give a column of one name.
    #[verus_spec(r =>
        requires
            named(self.text@, *a) is Some,
        ensures
            r == (named(self.text@, *a) == named(self.text@, *b)),
    )]
    fn is_same_name(&self, a: &Field, b: &Field) -> bool {
        let (one, other) = (self.asked(a), self.asked(b));
        proof! {
            let t = super::stats_over_proof::told_of(self.text@);
            assert(title(t, *a) == named(self.text@, *a));
            assert(title(t, *b) == named(self.text@, *b));
        }
        match (one, other) {
            (Some(one), Some(other)) => one.name == other.name,
            _ => false,
        }
    }

    /// The fields that no later one shadows; `None` where one has no name.
    #[verus_spec(r =>
        ensures
            r is None ==> exists|i: int| 0 <= i < of@.len()
                && named(self.text@, #[trigger] of@[i]) is None,
            r matches Some(kept) ==> forall|i: int| 0 <= i < kept@.len()
                ==> named(self.text@, #[trigger] kept@[i]) is Some,
            r is Some ==> forall|i: int| 0 <= i < of@.len()
                ==> named(self.text@, #[trigger] of@[i]) is Some,
            r matches Some(kept) ==> forall|t: Told| #[trigger] t.text == self.text@
                ==> kept@ == last_named(t, of@),
    )]
    fn last_of(&self, of: &[Field]) -> Option<Vec<Field>> {
        let mut kept: Vec<Field> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                forall|k: int| 0 <= k < i ==> named(self.text@, #[trigger] of@[k]) is Some,
                forall|k: int| 0 <= k < kept@.len() ==> named(self.text@, #[trigger] kept@[k]) is Some,
                forall|t: Told| #[trigger] t.text == self.text@
                    ==> kept@ == last_named(t, of@.take(i as int)),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let is_named = !matches!(of[i].name, opentide_esql::reading::Title::Parameter);
            if !is_named {
                proof! { assert(named(self.text@, of@[i as int]) is None); }
                return None;
            }
            proof_decl! { let ghost held = kept@; }
            let this = [same_field(&of[i])];
            let mut less = self.others(&kept, &this);
            proof_decl! { let ghost fewer = less@; }
            less.push(same_field(&of[i]));
            kept = less;
            proof! {
                assert(this@ =~= seq![of@[i as int]]);
                assert forall|t: Told| #[trigger] t.text == self.text@
                    implies kept@ == last_named(t, of@.take(i + 1)) by {
                    lemma_last_more(t, of@, i as int);
                }
                assert forall|k: int| 0 <= k < kept@.len()
                    implies named(self.text@, #[trigger] kept@[k]) is Some by {
                    if k < fewer.len() {
                        lemma_from(held, other_name(self.text@, this@));
                        assert(held.contains(fewer[k]));
                    }
                }
            }
            i += 1;
        }
        proof! { assert(of@.take(i as int) =~= of@); }
        Some(kept)
    }

    /// A `STATS` of the fields that nothing shadows; `None` where one has no name.
    #[expect(clippy::question_mark, reason = "the form that the proof reads")]
    #[verus_spec(r =>
        ensures
            r is None ==> !all_named(self.text@, *of),
            r matches Some(kept) ==> kept_so(self.text@, *of, kept),
    )]
    fn unshadowed(&self, of: &Stats) -> Option<Stats> {
        let Some(by) = self.last_of(&of.by) else {
            return None;
        };
        let Some(last) = self.last_of(&of.gives) else {
            return None;
        };
        let kept = Stats {
            is_inline: of.is_inline,
            gives: self.others(&last, &of.by),
            by,
        };
        proof! {
            reveal(kept_so);
            assert forall|t: Told| #[trigger] t.text == self.text@ implies kept.by@ == last_named(t, of.by@)
                && kept.gives@ == given_fields(t, of.gives@, of.by@) by {
                lemma_given_kept(t, *of);
            }
        }
        Some(kept)
    }

    /// Says of each field that is not among the kept that another one is its column.
    // unproved(no-promise): what a query is told of its module.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None,
            final(self).s.named() == old(self).s.named(),
    )]
    fn say_shadowed(&mut self, of: &Stats, kept: &Stats) {
        for (all, stay) in [(&of.by, &kept.by), (&of.gives, &kept.gives)] {
            for field in all {
                if !stay.iter().any(|one| one.at == field.at) {
                    self.s.leave_out(field.at, REPLACED);
                }
            }
        }
    }

    /// `STATS`, of the fields that nothing shadows ([`Lower::split_stats`]).
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None,
            exists|kept: Stats, flags: Seq<bool>| #[trigger]
                stats_lowered(*old(self), *final(self), plan.formal(), *stats, kept, flags, r),
    )]
    pub(super) fn stats(&mut self, plan: Plan, stats: &Stats, at: ByteSpan) -> Option<Plan> {
        proof_decl! {
            let ghost start = *self;
        }
        let Some(kept) = self.unshadowed(stats) else {
            let r = self.split_stats(plan, stats, at);
            proof! {
                assert(!all_named(start.text@, *stats));
                assert(stats_lowered(
                    start, *self, plan.formal(), *stats, *stats, Seq::empty(), r,
                ));
            }
            return r;
        };
        if kept.by.len() != stats.by.len() || kept.gives.len() != stats.gives.len() {
            self.say_shadowed(stats, &kept);
        }
        proof_decl! {
            let ghost mid = *self;
            let ghost input = plan.formal();
        }
        let r = self.split_stats(plan, &kept, at);
        proof! {
            assert(mid.env == start.env && mid.s.named() == start.s.named());
            let flags = choose|flags: Seq<bool>| #![trigger flags.len()] (forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols_of(mid.env), series, may)]
                mid.aggs is None && !mid.env.series
                    && h.t.text == mid.text@ && h.named == mid.s.named()
                    && gives(input, h, cols_of(mid.env), series, may)
                    && over_ready(h.t, cols_of(mid.env), kept)
                    && covers_over(input, h, cols_of(mid.env), kept, flags, may)
                    ==> !self.env.series && r is Some && gives(
                        r->Some_0.formal(),
                        How { t: h.t, named: self.s.named() },
                        cols_of(self.env),
                        false,
                        then(may, over_step(h.t, kept)),
                    ) && tidy(
                        r->Some_0.formal(),
                        How { t: h.t, named: self.s.named() },
                        cols_of(self.env),
                    ));
            assert(stats_lowered(start, *self, input, *stats, kept, flags, r));
        }
        r
    }
}
