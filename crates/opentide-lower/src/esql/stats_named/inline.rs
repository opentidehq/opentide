//! `INLINE STATS`: each row with what the aggregates give of its groups.
//!
//! Where a key may be a list, a row is in a group for each of its values. The `STATS` of the
//! same fields ([`Lower::split_stats`]) gives the groups, and each row takes those whose keys
//! are among its own. Where no key is a list, a row is in one group, and `Lower::inline_window`
//! (`stats`) writes a window instead: what it owes is in `esql::inline_proof`.
//!
//! Verus: proved in #5242
#[cfg(verus_keep_ghost)]
mod composed;
#[cfg(verus_keep_ghost)]
mod found;
#[cfg(verus_keep_ghost)]
mod given;
#[cfg(verus_keep_ghost)]
pub(in crate::esql) mod looked;
#[cfg(verus_keep_ghost)]
mod written;

use opentide_core::ByteSpan;
use opentide_esql::reading::{Field, Says, Stats};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::columns_proof::flat_row;
#[cfg(verus_keep_ghost)]
use super::super::columns_proof::tidy;
#[cfg(verus_keep_ghost)]
use super::super::evaluated_proof::lemma_gives_more;
use super::super::expr::{Column, Columns, Env, Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::super::fits::{cols_of, extends};
#[cfg(verus_keep_ghost)]
use super::super::fits::{keeps, lemma_extends_refl, lemma_extends_trans};
#[cfg(verus_keep_ghost)]
use super::super::inline_proof::{
    covers_window, inline_step, window_ready, window_rows_ok, window_said,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning;
#[cfg(verus_keep_ghost)]
use super::super::named_proof::{lemma_gives_once, only_table};
#[cfg(verus_keep_ghost)]
use super::super::sorted_proof::{Turns, turned};
#[cfg(verus_keep_ghost)]
use super::super::staged::lemma_read_less;
#[cfg(verus_keep_ghost)]
use super::super::staged::{How, gives, is_read, once_of, then};
#[cfg(verus_keep_ghost)]
use super::super::stages::single_keys;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Flow, Told, inline_command, title, titles};
#[cfg(verus_keep_ghost)]
use super::super::stats_over_proof::reads_alike;
#[cfg(verus_keep_ghost)]
use super::super::stats_proof::{stats_ready, stats_step};
#[cfg(verus_keep_ghost)]
use super::super::stats_whole::known_single;
#[cfg(verus_keep_ghost)]
use super::super::stats_whole::{covers_stats, quiet_keys, rows_ok};
#[cfg(verus_keep_ghost)]
use super::super::steps::{is_steady, lemma_tidy_more};
#[cfg(verus_keep_ghost)]
use super::super::value::doubled;
use super::super::value::{Val, stored};
#[cfg(verus_keep_ghost)]
use super::super::windowed_proof::inline_cols;
#[cfg(verus_keep_ghost)]
use super::{all_named, kept_so};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Keys, Op, Plan, Predicate, Term, Via};
#[cfg(verus_keep_ghost)]
use crate::made::lemma_dressed_plan;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::says_aggregate;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::gives as term_gives;
use crate::words::{OnEmpty, Truth};
#[cfg(verus_keep_ghost)]
use composed::{lemma_extends_split, lemma_extends_through, lemma_once_covers};
#[cfg(verus_keep_ghost)]
use given::rows_asked;
#[cfg(verus_keep_ghost)]
use looked::{key_values, stored_all, well_named};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::value_at;

/// A key of an `INLINE STATS`.
#[verus_verify]
struct KeyOf {
    /// The column that it is.
    name: String,
    /// What it is, on a row as it comes.
    value: Val,
    /// Whether it is the column of its own name, which is there already.
    own: bool,
}

verus! {

/// What [`Lower::inline_stats`] says of the plan it makes: `kept` are the fields that nothing
/// shadows. Where it knows of each key that it holds no list (`one`), which it does of every
/// column that is said to hold none, the plan gives what `inline_command` says of them
/// ([`window_said`]).
pub(in crate::esql) open spec fn inline_lowered(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    kept: Stats,
    one: bool,
    r: Option<Plan>,
) -> bool {
    &&& all_named(before.text@, of) ==> kept_so(before.text@, of, kept)
    &&& all_named(before.text@, of) && before.aggs is None && !before.env.series
        && kept.gives@.len() > 0 ==> {
        &&& one || knows_lists(before, input, kept)
        &&& one && single_keys(cols_of(before.env), kept.by@) ==> r is Some && window_said(
            before,
            after,
            input,
            kept,
            r->0.formal(),
        )
    }
}

/// Whether a key may be a list as far as the lowering knows, or the proof asks of the query
/// what does not hold.
pub(in crate::esql) open spec fn knows_lists(l: Lower<'_>, input: Json, kept: Stats) -> bool {
    known_single(cols_of(l.env), kept.by@) ==> forall|h: How|
        !#[trigger] window_ready(h, l, input, kept)
}

/// What is asked of the plan below and of its rows is so where more plans have a name.
proof fn lemma_ready_later(h: How, before: Lower<'_>, mid: Lower<'_>, input: Json, of: Stats)
    requires
        window_ready(h, before, input, of),
        keeps(before, mid),
    ensures
        window_ready(How { t: h.t, named: mid.s.named() }, mid, input, of),
{
    let more = How { t: h.t, named: mid.s.named() };
    let cols = cols_of(before.env);
    assert(covers_stats(input, more, cols, of)) by {
        reveal(covers_stats);
        assert forall|p: means::Plan, w: World, at: Scope|
            #![trigger table(w, p, at)]
            says_plan(input, p) && is_read(more, w) implies (table(w, p, at) matches Ok(rows)
            ==> rows_ok(h.t, cols, of, rows)) by {
            lemma_read_less(h, more, w);
        }
    }
    assert(covers_window(input, more, cols, of)) by {
        reveal(covers_window);
        assert forall|p: means::Plan, w: World, at: Scope|
            #![trigger table(w, p, at)]
            says_plan(input, p) && is_read(more, w) implies (table(w, p, at) matches Ok(rows)
            ==> window_rows_ok(h.t, cols, of, rows)) by {
            lemma_read_less(h, more, w);
        }
    }
}

/// What is said of a plan that is written after the keys were read is said of it from before.
proof fn lemma_said_later(
    before: Lower<'_>,
    mid: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    r: Json,
)
    requires
        before.aggs is None,
        keeps(before, mid),
        window_said(mid, after, input, of, r),
    ensures
        window_said(before, after, input, of, r),
{
    let cols = cols_of(before.env);
    assert forall|h: How, turns: Turns, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols, false, turned(turns, may))]
        is_steady(before, turns) && gives(input, h, cols, false, turned(turns, may)) && tidy(
            input,
            h,
            cols,
        ) && window_ready(h, before, input, of) implies {
        let more = How { t: h.t, named: after.s.named() };
        &&& !after.env.series
        &&& cols_of(after.env) == inline_cols(h.t, cols, of)
        &&& gives(
            r,
            more,
            cols_of(after.env),
            false,
            turned(turns, then(may, inline_step(h.t, of))),
        )
        &&& tidy(r, more, cols_of(after.env))
    } by {
        let late = How { t: h.t, named: mid.s.named() };
        lemma_ready_later(h, before, mid, input, of);
        lemma_gives_more(input, h, late, cols, false, turned(turns, may));
        lemma_tidy_more(input, h, late, cols);
        assert(is_steady(mid, turns));
    }
}

/// No query that the proof speaks of has a key without a name.
proof fn lemma_keys_titled(h: How, l: Lower<'_>, input: Json, of: Stats, k: int)
    requires
        0 <= k < of.by@.len(),
        of.by@[k].name is Parameter,
    ensures
        !window_ready(h, l, input, of),
{
    if window_ready(h, l, input, of) {
        assert(title(h.t, of.by@[k]) is Some);
    }
}

} // verus!

/// Whether none of the keys may be a list.
#[verus_spec(r =>
    ensures
        r == forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] keys@[k]).value.one,
)]
fn all_one(keys: &[KeyOf]) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= keys@.len(),
            forall|n: int| 0 <= n < k ==> (#[trigger] keys@[n]).value.one,
        decreases keys@.len() - k,
    ))]
    while k < keys.len() {
        if !keys[k].value.one {
            return false;
        }
        k += 1;
    }
    true
}

#[verus_verify]
impl Lower<'_> {
    /// `INLINE STATS`, of the fields that nothing shadows.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[expect(clippy::question_mark, reason = "the form that the proof reads")]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None && final(self).carried == old(self).carried,
            exists|kept: Stats, one: bool| #[trigger] inline_lowered(
                *old(self), *final(self), plan.formal(), *stats, kept, one, r,
            ),
    )]
    pub(in crate::esql) fn inline_stats(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
        proof_decl! {
            let ghost start = *self;
            let ghost input = plan.formal();
        }
        let Some(kept) = self.unshadowed(stats) else {
            proof! { assert(inline_lowered(start, *self, input, *stats, *stats, false, None)); }
            return None;
        };
        if self.env.series || self.aggs.is_some() {
            proof! { assert(inline_lowered(start, *self, input, *stats, kept, false, None)); }
            return None;
        }
        if kept.by.len() != stats.by.len() || kept.gives.len() != stats.gives.len() {
            self.say_shadowed(stats, &kept);
        }
        proof_decl! { let ghost told = *self; }
        let Some(keys) = self.inline_keys(&kept.by) else {
            proof! {
                let k = choose|k: int| 0 <= k < kept.by@.len() && (#[trigger] kept.by@[k]).name is Parameter;
                assert forall|h: How| !#[trigger] window_ready(h, start, input, kept) by {
                    lemma_keys_titled(h, start, input, kept, k);
                }
                assert(inline_lowered(start, *self, input, *stats, kept, false, None));
            }
            return None;
        };
        proof_decl! { let ghost mid = *self; }
        if all_one(&keys) {
            let r = self.inline_window(plan, &kept, at);
            proof! {
                assert(keeps(start, mid));
                if r is Some {
                    if kept.gives@.len() > 0 && single_keys(cols_of(start.env), kept.by@) {
                        lemma_said_later(start, mid, *self, input, kept, r->0.formal());
                    }
                    assert(inline_lowered(start, *self, input, *stats, kept, true, r));
                } else {
                    if kept.gives@.len() > 0 && known_single(cols_of(start.env), kept.by@) {
                        assert forall|h: How| !#[trigger] window_ready(h, start, input, kept) by {
                            if window_ready(h, start, input, kept) {
                                lemma_ready_later(h, start, mid, input, kept);
                            }
                        }
                    }
                    assert(inline_lowered(start, *self, input, *stats, kept, false, r));
                }
            }
            return r;
        }
        proof! { assert(!known_single(cols_of(start.env), kept.by@)); }
        let mut carried = Vec::new();
        std::mem::swap(&mut self.carried, &mut carried);
        let r = self.inline_lists(plan, &kept, keys, at);
        std::mem::swap(&mut self.carried, &mut carried);
        proof! { assert(inline_lowered(start, *self, input, *stats, kept, false, r)); }
        r
    }

    /// The keys, each read on the rows as they come; `None` where one has no name.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r is None ==> exists|k: int| 0 <= k < by@.len() && (#[trigger] by@[k]).name is Parameter,
            r matches Some(keys) ==> keys@.len() == by@.len() && (old(self).aggs is None
                && known_single(cols_of(old(self).env), by@) ==> forall|k: int|
                0 <= k < keys@.len() ==> (#[trigger] keys@[k]).value.one),
    )]
    fn inline_keys(&mut self, by: &[Field]) -> Option<Vec<KeyOf>> {
        proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
        proof_decl! { let ghost start = *self; }
        let mut keys: Vec<KeyOf> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= by@.len(),
                start == *old(self),
                keeps(start, *self),
                keys@.len() == i,
                start.aggs is None && known_single(cols_of(start.env), by@) ==> forall|k: int|
                    0 <= k < i ==> (#[trigger] keys@[k]).value.one,
            decreases by@.len() - i,
        ))]
        while i < by.len() {
            proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
            let field = &by[i];
            let asked = self.asked(field)?;
            let own = match &field.value.says {
                Says::Name(Some(name)) => {
                    name.as_str() == asked.name.as_str()
                        && self.env.column(name).stored.as_str() == stored(name).as_str()
                }
                _ => false,
            };
            let name = asked.name;
            let value = self.value(
                &field.value,
                Stands {
                    choosing: false,
                    several: false,
                    under_not: false,
                },
            );
            keys.push(KeyOf { name, value, own });
            i += 1;
        }
        Some(keys)
    }
}

#[verus_verify]
impl Lower<'_> {
    /// An `INLINE STATS` of which a key may be a list.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            old(self).aggs is None,
            !old(self).env.series,
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(self).aggs is None,
            forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may)]
                r is Some && lists_ready(
                    h,
                    *old(self),
                    *final(self),
                    plan.formal(),
                    *stats,
                    keys@,
                    series,
                    may,
                ) ==> lists_give(
                    r->0.formal(),
                    How { t: h.t, named: final(self).s.named() },
                    *old(self),
                    *stats,
                    keys@,
                    series,
                    may,
                    rows_of(h.t, *old(self), *final(self)),
                ),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    fn inline_lists(
        &mut self,
        plan: Plan,
        stats: &Stats,
        keys: Vec<KeyOf>,
        at: ByteSpan,
    ) -> Option<Plan> {
        proof_decl! {
            let ghost start = *self;
            let ghost input = plan.formal();
        }
        let mut env = same_env(&self.env);
        self.named = self.named.wrapping_add(1);
        let n = self.named;
        let rows_name = once_name("rows", n);
        proof_decl! { let ghost first_name = rows_name@; }
        let rows = self.s.plan(&rows_name, plan, true);
        proof_decl! {
            let ghost pushed = *self;
            let ghost read = rows.formal();
        }
        let again = rows.again();
        proof! {
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols_of(start.env), series, may)]
                h.named == start.s.named() && gives(input, h, cols_of(start.env), series, may)
                    && once_of(h.t, first_name) is Some implies gives(
                read,
                How { t: h.t, named: pushed.s.named() },
                cols_of(start.env),
                series,
                only_table(cols_of(start.env), once_of(h.t, first_name)->Some_0, series, may),
            ) by {
                let more = How { t: h.t, named: pushed.s.named() };
                assert(h.named.push((first_name, input)) =~= more.named);
                lemma_gives_once(
                    input,
                    read,
                    first_name,
                    h,
                    more,
                    cols_of(start.env),
                    series,
                    may,
                );
            }
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols_of(start.env), series, may)]
                h.named == start.s.named() && gives(input, h, cols_of(start.env), series, may)
                    && once_of(h.t, first_name) is Some && rows_ok(
                    h.t,
                    cols_of(start.env),
                    *stats,
                    once_of(h.t, first_name)->Some_0,
                ) implies covers_stats(
                read,
                How { t: h.t, named: pushed.s.named() },
                cols_of(start.env),
                *stats,
            ) by {
                lemma_once_covers(
                    read,
                    How { t: h.t, named: pushed.s.named() },
                    *stats,
                    cols_of(start.env),
                    once_of(h.t, first_name)->Some_0,
                    series,
                    may,
                );
            }
        }
        let groups = self.split_stats(again, stats, at);
        proof! { lemma_extends_split(start, pushed, *self, first_name, input); }
        let groups = groups?;
        proof_decl! {
            let ghost split = *self;
            let ghost grouped = groups.formal();
        }
        let groups_name = once_name("groups", n);
        proof_decl! { let ghost second_name = groups_name@; }
        let groups = self.s.plan(&groups_name, groups, true);
        proof_decl! {
            let ghost named = *self;
            let ghost found_ref = groups.formal();
        }
        proof! {
            lemma_extends_through(start, pushed, split, *self, first_name, second_name, input, grouped);
        }
        std::mem::swap(&mut self.env, &mut env);
        let found = env;
        let names = self.names_of(&stats.gives)?;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                self.text@ == named.text@,
                self.s.named() == named.s.named(),
                self.names == named.names,
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let ty = found.column(&names[i]).ty;
            let column = Column::made(&names[i], ty, false);
            self.env.columns.insert(names[i].clone(), column);
            i += 1;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= keys@.len(),
                self.text@ == named.text@,
                self.s.named() == named.s.named(),
                self.names == named.names,
            decreases keys@.len() - k,
        ))]
        while k < keys.len() {
            let key = &keys[k];
            let column = Column::made(&key.name, key.value.ty, key.value.one);
            self.env.columns.insert(key.name.clone(), column);
            k += 1;
        }
        let place = self.s.place(at);
        let made = joined(rows, groups, &keys, &names, place, self.s.via());
        proof! {
            lemma_extends_through(start, pushed, split, *self, first_name, second_name, input, grouped);
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols_of(start.env), series, may)]
                lists_ready(h, start, *self, input, *stats, keys@, series, may) implies lists_give(
                made.formal(),
                How { t: h.t, named: self.s.named() },
                start,
                *stats,
                keys@,
                series,
                may,
                rows_of(h.t, start, *self),
            ) by {
                let cols = cols_of(start.env);
                let n0 = start.s.named().len() as int;
                assert(self.s.named()[n0] == (first_name, input));
                assert(self.s.named().last() == (second_name, grouped));
                let rows = rows_of(h.t, start, *self);
                let mid = How { t: h.t, named: pushed.s.named() };
                let after = How { t: h.t, named: split.s.named() };
                let end = How { t: h.t, named: self.s.named() };
                let only = only_table(cols, rows, series, may);
                assert(gives(read, mid, cols, series, only));
                assert(covers_stats(read, mid, cols, *stats));
                let grouped_cols = cols_of(split.env);
                let step = then(only, stats_step(h.t, *stats));
                assert(h.t.text == pushed.text@);
                assert(h.t.text == start.text@);
                assert(after.named == split.s.named());
                assert(pushed.aggs is None);
                assert(!pushed.env.series);
                assert(pushed.env == start.env);
                assert(stats_ready(h.t, cols_of(pushed.env), *stats));
                assert(quiet_keys(h.t, cols_of(pushed.env), *stats));
                assert(gives(grouped, after, grouped_cols, false, step));
                let table = once_of(h.t, second_name)->Some_0;
                lemma_gives_once(
                    grouped,
                    found_ref,
                    second_name,
                    after,
                    end,
                    grouped_cols,
                    false,
                    step,
                );
                assert(h.named.push((first_name, input)).is_prefix_of(end.named));
                lemma_gives_once(input, read, first_name, h, end, cols, series, may);
                assert forall|p: means::Plan, w: World, at: Scope|
                    says_plan(made.formal(), p) && is_read(end, w) && keys_say(
                        h.t,
                        cols,
                        *stats,
                        rows,
                        owns(keys@),
                        key_terms(keys@),
                        w,
                    ) implies #[trigger] rows_said(p, w, at, h.t, cols, *stats, rows, series, may) by {
                    assert(module_names(names@) =~= stored_all(titles(h.t, stats.gives@))) by {
                        assert forall|c: int| 0 <= c < names@.len() implies titles(
                            h.t,
                            stats.gives@,
                        )[c] == (#[trigger] names@[c])@ by {
                            assert(title(h.t, stats.gives@[c]) == Some(names@[c]@));
                        }
                    }
                    assert(key_names(keys@) =~= stored_all(titles(h.t, stats.by@))) by {
                        assert forall|c: int| 0 <= c < keys@.len() implies titles(h.t, stats.by@)[c]
                            == (#[trigger] keys@[c]).name@ by {
                            assert(title(h.t, stats.by@[c]) == Some(keys@[c].name@));
                        }
                    }
                    composed::lemma_joined_rows(
                        *stats,
                        cols,
                        series,
                        may,
                        rows,
                        grouped_cols,
                        table,
                        end,
                        w,
                        p,
                        at,
                        read,
                        found_ref,
                        owns(keys@),
                        key_terms(keys@),
                    );
                }
            }
        }
        Some(made)
    }

    /// The names of some fields.
    #[verus_spec(r =>
        ensures
            r matches Some(names) ==> names@.len() == of@.len() && forall|t: Told, k: int|
                t.text == self.text@ && 0 <= k < of@.len() ==> #[trigger] title(t, of@[k]) == Some(
                    names@[k]@,
                ),
    )]
    fn names_of(&self, of: &[Field]) -> Option<Vec<String>> {
        let mut names: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                names@.len() == i,
                forall|t: Told, k: int|
                    t.text == self.text@ && 0 <= k < i ==> #[trigger] title(t, of@[k]) == Some(
                        names@[k]@,
                    ),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            names.push(self.asked(&of[i])?.name);
            i += 1;
        }
        Some(names)
    }
}

/// The same columns.
#[verus_verify]
fn same_env(of: &Env) -> Env {
    let mut columns: Vec<(String, Column)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.columns.0@.len(),
        decreases of.columns.0@.len() - i,
    ))]
    while i < of.columns.0.len() {
        let (name, column) = &of.columns.0[i];
        let same = Column {
            stored: column.stored.clone(),
            ty: column.ty,
            one: column.one,
        };
        columns.push((name.clone(), same));
        i += 1;
    }
    Env {
        columns: Columns(columns),
        open: of.open,
        ecs: of.ecs,
        clock: of.clock,
        series: of.series,
    }
}

/// The name of a plan that is evaluated once, by `format!`. Nothing is said of it: the proof
/// holds whatever the name is, of a run that reads the plan by it: that the name is new is not
/// proved, and of one that stood for another plan the claim would say nothing.
#[verus_verify(external_body)]
fn once_name(what: &str, n: usize) -> String {
    format!("{what}::{n}")
}

verus! {

/// The table of the rows, which an `INLINE STATS` evaluates once: of the first plan that it
/// names.
spec fn rows_of(t: Told, before: Lower<'_>, after: Lower<'_>) -> Table {
    once_of(t, after.s.named()[before.s.named().len() as int].0)->Some_0
}

/// What is asked of the query, of its rows and of the keys, for the rows of an `INLINE STATS`
/// with a key that may be a list.
spec fn lists_ready(
    h: How,
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    keys: Seq<KeyOf>,
    series: bool,
    may: spec_fn(Flow) -> bool,
) -> bool {
    let cols = cols_of(before.env);
    let rows = rows_of(h.t, before, after);
    &&& h.t.text == before.text@
    &&& h.named == before.s.named()
    &&& gives(
        input,
        h,
        cols,
        series,
        may,
    )
    // The two plans that are evaluated once each have one table.
    &&& once_of(h.t, after.s.named()[before.s.named().len() as int].0) is Some
    &&& once_of(h.t, after.s.named().last().0) is Some
    &&& of.by@.len() > 0
    &&& stats_ready(h.t, cols, of)
    &&& quiet_keys(h.t, cols, of)
    &&& well_named(h.t, of)
    &&& rows_ok(h.t, cols, of, rows)
    &&& rows_asked(h.t, cols, rows, of)
    &&& forall|i: int| 0 <= i < rows.len() ==> flat_row((#[trigger] rows[i]).row)
    &&& keys.len() == of.by@.len()
    &&& forall|k: int|
        0 <= k < keys.len() ==> title(h.t, of.by@[k]) == Some((#[trigger] keys[k]).name@)
}

/// What is asked of the keys in a run: a term of a key that is set is worth on each row what
/// the meaning says of the key, and a row has under a key that is its own column that.
spec fn keys_say(
    t: Told,
    cols: meaning::Columns,
    of: Stats,
    rows: Table,
    own: Seq<bool>,
    terms: Seq<Json>,
    w: World,
) -> bool {
    &&& forall|k: int, x: means::Term, here: Scope, i: int|
        0 <= k < of.by@.len() && !own[k] && 0 <= i < rows.len() && here.row == (
        #[trigger] rows[i]).row && #[trigger] says_term(terms[k], x) ==> #[trigger] term_gives(
            w,
            x,
            here,
            key_values(t, cols, of.by@, here.row)[k],
        )
    &&& forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < of.by@.len() && own[k] ==> value_at(
            (#[trigger] rows[i]).row,
            #[trigger] stored_all(titles(t, of.by@))[k],
        ) == key_values(t, cols, of.by@, rows[i].row)[k]
}

/// The rows of a plan read as those that `inline_command` says of these, which may come in.
spec fn rows_said(
    p: means::Plan,
    w: World,
    at: Scope,
    t: Told,
    cols: meaning::Columns,
    of: Stats,
    rows: Table,
    series: bool,
    may: spec_fn(Flow) -> bool,
) -> bool {
    &&& may(Flow { cols, rows, series })
    &&& table(w, p, at) matches Ok(out) && exists|bare: Flow|
        {
            &&& #[trigger] inline_command(t, of.by@, of.gives@, Flow { cols, rows, series }, bare)
            &&& out.len() == bare.rows.len()
            &&& forall|i: int|
                0 <= i < out.len() ==> reads_alike(
                    (#[trigger] out[i]).row,
                    bare.rows[i].row,
                    Seq::empty(),
                ) && out[i].behind == bare.rows[i].behind
        }
}

/// What the plan of an `INLINE STATS` with a key that may be a list gives: in every run where
/// the keys are worth what they say, the rows are ones that may come in, and the plan gives
/// what `inline_command` says of them.
spec fn lists_give(
    j: Json,
    h: How,
    before: Lower<'_>,
    of: Stats,
    keys: Seq<KeyOf>,
    series: bool,
    may: spec_fn(Flow) -> bool,
    rows: Table,
) -> bool {
    let cols = cols_of(before.env);
    &&& forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) && keys_say(
            h.t,
            cols,
            of,
            rows,
            owns(keys),
            key_terms(keys),
            w,
        ) ==> #[trigger] rows_said(p, w, at, h.t, cols, of, rows, series, may)
}

} // verus!

/// The names of the module for some columns.
#[verus_spec(r =>
    ensures
        r@.len() == names@.len(),
        forall|k: int| 0 <= k < names@.len() ==> (#[trigger] r@[k])@ == doubled(names@[k]@),
)]
fn all_stored(names: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == doubled(names@[k]@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        all.push(stored(&names[i]));
        i += 1;
    }
    all
}

verus! {

/// Whether a set has the keys at `places`, which are those that are no columns of their own.
spec fn sets_keys(set: Seq<(String, Term)>, keys: Seq<KeyOf>, places: Seq<int>) -> bool {
    &&& places.len() == set.len()
    &&& forall|i: int, j: int|
        0 <= i < j < places.len() ==> #[trigger] places[i] < #[trigger] places[j]
    &&& forall|j: int|
        0 <= j < places.len() ==> {
            &&& 0 <= #[trigger] places[j] < keys.len()
            &&& !keys[places[j]].own
            &&& set[j].0@ == doubled(keys[places[j]].name@)
            &&& set[j].1.formal() == keys[places[j]].value.term.formal()
        }
    &&& forall|k: int| 0 <= k < keys.len() && !(#[trigger] keys[k]).own ==> places.contains(k)
}

} // verus!
/// The keys that are no columns of the rows yet; none where each is.
#[verus_spec(r =>
    ensures
        r matches Some(set) ==> exists|places: Seq<int>|
            #[trigger] sets_keys(set@, keys@, places),
        r is None ==> forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] keys@[k]).own,
)]
fn keys_set(keys: &[KeyOf]) -> Option<Vec<(String, Term)>> {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost mut places = Seq::<int>::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            places.len() == set@.len(),
            forall|a: int, b: int|
                0 <= a < b < places.len() ==> #[trigger] places[a] < #[trigger] places[b],
            forall|j: int|
                0 <= j < places.len() ==> {
                    &&& 0 <= #[trigger] places[j] < i
                    &&& !keys@[places[j]].own
                    &&& set@[j].0@ == doubled(keys@[places[j]].name@)
                    &&& set@[j].1.formal() == keys@[places[j]].value.term.formal()
                },
            forall|k: int| 0 <= k < i && !(#[trigger] keys@[k]).own ==> places.contains(k),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if !keys[i].own {
            proof_decl! { let ghost before = places; }
            set.push((stored(&keys[i].name), keys[i].value.term.again()));
            proof! {
                places = places.push(i as int);
                assert forall|k: int| 0 <= k <= i && !(#[trigger] keys@[k]).own implies places
                    .contains(k) by {
                    if k < i {
                        let j = choose|j: int| 0 <= j < before.len() && before[j] == k;
                        assert(places[j] == k);
                    } else {
                        assert(places[places.len() - 1] == k);
                    }
                }
            }
        }
        i += 1;
    }
    let r = if set.is_empty() {
        proof! {
            assert forall|k: int| 0 <= k < keys@.len() implies (#[trigger] keys@[k]).own by {
                if !keys@[k].own {
                    assert(places.contains(k));
                }
            }
        }
        None
    } else {
        Some(set)
    };
    proof! {
        if r is Some {
            assert(sets_keys(r->0@, keys@, places));
        }
    }
    r
}

/// Each row with what its groups have: the keys set and the names that are given gone, and
/// the groups found for each.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> composed::is_joined(
                p,
                rows.formal(),
                groups.formal(),
                key_names(keys@),
                owns(keys@),
                key_terms(keys@),
                module_names(names@),
            ),
)]
fn joined(
    rows: Plan,
    groups: Plan,
    keys: &[KeyOf],
    names: &[String],
    place: ByteSpan,
    via: &[Via],
) -> Plan {
    proof_decl! { let ghost (read, grouped) = (rows, groups); }
    let set = keys_set(keys);
    proof_decl! { let ghost given = set; }
    let keyed = match set {
        Some(set) => {
            proof_decl! { let ghost all = set@; }
            let map = rows.map(set);
            proof_decl! { let ghost made = map; }
            let keyed = map.at(place, via);
            proof! {
                assert forall|m: means::Plan| #[trigger]
                    says_plan(keyed.formal(), m) implies composed::sets_over(
                    m,
                    read.formal(),
                    key_names(keys@),
                    owns(keys@),
                    key_terms(keys@),
                ) by {
                    lemma_dressed_plan(keyed.formal(), made.formal(), m);
                    let places = choose|places: Seq<int>| #[trigger]
                        sets_keys(all, keys@, places);
                    composed::lemma_sets_read(
                        read,
                        all,
                        made,
                        key_names(keys@),
                        owns(keys@),
                        key_terms(keys@),
                        places,
                        m,
                    );
                }
            }
            keyed
        }
        None => rows,
    };
    let stored_names = all_stored(names);
    proof_decl! { let ghost (below, gone) = (keyed, stored_names@); }
    let dropped = keyed.without(stored_names);
    proof_decl! { let ghost made = dropped; }
    let base = dropped.at(place, via);
    let found = finding(groups, keys, names);
    let passed = params(keys);
    proof_decl! { let ghost (finds, sent) = (found, passed@); }
    let apply = base.apply(passed, found, true);
    proof_decl! { let ghost applied = apply; }
    let r = apply.at(place, via);
    proof! {
        assert forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) implies composed::is_joined(
            p,
            read.formal(),
            grouped.formal(),
            key_names(keys@),
            owns(keys@),
            key_terms(keys@),
            module_names(names@),
        ) by {
            lemma_dressed_plan(r.formal(), applied.formal(), p);
            composed::lemma_apply_read(base, sent, finds, applied, key_names(keys@), p);
            let input = *p->Apply_input;
            lemma_dressed_plan(base.formal(), made.formal(), input);
            composed::lemma_drop_read(below, gone, made, module_names(names@), input);
            let m = *input->Map_input;
            let q = choose|q: means::Plan| #[trigger]
                found::is_finding(*p->Apply_plan, q, key_names(keys@), module_names(names@))
                    && says_plan(grouped.formal(), q);
            if given is None {
                assert forall|k: int| 0 <= k < keys@.len() implies #[trigger] owns(keys@)[k] by {
                    assert(keys@[k].own);
                }
            }
        }
    }
    r
}

verus! {

/// Which keys are columns of their own.
spec fn owns(keys: Seq<KeyOf>) -> Seq<bool> {
    Seq::new(keys.len(), |k: int| keys[k].own)
}

/// What each key is written as.
spec fn key_terms(keys: Seq<KeyOf>) -> Seq<opentide_semantics::json::Json> {
    Seq::new(keys.len(), |k: int| keys[k].value.term.formal())
}

} // verus!

/// What the plan of the groups is asked with: the keys of a row.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] r@[k]).0@ == doubled(keys@[k].name@),
        forall|k: int, x: means::Term|
            0 <= k < keys@.len() && #[trigger] says_term(r@[k].1.formal(), x) ==> x
                == means::Term::Field(doubled(keys@[k].name@), None),
)]
fn params(keys: &[KeyOf]) -> Vec<(String, Term)> {
    let mut all: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == doubled(keys@[k].name@),
            forall|k: int, x: means::Term|
                0 <= k < i && #[trigger] says_term(all@[k].1.formal(), x) ==> x
                    == means::Term::Field(doubled(keys@[k].name@), None),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let name = stored(&keys[i].name);
        let field = Term::field(&name, None);
        all.push((name, field));
        i += 1;
    }
    all
}

/// Whether a group is one of the row: each of its keys is among the row's, and a null is one
/// like another.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|k: int, p: means::Predicate|
            0 <= k < keys@.len() && #[trigger] says(r@[k].formal(), p) ==> found::is_key_test(
                p,
                doubled(keys@[k].name@),
            ),
)]
fn meets(keys: &[KeyOf]) -> Vec<Predicate> {
    let mut all: Vec<Predicate> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            all@.len() == i,
            forall|k: int, p: means::Predicate|
                0 <= k < i && #[trigger] says(all@[k].formal(), p) ==> found::is_key_test(
                    p,
                    doubled(keys@[k].name@),
                ),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let name = stored(&keys[i].name);
        let field = Term::field(&name, None);
        let passed = Term::param(&name);
        proof_decl! { let ghost (of, with) = (field, passed); }
        let values = vec![passed];
        proof_decl! { let ghost list = values@; }
        let same = Predicate::test(field, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost first = same; }
        let test = same.both_missing(Truth::True);
        proof! {
            assert(list =~= seq![with]);
            assert forall|p: means::Predicate| #[trigger]
                says(test.formal(), p) implies found::is_key_test(p, name@) by {
                written::lemma_key_test(of, with, list, first, test, name@, p);
            }
        }
        all.push(test);
        i += 1;
    }
    all
}

/// What each of some columns has in the groups of a row, each value of a list.
#[verus_spec(r =>
    ensures
        r@.len() == names@.len(),
        forall|k: int, a: means::Aggregate|
            0 <= k < names@.len() && #[trigger] says_aggregate(r@[k].formal(), a)
                ==> found::is_gathering(a, doubled(names@[k]@)),
)]
fn gathered(names: &[String]) -> Vec<Aggregate> {
    let mut all: Vec<Aggregate> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int, a: means::Aggregate|
                0 <= k < i && #[trigger] says_aggregate(all@[k].formal(), a)
                    ==> found::is_gathering(a, doubled(names@[k]@)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = stored(&names[i]);
        let field = Term::field(&name, None);
        proof_decl! { let ghost of = field; }
        let list = Agg::List(field);
        let first = Aggregate::new(&name, list);
        proof_decl! { let ghost one = first; }
        let second = first.with("elements", "each");
        proof_decl! { let ghost two = second; }
        let third = second.with("empty", "missing");
        proof! {
            assert forall|a: means::Aggregate| #[trigger]
                says_aggregate(third.formal(), a) implies found::is_gathering(a, name@) by {
                written::lemma_gathering(of, one, two, third, name@, a);
            }
        }
        all.push(third);
        i += 1;
    }
    all
}

verus! {

/// The names of the module for some columns.
spec fn module_names(names: Seq<String>) -> Seq<Text> {
    Seq::new(names.len(), |k: int| doubled(names[k]@))
}

/// The same of the keys.
spec fn key_names(keys: Seq<KeyOf>) -> Seq<Text> {
    Seq::new(keys.len(), |k: int| doubled(keys[k].name@))
}

} // verus!

/// The plan that finds the groups of a row.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> exists|q: means::Plan| #[trigger]
                found::is_finding(
                    p,
                    q,
                    key_names(keys@),
                    module_names(names@),
                ) && says_plan(groups.formal(), q),
)]
fn finding(groups: Plan, keys: &[KeyOf], names: &[String]) -> Plan {
    proof_decl! { let ghost input = groups; }
    let tests = meets(keys);
    proof_decl! { let ghost each_test = tests@; }
    let condition = Predicate::all(tests);
    proof_decl! { let ghost all = condition; }
    let among = groups.filter(condition);
    proof_decl! { let ghost filtered = among; }
    let aggs = gathered(names);
    proof_decl! { let ghost each_agg = aggs@; }
    let found = among.group(Keys::None, aggs, OnEmpty::Row);
    proof! {
        assert(crate::made::nodes::is_node(
            found.formal(),
            "group"@,
            seq![
                ("input"@, filtered.formal()),
                ("keys"@, crate::made::each_pair(Seq::empty())),
                ("aggs"@, crate::made::each(each_agg)),
                ("on_empty"@, OnEmpty::Row.formal()),
            ],
        )) by {
            let none = Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty();
            assert(seq![
                ("input"@, filtered.formal()),
                ("keys"@, crate::made::each_pair(Seq::empty())),
            ] + none + seq![("aggs"@, crate::made::each(each_agg))] + seq![
                ("on_empty"@, OnEmpty::Row.formal()),
            ] =~= seq![
                ("input"@, filtered.formal()),
                ("keys"@, crate::made::each_pair(Seq::empty())),
                ("aggs"@, crate::made::each(each_agg)),
                ("on_empty"@, OnEmpty::Row.formal()),
            ]);
        }
        let stored_keys = key_names(keys@);
        let stored_names = module_names(names@);
        assert forall|p: means::Plan| #[trigger]
            says_plan(found.formal(), p) implies exists|q: means::Plan| #[trigger]
            found::is_finding(p, q, stored_keys, stored_names) && says_plan(input.formal(), q) by {
            written::lemma_finding_read(
                input,
                each_test,
                all,
                filtered,
                each_agg,
                found,
                stored_keys,
                stored_names,
                p,
            );
        }
    }
    found
}
