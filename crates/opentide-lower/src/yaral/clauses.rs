//! `match`, `outcome` and `condition`: the keys of the group, its aggregates and
//! what is above it.
//!
//! Verus: proved in #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says, Sign, WindowKind as Windows};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_placed, reads};
#[cfg(verus_keep_ghost)]
use super::conditions::{
    are_conditions, ctx_above, is_event_there, lemma_line_left, lemma_line_tested, lines_covered,
    says_there,
};
#[cfg(verus_keep_ghost)]
use super::exists::line_counts;
#[cfg(verus_keep_ghost)]
use super::expr::{lemma_still, only_told};
use super::fields;
#[cfg(verus_keep_ghost)]
use super::fields::Source;
#[cfg(verus_keep_ghost)]
use super::fits::{grows, has_own, placeholder_input, proved_in, read_term};
#[cfg(verus_keep_ghost)]
use super::joins::events_at;
#[cfg(verus_keep_ghost)]
use super::joins::{may_time, stage_blocks};
#[cfg(verus_keep_ghost)]
use super::keyed::{are_ids, keys_covered, lemma_placeholder_worth, names_part, names_parts};
#[cfg(verus_keep_ghost)]
use super::kinds::typed_as;
#[cfg(verus_keep_ghost)]
use super::lines::{
    Steps, are_lines, assigned, columns_of, is_bare, is_line, lemma_one_step, lemma_total_told,
    lemma_value_told, line_makes, steps_through,
};
#[cfg(verus_keep_ghost)]
use super::marked::names_in;
#[cfg(verus_keep_ghost)]
use super::needs::{lemma_every_grows, reads_every};
#[cfg(verus_keep_ghost)]
use super::page::{lemma_grows_aside, lemma_one_more, lemma_worth_before, terms_worth};
#[cfg(verus_keep_ghost)]
use super::parts::preorder;
#[cfg(verus_keep_ghost)]
use super::parts::values_of;
use super::query::{
    Blocks, Conditions, Outcomes, Rest, Window, WindowKind, assignment, bare_variable,
    placeholder_names,
};
#[cfg(verus_keep_ghost)]
use super::shows::terms_of;
#[cfg(verus_keep_ghost)]
use super::spelled::written_of_path;
#[cfg(verus_keep_ghost)]
use super::started::{keys_told, same_kind, window_kept};
use super::{Ctx, Lowering};
use crate::eql::value::decimal;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Argument, Boxed, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_term, says_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

/// Whether `match` of a query says a tumbling or hopping window of some seconds.
pub(super) open spec fn lowers_window(query: Query) -> bool {
    query.matched@.len() > 0 && (query.matched@[0].window matches Some(asked) && (
    asked.kind is Tumbling || asked.kind is Hop) && (asked.seconds matches Some(n) && n > 0))
}

/// Whether no input is the rows of a stage.
pub(super) open spec fn no_stage(l: Lowering) -> bool {
    forall|i: int| 0 <= i < l.inputs@.len() ==> !((#[trigger] l.inputs@[i]).source is Stage)
}

/// Whether some input is of events or detections, and none the rows of a stage.
pub(super) open spec fn timed_unsplit(l: Lowering) -> bool {
    &&& exists|i: int| #[trigger] events_at(l, i)
    &&& no_stage(l)
}

/// That is so whether a row stands for an event or for a group.
pub(super) proof fn lemma_rows_unsplit(l: Lowering, rows: bool)
    ensures
        timed_unsplit(Lowering { rows, ..l }) == timed_unsplit(l),
{
    let m = Lowering { rows, ..l };
    assert forall|i: int| events_at(m, i) == #[trigger] events_at(l, i) by {}
    if timed_unsplit(m) {
        let i = choose|i: int| #[trigger] events_at(m, i);
        assert(events_at(l, i));
    }
    if timed_unsplit(l) {
        let i = choose|i: int| #[trigger] events_at(l, i);
        assert(events_at(m, i));
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// The keys that `match` names: a field's value, or a placeholder's column.
    #[verus_spec(r =>
        ensures
            r@.len() == names@.len(),
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).0@ == names@[i].0@,
            proved_in(*old(self)) && !old(self).rows && keys_covered(*old(self), names@) ==> {
                &&& grows(*old(self), *final(self))
                &&& forall|by: Seq<Part>| #[trigger] names_parts(names@, by) ==> terms_worth(
                    *old(self),
                    *final(self),
                    Ctx::Above,
                    terms_of(r@),
                    by,
                    true,
                )
            },
    )]
    fn match_keys(
        &mut self,
        names: &[(String, Option<&Part>)],
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        proof_decl! {
            let ghost first = *self;
            let ghost all = proved_in(first) && !first.rows && keys_covered(first, names@);
        }
        proof! { lemma_still(first); }
        let mut keys: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                keys@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] keys@[k]).0@ == names@[k].0@,
                all == (proved_in(first) && !first.rows && keys_covered(first, names@)),
                all ==> grows(first, *self) && proved_in(*self),
                all ==> forall|by: Seq<Part>| #[trigger] names_parts(names@, by) ==> terms_worth(
                    first,
                    *self,
                    Ctx::Above,
                    terms_of(keys@),
                    by.take(i as int),
                    true,
                ),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            proof_decl! { let ghost (was, had) = (*self, keys@); }
            let place = self.session.place(at);
            let name = names[i].0.as_str();
            let (key, typed) = match names[i].1 {
                Some(expr) => {
                    let typed = self.typed(expr);
                    (self.value(expr, Ctx::Above, 0), typed)
                }
                None => (
                    self.placeholder_key(name, place),
                    self.typed_placeholder(name),
                ),
            };
            proof_decl! { let ghost bare = key; }
            let made = if names[i].1.is_some() || self.placeholders.get(name).is_some() {
                self.search_key(key, typed, place)
            } else {
                key
            };
            proof_decl! { let ghost term = made; }
            keys.push((names[i].0.clone(), made));
            proof! {
                if all {
                    assert(terms_of(keys@) =~= terms_of(had).push(term));
                    assert forall|by: Seq<Part>| #[trigger] names_parts(names@, by) implies terms_worth(
                        first, *self, Ctx::Above, terms_of(keys@), by.take(i + 1), true) by {
                        assert(names_part(names@[i as int], by[i as int]));
                        let part = by[i as int];
                        if names@[i as int].1 is None {
                            lemma_placeholder_worth(was, name@, bare, part);
                        }
                        lemma_one_more(first, was, *self, Ctx::Above, terms_of(had), by.take(i as int), bare, term, part, true);
                        assert(by.take(i as int).push(part) =~= by.take(i + 1));
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert forall|by: Seq<Part>| #[trigger] names_parts(names@, by) implies by.take(names@.len() as int) == by by {
                assert(by.take(names@.len() as int) =~= by);
            }
        }
        keys
    }

    /// The column of a placeholder that `match` groups by, or a box where there is none.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            self.placeholders.at(name@) matches Some(found) ==> reads(
                r,
                read_term(*self, placeholder_input(found, Ctx::Above), "$ph."@ + name@, Ctx::Above),
            ),
    )]
    pub(super) fn placeholder_key(&self, name: &str, place: ByteSpan) -> Term {
        let Some(found) = self.placeholders.get(name) else {
            let of = Argument::Of(Term::text(name));
            let boxed = Boxed::new("yaral.match", Why::Unresolved, vec![of]);
            return Term::boxed(boxed).at(place, self.session.via());
        };
        let input = if found.inputs.is_empty() {
            0
        } else {
            found.inputs[0]
        };
        proof! { reveal_strlit("$ph."); }
        let mut column = "$ph.".to_owned();
        column.push_str(name);
        let first = self.named(input, column.as_str(), Ctx::Above);
        proof_decl! { let ghost bare = first; }
        let r = first.at(place, self.session.via());
        proof! {
            lemma_placed(r, bare, read_term(*self, input as int, "$ph."@ + name@, Ctx::Above));
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The keys of `match`, and what its window puts on each input.
    #[verus_spec(
        requires
            old(rest).window is None,
        ensures
            names@.len() > 0 && parts.matched@.len() > 0 ==> final(rest).keys@.len() > 0,
            final(rest).window matches Some(w) ==> parts.matched@.len() > 0 && (
            parts.matched@[0].window matches Some(asked) && asked.seconds == Some(w.seconds)
                && w.seconds > 0 && same_kind(w.kind, asked.kind)),
            proved_in(*old(self)) && !old(self).rows && keys_covered(*old(self), names@) ==> grows(
                *old(self),
                *final(self),
            ),
            lowers_window(*parts) && timed_unsplit(*final(self)) ==> final(rest).window is Some,
            parts.matched@.len() == 0 ==> final(rest).keys@ == old(rest).keys@,
            window_kept(*parts, *final(rest)) ==> keys_told(
                *old(self),
                *final(self),
                names@,
                final(rest).keys@,
            ),
            parts.matched@.len() > 0 && !window_kept(*parts, *final(rest)) ==>
                final(rest).keys@.len() == names@.len() + 1 && keys_told(
                *old(self),
                *final(self),
                names@,
                final(rest).keys@.drop_last(),
            ),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::manual_map,
            reason = "a closure would have no contract for Verus"
        )
    )]
    pub(super) fn group_keys(
        &mut self,
        parts: &Query,
        names: &[(String, Option<&Part>)],
        rest: &mut Rest,
    ) {
        proof! { lemma_still(*self); }
        if parts.matched.is_empty() {
            return;
        }
        let clause = &parts.matched[0];
        let at = clause.at;
        rest.at = Some(at);
        self.session.stage(at);
        proof_decl! { let ghost staged = *self; }
        proof! { assert(keys_covered(*old(self), names@) ==> keys_covered(staged, names@)); }
        rest.keys = self.match_keys(names, at);
        proof! {
            if proved_in(*old(self)) && !old(self).rows && keys_covered(*old(self), names@) {
                assert(grows(*old(self), staged));
                lemma_grows_on(*old(self), staged, *self);
                assert forall|by: Seq<Part>| #[trigger] names_parts(names@, by) implies terms_worth(
                    *old(self), *self, Ctx::Above, terms_of(rest.keys@), by, true) by {
                    lemma_worth_before(*old(self), staged, *self, terms_of(rest.keys@), by);
                }
            }
            assert(keys_told(*old(self), *self, names@, rest.keys@));
        }
        proof_decl! { let ghost told = rest.keys@; }
        if let Some(window) = &clause.window {
            let kind = match &window.kind {
                Windows::Tumbling => Some(WindowKind::Tumbling),
                Windows::Hop => Some(WindowKind::Hop),
                Windows::After(pivot) => match self.input_named(pivot.as_str()) {
                    Some(input) => Some(WindowKind::After(input)),
                    None => None,
                },
                Windows::Before(pivot) => match self.input_named(pivot.as_str()) {
                    Some(input) => Some(WindowKind::Before(input)),
                    None => None,
                },
                Windows::Other => None,
            };
            let whole = self.keeps_windows(window.seconds, kind.as_ref());
            match (window.seconds, kind) {
                (Some(seconds), Some(kind)) if seconds > 0 && whole => {
                    rest.window = Some(Window {
                        seconds,
                        kind,
                        at: window.at,
                    });
                }
                _ => {
                    let term = self.boxed_window(window.at);
                    // No variable of a query has a name with a `$` in it.
                    rest.keys.push(("$window".to_owned(), term));
                    proof! { assert(rest.keys@.drop_last() =~= told); }
                }
            }
        }
    }

    /// Whether some input has a time, and a window keeps the rows of each in one block.
    ///
    /// A window over rows that hold for an interval puts them in several blocks, which is not
    /// lowered: the entity graph's, and a stage's own windows unless each is inside one block.
    #[verus_spec(r =>
        ensures
            timed_unsplit(*self) ==> r,
            r ==> exists|i: int| #[trigger] may_time(*self, i),
            r ==> forall|i: int|
                0 <= i < self.inputs@.len() ==> (stage_blocks(*self, #[trigger] self.inputs@[i])
                    matches Some(blocks) ==> splits_none(blocks, number, kind)),
    )]
    fn keeps_windows(&self, number: Option<i64>, kind: Option<&WindowKind>) -> bool {
        let mut timed = false;
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.inputs@.len(),
                forall|k: int| 0 <= k < n && #[trigger] events_at(*self, k) ==> timed,
                timed ==> exists|i: int| #[trigger] may_time(*self, i),
            decreases self.inputs@.len() - n,
        ))]
        while n < self.inputs.len() {
            if self.has_time(n) {
                timed = true;
            }
            n += 1;
        }
        let mut split = false;
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.inputs@.len(),
                no_stage(*self) ==> !split,
                !split ==> forall|i: int|
                    0 <= i < n ==> (stage_blocks(*self, #[trigger] self.inputs@[i])
                        matches Some(blocks) ==> splits_none(blocks, number, kind)),
            decreases self.inputs@.len() - n,
        ))]
        while n < self.inputs.len() {
            if let Some(blocks) = self.stage_window(&self.inputs[n]) {
                proof! { assert(self.inputs@[n as int].source is Stage); }
                if Self::splits(blocks, number, kind) {
                    split = true;
                }
            }
            n += 1;
        }
        timed && !split
    }

    /// Whether a window puts the rows of a stage with these blocks in several of its own.
    #[verus_spec(r =>
        ensures
            !r ==> splits_none(blocks, number, kind),
            (blocks matches Blocks::Apart(block) ==> block > 0) && (number matches Some(n) ==> n >= 0)
                ==> r == !(inside_blocks(blocks, number) && (kind matches Some(k) && *k is Tumbling)),
    )]
    fn splits(blocks: Blocks, number: Option<i64>, kind: Option<&WindowKind>) -> bool {
        // A block has a number of seconds above 0, so `checked_rem` always has an answer.
        let inside = match (blocks.seconds(), number) {
            (Some(block), Some(n)) => {
                proof! {
                    if block > 0 && n >= 0 {
                        vstd::arithmetic::div_mod::lemma_mod_bound(n as int, block as int);
                        vstd::arithmetic::div_mod::lemma_mod_bound(86_400, block as int);
                        vstd::arithmetic::div_mod::lemma_small_mod(0, block as nat);
                        assert(vstd::arithmetic::div_mod::rust_rem(n as int, block as int) == (n as int) % (block as int));
                        assert(vstd::arithmetic::div_mod::rust_rem(86_400, block as int) == 86_400int % (block as int));
                    }
                }
                matches!(n.checked_rem(block), Some(0))
                    && matches!(86_400_i64.checked_rem(block), Some(0))
            }
            _ => false,
        };
        let tumbles = match kind {
            Some(asked) => matches!(*asked, WindowKind::Tumbling),
            None => false,
        };
        !(inside && tumbles)
    }

    /// The box that a window is which is not lowered.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Opaque(call) && call.name == "yaral.window"@
                    && call.args.len() == 1 && call.reads is Outside && call.repeats is Never),
    )]
    fn boxed_window(&self, at: ByteSpan) -> Term {
        let of = Boxed::new(
            "yaral.window",
            Why::Unsupported,
            vec![Argument::Of(Term::text(self.session.written(at)))],
        );
        let made = Term::boxed(of);
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                x matches means::Term::Opaque(call) && call.name == "yaral.window"@
                    && call.args.len() == 1 && call.reads is Outside && call.repeats is Never) by {
                lemma_dressed_term(r.formal(), bare.formal(), x);
            }
        }
        r
    }

    /// Whether a query without `match` still makes groups: an outcome aggregates,
    /// or a rule's condition counts, which then goes by the event.
    /// `aggs::AGGREGATES` does not have every `window.*` that the meaning's
    /// `outcomes::is_aggregated` counts, as `window.mode`.
    #[verus_spec(r =>
        ensures
            r ==> (exists|k: int|
                0 <= k < parts.outcome@.len() && ((#[trigger] parts.outcome@[k]).says matches Says::Part(e)
                    && call_ensures(Self::aggregates_in, (&e,), true))) || (!self.search && exists|k: int|
                0 <= k < parts.condition@.len() && line_counts(*self, #[trigger] parts.condition@[k])),
            !r ==> forall|k: int|
                0 <= k < parts.outcome@.len() ==> ((#[trigger] parts.outcome@[k]).says matches Says::Part(e)
                    ==> call_ensures(Self::aggregates_in, (&e,), false)),
            !r && !self.search ==> forall|k: int|
                0 <= k < parts.condition@.len() ==> !line_counts(*self, #[trigger] parts.condition@[k]),
    )]
    pub(super) fn aggregates(&self, parts: &Query) -> bool {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.outcome@.len(),
                forall|k: int|
                    0 <= k < n ==> ((#[trigger] parts.outcome@[k]).says matches Says::Part(e)
                        ==> call_ensures(Self::aggregates_in, (&e,), false)),
            decreases parts.outcome@.len() - n,
        ))]
        while n < parts.outcome.len() {
            proof! { assert(parts.outcome@[n as int] == parts.outcome[n as int]); }
            match &parts.outcome[n].says {
                Says::Part(e) if Self::aggregates_in(e) => return true,
                _ => {}
            }
            n += 1;
        }
        !self.search && self.counts_in(parts)
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The keys of a rule without `match`: the id of the event of each input whose rows have
    /// one.
    #[verus_spec(r =>
        ensures
            exists|of: Seq<int>| #[trigger] are_ids(*self, r@, of, self.inputs@.len()),
    )]
    pub(super) fn event_ids(&self, at: ByteSpan) -> Vec<(String, Term)> {
        let mut keys: Vec<(String, Term)> = Vec::new();
        proof_decl! { let ghost mut of: Seq<int> = Seq::empty(); }
        let mut input = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                input <= self.inputs@.len(),
                are_ids(*self, keys@, of, input as nat),
            decreases self.inputs@.len() - input,
        ))]
        while input < self.inputs.len() {
            proof_decl! { let ghost (before, had) = (of, keys@); }
            if !self.has_no_id(input) {
                let made = self.named(input, "$id", Ctx::Above);
                proof_decl! { let ghost first = made; }
                let id = made.at(at, &[]);
                proof! {
                    lemma_placed(id, first, read_term(*self, input as int, "$id"@, Ctx::Above));
                    of = of.push(input as int);
                }
                proof_decl! { let ghost t = id; }
                keys.push((id_column(input), id));
                proof! {
                    assert(keys@.last().1 == t);
                    assert(of[of.len() - 1] == input as int);
                }
            }
            proof! {
                assert forall|c: int|
                    #![trigger of[c]]
                    #![trigger before[c]]
                    #![trigger had[c]]
                    0 <= c < before.len() implies of[c] == before[c] && keys@[c] == had[c] by {}
                assert forall|i: int| 0 <= i < input + 1 && has_own((#[trigger] self.inputs@[i]).source) implies of.contains(i) by {
                    if i < input {
                        let c = choose|c: int| 0 <= c < before.len() && before[c] == i;
                        assert(of[c] == i);
                    }
                }
            }
            input += 1;
        }
        keys
    }
}

verus! {

/// Whether a block of a stage lies inside one window of so many seconds that a day has whole.
pub(super) open spec fn inside_blocks(blocks: Blocks, number: Option<i64>) -> bool {
    match (blocks, number) {
        (Blocks::Apart(block), Some(n)) => block != 0 && n % block == 0 && 86_400int % (
        block as int) == 0,
        _ => false,
    }
}

/// Whether a window puts each block of a stage inside one of its own: said of blocks and a window of
/// a number of seconds that is not below 0.
pub(super) open spec fn splits_none(
    blocks: Blocks,
    number: Option<i64>,
    kind: Option<&WindowKind>,
) -> bool {
    (blocks matches Blocks::Apart(block) ==> block > 0) && (number matches Some(n) ==> n >= 0)
        ==> inside_blocks(blocks, number) && (kind matches Some(k) && *k is Tumbling)
}

/// Whether an expression names a variable of `outcome`.
pub(super) open spec fn reads_an_outcome(l: Lowering, expr: Part) -> bool {
    exists|k: int|
        0 <= k < names_in(preorder(expr)).len() && l.outcomes.has(
            #[trigger] names_in(preorder(expr))[k],
        )
}

} // verus!

/// The name of the column of an input's id.
#[verus_spec(r =>
    ensures
        r@ == "$id."@ + opentide_semantics::text::decimal(input as nat),
)]
fn id_column(input: usize) -> String {
    let mut name = "$id.".to_owned();
    decimal(input as u64, &mut name);
    name
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The outcome variables, each line in its order. Without a window, what is not aggregated
    /// is the same in every row of an event.
    #[verus_spec(r =>
        ensures
            proved_in(*old(self)) && are_lines(*old(self), parts.outcome@, aggregating) ==> {
                &&& proved_in(*final(self))
                &&& exists|steps: Steps| {
                    &&& #[trigger] steps_through(steps, parts.outcome@, grouped, aggregating)
                    &&& steps.at[0] == *old(self) && steps.at.last() == *final(self)
                    &&& steps.made.last() == columns_of(r)
                    &&& forall|k: int| 0 <= k < steps.at.len() ==> proved_in(#[trigger] steps.at[k])
                }
            },
    )]
    pub(super) fn outcome(&mut self, parts: &Query, grouped: bool, aggregating: bool) -> Outcomes {
        let mut out = Outcomes {
            aggregates: Vec::new(),
            after: Vec::new(),
            rows: Vec::new(),
        };
        let lines = parts.outcome.as_slice();
        proof_decl! {
            let ghost first = *self;
            let ghost all = proved_in(first) && are_lines(first, lines@, aggregating);
            let ghost mut steps = Steps { at: seq![first], made: seq![columns_of(out)], mid: seq![] };
        }
        proof! {
            assert(out.aggregates@ =~= seq![] && out.after@ =~= seq![] && out.rows@ =~= seq![]);
            assert(lines@.take(0) =~= seq![]);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= lines@.len(),
                first == *old(self),
                lines@ == parts.outcome@,
                all == (proved_in(first) && are_lines(first, lines@, aggregating)),
                all ==> {
                    &&& proved_in(*self) && self.profile == first.profile
                    &&& steps_through(steps, lines@.take(i as int), grouped, aggregating)
                    &&& steps.at[0] == first && steps.at[i as int] == *self
                    &&& steps.made[i as int] == columns_of(out)
                    &&& forall|k: int| 0 <= k < steps.at.len() ==> proved_in(#[trigger] steps.at[k])
                },
            decreases lines@.len() - i,
        ))]
        while i < lines.len() {
            proof_decl! { let ghost (was, had) = (*self, columns_of(out)); }
            self.outcome_line(&lines[i], grouped, aggregating, &mut out);
            proof! {
                if all {
                    let line = lines@[i as int];
                    if let Some((_, of)) = assigned(line) {
                        assert(is_line(first, of, aggregating));
                        assert(is_line(was, of, aggregating));
                    }
                    let now = columns_of(out);
                    let mid = choose|mid: Lowering| #[trigger] line_makes(was, mid, *self, had, now, line, grouped, aggregating);
                    lemma_one_step(steps, lines@, i as int, mid, *self, now, grouped, aggregating);
                    steps = Steps {
                        at: steps.at.push(*self),
                        made: steps.made.push(now),
                        mid: steps.mid.push(mid),
                    };
                }
            }
            i += 1;
        }
        proof! {
            assert(lines@.take(lines@.len() as int) =~= lines@);
            if all {
                assert(steps_through(steps, parts.outcome@, grouped, aggregating));
            }
        }
        out
    }

    /// A line of `outcome`.
    #[verus_spec(
        ensures
            proved_in(*old(self)) && (assigned(*statement) matches Some((_, of)) ==> is_line(
                *old(self),
                of,
                aggregating,
            )) ==> {
                &&& proved_in(*final(self)) && final(self).profile == old(self).profile
                &&& exists|mid: Lowering| #[trigger] line_makes(
                    *old(self),
                    mid,
                    *final(self),
                    columns_of(*old(out)),
                    columns_of(*final(out)),
                    *statement,
                    grouped,
                    aggregating,
                )
            },
    )]
    fn outcome_line(
        &mut self,
        statement: &Line,
        grouped: bool,
        aggregating: bool,
        out: &mut Outcomes,
    ) {
        proof_decl! { let ghost (was, had) = (*self, columns_of(*out)); }
        proof! { lemma_still(was); }
        let at = statement.at;
        let Some((left, sign, value)) = assignment(statement) else {
            self.nothing_assigned(at);
            proof! {
                lemma_grows_aside(was, *self);
                assert(line_makes(was, was, *self, had, columns_of(*out), *statement, grouped, aggregating));
            }
            return;
        };
        let (Some(name), true) = (bare_variable(left), matches!(sign, Sign::Eq)) else {
            self.nothing_assigned(at);
            proof! {
                lemma_grows_aside(was, *self);
                assert(line_makes(was, was, *self, had, columns_of(*out), *statement, grouped, aggregating));
            }
            return;
        };
        self.tell(value, 0);
        proof_decl! { let ghost start = *self; }
        proof! { lemma_grows_aside(was, start); }
        let typed = self.typed(value);
        proof! { assert(typed_as(was, *value, typed is Enum)); }
        let place = self.session.place(at);
        if aggregating && Self::aggregates_in(value) {
            let (mut made, read) = self.total_line(value, name.as_str());
            out.aggregates.append(&mut made);
            if let Some(term) = read {
                out.after.push((name.clone(), term, at));
            }
        } else if aggregating && !grouped && !self.reads_outcome(value) {
            let term = self.value(value, Ctx::Above, 0);
            let one = Aggregate::new(&name, Agg::Any(term)).at(place, self.session.via());
            out.aggregates.push(one);
        } else if aggregating {
            let term = self.value(value, Ctx::Grouped, 0);
            out.after.push((name.clone(), term, at));
        } else {
            let term = self.value(value, Ctx::Above, 0);
            out.rows.push((name.clone(), term, at));
        }
        proof_decl! { let ghost (mid, now) = (*self, columns_of(*out)); }
        proof! {
            assert(now.aggregates.take(had.aggregates.len() as int) =~= had.aggregates);
            if now.after.len() > had.after.len() {
                assert(now.after.take(had.after.len() as int) =~= had.after);
            }
            if now.rows.len() > had.rows.len() {
                assert(now.rows.take(had.rows.len() as int) =~= had.rows);
            }
        }
        self.defined.insert(name, typed);
        proof! {
            let (x, of) = assigned(*statement)->0;
            if proved_in(was) && is_line(was, of, aggregating) {
                assert(of == *value);
                if is_bare(of) {
                    if let Kind::Call(call) = of.is {
                        let one = values_of(call.args@)[0];
                        lemma_every_grows(was, start, one);
                        lemma_total_told(was, start, mid, now.aggregates.last(), call.name@, x, one, reads_every(was, one));
                    }
                } else if now.rows.len() > had.rows.len() {
                    lemma_value_told(was, start, mid, now.rows.last().1, of, Ctx::Above);
                } else if now.after.len() > had.after.len() {
                    lemma_value_told(was, start, mid, now.after.last().1, of, Ctx::Grouped);
                }
                lemma_grows_on(was, start, mid);
                lemma_still(mid);
                assert(grows(mid, Lowering { defined: mid.defined, ..*self }));
                assert(line_makes(was, mid, *self, had, now, *statement, grouped, aggregating));
            }
        }
    }

    /// Whether an expression reads a variable of `outcome`.
    #[verus_spec(r =>
        ensures
            r == reads_an_outcome(*self, *expr),
    )]
    pub(super) fn reads_outcome(&self, expr: &Part) -> bool {
        let names = placeholder_names(expr);
        proof_decl! { let ghost texts = names@.map_values(|name: String| name@); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                texts == names_in(preorder(*expr)),
                texts == names@.map_values(|name: String| name@),
                forall|k: int| 0 <= k < i ==> !self.outcomes.has(#[trigger] texts[k]),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            proof! { assert(texts[i as int] == names@[i as int]@); }
            if self.outcomes.contains(names[i].as_str()) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Says that a line of `outcome` is left out.
    #[verus_spec(
        ensures
            only_told(*old(self), *final(self)),
    )]
    fn nothing_assigned(&mut self, at: ByteSpan) {
        self.session.stage(at);
        self.session.leave_out(
            at,
            "an outcome statement that assigns nothing changes no row",
        );
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// `condition`: what is above the group.
    #[verus_spec(r =>
        ensures
            proved_in(*old(self)) && btree_set_inv(&old(self).optional) && lines_covered(parts.condition@) ==> {
                &&& grows(*old(self), *final(self))
                &&& exists|of: Seq<Part>| #[trigger] are_conditions(
                    *old(self),
                    *final(self),
                    ctx_above(grouped),
                    r.filters@,
                    of,
                    parts.condition@,
                )
            },
    )]
    pub(super) fn condition(&mut self, parts: &Query, grouped: bool) -> Conditions {
        let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
        let lines = parts.condition.as_slice();
        proof_decl! {
            let ghost first = *self;
            let ghost all = proved_in(first) && btree_set_inv(&first.optional) && lines_covered(lines@);
            let ghost mut of: Seq<Part> = Seq::empty();
        }
        proof! { lemma_still(first); }
        let mut filters: Vec<(Predicate, ByteSpan)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= lines@.len(),
                first == *old(self),
                lines@ == parts.condition@,
                ctx == ctx_above(grouped),
                all == (proved_in(first) && btree_set_inv(&first.optional) && lines_covered(lines@)),
                all ==> grows(first, *self) && proved_in(*self) && are_conditions(
                    first,
                    *self,
                    ctx,
                    filters@,
                    of,
                    lines@.take(i as int),
                ),
            decreases lines@.len() - i,
        ))]
        while i < lines.len() {
            let statement = &lines[i];
            let at = statement.at;
            proof_decl! { let ghost (was, had) = (*self, filters@); }
            if let Says::Part(whole) = &statement.says {
                if self.is_there_anyway(whole) {
                    self.session.leave_out(
                        at,
                        "an inner join, or the source itself, already says that these events are there",
                    );
                    proof! {
                        if all {
                            lemma_grows_aside(was, *self);
                            lemma_line_left(first, was, *self, ctx, filters@, of, lines@, i as int);
                        }
                    }
                } else {
                    self.tell(whole, 0);
                    proof_decl! { let ghost mid = *self; }
                    let made = self.truth(whole, ctx, 0);
                    proof_decl! { let ghost test = made; }
                    filters.push((made, at));
                    proof! {
                        if all {
                            assert(filters@.drop_last() =~= had);
                            lemma_grows_aside(was, mid);
                            lemma_line_tested(first, was, mid, *self, ctx, had, filters@, of, lines@, i as int, *whole, test);
                        }
                        of = of.push(*whole);
                    }
                }
            } else {
                self.session.stage(at);
                self.session
                    .leave_out(at, "a cross join tests nothing of a detection");
                proof! {
                    if all {
                        lemma_grows_aside(was, *self);
                        lemma_line_left(first, was, *self, ctx, filters@, of, lines@, i as int);
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert(lines@.take(lines@.len() as int) =~= lines@);
            if all {
                assert(are_conditions(first, *self, ctx_above(grouped), filters@, of, parts.condition@));
            }
        }
        proof_decl! { let ghost made = filters@; }
        let r = Conditions { filters };
        proof! {
            assert(r.filters@ == made);
            assert(all ==> are_conditions(*old(self), *self, ctx_above(grouped), r.filters@, of, parts.condition@));
            assert(all ==> grows(*old(self), *self));
        }
        r
    }

    /// Whether a line of `condition` says no more than that events are there which every row
    /// has.
    #[verus_spec(r =>
        ensures
            r && btree_set_inv(&self.optional) ==> says_there(*self, *whole),
    )]
    fn is_there_anyway(&self, whole: &Part) -> bool {
        let Kind::And(parts) = &whole.is else {
            return self.is_there(whole);
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                btree_set_inv(&self.optional) ==> forall|k: int|
                    0 <= k < i ==> is_event_there(*self, #[trigger] parts@[k]),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if !self.is_there(&parts[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether a part is `$e` of an event that every row has.
    #[verus_spec(r =>
        ensures
            r && btree_set_inv(&self.optional) ==> is_event_there(*self, *part),
    )]
    fn is_there(&self, part: &Part) -> bool {
        match &part.is {
            Kind::Variable(name) => self.is_needed(self.input_named(name.as_str())),
            _ => false,
        }
    }
}

/// The text of a field expression, as a column's name.
#[verus_spec(r =>
    ensures
        r@ == written_of_path(*path),
)]
pub(super) fn written_of(path: &Path) -> String {
    let (root, raw) = fields::root_of(path.steps.as_slice());
    fields::written(fields::walk(root, raw).steps.as_slice())
}
