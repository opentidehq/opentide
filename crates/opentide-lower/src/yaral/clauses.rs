//! `match`, `outcome` and `condition`: the keys of the group, its aggregates and
//! what is above it.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Part, Path, Query, Says, Sign, WindowKind as Windows};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::columns::{lemma_placed, reads};
#[cfg(verus_keep_ghost)]
use super::conditions::{
    are_conditions, ctx_above, is_event_there, lemma_line_left, lemma_line_tested, lines_covered,
    says_there,
};
#[cfg(verus_keep_ghost)]
use super::expr::lemma_still;
use super::fields;
#[cfg(verus_keep_ghost)]
use super::fits::{grows, placeholder_input, proved_in, read_term};
#[cfg(verus_keep_ghost)]
use super::keyed::{keys_covered, lemma_placeholder_worth, names_part, names_parts};
#[cfg(verus_keep_ghost)]
use super::page::{lemma_grows_aside, lemma_one_more, terms_worth};
use super::query::{
    Conditions, Outcomes, Rest, Window, WindowKind, assignment, bare_variable, placeholder_names,
};
#[cfg(verus_keep_ghost)]
use super::shows::terms_of;
#[cfg(verus_keep_ghost)]
use super::spelled::written_of_path;
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Argument, Boxed, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;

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
    fn placeholder_key(&self, name: &str, place: ByteSpan) -> Term {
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

impl Lowering<'_, '_> {
    /// The keys of `match`, and what its window puts on each input.
    // unproved(pending #5246)
    pub(super) fn group_keys(
        &mut self,
        parts: &Query,
        names: &[(String, Option<&Part>)],
        rest: &mut Rest,
    ) {
        let Some(clause) = parts.matched.first() else {
            return;
        };
        let at = &clause.at;
        rest.at = Some(*at);
        self.session.stage(*at);
        rest.keys = self.match_keys(names, *at);
        if let Some(window) = &clause.window {
            let number = window.seconds;
            let kind = match &window.kind {
                Windows::Tumbling => Some(WindowKind::Tumbling),
                Windows::Hop => Some(WindowKind::Hop),
                Windows::After(pivot) => self.input_named(pivot).map(WindowKind::After),
                Windows::Before(pivot) => self.input_named(pivot).map(WindowKind::Before),
                Windows::Other => None,
            };
            // A window over rows that hold for an interval puts them in
            // several blocks, which is not lowered: the entity graph's, and a
            // stage's own windows unless each is inside one block.
            let timed = (0..self.inputs.len()).any(|i| self.has_time(i));
            let split = self
                .inputs
                .iter()
                .any(|input| match self.stage_window(input) {
                    None => false,
                    Some(blocks) => {
                        let inside = blocks
                            .seconds()
                            .zip(number)
                            .is_some_and(|(block, n)| n % block == 0 && 86_400 % block == 0);
                        !(inside && kind == Some(WindowKind::Tumbling))
                    }
                });
            match (number.filter(|n| *n > 0 && timed && !split), kind) {
                (Some(seconds), Some(kind)) => {
                    rest.window = Some(Window {
                        seconds,
                        kind,
                        at: window.at,
                    });
                }
                _ => {
                    let at = window.at;
                    let of = Boxed::new(
                        "yaral.window",
                        Why::Unsupported,
                        vec![Argument::Of(Term::text(self.session.written(at)))],
                    );
                    let term = Term::boxed(of).at(self.session.place(at), self.session.via());
                    // No variable of a query has a name with a `$` in it.
                    rest.keys.push(("$window".to_owned(), term));
                }
            }
        }
    }

    /// Whether a query without `match` still makes groups: an outcome aggregates,
    /// or a rule's condition counts, which then goes by the event.
    // unproved(pending #5246)
    pub(super) fn aggregates(&self, parts: &Query) -> bool {
        let aggregates = parts
            .outcome
            .iter()
            .any(|s| matches!(&s.says, Says::Part(e) if Self::aggregates_in(e)));
        aggregates || (!self.search && self.counts_in(parts))
    }

    /// The outcome variables.
    // unproved(pending #5246)
    pub(super) fn outcome(&mut self, parts: &Query, grouped: bool, aggregating: bool) -> Outcomes {
        let mut out = Outcomes {
            aggregates: Vec::new(),
            after: Vec::new(),
            rows: Vec::new(),
        };
        // Without a window, what is not aggregated is the same in every row of
        // an event.
        for statement in &parts.outcome {
            let Some((left, sign, value)) = assignment(statement) else {
                let at = statement.at;
                self.session.stage(at);
                self.session.leave_out(
                    at,
                    "an outcome statement that assigns nothing changes no row",
                );
                continue;
            };
            let (Some(name), true) = (bare_variable(left), sign == Sign::Eq) else {
                let at = statement.at;
                self.session.stage(at);
                self.session.leave_out(
                    at,
                    "an outcome statement that assigns nothing changes no row",
                );
                continue;
            };
            self.tell(value, 0);
            let typed = self.typed(value);
            let at = statement.at;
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
            self.defined.insert(name, typed);
        }
        out
    }

    // unproved(pending #5246)
    pub(super) fn reads_outcome(&self, expr: &Part) -> bool {
        placeholder_names(expr)
            .iter()
            .any(|n| self.outcomes.contains(n))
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
