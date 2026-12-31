//! `match`, `outcome` and `condition`: the keys of the group, its aggregates and
//! what is above it.
//!
//! Verus: pending #5246

#[cfg(verus_keep_ghost)]
use super::spelled::written_of_path;
use opentide_yaral::reading::{Kind, Part, Path, Query, Says, Sign, WindowKind as Windows};
use vstd::prelude::*;

use super::expr::conjuncts_of;
use super::fields;
use super::query::{
    Conditions, Outcomes, Rest, Window, WindowKind, assignment, bare_variable, placeholder_names,
};
use super::{Ctx, Lowering};
use crate::form::{Agg, Aggregate, Argument, Boxed, Term, Why};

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
        for (name, expr) in names {
            let place = self.session.place(*at);
            let term = match expr {
                Some(expr) => {
                    let typed = self.typed(expr);
                    let key = self.value(expr, Ctx::Above, 0);
                    self.search_key(key, typed, place)
                }
                None => match self.placeholders.get(name) {
                    Some(found) => {
                        let input = found.inputs.first().copied().unwrap_or(0);
                        let column = format!("$ph.{name}");
                        let key = self
                            .named(input, &column, Ctx::Above)
                            .at(place, self.session.via());
                        self.search_key(key, self.typed_placeholder(name), place)
                    }
                    None => Term::boxed(Boxed::new(
                        "yaral.match",
                        Why::Unresolved,
                        vec![Argument::Of(Term::text(name))],
                    ))
                    .at(self.session.place(*at), self.session.via()),
                },
            };
            rest.keys.push((name.clone(), term));
        }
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
                let bare = matches!(&value.is, Kind::Call(f) if super::aggs::AGGREGATES.contains(&f.name.as_str()));
                self.aggregating = Some(Vec::new());
                let term = self.value(value, Ctx::Grouped, 0);
                let mut made = self.aggregating.take().unwrap_or_default();
                if bare && made.len() == 1 {
                    if let Some(one) = made.pop() {
                        out.aggregates.push(one.with("name", name.as_str()));
                    }
                } else {
                    out.aggregates.append(&mut made);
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

    /// `condition`: what is above the group.
    // unproved(pending #5246)
    pub(super) fn condition(&mut self, parts: &Query, grouped: bool) -> Conditions {
        let mut filters = Vec::new();
        for statement in &parts.condition {
            let Says::Part(whole) = &statement.says else {
                let at = statement.at;
                self.session.stage(at);
                self.session
                    .leave_out(at, "a cross join tests nothing of a detection");
                continue;
            };
            let at = statement.at;
            let only_existence = conjuncts_of(whole).iter().all(|part| {
                bare_variable(part)
                    .and_then(|name| self.input_named(&name))
                    .is_some_and(|input| !self.optional.contains(&input))
            });
            if only_existence {
                self.session.leave_out(
                    at,
                    "an inner join, or the source itself, already says that these events are there",
                );
                continue;
            }
            self.tell(whole, 0);
            let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
            filters.push((self.truth(whole, ctx, 0), at));
        }
        Conditions { filters }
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
