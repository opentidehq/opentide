//! What a part reads: a field, a data table's column or a stage's, as a column
//! of its input, where the query asks for it.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Part, Path};

use super::compare::one_of_reference;
use super::fields::{self, Raw, Source, Zero};
use super::{Ctx, Lowering};
use crate::form::{Argument, Boxed, Constant, Term, Why};

impl Lowering<'_, '_> {
    /// A field read, or a data table's column.
    // unproved(pending #5246)
    pub(super) fn field(&mut self, expr: &Part, ctx: Ctx, whole: bool) -> Term {
        let at = expr.at;
        if ctx == Ctx::Grouped {
            // A group has the fields that `match` names and no other, and one
            // value of each, not a list.
            return match &expr.is {
                Kind::Field(path) if !whole && let Some(column) = self.grouped_by(path) => {
                    Term::field(column, None).at(self.session.place(at), self.session.via())
                }
                _ => self.boxed_term(expr, "yaral.grouped_field", Why::Unsupported, ctx),
            };
        }
        match self.locate(expr) {
            Some((input, path)) => self.column(input, &path, whole, at, ctx),
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// The input and the typed path a field expression reads.
    // unproved(pending #5246)
    pub(super) fn locate(&mut self, expr: &Part) -> Option<(usize, fields::Path)> {
        match &expr.is {
            Kind::Field(Path { of, steps, known }) => {
                // A key with an escape that no page has names no field.
                if !known {
                    return None;
                }
                if of.is_empty() {
                    let (root, raw) = fields::root_of(steps);
                    let input = self.input_named("")?;
                    let path = fields::walk(root, raw);
                    Some((input, path))
                } else {
                    let input = self.input_named(of)?;
                    let (root, raw) = fields::root_of(steps);
                    let raw = self.strip_graph(input, raw);
                    let path = fields::walk(root, &raw);
                    Some((input, path))
                }
            }
            Kind::Column(table, column) => {
                let input = self.input_named(&format!("%{table}"))?;
                Some((
                    input,
                    fields::Path {
                        steps: vec![fields::Step::Field {
                            name: column.clone(),
                            repeated: false,
                        }],
                        zero: Zero::Open,
                        list: false,
                    },
                ))
            }
            _ => None,
        }
    }

    /// `graph.` is the source, not a field of the entity.
    pub(super) fn strip_graph(&self, input: usize, raw: &[Raw]) -> Vec<Raw> {
        let graph = self
            .inputs
            .get(input)
            .is_some_and(|i| i.source == Source::Graph);
        match raw.first() {
            Some(Raw::Name(n)) if graph && n == "graph" && raw.len() > 1 => {
                raw.get(1..).unwrap_or_default().to_vec()
            }
            _ => raw.to_vec(),
        }
    }

    /// The column of a path of an input.
    pub(super) fn column(
        &mut self,
        input: usize,
        path: &fields::Path,
        whole: bool,
        at: ByteSpan,
        ctx: Ctx,
    ) -> Term {
        let place = self.session.place(at);
        let Some(one) = self.inputs.get(input) else {
            return Term::constant(Constant::Missing).at(place, self.session.via());
        };
        // The event's own id and time are module columns.
        let own = one.source == Source::Events || one.source == Source::Detections;
        let written = fields::written(&path.steps);
        if own {
            let special = match written.as_str() {
                "metadata.id" => Some(("$id", false)),
                "metadata.event_timestamp" => Some(("$time", false)),
                "metadata.event_timestamp.seconds" => Some(("$time", true)),
                _ => None,
            };
            if let Some((name, seconds)) = special {
                let mut column = self.named(input, name, ctx).at(place, self.session.via());
                if seconds {
                    column = epoch_seconds(column).at(place, self.session.via());
                }
                // A field of an event that is not there reads as its zero.
                let zero = match (seconds, name) {
                    _ if !self.optional.contains(&input) || !matches!(ctx, Ctx::Above) => None,
                    (true, _) => Some(Term::constant(Constant::Int(0))),
                    (false, "$id") => Some(Term::text("")),
                    _ => None,
                };
                return match zero {
                    Some(zero) => Term::call("coalesce", vec![column, zero.at(place, &[])])
                        .at(place, self.session.via()),
                    None => column,
                };
            }
        }
        if let Source::Stage(stage) = &one.source {
            let bound = matches!(written.as_str(), "window_start" | "window_end");
            let windowed = self.stage_window(one).is_some();
            // The page: a stage has its match and outcome variables, and its
            // window. One that groups by a path of two events has a column of
            // each, and the path alone names neither.
            let columns = self.stages.get(stage).map(|s| &s.columns);
            let there = columns.is_some_and(|c| c.contains_key(&written));
            if !(there || bound && windowed) {
                let what = vec![Argument::Of(Term::text(&written))];
                let of = Boxed::new("yaral.stage_field", Why::Unresolved, what);
                return Term::boxed(of).at(place, self.session.via());
            }
            self.inputs[input].table.insert(written.clone());
            let column = self
                .named(input, &written, ctx)
                .at(place, self.session.via());
            return if bound && windowed {
                // The page: whole seconds since the epoch.
                epoch_seconds(column).at(place, self.session.via())
            } else {
                column
            };
        }
        let name = match one.source {
            // A reference has the columns the query reads.
            Source::Graph | Source::Table(_) => {
                let column = one_of_reference(path);
                let one = &mut self.inputs[input];
                one.table.insert(column);
                one.read(self.profile, path, whole, place)
            }
            _ => self.inputs[input].read(self.profile, path, whole, place),
        };
        self.named(input, &name, ctx).at(place, self.session.via())
    }

    /// The column `name` of an input, where `ctx` reads it from.
    pub(super) fn named(&self, input: usize, name: &str, ctx: Ctx) -> Term {
        let prefixed = match ctx {
            Ctx::Below(_) => name.to_owned(),
            _ => self.carried(input, name),
        };
        let side = match ctx {
            Ctx::Where { right } => Some(if input == right { "right" } else { "left" }),
            _ => None,
        };
        Term::field(&prefixed, side)
    }

    /// What the column `name` of an input is named above the join, if there is
    /// one.
    // unproved(pending #5246)
    pub(super) fn carried(&self, input: usize, name: &str) -> String {
        match self.inputs.get(input) {
            Some(one) if self.inputs.len() > 1 && !name.starts_with("$ph.") => {
                format!("{}.{name}", one.shown)
            }
            _ => name.to_owned(),
        }
    }
}

/// A time as whole seconds since the epoch.
fn epoch_seconds(time: Term) -> Term {
    Term::call("cast", vec![time])
        .with("to", "int")
        .with("unit", "1s")
}
