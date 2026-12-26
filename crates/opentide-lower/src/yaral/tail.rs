//! What comes after the rows of a query: `dedup`, `order`, `limit`, `select`,
//! `export` and the options.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Line, Part, Query, Says};

use super::clauses::written_of;
use super::{Ctx, Lowering};
use crate::form::{Argument, Boxed, Choice, Keys, Limit, Order, Plan, Term, Why};
use crate::session::Session;
use crate::words::{BoxRows, Dir, MissingKey, Place};

/// A literal `true` of an option.
pub(super) fn is_true((_, value): &(ByteSpan, String)) -> bool {
    value.eq_ignore_ascii_case("true")
}

impl Lowering<'_, '_> {
    // unproved(pending #5246)
    pub(super) fn option<'p>(
        &self,
        parts: &'p Query,
        name: &str,
    ) -> Option<&'p (ByteSpan, String)> {
        parts
            .options
            .iter()
            .filter(|o| o.name == name)
            .filter_map(|o| o.value.as_ref())
            .next_back()
    }

    /// `dedup`, `order`, `limit`, `select`, `export`, `setup` and suppression.
    // unproved(pending #5246)
    pub(super) fn tail(&mut self, parts: &Query, mut plan: Plan, grouped: bool) -> Plan {
        let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
        for section in &parts.dedup {
            let at = &section.at;
            let place = self.session.place(*at);
            let per: Vec<Term> = section
                .of
                .iter()
                .map(|e| {
                    let typed = self.typed(e);
                    let key = self.value(e, ctx, 0);
                    self.search_key(key, typed, place)
                })
                .collect();
            if per.is_empty() {
                continue;
            }
            self.session.stage(*at);
            let at = self.session.place(*at);
            plan = plan
                .keep(
                    Limit::stated(1),
                    Keys::by(per, MissingKey::Same),
                    Order::default(),
                )
                .at(at, &[]);
        }
        self.sorted(parts, plan, ctx)
    }

    /// `order` and `limit`, then what is left of the tail.
    // unproved(pending #5246)
    fn sorted(&mut self, parts: &Query, mut plan: Plan, ctx: Ctx) -> Plan {
        let mut order = Vec::new();
        for section in &parts.order {
            let at = &section.at;
            for (value, down) in &section.by {
                let term = self.value(value, ctx, 0);
                let dir = if *down { Dir::Desc } else { Dir::Asc };
                order.push((term, Choice::of(dir), Choice::of(Place::Last)));
            }
            if parts.limit.is_empty() && !parts.limit_unsaid {
                self.session.stage(*at);
                self.session
                    .leave_out(*at, "a sort that nothing cuts changes no row");
            }
        }
        for section in &parts.limit {
            // More rows than a module can say is all of them.
            let n = section.most;
            self.session.stage(section.at);
            let at = self.session.place(section.at);
            let sort = Order(std::mem::take(&mut order));
            plan = plan.keep(Limit::stated(n), Keys::None, sort).at(at, &[]);
        }
        for section in &parts.select {
            let at = &section.at;
            let set: Vec<(String, Term)> = section
                .of
                .iter()
                .map(|e| (column_name(self.session, e), self.value(e, ctx, 0)))
                .collect();
            let names = set.iter().map(|(n, _)| n.clone()).collect();
            self.session.stage(*at);
            let at = self.session.place(*at);
            plan = plan.project(set, names).at(at, &[]);
        }
        for section in &parts.unselect {
            let names = section
                .of
                .iter()
                .map(|e| column_name(self.session, e))
                .collect();
            self.session.stage(section.at);
            let at = self.session.place(section.at);
            plan = plan.without(names).at(at, &[]);
        }
        for statement in &parts.export {
            self.session.stage(statement.at);
            plan = self.exported(plan, statement, ctx);
        }
        // One the page does not have may do anything.
        for option in &parts.options {
            if matches!(
                option.name.as_str(),
                "allow_zero_values" | "suppression_window"
            ) {
                continue;
            }
            self.session.stage(option.at);
            let at = self.session.place(option.at);
            let text = self.session.written(option.at);
            let args = vec![Argument::Of(Term::text(text).at(at, &[]))];
            let of = Boxed::new("options", Why::Unresolved, args);
            plan = Plan::boxed(of, vec![plan], BoxRows::Any).at(at, &[]);
        }
        if let Some((at, value)) = self.option(parts, "suppression_window") {
            self.session.stage(*at);
            let at = self.session.place(*at);
            let of = Boxed::new(
                "options.suppression_window",
                Why::Unsupported,
                vec![Argument::Of(Term::text(value).at(at, &[]))],
            );
            plan = Plan::boxed(of, vec![plan], BoxRows::Some)
                .sets(Vec::new())
                .at(at, &[]);
        }
        plan
    }

    /// `%table.write_row(column: value)`: the rows, with the values beside them
    /// under the table's names while they are sent.
    // unproved(pending #5246)
    fn exported(&mut self, plan: Plan, statement: &Line, ctx: Ctx) -> Plan {
        let at = self.session.place(statement.at);
        // A call in parentheses is no write.
        let call = match &statement.says {
            Says::Part(Part {
                at,
                is: Kind::Write(call),
            }) if *at == statement.at => Some(call),
            _ => None,
        };
        let writes = call.is_some_and(|c| c.function.eq_ignore_ascii_case("write_row"));
        let (Some(call), true) = (call, writes) else {
            let text = self.session.written(statement.at);
            let args = vec![Argument::Of(Term::text(text).at(at, &[]))];
            let of = Boxed::new("export", Why::Unsupported, args);
            return Plan::boxed(of, vec![plan], BoxRows::Each)
                .sets(Vec::new())
                .at(at, &[]);
        };
        let table = &call.table;
        let set: Vec<(String, Term)> = call
            .args
            .iter()
            .filter_map(|argument| Some((argument.name.as_ref(), argument.value.as_ref()?)))
            .map(|(name, value)| {
                let name = name
                    .cloned()
                    .unwrap_or_else(|| column_name(self.session, value));
                (format!("%{table}.{name}"), self.value(value, ctx, 0))
            })
            .collect();
        let names: Vec<String> = set.iter().map(|(name, _)| name.clone()).collect();
        if set.is_empty() {
            return plan.write(table).at(at, &[]);
        }
        plan.map(set)
            .at(at, &[])
            .write(table)
            .at(at, &[])
            .without(names)
            .at(at, &[])
    }
}

/// The column `select` and `unselect` name.
// unproved(pending #5246)
pub(super) fn column_name(session: &Session<'_>, expr: &Part) -> String {
    match &expr.is {
        Kind::Field(path) => written_of(path),
        _ => session.written(expr.at).trim_start_matches('$').to_owned(),
    }
}
