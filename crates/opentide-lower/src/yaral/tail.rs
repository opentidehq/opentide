//! What comes after the rows of a query: `dedup`, `order`, `limit`, `select`,
//! `export` and the options.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_parse::ast::AstNode;
use opentide_yaral::ast::{self, Expr};

use super::clauses::written_of;
use super::expr::unparen;
use super::query::Parts;
use super::{Ctx, Lowering, span};
use crate::form::{Argument, Boxed, Choice, Keys, Limit, Order, Plan, Term, Why};
use crate::words::{BoxRows, Dir, MissingKey, Place};

/// A literal `true` of an option.
pub(super) fn is_true(value: &ast::SettingValue) -> bool {
    value
        .syntax()
        .text()
        .to_string()
        .eq_ignore_ascii_case("true")
}

impl Lowering<'_, '_> {
    pub(super) fn option(&self, parts: &Parts, name: &str) -> Option<ast::SettingValue> {
        parts
            .options
            .iter()
            .filter(|o| {
                o.option_key()
                    .and_then(|k| k.ident_token())
                    .is_some_and(|t| t.text().eq_ignore_ascii_case(name))
            })
            .filter_map(ast::OptionEntry::value)
            .next_back()
    }

    /// `dedup`, `order`, `limit`, `select`, `export`, `setup` and suppression.
    pub(super) fn tail(&mut self, parts: &Parts, mut plan: Plan, grouped: bool) -> Plan {
        let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
        for (at, section) in &parts.dedup {
            let exprs: Vec<Expr> = section.exprs().collect();
            let place = self.session.place(*at);
            let per: Vec<Term> = exprs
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
    fn sorted(&mut self, parts: &Parts, mut plan: Plan, ctx: Ctx) -> Plan {
        let mut order = Vec::new();
        for (at, section) in &parts.order {
            for item in section.order_items() {
                let Some(value) = item.value() else { continue };
                let term = self.value(&value, ctx, 0);
                let down = item
                    .direction()
                    .is_some_and(|t| t.text().eq_ignore_ascii_case("desc"));
                let dir = if down { Dir::Desc } else { Dir::Asc };
                order.push((term, Choice::of(dir), Choice::of(Place::Last)));
            }
            if parts.limit.is_empty() {
                self.session.stage(*at);
                self.session
                    .leave_out(*at, "a sort that nothing cuts changes no row");
            }
        }
        for (at, section) in &parts.limit {
            let Some(n) = section.integer_token() else {
                continue;
            };
            // More rows than a module can say is all of them.
            let n = n.text().parse::<u32>().unwrap_or(u32::MAX);
            self.session.stage(*at);
            let at = self.session.place(*at);
            let sort = Order(std::mem::take(&mut order));
            plan = plan.keep(Limit::stated(n), Keys::None, sort).at(at, &[]);
        }
        for (at, exprs) in &parts.select {
            let set: Vec<(String, Term)> = exprs
                .iter()
                .map(|e| (column_name(e), self.value(e, ctx, 0)))
                .collect();
            let names = set.iter().map(|(n, _)| n.clone()).collect();
            self.session.stage(*at);
            let at = self.session.place(*at);
            plan = plan.project(set, names).at(at, &[]);
        }
        for (at, exprs) in &parts.unselect {
            let names = exprs.iter().map(column_name).collect();
            self.session.stage(*at);
            let at = self.session.place(*at);
            plan = plan.without(names).at(at, &[]);
        }
        for (_, section) in &parts.export {
            for statement in section.statements() {
                self.session.stage(span(statement.syntax()));
                plan = self.exported(plan, &statement, ctx);
            }
        }
        // One the page does not have may do anything.
        for option in &parts.options {
            let name = option.option_key().map(|k| k.syntax().text().to_string());
            let name = name.unwrap_or_default().trim().to_ascii_lowercase();
            if matches!(name.as_str(), "allow_zero_values" | "suppression_window") {
                continue;
            }
            let at = span(option.syntax());
            self.session.stage(at);
            let at = self.session.place(at);
            let text = option.syntax().text().to_string();
            let args = vec![Argument::Of(Term::text(&text).at(at, &[]))];
            let of = Boxed::new("options", Why::Unresolved, args);
            plan = Plan::boxed(of, vec![plan], BoxRows::Any).at(at, &[]);
        }
        if let Some(value) = self.option(parts, "suppression_window") {
            let at = span(value.syntax());
            self.session.stage(at);
            let at = self.session.place(at);
            let of = Boxed::new(
                "options.suppression_window",
                Why::Unsupported,
                vec![Argument::Of(
                    Term::text(&value.syntax().text().to_string()).at(at, &[]),
                )],
            );
            plan = Plan::boxed(of, vec![plan], BoxRows::Some)
                .sets(Vec::new())
                .at(at, &[]);
        }
        plan
    }

    /// `%table.write_row(column: value)`: the rows, with the values beside them
    /// under the table's names while they are sent.
    fn exported(&mut self, plan: Plan, statement: &ast::Statement, ctx: Ctx) -> Plan {
        let at = self.session.place(span(statement.syntax()));
        let call = match statement {
            ast::Statement::Expr(Expr::TableCall(call)) => Some(call),
            _ => None,
        };
        let table = call
            .and_then(ast::TableCall::table)
            .and_then(|t| t.reference_list_token())
            .map(|t| t.text().trim_start_matches('%').to_owned());
        let writes = call
            .and_then(ast::TableCall::function)
            .is_some_and(|f| f.text().eq_ignore_ascii_case("write_row"));
        let (Some(call), Some(table), true) = (call, table, writes) else {
            let text = statement.syntax().text().to_string();
            let args = vec![Argument::Of(Term::text(&text).at(at, &[]))];
            let of = Boxed::new("export", Why::Unsupported, args);
            return Plan::boxed(of, vec![plan], BoxRows::Each)
                .sets(Vec::new())
                .at(at, &[]);
        };
        let set: Vec<(String, Term)> = call
            .arguments()
            .into_iter()
            .flat_map(|a| a.arguments().collect::<Vec<_>>())
            .filter_map(|argument| match argument {
                ast::Argument::NamedArgument(n) => {
                    Some((n.name()?.syntax().text().to_string(), n.value()?))
                }
                ast::Argument::Expr(e) => Some((column_name(&e), e)),
            })
            .map(|(name, value)| (format!("%{table}.{name}"), self.value(&value, ctx, 0)))
            .collect();
        let names: Vec<String> = set.iter().map(|(name, _)| name.clone()).collect();
        if set.is_empty() {
            return plan.write(&table).at(at, &[]);
        }
        plan.map(set)
            .at(at, &[])
            .write(&table)
            .at(at, &[])
            .without(names)
            .at(at, &[])
    }
}

/// The column `select` and `unselect` name.
pub(super) fn column_name(expr: &Expr) -> String {
    match unparen(expr.clone()) {
        Expr::UdmField(_) | Expr::BareField(_) => written_of(&unparen(expr.clone())),
        other => other
            .syntax()
            .text()
            .to_string()
            .trim_start_matches('$')
            .to_owned(),
    }
}
