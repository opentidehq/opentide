//! Values and tests of an expression, over one variable's input, over a join,
//! or over the groups.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_yaral::ast::{self, Expr};
use opentide_yaral::{SyntaxKind as K, SyntaxNode};

use super::compare::one_of_reference;
use super::exists::denied;
use super::fields::{self, Raw, Source, Zero};
use super::shape::{HIGH, height};
use super::{Ctx, Lowering, NEST, decode, readings, span};
use crate::form::{Argument, Boxed, Constant, Duration, Op, Predicate, Term, Why};
use crate::seal::Connective;
use crate::words::Truth;

/// The expression without the parentheses around it.
pub(super) fn unparen(mut expr: Expr) -> Expr {
    while let Expr::ParenExpr(paren) = &expr {
        match paren.expr() {
            Some(inner) => expr = inner,
            None => break,
        }
    }
    expr
}

/// The parts of a chain of `and` or of `or`, whatever its parentheses, in
/// their order.
pub(super) fn chain(expr: &Expr, what: Connective) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut todo = vec![expr.clone()];
    while let Some(one) = todo.pop() {
        let one = unparen(one);
        let parts: Option<Vec<Expr>> = match &one {
            Expr::AndExpr(and) if what == Connective::All => Some(and.exprs().collect()),
            Expr::OrExpr(or) if what == Connective::Any => Some(or.exprs().collect()),
            _ => None,
        };
        match parts {
            Some(parts) => todo.extend(parts.into_iter().rev()),
            None => out.push(one),
        }
    }
    out
}

pub(super) fn regex_literal(expr: &Expr) -> Option<String> {
    let Expr::Literal(literal) = unparen(expr.clone()) else {
        return None;
    };
    let token = literal.regex_lit_token()?;
    let raw = token.text();
    let inner = raw.get(1..raw.len().checked_sub(1)?)?;
    Some(inner.replace("\\/", "/"))
}

/// Whether the text of `expr` is a constant.
pub(super) fn is_literal(expr: &Expr) -> bool {
    matches!(unparen(expr.clone()), Expr::Literal(_))
}

impl Lowering<'_, '_> {
    /// Says of every `and`, `or` and `not` in an expression where it is and
    /// where its parts are, before anything is made of it.
    pub(super) fn tell(&mut self, expr: &Expr, depth: u32) {
        if depth >= NEST {
            return;
        }
        let expr = unparen(expr.clone());
        let at = span(expr.syntax());
        match &expr {
            Expr::AndExpr(_) | Expr::OrExpr(_) => {
                let what = match expr {
                    Expr::AndExpr(_) => Connective::All,
                    _ => Connective::Any,
                };
                let parts = chain(&expr, what);
                let places: Vec<ByteSpan> = parts.iter().map(|p| span(p.syntax())).collect();
                self.session.connective(at, what, &places);
                for part in &parts {
                    self.tell(part, depth + 1);
                }
            }
            Expr::NotExpr(_) | Expr::UnaryExpr(_) if denied(&expr).is_some() => {
                if let Some(of) = denied(&expr) {
                    let of = unparen(of);
                    self.session
                        .connective(at, Connective::Not, &[span(of.syntax())]);
                    self.tell(&of, depth + 1);
                }
            }
            _ => {
                // Parts of a call or of an `if` may hold connectives too.
                for child in expr.syntax().children() {
                    self.tell_within(&child, depth + 1);
                }
            }
        }
    }

    pub(super) fn tell_within(&mut self, node: &SyntaxNode, depth: u32) {
        if depth >= NEST {
            return;
        }
        if let Some(expr) = Expr::cast(node.clone()) {
            self.tell(&expr, depth);
        } else {
            for child in node.children() {
                self.tell_within(&child, depth + 1);
            }
        }
    }

    /// A predicate.
    pub(super) fn truth(&mut self, expr: &Expr, ctx: Ctx, depth: u32) -> Predicate {
        let expr = unparen(expr.clone());
        let at = span(expr.syntax());
        if depth >= NEST {
            return self.boxed_truth(&expr, ctx);
        }
        if !matches!(ctx, Ctx::Below(_) | Ctx::Where { .. })
            && let Some(made) = self.existence(&expr, ctx)
        {
            return made;
        }
        let made = match &expr {
            Expr::AndExpr(_) => {
                let parts = chain(&expr, Connective::All);
                let parts = parts
                    .iter()
                    .map(|p| self.truth(p, ctx, depth + 1))
                    .collect();
                Predicate::all(parts)
            }
            Expr::OrExpr(_) => {
                let parts = chain(&expr, Connective::Any);
                let parts = parts
                    .iter()
                    .map(|p| self.truth(p, ctx, depth + 1))
                    .collect();
                Predicate::some_of(parts)
            }
            Expr::NotExpr(_) | Expr::UnaryExpr(_) if denied(&expr).is_some() => match denied(&expr)
            {
                Some(of) => {
                    // Every value has a zero, so `not` is two-valued.
                    let of = self.truth(&of, ctx, depth + 1);
                    let settled =
                        Predicate::settle(of).at(self.session.place(at), self.session.via());
                    Predicate::not(settled)
                }
                None => return self.boxed_truth(&expr, ctx),
            },
            Expr::Comparison(comparison) => self.comparison(&expr, comparison, ctx, depth),
            Expr::InExpr(within) => self.within_list(&expr, within, ctx, depth),
            Expr::FunctionCall(call) => self.call_truth(&expr, call, ctx, depth),
            Expr::Literal(literal) if literal.true_token().is_some() => {
                Predicate::literal(Truth::True)
            }
            Expr::Literal(literal) if literal.false_token().is_some() => {
                Predicate::literal(Truth::False)
            }
            Expr::OfExpr(of) => self.of_truth(&expr, of, ctx, depth),
            _ => {
                let value = self.value(&expr, ctx, depth + 1);
                Predicate::truth(value)
            }
        };
        made.at(self.session.place(at), self.session.via())
    }

    /// A test nobody here lowers.
    pub(super) fn boxed_truth(&mut self, expr: &Expr, ctx: Ctx) -> Predicate {
        self.boxed_as(expr, "yaral", ctx)
    }

    /// A test nobody here lowers, whose reason has a name.
    pub(super) fn boxed_as(&mut self, expr: &Expr, name: &str, ctx: Ctx) -> Predicate {
        let at = span(expr.syntax());
        let term = self.boxed_term(expr, name, Why::Unsupported, ctx);
        Predicate::truth(term).at(self.session.place(at), self.session.via())
    }

    /// A part nobody here lowers, with the fields it reads as its arguments.
    pub(super) fn boxed_term(&mut self, expr: &Expr, name: &str, why: Why, ctx: Ctx) -> Term {
        let at = span(expr.syntax());
        let mut args = Vec::new();
        let paths: Vec<Expr> = expr
            .syntax()
            .descendants()
            .filter(|n| matches!(n.kind(), K::UDM_FIELD | K::VARIABLE) && n != expr.syntax())
            .filter(|n| {
                // A variable of a field is read with the field.
                n.kind() != K::VARIABLE || n.parent().is_none_or(|p| p.kind() != K::UDM_FIELD)
            })
            .filter_map(Expr::cast)
            .take(8)
            .collect();
        for path in paths {
            let term = self.value(&path, ctx, NEST - 1);
            args.push(Argument::Of(term));
        }
        args.push(Argument::Of(
            Term::text(&expr.syntax().text().to_string())
                .at(self.session.place(at), self.session.via()),
        ));
        let mut of = Boxed::new(name, why, args);
        of.reads = None;
        Term::boxed(of).at(self.session.place(at), self.session.via())
    }

    /// A value.
    pub(super) fn value(&mut self, expr: &Expr, ctx: Ctx, depth: u32) -> Term {
        let expr = unparen(expr.clone());
        let at = span(expr.syntax());
        if depth >= NEST {
            let place = self.session.place(at);
            let of = Boxed::new(
                "yaral",
                Why::Unsupported,
                vec![Argument::Of(Term::text(&expr.syntax().text().to_string()))],
            );
            return Term::boxed(of).at(place, self.session.via());
        }
        if let Some((node, element)) = &self.quantified
            && node == expr.syntax()
        {
            return element.again();
        }
        let made = match &expr {
            Expr::Literal(literal) => return self.literal(&expr, literal, ctx),
            Expr::UdmField(_) | Expr::BareField(_) | Expr::DataTableColumn(_) => {
                return self.field(&expr, ctx, false);
            }
            Expr::Variable(variable) => return self.variable(&expr, variable, ctx),
            Expr::CountRef(count) => {
                let name = count
                    .count_ref_token()
                    .map(|t| t.text().trim_start_matches('#').to_owned())
                    .unwrap_or_default();
                return self.count_of(&name, at, ctx);
            }
            Expr::FunctionCall(call) => return self.call_value(&expr, call, ctx, depth),
            Expr::BinaryExpr(binary) => return self.arithmetic(&expr, binary, ctx, depth),
            Expr::UnaryExpr(unary) => {
                let minus = unary.op().is_some_and(|t| t.text() == "-");
                match unary.operand() {
                    Some(of) if minus => {
                        let of = self.value(&of, ctx, depth + 1);
                        Term::call(
                            "subtract",
                            vec![
                                Term::constant(Constant::Int(0))
                                    .at(self.session.place(at), self.session.via()),
                                of,
                            ],
                        )
                    }
                    _ => return self.boxed_term(&expr, "yaral", Why::Unsupported, ctx),
                }
            }
            Expr::IfExpr(choice) => return self.conditional(&expr, choice, ctx, depth),
            Expr::AndExpr(_)
            | Expr::OrExpr(_)
            | Expr::NotExpr(_)
            | Expr::Comparison(_)
            | Expr::InExpr(_) => {
                let of = self.truth(&expr, ctx, depth + 1);
                Term::bool(of)
            }
            Expr::WindowBound(bound) => {
                let start = bound.window_start_token().is_some();
                let name = if start { "window_start" } else { "window_end" };
                Term::field(name, None)
            }
            Expr::ArrayExpr(array) => {
                let items: Vec<Expr> = array.exprs().collect();
                let items = items
                    .iter()
                    .take(1000)
                    .map(|i| self.value(i, ctx, depth + 1))
                    .collect();
                Term::call("list", items)
            }
            _ => return self.boxed_term(&expr, "yaral", Why::Unsupported, ctx),
        };
        made.at(self.session.place(at), self.session.via())
    }

    pub(super) fn literal(&mut self, expr: &Expr, literal: &ast::Literal, ctx: Ctx) -> Term {
        let at = span(expr.syntax());
        let written = literal
            .string_token()
            .or_else(|| literal.raw_string_token())
            .map(|t| readings(t.kind(), t.text()));
        if let Some(texts) = written {
            return self.text_of(&texts, at);
        }
        let constant = if let Some(t) = literal.integer_token() {
            t.text().parse().ok().map(Constant::Int)
        } else if let Some(t) = literal.float_token() {
            t.text()
                .parse()
                .ok()
                .filter(|x: &f64| x.is_finite())
                .map(Constant::Real)
        } else if let Some(pattern) = regex_literal(expr) {
            Some(Constant::Text(pattern))
        } else if let Some(t) = literal.duration_token() {
            seconds_of(t.text()).map(|s| Constant::Duration(Duration::seconds(s)))
        } else if literal.true_token().is_some() {
            Some(Constant::Bool(true))
        } else if literal.false_token().is_some() {
            Some(Constant::Bool(false))
        } else {
            None
        };
        match constant {
            Some(constant) => {
                Term::constant(constant).at(self.session.place(at), self.session.via())
            }
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// A field read, or a data table's column.
    pub(super) fn field(&mut self, expr: &Expr, ctx: Ctx, whole: bool) -> Term {
        let at = span(expr.syntax());
        match self.locate(expr) {
            Some((input, path)) => self.column(input, &path, whole, at, ctx),
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// The input and the typed path a field expression reads.
    pub(super) fn locate(&mut self, expr: &Expr) -> Option<(usize, fields::Path)> {
        match expr {
            Expr::UdmField(field) => {
                keys_are_known(field.accessors())?;
                let variable = field.variable()?.variable_token()?.text().to_owned();
                let name = variable.trim_start_matches('$').to_owned();
                let input = self.input_named(&name)?;
                let raw = accessors(field.accessors());
                let (root, raw) = fields::root_of(&raw);
                let raw = self.strip_graph(input, raw);
                let path = fields::walk(root, &raw);
                Some((input, path))
            }
            Expr::BareField(field) => {
                keys_are_known(field.accessors())?;
                let first = field.root()?.text().to_owned();
                let mut raw = vec![Raw::Name(first)];
                raw.extend(accessors(field.accessors()));
                let (root, raw) = fields::root_of(&raw);
                let input = self.input_named("")?;
                let path = fields::walk(root, raw);
                Some((input, path))
            }
            Expr::DataTableColumn(column) => {
                let table = column.table()?.reference_list_token()?.text().to_owned();
                let table = table.trim_start_matches('%').to_owned();
                let name = column.column()?.text().to_owned();
                let input = self.input_named(&format!("%{table}"))?;
                Some((
                    input,
                    fields::Path {
                        steps: vec![fields::Step::Field {
                            name,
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
        if let Source::Stage(_) = one.source {
            let bound = matches!(written.as_str(), "window_start" | "window_end");
            let windowed = self.stage_window(one).is_some();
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
        let multi = self.inputs.len() > 1;
        let prefixed = match self.inputs.get(input) {
            Some(one) if multi && !matches!(ctx, Ctx::Below(_)) && !name.starts_with("$ph.") => {
                format!("{}.{name}", one.shown)
            }
            _ => name.to_owned(),
        };
        let side = match ctx {
            Ctx::Where { right } => Some(if input == right { "right" } else { "left" }),
            _ => None,
        };
        Term::field(&prefixed, side)
    }

    pub(super) fn variable(&mut self, expr: &Expr, variable: &ast::Variable, ctx: Ctx) -> Term {
        let at = span(expr.syntax());
        let place = self.session.place(at);
        let name = variable
            .variable_token()
            .map(|t| t.text().trim_start_matches('$').to_owned())
            .unwrap_or_default();
        if self.outcomes.contains(&name)
            && (matches!(ctx, Ctx::Grouped) || (self.rows && self.defined.contains_key(&name)))
        {
            return Term::field(&name, None).at(place, self.session.via());
        }
        if let Some(found) = self.placeholders.get(&name) {
            if matches!(ctx, Ctx::Grouped) {
                if self.keys.contains(&name) {
                    return Term::field(&name, None).at(place, self.session.via());
                }
            } else {
                let input = match ctx {
                    Ctx::Below(one) => one,
                    Ctx::Where { right } => found
                        .inputs
                        .iter()
                        .copied()
                        .find(|i| *i != right)
                        .unwrap_or(right),
                    Ctx::Above | Ctx::Grouped => found.inputs.first().copied().unwrap_or(0),
                };
                let column = format!("$ph.{name}");
                return self
                    .named(input, &column, ctx)
                    .at(place, self.session.via());
            }
        }
        self.boxed_term(expr, "yaral", Why::Unresolved, ctx)
    }

    pub(super) fn conditional(
        &mut self,
        expr: &Expr,
        of: &ast::IfExpr,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = span(expr.syntax());
        let parts: Vec<Expr> = of.exprs().collect();
        let [when, then, rest @ ..] = parts.as_slice() else {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        };
        if rest.len() > 1 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let when = self.truth(when, ctx, depth + 1);
        let then = self.value(then, ctx, depth + 1);
        let otherwise = match rest.first() {
            Some(other) => self.value(other, ctx, depth + 1),
            // The default is the zero value: 0 for a number.
            None => Term::constant(Constant::Int(0)).at(self.session.place(at), self.session.via()),
        };
        Term::choose(vec![(when, then)], Some(otherwise))
            .at(self.session.place(at), self.session.via())
    }

    pub(super) fn arithmetic(
        &mut self,
        expr: &Expr,
        of: &ast::BinaryExpr,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = span(expr.syntax());
        let parts: Vec<Expr> = of.exprs().collect();
        let operators = of.op();
        if parts.len() > 40 || parts.len() != operators.len() + 1 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let mut parts = parts.iter();
        let Some(first) = parts.next() else {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        };
        let mut all = self.value(first, ctx, depth + 1);
        for (operator, part) in operators.iter().zip(parts) {
            let part = self.value(part, ctx, depth + 1);
            let name = match operator.text() {
                "+" => "add",
                "-" => "subtract",
                "*" => "multiply",
                "/" => "divide",
                _ => "modulo",
            };
            all = Term::call(name, vec![all, part]);
            all = match name {
                // A quotient is a float: `(2/1)` is how the page makes one.
                "divide" => all.with("result", "real"),
                "modulo" => all.with("result", "truncate"),
                _ => all,
            };
            all = all.at(self.session.place(at), self.session.via());
        }
        if height(all.draft()) > HIGH {
            return self.boxed_term(expr, "yaral.nesting", Why::Unsupported, ctx);
        }
        all
    }

    /// `any` or `all` of a path around the test that reads it, over every
    /// repeated level.
    pub(super) fn quantify(&mut self, expr: &Expr, ctx: Ctx, depth: u32) -> Option<Predicate> {
        let found = expr
            .syntax()
            .descendants()
            .find(|n| n.kind() == K::QUANTIFIED_FIELD)?;
        let quantified = ast::QuantifiedField::cast(found.clone())?;
        let all = quantified
            .quantifier()
            .is_some_and(|t| t.text().eq_ignore_ascii_case("all"));
        let path = match quantified.field()? {
            ast::FieldRef::UdmField(f) => Expr::UdmField(f),
            ast::FieldRef::BareField(f) => Expr::BareField(f),
            ast::FieldRef::Variable(_) => return None,
        };
        let (input, path) = self.locate(&path)?;
        let at = span(&found);
        let place = self.session.place(at);
        let made = self.levels(input, &path, place, ctx)?;
        let levels = made.levels;
        let saved = self.quantified.replace((found.clone(), made.leaf));
        let body = self.test_of(expr, ctx, depth);
        self.quantified = saved;
        // The outermost level is the test as the query writes it.
        let whole = self.session.place(span(expr.syntax()));
        let over = |levels: &[(Term, String)], body: Predicate, padded: bool| {
            let mut body = body;
            for (level, (list_term, element)) in levels.iter().enumerate().rev() {
                let list_term = if padded {
                    let zero = made
                        .zero
                        .term(self.profile)
                        .unwrap_or_else(|| Term::constant(Constant::Missing));
                    let empty = Predicate::test(
                        Term::call("size", vec![list_term.again()]).at(place, &[]),
                        Op::Eq(None),
                        vec![Term::constant(Constant::Int(0)).at(place, &[])],
                        Truth::False,
                    )
                    .at(place, &[]);
                    Term::choose(
                        vec![(
                            empty,
                            Term::call("list", vec![zero.at(place, &[])]).at(place, &[]),
                        )],
                        Some(list_term.again()),
                    )
                    .at(place, &[])
                } else {
                    list_term.again()
                };
                body = if all {
                    Predicate::every(list_term, element, body)
                } else {
                    Predicate::some(list_term, element, body)
                }
                .at(if level == 0 { whole } else { place }, &[]);
            }
            body
        };
        // An empty text that is not the one asked for changes neither: `any`
        // finds nothing in it, and `all` nothing against it.
        if matches!(made.zero, Zero::Text) && asks_for_a_text(expr, all) {
            return Some(over(&levels, body, false));
        }
        let again = body.again();
        let plain = over(&levels, body, false);
        let padded = over(&levels, again, true);
        Some(Predicate::open(
            &self.profile.unknown("empty_list"),
            plain,
            padded,
        ))
    }

    /// The repeated levels of a path, or nothing where it has none.
    pub(super) fn levels(
        &mut self,
        input: usize,
        path: &fields::Path,
        place: ByteSpan,
        ctx: Ctx,
    ) -> Option<fields::Quantified> {
        let one = self.inputs.get_mut(input)?;
        let mut made = one.quantified(self.profile, path, place);
        // The column of the outermost list is where the join reads it.
        let (list_term, _) = made.levels.first_mut()?;
        let outer = crate::form::under(list_term.draft(), "field").and_then(|f| match &f.kind {
            opentide_mir::Kind::Str(name) => Some(name.clone()),
            _ => None,
        });
        if let Some(outer) = outer {
            *list_term = self.named(input, &outer, ctx).at(place, self.session.via());
        }
        Some(made)
    }

    /// The test a comparison, a list test or a call makes, with the quantified
    /// path standing for one element.
    pub(super) fn test_of(&mut self, expr: &Expr, ctx: Ctx, depth: u32) -> Predicate {
        match expr {
            Expr::Comparison(c) => self.comparison_of(expr, c, ctx, depth),
            Expr::InExpr(within) => self.within_of(expr, within, ctx, depth),
            Expr::FunctionCall(call) => self.call_truth_of(expr, call, ctx, depth),
            _ => self.boxed_truth(expr, ctx),
        }
    }

    pub(super) fn has_quantifier(expr: &Expr) -> bool {
        expr.syntax()
            .descendants()
            .any(|n| n.kind() == K::QUANTIFIED_FIELD)
    }
}

/// A time as whole seconds since the epoch.
fn epoch_seconds(time: Term) -> Term {
    Term::call("cast", vec![time])
        .with("to", "int")
        .with("unit", "1s")
}

/// Whether a quantified test is `any … = "text"` or `all … != "text"`, of a
/// text that is not empty.
fn asks_for_a_text(expr: &Expr, all: bool) -> bool {
    let Expr::Comparison(c) = unparen(expr.clone()) else {
        return false;
    };
    let wanted = if all { "!=" } else { "=" };
    c.op().is_some_and(|op| op.text() == wanted)
        && [c.left(), c.right()]
            .into_iter()
            .flatten()
            .filter_map(|side| super::funcs::string_of(&side))
            .any(|text| !text.is_empty())
}

/// Nothing where a key of a path has an escape no page has.
fn keys_are_known(mut of: impl Iterator<Item = ast::Accessor>) -> Option<()> {
    let known = of.all(|one| match one {
        ast::Accessor::Index(index) => index
            .key()
            .is_none_or(|key| key.kind() != K::STRING || decode(K::STRING, key.text()).is_some()),
        ast::Accessor::Member(_) => true,
    });
    known.then_some(())
}

/// The raw steps of the accessors of a path.
pub(super) fn accessors(of: impl Iterator<Item = ast::Accessor>) -> Vec<Raw> {
    let mut out = Vec::new();
    for one in of {
        match one {
            ast::Accessor::Member(member) => {
                if let Some(name) = member.field_name_token() {
                    out.push(Raw::Name(name.text().to_owned()));
                }
            }
            ast::Accessor::Index(index) => {
                let Some(key) = index.key() else { continue };
                match key.kind() {
                    K::INTEGER => out.push(Raw::Number(key.text().parse().unwrap_or(i64::MAX))),
                    kind => {
                        let text = readings(kind, key.text()).pop();
                        out.push(Raw::Text(text.unwrap_or_default()));
                    }
                }
            }
        }
    }
    out
}

/// The seconds of a duration literal (`5m`).
pub(super) fn seconds_of(text: &str) -> Option<i64> {
    let split = text.find(|c: char| !c.is_ascii_digit())?;
    let (number, unit) = text.split_at(split);
    let number: i64 = number.parse().ok()?;
    let unit: i64 = match unit.to_ascii_lowercase().as_str() {
        "s" => 1,
        "m" => 60,
        "h" => 3_600,
        "d" => 86_400,
        "w" => 604_800,
        _ => return None,
    };
    number.checked_mul(unit).filter(|s| *s <= 3_153_600_000)
}
