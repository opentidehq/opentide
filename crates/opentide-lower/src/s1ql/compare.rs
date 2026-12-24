//! Comparisons and searches: what a test of a field, a field set, a shortcut or
//! every field is.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::{SyntaxKind, SyntaxToken, ast, catalog::Catalog};

use crate::form::{Constant, Op, Predicate, Term, Why};
use crate::words::{Case, Dialect, Span, Truth};

use super::expr::{Ctx, Kind, Lower, field_name, spanned, strip};
use super::literal::{Lit, listed, literal, number, unquote};

/// The longest pattern `matches` takes, in bytes.
const PATTERN_MOST: usize = 1000;

/// The most tests one field set or shortcut comparison may become.
const MOST_TESTS: usize = 10_000;

/// Which comparison.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    Contains,
    Matches,
    StartsWith,
    EndsWith,
}

impl Cmp {
    fn text(self) -> bool {
        matches!(
            self,
            Self::Contains | Self::Matches | Self::StartsWith | Self::EndsWith
        )
    }
}

/// A comparison's operator: which, and whether it compares letter case as
/// written.
#[derive(Debug, Clone, Copy)]
struct Operator {
    cmp: Cmp,
    exact: bool,
}

fn operator(token: &SyntaxToken) -> Option<Operator> {
    let text = token.text().to_ascii_lowercase();
    let (cmp, exact) = match token.kind() {
        SyntaxKind::EQ | SyntaxKind::EQ_EQ => (Cmp::Eq, true),
        SyntaxKind::BANG_EQ => (Cmp::Ne, true),
        SyntaxKind::LT => (Cmp::Lt, true),
        SyntaxKind::LT_EQ => (Cmp::Le, true),
        SyntaxKind::GT => (Cmp::Gt, true),
        SyntaxKind::GT_EQ => (Cmp::Ge, true),
        SyntaxKind::IN_KW => (Cmp::In, !text.ends_with(":anycase")),
        SyntaxKind::CONTAINS_KW => (Cmp::Contains, text.ends_with(":matchcase")),
        SyntaxKind::MATCHES_KW => (Cmp::Matches, text.ends_with(":matchcase")),
        SyntaxKind::STARTS_WITH_KW => (Cmp::StartsWith, text.ends_with(":matchcase")),
        SyntaxKind::ENDS_WITH_KW => (Cmp::EndsWith, text.ends_with(":matchcase")),
        _ => return None,
    };
    Some(Operator { cmp, exact })
}

/// What is tested.
pub(super) struct Subject {
    pub term: Term,
    /// The name of the field, where one field is what is tested.
    pub name: Option<String>,
    pub kind: Option<Kind>,
    /// It is the event's own field, which a quoted number is converted for.
    pub raw: bool,
}

/// The catalogued fields a shortcut searches, by how their names end.
fn endings(shortcut: &str) -> &'static [&'static str] {
    match shortcut {
        "cmdline" => &[".cmdline"],
        "filepath" => &[".file.path", ".image.path", "module.path"],
        "hash" => &[".md5", ".sha1", ".sha256"],
        "ip" => &[".ip.address"],
        "md5" => &[".md5"],
        "name" => &["process.name", "parent.name"],
        "sha1" => &[".sha1"],
        "sha256" => &[".sha256"],
        "storylineid" => &[".storyline.id"],
        "uid" => &[".uid"],
        "username" => &["process.user", "parent.user"],
        _ => &[],
    }
}

fn shortcut_fields(name: &str) -> Vec<&'static str> {
    Catalog::cached()
        .fields
        .iter()
        .map(|field| field.name.as_str())
        .filter(|field| {
            if name == "dns" {
                field.starts_with("event.dns.")
            } else {
                endings(name).iter().any(|end| field.ends_with(end))
            }
        })
        .collect()
}

impl Lower<'_> {
    pub fn compare(&mut self, of: &ast::Comparison, ctx: Ctx, at: ByteSpan) -> Predicate {
        let (Some(lhs), Some(token), Some(rhs)) = (of.lhs().map(strip), of.operator(), of.rhs())
        else {
            return self.box_pred("comparison", Why::Unsupported, at);
        };
        if token.kind() == SyntaxKind::LEGACY_OPERATOR {
            return self.never(
                of.syntax(),
                "SentinelOne matches nothing with a 1.0 operator",
            );
        }
        if token.kind() == SyntaxKind::EQ_ANYCASE {
            return self.box_pred("=:anycase", Why::Closed, at);
        }
        let Some(operator) = operator(&token) else {
            return self.box_pred(token.text(), Why::Unsupported, at);
        };
        if of.not_token().is_some() {
            let one = matches!(&rhs, ast::Operand::List(list) if list.literals().count() == 1);
            if operator.cmp == Cmp::In && one {
                return self.never(of.syntax(), "SentinelOne returns no row for `not in`");
            }
            return self.box_pred("not", Why::Closed, at);
        }
        match &lhs {
            ast::Expr::FieldSet(set) => self.field_set(set, operator, &rhs, at),
            ast::Expr::ShortcutField(shortcut) => {
                let name = shortcut
                    .shortcut_token()
                    .map(|token| token.text().to_owned())
                    .unwrap_or_default();
                self.shortcut(&name, operator, &rhs, at)
            }
            ast::Expr::AllFields(_) => {
                if !matches!(operator.cmp, Cmp::Contains | Cmp::Matches) {
                    return self.box_pred("*", Why::Closed, at);
                }
                let below = spanned(lhs.syntax());
                let subject = Subject {
                    term: self.term_at(Term::row(), below),
                    name: None,
                    kind: None,
                    raw: false,
                };
                self.with_subject(&subject, operator, &rhs, ctx, at)
            }
            _ => {
                let subject = self.subject(&lhs, operator.cmp);
                self.with_subject(&subject, operator, &rhs, ctx, at)
            }
        }
    }

    fn subject(&mut self, of: &ast::Expr, cmp: Cmp) -> Subject {
        let kind = self.kind_of(of);
        let name = match of {
            ast::Expr::Field(field) => field_name(field),
            _ => None,
        };
        let own = name.as_ref().is_some_and(|name| {
            (self.scope.raw(name) || self.scope.copied.contains(name))
                && !self.params.contains(name)
        });
        // Measured: a quoted number stays a text inside an aggregate, except in
        // the list of an `in`.
        let raw = own && (!self.strict || cmp == Cmp::In);
        Subject {
            term: self.kept(of),
            name,
            kind,
            raw,
        }
    }

    /// `any(a, b) …` is true of one of them, `all(a, b) …` of each.
    fn field_set(
        &mut self,
        of: &ast::FieldSet,
        operator: Operator,
        rhs: &ast::Operand,
        at: ByteSpan,
    ) -> Predicate {
        let all = of
            .function()
            .is_some_and(|name| name.kind() == SyntaxKind::ALL_KW);
        let mut fields = Vec::new();
        for arg in of.field_args() {
            match arg {
                ast::FieldArg::Field(field) => fields.push(field),
                ast::FieldArg::Literal(_) => {
                    return self.box_pred("any", Why::Closed, at);
                }
            }
        }
        if !self.cheap(rhs, fields.len()) {
            return self.box_pred("any", Why::Unsupported, at);
        }
        let mut tests = Vec::new();
        for field in &fields {
            let subject = self.subject(&ast::Expr::Field(field.clone()), operator.cmp);
            tests.push(self.with_subject(&subject, operator, rhs, Ctx::Value, at));
        }
        let made = if all {
            Predicate::all(tests)
        } else {
            Predicate::some_of(tests)
        };
        self.pred_at(made, at)
    }

    /// Whether an operand may be written once for each of so many fields.
    fn cheap(&self, rhs: &ast::Operand, fields: usize) -> bool {
        let values = match rhs {
            ast::Operand::List(list) => list.literals().count(),
            ast::Operand::Expr(expr) => match strip(expr.clone()) {
                ast::Expr::Literal(_) | ast::Expr::Field(_) | ast::Expr::AllFields(_) => 1,
                _ => return fields <= 1,
            },
        };
        fields.saturating_mul(values.max(1)) <= MOST_TESTS
    }

    /// `#md5 …` in a hunt's initial filter: the fields SentinelOne documents of
    /// that kind, and whatever else the server searches.
    fn shortcut(
        &mut self,
        written: &str,
        operator: Operator,
        rhs: &ast::Operand,
        at: ByteSpan,
    ) -> Predicate {
        let fields = shortcut_fields(&written.trim_start_matches('#').to_ascii_lowercase());
        if !self.search || self.scope.piped || fields.is_empty() || !self.cheap(rhs, fields.len()) {
            return self.box_pred(written, Why::Closed, at);
        }
        let mut tests = Vec::new();
        for name in fields {
            let kind = match Catalog::cached().field(name).map(|field| field.ty.as_str()) {
                Some("number") => Some(Kind::Number),
                Some("string") => Some(Kind::Text),
                _ => None,
            };
            let subject = Subject {
                term: self.term_at(Term::field(name, None), at),
                name: None,
                kind,
                raw: true,
            };
            tests.push(self.with_subject(&subject, operator, rhs, Ctx::Value, at));
        }
        tests.push(self.box_pred(written, Why::Closed, at));
        let made = Predicate::some_of(tests);
        self.pred_at(made, at)
    }

    /// A comparison of one subject with the operand.
    fn with_subject(
        &mut self,
        subject: &Subject,
        operator: Operator,
        rhs: &ast::Operand,
        ctx: Ctx,
        at: ByteSpan,
    ) -> Predicate {
        match rhs {
            ast::Operand::List(list) => {
                let literals = listed(list);
                let mut values = Vec::new();
                for one in &literals {
                    let below = spanned(one.syntax());
                    match literal(one) {
                        Some(value) => values.push((value, below)),
                        None => return self.box_pred("number", Why::Unsupported, at),
                    }
                }
                self.with_literals(subject, operator, values, at)
            }
            ast::Operand::Expr(expr) => {
                let expr = strip(expr.clone());
                let below = spanned(expr.syntax());
                match &expr {
                    ast::Expr::AllFields(_) => match operator.cmp {
                        Cmp::Eq => {
                            let present = Predicate::present(subject.term.again());
                            self.pred_at(present, at)
                        }
                        Cmp::Ne => self.box_pred("!= *", Why::Closed, at),
                        _ => self.box_pred("*", Why::Unsupported, at),
                    },
                    ast::Expr::Literal(one) => match literal(one) {
                        Some(Lit::Null) => self.null(subject, operator, ctx, at),
                        Some(value) => {
                            self.with_literals(subject, operator, vec![(value, below)], at)
                        }
                        None => self.box_pred("number", Why::Unsupported, at),
                    },
                    ast::Expr::Subquery(query) => {
                        self.member(subject, operator.cmp, operator.exact, query, at)
                    }
                    _ => self.with_term(subject, operator, &expr, at),
                }
            }
        }
    }

    /// `!= null` is presence. `== null` is refused until a stage has made a
    /// table, and is absence after.
    fn null(&mut self, subject: &Subject, operator: Operator, ctx: Ctx, at: ByteSpan) -> Predicate {
        let present = Predicate::present(subject.term.again());
        let present = self.pred_at(present, at);
        match operator.cmp {
            Cmp::Ne => present,
            Cmp::Eq if self.search && (self.scope.nulls || ctx == Ctx::Value) => {
                let settled = self.pred_at(Predicate::settle(present), at);
                self.pred_at(Predicate::not(settled), at)
            }
            Cmp::Eq => self.box_pred("== null", Why::Closed, at),
            _ => self.box_pred("null", Why::Unsupported, at),
        }
    }

    /// A comparison with an expression: a field with a field.
    fn with_term(
        &mut self,
        subject: &Subject,
        operator: Operator,
        of: &ast::Expr,
        at: ByteSpan,
    ) -> Predicate {
        // Two times are compared as they are, and one with anything else as the
        // number it is.
        let both = subject.kind == Some(Kind::Time) && self.kind_of(of) == Some(Kind::Time);
        let value = if both { self.kept(of) } else { self.value(of) };
        let left = subject.term.again();
        let left = if subject.kind == Some(Kind::Time) && !both {
            self.nanoseconds(left, at)
        } else {
            left
        };
        let op = match operator.cmp {
            Cmp::Eq | Cmp::Ne => Op::Eq(None),
            Cmp::Lt => Op::Lt,
            Cmp::Le => Op::Le,
            Cmp::Gt => Op::Gt,
            Cmp::Ge => Op::Ge,
            Cmp::In => Op::Eq((!operator.exact).then(|| self.folding(false))),
            Cmp::Contains => Op::Contains(self.folding(operator.exact)),
            Cmp::StartsWith => Op::Prefix(self.folding(operator.exact)),
            Cmp::EndsWith => Op::Suffix(self.folding(operator.exact)),
            Cmp::Matches => return self.box_pred("matches", Why::Unsupported, at),
        };
        let missing = if operator.cmp == Cmp::Ne {
            Truth::True
        } else {
            Truth::False
        };
        let mut test = Predicate::test(left, op, vec![value], missing);
        match operator.cmp {
            Cmp::Eq => test = test.both_missing(Truth::True),
            Cmp::Ne => test = test.negated().both_missing(Truth::False),
            _ => {}
        }
        self.pred_at(test, at)
    }

    /// Letter case as written, or ignored by a folding no page names.
    pub fn folding(&self, exact: bool) -> crate::form::Choice<Case> {
        if exact {
            Case::Exact.into()
        } else {
            let why = self.session.profile.unknown("fold");
            crate::form::Choice::open(&why, Case::Ascii, Case::Simple)
        }
    }

    fn with_literals(
        &mut self,
        subject: &Subject,
        operator: Operator,
        values: Vec<(Lit, ByteSpan)>,
        at: ByteSpan,
    ) -> Predicate {
        if operator.cmp.text() {
            return self.text_test(subject, operator, values, at);
        }
        let (plain, other, open) = self.converted(subject, operator.cmp, &values);
        if plain.is_empty() {
            // A list of nothing but null matches nothing.
            let no = Predicate::literal(Truth::False);
            return self.pred_at(no, at);
        }
        if open {
            let why = self.session.profile.unknown("number-against-text");
            let strict = self.equals(subject, operator, plain, at);
            let lenient = self.equals(subject, operator, other, at);
            let made = Predicate::open(&why, strict, lenient);
            return self.pred_at(made, at);
        }
        self.equals(subject, operator, plain, at)
    }

    /// The test of an equality or an order.
    fn equals(
        &mut self,
        subject: &Subject,
        operator: Operator,
        values: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        let op = match operator.cmp {
            Cmp::Lt => Op::Lt,
            Cmp::Le => Op::Le,
            Cmp::Gt => Op::Gt,
            Cmp::Ge => Op::Ge,
            Cmp::In if !operator.exact => Op::Eq(Some(self.folding(false))),
            _ => Op::Eq(None),
        };
        let negated = operator.cmp == Cmp::Ne;
        let missing = if negated { Truth::True } else { Truth::False };
        let mut test = Predicate::test(subject.term.again(), op, values, missing);
        if negated {
            test = test.negated();
        }
        self.pred_at(test, at)
    }

    /// The values some literals stand for against a subject; those they also
    /// stand for where a text that holds a number is matched by it, and whether
    /// nobody says which.
    fn converted(
        &mut self,
        subject: &Subject,
        cmp: Cmp,
        values: &[(Lit, ByteSpan)],
    ) -> (Vec<Term>, Vec<Term>, bool) {
        // SentinelOne's references say an order against a number is met by no
        // field that holds texts.
        let ordered = matches!(cmp, Cmp::Lt | Cmp::Le | Cmp::Gt | Cmp::Ge);
        let (mut plain, mut other, mut open) = (Vec::new(), Vec::new(), false);
        for (value, at) in values {
            let at = *at;
            match value {
                Lit::Text(text) => match number(text) {
                    Some(n) if subject.raw && subject.kind == Some(Kind::Time) => {
                        plain.push(self.moment(n.clone(), at));
                        other.push(self.moment(n, at));
                    }
                    Some(n) if subject.raw && subject.kind == Some(Kind::Number) => {
                        plain.push(self.term_at(Term::constant(n.clone().constant()), at));
                        other.push(self.term_at(Term::constant(n.constant()), at));
                    }
                    Some(n) if subject.raw && subject.kind.is_none() => {
                        for side in [&mut plain, &mut other] {
                            side.push(self.term_at(Term::text(text), at));
                            side.push(self.term_at(Term::constant(n.clone().constant()), at));
                        }
                    }
                    _ => {
                        plain.push(self.term_at(Term::text(text), at));
                        other.push(self.term_at(Term::text(text), at));
                    }
                },
                Lit::Int(_) | Lit::Real(_) => {
                    if subject.kind == Some(Kind::Time) {
                        plain.push(self.moment(value.clone(), at));
                        other.push(self.moment(value.clone(), at));
                        continue;
                    }
                    plain.push(self.term_at(Term::constant(value.clone().constant()), at));
                    other.push(self.term_at(Term::constant(value.clone().constant()), at));
                    if subject.raw && !ordered && subject.kind != Some(Kind::Number) {
                        let written = self.text_of(at).replace('_', "");
                        other.push(self.term_at(Term::text(&written), at));
                        open = true;
                    }
                }
                Lit::Bool(_) => {
                    plain.push(self.term_at(Term::constant(value.clone().constant()), at));
                    other.push(self.term_at(Term::constant(value.clone().constant()), at));
                }
                // `in` cannot match null.
                Lit::Null => {}
            }
        }
        (plain, other, open)
    }

    /// A number against the event's time: nanoseconds since the epoch.
    fn moment(&mut self, of: Lit, at: ByteSpan) -> Term {
        let number = self.term_at(Term::constant(of.constant()), at);
        let time = Term::call("cast", vec![number])
            .with("to", "time")
            .with("unit", "1ns");
        self.term_at(time, at)
    }

    /// `contains`, `matches`, `starts_with`, `ends_with`.
    fn text_test(
        &mut self,
        subject: &Subject,
        operator: Operator,
        values: Vec<(Lit, ByteSpan)>,
        at: ByteSpan,
    ) -> Predicate {
        let time = subject.kind == Some(Kind::Time);
        if time || subject.raw && matches!(subject.kind, Some(Kind::Number | Kind::Bool)) {
            // A number is not matched.
            let no = Predicate::literal(Truth::False);
            return self.pred_at(no, at);
        }
        let mut texts = Vec::new();
        for (value, below) in values {
            match value {
                Lit::Text(text) => {
                    if operator.cmp == Cmp::Matches && text.len() > PATTERN_MOST {
                        return self.box_pred("matches", Why::Closed, at);
                    }
                    texts.push(self.term_at(Term::text(&text), below));
                }
                _ => return self.box_pred("contains", Why::Unsupported, at),
            }
        }
        let case = self.folding(operator.exact);
        let op = match operator.cmp {
            Cmp::StartsWith => Op::Prefix(case),
            Cmp::EndsWith => Op::Suffix(case),
            Cmp::Matches => Op::Regex(case, Dialect::Java, "", Span::Part),
            _ => Op::Contains(case),
        };
        let test = Predicate::test(subject.term.again(), op, texts, Truth::False);
        self.pred_at(test, at)
    }

    /// A search that names no field: `message` contains the text.
    pub fn search_message(&mut self, word: &str, at: ByteSpan) -> Predicate {
        let name = self.column_name("message");
        let message = self.term_at(Term::field(&name, None), at);
        let value = self.term_at(Term::text(word), at);
        let case = self.folding(false);
        let test = Predicate::test(message, Op::Contains(case), vec![value], Truth::False);
        self.pred_at(test, at)
    }

    /// `$"…"`: `message` matches the text as written.
    pub fn shorthand(&mut self, of: &ast::RegexShorthand, at: ByteSpan) -> Predicate {
        let Some(pattern) = of.regex_string_token().as_ref().and_then(unquote) else {
            return self.box_pred("$", Why::Unsupported, at);
        };
        if pattern.len() > PATTERN_MOST {
            return self.box_pred("matches", Why::Closed, at);
        }
        let name = self.column_name("message");
        let message = self.term_at(Term::field(&name, None), at);
        let value = self.term_at(Term::constant(Constant::Text(pattern)), at);
        let op = Op::Regex(self.folding(false), Dialect::Java, "", Span::Part);
        let test = Predicate::test(message, op, vec![value], Truth::False);
        self.pred_at(test, at)
    }
}
