//! Expressions: terms and predicates. What is here walks the tree: it reads an
//! expression's parts in their order and hands their terms to the steps of
//! `convert`, `arithmetic`, `compared` and `searched`. A call is walked in
//! `calling`.
//!
//! Verus: pending #5243

use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::convert::{self, custom, member, on_row, unset};
#[cfg(verus_keep_ghost)]
use super::frame::{walks_expr, walks_scalar, walks_term, walks_test, walks_typed, walks_value_of};
use super::searched::{self, TextOp};
use super::texts::or_empty;
use super::tree::{Argument, Call, Expr, Name, Of, Primary, Says, Set, Sign, Stands, Tabular};
use super::types::{Table, Type};
use super::{Held, Kql, arithmetic, calls, compared};
use crate::form::{
    Aggregate, Argument as BoxArgument, Boxed, Constant, Keys, Predicate, Term, Via, Why,
};
use crate::words::{OnEmpty, Quantor, Truth};

/// What an expression is.
#[verus_verify]
pub(super) enum Expressed {
    Value(Term, Type),
    Test(Predicate),
}

/// The rows an expression reads, and what it may use of them.
#[verus_verify]
pub(super) struct Row<'t> {
    pub(super) columns: &'t [(String, Type)],
    pub(super) open: bool,
    /// The side its columns are on, in a join.
    pub(super) side: Option<&'static str>,
    /// Whether `prev`, `row_number` and their like may stand here.
    ///
    /// Each is a column of its own; with `true`, it reads the rows up to its own.
    pub(super) windows: Option<Vec<(String, Aggregate, bool)>>,
    /// The aggregates found, where they may stand here.
    pub(super) aggregates: Option<super::aggregate::Found>,
    /// In a `search`, where a text alone is looked for in the whole row: whether
    /// by exact case.
    pub(super) search: Option<bool>,
}

impl<'t> Row<'t> {
    pub(super) fn of(table: &'t Table) -> Self {
        Self {
            columns: &table.columns,
            open: table.open,
            side: None,
            windows: None,
            aggregates: None,
            search: None,
        }
    }

    pub(super) fn nothing() -> Self {
        Self {
            columns: &[],
            open: false,
            side: None,
            windows: None,
            aggregates: None,
            search: None,
        }
    }

    pub(super) fn find(&self, name: &str) -> Option<Type> {
        let mut i = 0;
        while i < self.columns.len() {
            if self.columns[i].0.as_str() == name {
                return Some(self.columns[i].1);
            }
            i += 1;
        }
        None
    }
}

impl Expressed {
    /// It, made of a part of the text.
    pub(super) fn at(self, at: ByteSpan, via: &[Via]) -> Self {
        match self {
            Self::Value(term, ty) => Self::Value(term.at(at, via), ty),
            Self::Test(test) => Self::Test(test.at(at, via)),
        }
    }

    /// It as a term.
    fn into_term(self) -> (Term, Type) {
        match self {
            Self::Value(term, ty) => (term, ty),
            Self::Test(test) => (Term::bool(test), Type::Bool),
        }
    }

    /// Whether a module has room for it.
    fn fits(&self) -> bool {
        match self {
            Self::Value(term, _) => super::fits(term.draft()),
            Self::Test(test) => super::fits(test.draft()),
        }
    }
}

/// An operator without the `!` or `not` before it.
fn unnegated(written: &str) -> &str {
    written.trim_start_matches('!').trim_start_matches("not")
}

/// An operator without the `!` before it.
fn without_bang(written: &str) -> &str {
    written.trim_start_matches('!')
}

/// The type that Kusto converts each element of a list or a table to: the
/// tested value's, and a text beside a value of several types, but with `in`.
/// Beside a guid they stay as they are.
// unproved(pending #5243)
fn element_type(how: &Membership, tested: Type) -> Option<Type> {
    match tested {
        Type::Dyn | Type::Unknown => (!matches!(how, Membership::Among)).then_some(Type::Str),
        other => Some(other),
    }
}

/// Whether `in~` of a value of a type is `in`: its values have no letters.
fn is_caseless(of: Type) -> bool {
    matches!(
        of,
        Type::Int | Type::Long | Type::Real | Type::Bool | Type::Time | Type::Span
    )
}

/// The name that the query writes, from the name of an expansion.
pub(super) fn unlabelled(name: &str) -> &str {
    name.trim_start_matches("let::")
}

/// The text that an expression of a `search` looks for by itself, and whether by
/// exact case.
fn alone_in_search(of: &Expr, search: Option<bool>) -> Option<(&str, bool)> {
    let exact = search?;
    let Says::Literal(literal) = &of.says else {
        return None;
    };
    match &literal.value {
        Some((Constant::Text(text), _)) => Some((text, exact)),
        _ => None,
    }
}

/// The value that `not(…)` negates.
fn negated_argument(call: &Call) -> Option<&Expr> {
    if call.args.is_empty() {
        return None;
    }
    match &call.args[0] {
        Argument::Of(one) => Some(one),
        _ => None,
    }
}

/// What a list operator asks.
enum Membership {
    /// An operator of texts, and how many of the values have to match.
    Texts(TextOp, Quantor),
    /// One that no module says.
    Unsaid,
    /// `in` and `!in`: whether it is one of the values.
    Among,
}

/// What a list operator is, without the `!` before it.
fn membership_of(plain: &str) -> Membership {
    if plain == "has_all" {
        Membership::Texts(TextOp::Listed, Quantor::All)
    } else if plain == "has_any" {
        Membership::Texts(TextOp::Listed, Quantor::Any)
    } else if plain == "in~" {
        Membership::Texts(TextOp::Caseless, Quantor::Any)
    } else if plain == "has_any_ipv4" || plain == "has_any_ipv4_prefix" {
        // Kusto has these as functions only and refuses them as operators, so
        // what one would mean here is not known.
        Membership::Unsaid
    } else {
        Membership::Among
    }
}

#[verus_verify]
impl Kql<'_> {
    /// An expression as a term.
    // TEMPORARY(kql-whole): proved by K6
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_term(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 4nat,
    )]
    pub(super) fn term(&mut self, of: &Expr, row: &mut Row<'_>) -> (Term, Type) {
        self.expr(of, row).into_term()
    }

    /// An expression as a predicate.
    // TEMPORARY(kql-whole): proved by K6
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_test(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 4nat,
    )]
    pub(super) fn test(&mut self, of: &Expr, row: &mut Row<'_>) -> Predicate {
        let at = self.s.place(of.at);
        if let Some((text, exact)) = alone_in_search(of, row.search) {
            return searched::anywhere(self.s.profile, text, exact).at(at, self.s.via());
        }
        let test = match self.expr(of, row) {
            Expressed::Test(test) => test,
            Expressed::Value(term, ty) => {
                let term = self.converted(term, ty, Type::Bool);
                Predicate::truth(term)
            }
        };
        test.at(at, self.s.via())
    }

    /// An expression as a term of a type.
    // TEMPORARY(kql-whole): proved by K6
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_typed(*old(self), *old(row), *final(self), *final(row), *of, to, r),
        decreases *of, 5nat,
    )]
    pub(super) fn typed(&mut self, of: &Expr, to: Type, row: &mut Row<'_>) -> Term {
        let (term, ty) = self.term(of, row);
        self.converted(term, ty, to)
    }

    /// An expression, as far as a module has room for it.
    // TEMPORARY(kql-whole): proved by K6
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_expr(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 3nat,
    )]
    pub(super) fn expr(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        if self.is_too_much() {
            return Expressed::Value(Term::constant(Constant::Missing), Type::Unknown);
        }
        let at = self.s.place(of.at);
        if self.level >= super::MOST_LEVELS {
            self.s.too_large(of.at);
            return self
                .lost(of.at, "an expression this deep")
                .at(at, self.s.via());
        }
        self.level += 1;
        let read = self.read(of, row);
        self.level -= 1;
        let read = if read.fits() {
            read
        } else {
            self.s.too_large(of.at);
            self.lost(of.at, "an expression this large")
        };
        read.at(at, self.s.via())
    }

    /// What the grammar reads as a table, as the value it is: a name of a `let`
    /// that is no table, or a call that gives none.
    // TEMPORARY(kql-whole): proved by K6
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_value_of(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 2nat,
    )]
    pub(super) fn value_of(&mut self, of: &Tabular, row: &mut Row<'_>) -> Option<(Term, Type)> {
        if !of.stages.is_empty() {
            return None;
        }
        match &of.source.is {
            Primary::Named(name) => {
                if row.find(&name.text).is_none()
                    && (matches!(name.stands, Stands::Nothing)
                        || self.is_table(&name.text, &name.stands))
                {
                    return None;
                }
                Some(self.name(name, row).into_term())
            }
            Primary::Call(of) if !self.may_be_table(of) => Some(self.term(of, row)),
            Primary::Value(of) => {
                if self.table_of(of).is_some() {
                    return None;
                }
                Some(self.term(of, row))
            }
            Primary::Of(of) => self.value_of(of, row),
            _ => None,
        }
    }

    /// `toscalar(…)`.
    // TEMPORARY(kql-whole): proved by K6
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_scalar(*old(self), *old(row), *final(self), *final(row), *body, r),
        decreases *body, 2nat,
    )]
    fn toscalar(&mut self, at: ByteSpan, body: &Tabular, row: &mut Row<'_>) -> Expressed {
        if let Some((term, ty)) = self.value_of(body, row) {
            return Expressed::Value(term, ty);
        }
        let table = self.tabular(body);
        match self.scalar(table) {
            Some(value) => value,
            None => self.lost(at, "toscalar"),
        }
    }
}

impl Kql<'_> {
    fn read(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        match &of.says {
            Says::All(parts) => Expressed::Test(Predicate::all(self.tests(parts, row))),
            Says::Any(parts) => Expressed::Test(Predicate::some_of(self.tests(parts, row))),
            Says::Not(call) => self.negation(call, row),
            Says::Compare(written, lhs, rhs) => self.comparison(of.at, written, lhs, rhs, row),
            Says::Among(written, lhs, set) => self.membership(of.at, written, lhs, set, row),
            Says::Between(written, lhs, from, to) => self.between(written, lhs, from, to, row),
            Says::Chain(first, rest) => self.chain(first, rest, row),
            Says::Minus(operand) => self.minus(operand, row),
            Says::Plus(operand) => {
                let (term, ty) = self.term(operand, row);
                Expressed::Value(term, ty)
            }
            Says::Member(object, name) => self.named_member(object, name, row),
            // `$left.a` is of a join's `on`, which reads its pairs itself.
            // Anywhere else nothing has a left or a right.
            Says::Side(..) => self.lost(of.at, "."),
            Says::Index(object, index) => self.element(object, index, row),
            Says::Call(call) => self.call(call, row),
            Says::Scalar(body) => self.toscalar(of.at, body, row),
            Says::Name(name) => self.name(name, row),
            Says::Literal(literal) => match &literal.value {
                Some((value, ty)) => Expressed::Value(Term::constant(value.again()), *ty),
                None => self.lost(of.at, "a literal"),
            },
            Says::Dynamic(value) => Expressed::Value(Term::constant(value.again()), Type::Dyn),
            Says::Star => Expressed::Value(Term::row(), Type::Dyn),
            Says::Unread(name) => self.lost(of.at, name),
        }
    }

    fn tests(&mut self, of: &[Expr], row: &mut Row<'_>) -> Vec<Predicate> {
        let mut tests = Vec::with_capacity(of.len());
        let mut i = 0;
        while i < of.len() {
            tests.push(self.test(&of[i], row));
            i += 1;
        }
        tests
    }

    /// `not(…)`.
    fn negation(&mut self, call: &Call, row: &mut Row<'_>) -> Expressed {
        let test = match negated_argument(call) {
            Some(one) => Predicate::not(self.test(one, row)),
            None => Predicate::literal(Truth::Unknown),
        };
        Expressed::Test(test)
    }

    /// `-a`.
    fn minus(&mut self, operand: &Expr, row: &mut Row<'_>) -> Expressed {
        let (term, ty) = self.term(operand, row);
        let (term, ty) = convert::negative(self.s.profile, term, ty);
        Expressed::Value(term, ty)
    }

    /// An expression as the `dynamic` value that `a.b` and `a[b]` look into.
    fn typed_loosely(&mut self, of: &Expr, row: &mut Row<'_>) -> Term {
        let (object, ty) = self.term(of, row);
        self.converted(object, ty, Type::Dyn)
    }

    /// `a.b`.
    fn named_member(&mut self, object: &Expr, name: &str, row: &mut Row<'_>) -> Expressed {
        let object = self.typed_loosely(object, row);
        Expressed::Value(member(object, Term::text(name)), Type::Dyn)
    }

    /// `a[b]`.
    fn element(&mut self, object: &Expr, index: &Expr, row: &mut Row<'_>) -> Expressed {
        let object = self.typed_loosely(object, row);
        let index = self.term(index, row);
        let found = convert::element(self.s.profile, object, index);
        Expressed::Value(found, Type::Dyn)
    }

    /// `a between (b .. c)`.
    fn between(
        &mut self,
        written: &str,
        value: &Expr,
        from: &Expr,
        to: &Expr,
        row: &mut Row<'_>,
    ) -> Expressed {
        let value = self.term(value, row);
        let from = self.term(from, row);
        let to = self.term(to, row);
        let profile = self.s.profile;
        Expressed::Test(compared::between(profile, value, from, to, written))
    }

    /// `a + b - c`, `a * b / c`, from the left.
    fn chain(&mut self, first: &Expr, rest: &[(Sign, Expr)], row: &mut Row<'_>) -> Expressed {
        let mut all = vec![self.term(first, row)];
        let mut signs = Vec::with_capacity(rest.len());
        let mut i = 0;
        while i < rest.len() {
            all.push(self.term(&rest[i].1, row));
            signs.push(rest[i].0);
            i += 1;
        }
        let (term, ty) = arithmetic::chained(self.s.profile, all, &signs);
        Expressed::Value(term, ty)
    }

    /// `a == b`, `a has b`.
    // unproved(pending #5243)
    fn comparison(
        &mut self,
        at: ByteSpan,
        written: &str,
        left: &Expr,
        right: &Expr,
        row: &mut Row<'_>,
    ) -> Expressed {
        let left = self.term(left, row);
        let right = self.term(right, row);
        let profile = self.s.profile;
        if let Some(how) = compared::relation(written, on_row(&left.0)) {
            // A `decimal` is typed as a real, and Kusto writes `5` where a real is
            // `5.0`: in a query with one, a text beside a real is a box.
            let real_at_text = matches!((left.1, right.1), (Type::Str, Type::Real));
            let right = if real_at_text && self.source.contains("decimal") {
                (calls::untold_text(right.0), Type::Str)
            } else {
                right
            };
            let test = compared::related(profile, how, left, right, written);
            return Expressed::Test(test);
        }
        let Some(op) = searched::text_op(unnegated(written)) else {
            return self.lost(at, written);
        };
        let values = vec![right];
        let test = searched::on_text(profile, op, written, left, values, Quantor::Any);
        Expressed::Test(test)
    }

    /// `a in (…)`, `a has_any (…)`.
    fn membership(
        &mut self,
        at: ByteSpan,
        written: &str,
        lhs: &Expr,
        set: &Set,
        row: &mut Row<'_>,
    ) -> Expressed {
        let left = self.term(lhs, row);
        let how = membership_of(without_bang(written));
        let to = element_type(&how, left.1);
        let mut values = self.set(set, to, row);
        let profile = self.s.profile;
        let any = matches!(how, Membership::Texts(TextOp::Listed, Quantor::Any));
        if any && convert::has_null_among(&values) {
            // `has_any` finds a null in every value, also in one that is null.
            let values = values.into_iter().map(|(value, _)| value).collect();
            let test = compared::settled(profile, left, values, true);
            return Expressed::Test(test.written(written));
        }
        if let Some(to) = to {
            values = convert::elements_as(profile, values, to);
        }
        // `in~` of what has no letter case is `in`.
        let how = match how {
            Membership::Texts(TextOp::Caseless, _) if is_caseless(left.1) => Membership::Among,
            other => other,
        };
        match how {
            Membership::Texts(op, how) => {
                let test = searched::on_text(profile, op, written, left, values, how);
                Expressed::Test(test)
            }
            Membership::Unsaid => self.lost(at, written),
            Membership::Among => Expressed::Test(compared::among(profile, left, values, written)),
        }
    }

    /// The values of a list: those written, or a table's first column, as a
    /// value of the type `to` where there is one.
    fn set(&mut self, of: &Set, to: Option<Type>, row: &mut Row<'_>) -> Vec<(Term, Type)> {
        match of {
            Set::Table(table) => {
                if let Some(value) = self.value_of(table, row) {
                    return vec![value];
                }
                let at = table.at;
                let table = self.tabular(table);
                vec![self.column_as_list(table, to, at)]
            }
            Set::Listed(values) => {
                let mut listed = Vec::with_capacity(values.len());
                let mut i = 0;
                while i < values.len() {
                    listed.push(self.listed(&values[i], to, row));
                    i += 1;
                }
                listed
            }
        }
    }

    /// A value of a list, or a table that a name in it stands for.
    fn listed(&mut self, one: &Expr, to: Option<Type>, row: &mut Row<'_>) -> (Term, Type) {
        match &one.says {
            Says::Name(name)
                if row.find(&name.text).is_none() && self.is_table(&name.text, &name.stands) =>
            {
                let table = self.table_named(&name.text, name.at, &name.stands);
                self.column_as_list(table, to, name.at)
            }
            _ => self.term(one, row),
        }
    }

    /// An expression nobody lowers: a box over the whole row. Its type is not
    /// known, so `parse_json` of it has to read a text.
    pub(super) fn lost(&mut self, at: ByteSpan, name: &str) -> Expressed {
        let mut of = self.whole_text(at);
        of.push(BoxArgument::Row);
        Expressed::Value(
            Term::boxed(Boxed::new(name, Why::Unsupported, of)),
            Type::Unknown,
        )
    }

    /// What a name stands for: a column first, as Kusto reads it, then a `let`.
    fn name(&mut self, of: &Name, row: &Row<'_>) -> Expressed {
        let name = of.text.as_str();
        if let Some(ty) = row.find(name) {
            return Expressed::Value(Term::field(name, row.side), ty);
        }
        match &of.stands {
            Stands::Given(number) => match self.held(*number) {
                Some(Held::Value(term, ty)) => {
                    let (term, ty) = (term.again(), *ty);
                    self.takes_all_of(term.draft());
                    Expressed::Value(term, ty)
                }
                _ => self.table_value(of),
            },
            Stands::Let(one) => match &one.of {
                Of::Value(value) => {
                    self.uses(one.at);
                    // `let T = SigninLogs;` is a table: the parser cannot know.
                    self.let_value(name, value, of.at)
                }
                Of::Table(_) => self.table_value(of),
                Of::Function(_) => self.function(name, of.at, &[], &of.stands, row),
                Of::Unset(ty) => Expressed::Value(unset(&one.name), *ty),
            },
            Stands::Nothing => {
                let ty = if row.open {
                    custom(name)
                } else {
                    Type::Unknown
                };
                Expressed::Value(Term::field(name, row.side), ty)
            }
        }
    }

    /// The value of a `let`, as an expansion, or a box where there are too many.
    fn let_value(&mut self, name: &str, value: &Expr, at: ByteSpan) -> Expressed {
        if !self.may_expand() {
            self.s.too_large(at);
            return self.undefined(unlabelled(name), at);
        }
        self.enter(&convert::joined_name("let", name), at);
        let made = self.expr(value, &mut Row::nothing());
        self.s.leave();
        self.takes_value(&made);
        made
    }

    /// Counts what an expansion made, as every part of it stands in the module.
    pub(super) fn takes_value(&mut self, made: &Expressed) {
        self.takes_all_of(match made {
            Expressed::Value(term, _) => term.draft(),
            Expressed::Test(test) => test.draft(),
        });
    }

    /// The name of a table where a value stands: its first column.
    fn table_value(&mut self, of: &Name) -> Expressed {
        let table = self.table_named(&of.text, of.at, &of.stands);
        match self.scalar(table) {
            Some(value) => value,
            None => self.undefined(&of.text, of.at),
        }
    }

    pub(super) fn enter(&mut self, name: &str, at: ByteSpan) {
        self.s.enter(name, at, "query");
    }

    /// The first column of a table's one row.
    /// `None` when nobody knows which that is.
    pub(super) fn scalar(&mut self, table: Table) -> Option<Expressed> {
        if table.columns.is_empty() {
            return None;
        }
        let name = table.columns[0].0.clone();
        let ty = table.columns[0].1;
        let plan = convert::numbered("scalar", self.number());
        let plan = self.s.plan(&plan, table.plan, true);
        let term = Term::scalar(plan, &name);
        // No row gives no value, and a string has one.
        let term = if matches!(ty, Type::Str) {
            or_empty(term)
        } else {
            term
        };
        Some(Expressed::Value(term, ty))
    }

    /// A name of the query that is not lowered: a box with its definition.
    pub(super) fn undefined(&mut self, name: &str, at: ByteSpan) -> Expressed {
        let mut of = self.called(at);
        let mut definitions = self.definitions(name, at.start);
        of.append(&mut definitions);
        of.push(BoxArgument::Row);
        let of = Boxed::new(name, Why::Unsupported, of);
        let of = Term::boxed(of).at(self.s.place(at), self.s.via());
        Expressed::Value(of, Type::Unknown)
    }

    /// A value as another type, as the profile's row of the pair says.
    pub(super) fn converted(&mut self, term: Term, from: Type, to: Type) -> Term {
        convert::converted(self.s.profile, term, from, to)
    }

    /// Every value of a table's first column, as one list.
    fn column_as_list(&mut self, table: Table, to: Option<Type>, at: ByteSpan) -> (Term, Type) {
        if table.columns.is_empty() {
            // No plan reads the table, so the box says what is in it.
            let text = self.whole_text(at);
            let of = Term::boxed(Boxed::new("in", Why::Unsupported, text));
            return (of.at(self.s.place(at), self.s.via()), Type::Dyn);
        }
        let name = table.columns[0].0.clone();
        let (of, ty) = convert::column(self.s.profile, &name, table.columns[0].1, to);
        let of = convert::set_of(&name, of, ty);
        let plan = table.plan.group(Keys::None, vec![of], OnEmpty::Row);
        let plan_name = convert::numbered("set", self.number());
        let plan = self.s.plan(&plan_name, plan, true);
        (Term::scalar(plan, &name), Type::Dyn)
    }
}
