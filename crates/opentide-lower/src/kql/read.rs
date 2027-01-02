//! The parser's tree read as a [`tree::Query`]: parentheses dropped, the chains
//! of one connective in one list, options read, and each name bound. A `let` sees
//! the names before it, a function's body its parameters and its own `let`s, and
//! `as X` is seen to the end of its statement, also by other pipelines, wherever
//! a table may stand.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use std::collections::BTreeSet;
use std::rc::Rc;

use opentide_core::ByteSpan;
use opentide_kql::ast::{self, LetValue, TabularOperator, TabularPrimary, UnionLeg};
use opentide_kql::{Catalog, Dialect, SyntaxKind, SyntaxNode, SyntaxToken};
use opentide_parse::ast::AstNode as _;
use rowan::{NodeOrToken, WalkEvent};

use super::copies::{
    LetLists, LostLets, keep_asked, list_for, listed_lets, mark_copied, read_by_function,
    read_by_table,
};
use super::kinds::Kinds;
use super::shown::shown_before;
use super::tree::{self, Body, Called, Does, Gives, Keeps, Of, Primary, Reach, Says, Sign, Stands};
use super::types::Type;
use super::{literal, outline};
use crate::esql::value::stored;
use crate::form::{Constant, list};
use crate::seal::Connective;
use crate::session::{Refused, Session};

/// How deep the tree of a query may be. The parser counts brackets, and not the
/// members of `a.b.c`, each of which is a level too.
const DEEPEST_TREE: usize = 600;

/// Reads a query, and tells a session of its connectives and stages.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
pub(super) fn query(
    session: &mut Session<'_>,
    source: &str,
    dialect: Dialect,
    catalog: &Catalog,
) -> Result<tree::Query, Refused> {
    let file = parsed(source, dialect)?;
    let queries: Vec<ast::Query> = file.queries().collect();
    let Some(last) = queries.last() else {
        return Err(Refused::Empty);
    };
    outline::draw(session, &file);
    let profile = session.profile;
    let reader = |listed: LetLists| Reader {
        source,
        catalog,
        reach: Reach::default(),
        tables: BTreeSet::new(),
        numbers: 0,
        named: BTreeSet::new(),
        listed,
        read: LetLists::new(),
        lost: LostLets::new(catalog, profile),
        lets: tree::Lets::default(),
    };
    let (query, read) = reader(LetLists::new()).file(&file, last)?;
    // A `let` is read before what reads it: where a list of it is read later, the
    // query is read again, and only then.
    let listed = listed_lets(&query, read);
    if listed.is_empty() {
        return Ok(query);
    }
    drop(query);
    Ok(reader(listed).file(&file, last)?.0)
}

/// The parser's tree of a query.
pub(super) fn parsed(source: &str, dialect: Dialect) -> Result<ast::SourceFile, Refused> {
    let Some(root) = opentide_kql::inspect::syntax_tree(source) else {
        let first = opentide_kql::analyze(source, dialect)
            .diagnostics
            .into_iter()
            .find(|d| d.severity == opentide_core::Severity::Error);
        return Err(Refused::Syntax(
            None,
            first.map_or_else(|| "a syntax error".to_owned(), |d| d.message),
        ));
    };
    if deeper(&root, DEEPEST_TREE) {
        let why = format!("nested deeper than {DEEPEST_TREE} levels");
        return Err(Refused::Syntax(None, why));
    }
    ast::SourceFile::cast(root).ok_or(Refused::Empty)
}

/// Whether a tree has more levels than this.
fn deeper(root: &SyntaxNode, most: usize) -> bool {
    let mut level = 0_usize;
    root.preorder().any(|event| {
        match event {
            WalkEvent::Enter(_) => level += 1,
            WalkEvent::Leave(_) => level = level.saturating_sub(1),
        }
        level > most
    })
}

/// Where a node is, without the white space and the comments at its ends.
pub(super) fn span(node: &SyntaxNode) -> ByteSpan {
    let first = node
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .find(is_written);
    let Some(first) = first else {
        let at = usize::from(node.text_range().start());
        return ByteSpan::new(at, at);
    };
    let last = last_written(node).unwrap_or_else(|| first.clone());
    ByteSpan::new(
        first.text_range().start().into(),
        last.text_range().end().into(),
    )
}

fn is_written(token: &SyntaxToken) -> bool {
    !matches!(token.kind(), SyntaxKind::WHITESPACE | SyntaxKind::COMMENT)
}

/// The last token of a node that writes something, found from its end: a span
/// is asked of every node, and reading all of each would cost their product.
fn last_written(node: &SyntaxNode) -> Option<SyntaxToken> {
    let mut at = node.last_child_or_token();
    while let Some(one) = at {
        let found = match &one {
            NodeOrToken::Node(node) => last_written(node),
            NodeOrToken::Token(token) => is_written(token).then(|| token.clone()),
        };
        if found.is_some() {
            return found;
        }
        at = one.prev_sibling_or_token();
    }
    None
}

fn token_span(token: &SyntaxToken) -> ByteSpan {
    let at = token.text_range();
    ByteSpan::new(at.start().into(), at.end().into())
}

/// What a literal is called by in the name of a column: of `real(5)` what the parentheses hold.
/// A `decimal` has no such name, as measured.
// unproved(pending #5243)
fn key_of(token: &SyntaxToken) -> String {
    if token.kind() != SyntaxKind::TYPED_LITERAL {
        return written(token);
    }
    let Some((name, rest)) = token.text().split_once('(') else {
        return written(token);
    };
    if name.trim() == "decimal" {
        return String::new();
    }
    rest.trim_end_matches(')').trim().to_owned()
}

/// The name a token writes, as a module has a column of it: `['my col']` is `my col`, and a `$`
/// that it begins with is written twice (`['$x']` is `$$x`), since a name with one is the
/// module's own (#6120).
pub(super) fn name_of(token: &SyntaxToken) -> String {
    stored(&written(token))
}

/// The same as the query has it: of a table, a function, a key or an `as`, which are no columns.
// unproved(pending #5243)
fn written(token: &SyntaxToken) -> String {
    let text = token.text();
    let inner = text
        .strip_prefix('[')
        .and_then(|t| t.strip_suffix(']'))
        .map_or(text, str::trim);
    if inner.starts_with(['"', '\'', '@']) {
        opentide_kql::string_token_value(inner)
    } else {
        inner.to_owned()
    }
}

/// An expression without the parentheses around it.
pub(super) fn bare(of: &ast::Expr) -> ast::Expr {
    let mut of = of.clone();
    while let ast::Expr::ParenExpr(paren) = &of {
        match paren.expr() {
            Some(inner) => of = inner,
            None => break,
        }
    }
    of
}

fn is_name(token: &SyntaxToken) -> bool {
    matches!(token.kind(), SyntaxKind::IDENT | SyntaxKind::QUOTED_IDENT)
}

fn tokens(of: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    of.descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
}

/// Whether the order of a pipeline's rows says which is its first: no stage after the last
/// sort, and where none sorts no stage at all, gives rows that are in no order.
fn first_by_order(of: &ast::TabularExpression) -> bool {
    let stages: Vec<TabularOperator> = of.tabular_operators().collect();
    let last = stages.iter().rev().find(|stage| {
        matches!(
            stage,
            TabularOperator::SortOperator(_)
                | TabularOperator::TopOperator(_)
                | TabularOperator::CountOperator(_)
                | TabularOperator::DistinctOperator(_)
                | TabularOperator::SummarizeOperator(_)
        )
    });
    last.is_none_or(|stage| {
        matches!(
            stage,
            TabularOperator::SortOperator(_) | TabularOperator::TopOperator(_)
        )
    })
}

/// The keys and the count of a `take` or a `limit` right after a `sort`: as `top`, for "`top 5
/// by name` is equivalent to the expression `sort by name | take 5`".
fn first_by(
    sort: &TabularOperator,
    next: &TabularOperator,
) -> Option<(Vec<ast::SortItem>, ast::Expr)> {
    let TabularOperator::SortOperator(sort) = sort else {
        return None;
    };
    let count = match next {
        TabularOperator::TakeOperator(of) => of.count(),
        TabularOperator::LimitOperator(of) => of.count(),
        _ => None,
    }?;
    let keys: Vec<ast::SortItem> = sort.sort_items().collect();
    let reads = !keys.is_empty() && keys.iter().all(|key| key.expr().is_some());
    (reads && matches!(count, ast::Expr::Literal(_))).then_some((keys, count))
}

/// The `take` that one `sort` is read with, and the `sort` that a `take` is.
pub(super) fn other_half(stage: &SyntaxNode) -> Option<SyntaxNode> {
    let other = match stage.kind() {
        SyntaxKind::SORT_OPERATOR => stage.next_sibling()?,
        _ => stage.prev_sibling()?,
    };
    let (first, last) = if other.index() > stage.index() {
        (stage, &other)
    } else {
        (&other, stage)
    };
    let (sort, take) = (
        TabularOperator::cast(first.clone())?,
        TabularOperator::cast(last.clone())?,
    );
    first_by(&sort, &take).map(|_| other)
}

/// Whether this is the word of such a `take`, which asks for no order but its own.
fn ends_a_sort(word: &SyntaxToken) -> bool {
    word.parent()
        .is_some_and(|stage| other_half(&stage).is_some())
}

/// Every name a query writes, and the words of it that read the order of the rows: `toscalar`
/// is one where it takes the first of rows that may be in an order (#6164).
fn names(of: &SyntaxNode) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut values = of.descendants().filter_map(ast::ToscalarExpr::cast);
    if values.any(|value| value.body().is_some_and(|body| first_by_order(&body))) {
        names.insert("toscalar".to_owned());
    }
    for token in tokens(of) {
        if matches!(token.text(), "take" | "limit" | "scan") && !ends_a_sort(&token) {
            names.insert(token.text().to_owned());
        }
        if is_name(&token) {
            names.insert(name_of(&token));
        }
    }
    names
}

/// The names that an `mv-expand` or an `mv-apply` gives to a list or to the number of its
/// elements, and that the query writes neither before that stage nor in what its lists read.
fn made_by_lists(of: &SyntaxNode) -> BTreeSet<String> {
    let (mut seen, mut made) = (BTreeSet::new(), BTreeSet::new());
    for stage in of.descendants() {
        let (options, items): (Vec<_>, Vec<_>) =
            if let Some(of) = ast::MvExpandOperator::cast(stage.clone()) {
                (of.mv_options().collect(), of.mv_expand_items().collect())
            } else if let Some(of) = ast::MvApplyOperator::cast(stage.clone()) {
                (of.mv_options().collect(), of.mv_expand_items().collect())
            } else {
                continue;
            };
        let index = options
            .iter()
            .filter(|one| one.name().is_some_and(|t| t.text() == "with_itemindex"))
            .filter_map(mv_value);
        let mut gives: BTreeSet<String> = index.collect();
        let mut reads = BTreeSet::new();
        for item in items.iter().filter_map(ast::MvExpandItem::column_item) {
            let value = match &item {
                ast::ColumnItem::Assignment(one) => {
                    gives.extend(one.name().iter().flat_map(|name| names(name.syntax())));
                    one.value()
                }
                ast::ColumnItem::TupleAssignment(one) => one.value(),
                ast::ColumnItem::Expr(of) => Some(of.clone()),
            };
            reads.extend(value.iter().flat_map(|value| names(value.syntax())));
        }
        for name in gives {
            if !seen.insert(name.clone()) {
                continue;
            }
            let start = stage.text_range().start();
            let before = || tokens(of).take_while(|token| token.text_range().start() < start);
            if !reads.contains(&name)
                && !before().any(|token| is_name(&token) && name_of(&token) == name)
            {
                made.insert(name);
            }
        }
    }
    made
}

/// Whether a stage writes a name of nothing, `['']`. No column of a module has
/// one, and Kusto refuses nearly all of them.
fn nameless(node: &SyntaxNode) -> bool {
    tokens(node).any(|t| t.kind() == SyntaxKind::QUOTED_IDENT && name_of(&t).is_empty())
}

/// The names that what a function gives reads: those of its body, and of each of
/// its `let`s that is one of them. A `let` that nothing reads reads nothing.
#[derive(Default)]
struct Read {
    /// Every name, for the `let`s: a function among them is called.
    all: BTreeSet<String>,
    /// Those that are not called: a call by a parameter's name is of a function,
    /// and a parameter is none.
    values: BTreeSet<String>,
}

impl Read {
    fn by(function: &ast::FunctionDefinition) -> Self {
        let mut read = Self::default();
        if let Some(body) = function.body() {
            read.add(body.syntax());
        }
        let lets: Vec<ast::LetStatement> = function.let_statements().collect();
        // A `let` reads those before it only.
        for one in lets.iter().rev() {
            let name = one.name().map(|token| name_of(&token));
            if let (Some(name), Some(value)) = (name, one.value())
                && read.all.contains(&name)
            {
                read.add(value.syntax());
            }
        }
        read
    }

    fn add(&mut self, of: &SyntaxNode) {
        let mut tokens = tokens(of)
            .filter(|token| !token.text().trim().is_empty())
            .peekable();
        while let Some(token) = tokens.next() {
            let name = name_of(&token);
            let called = (tokens.peek()).is_some_and(|t| t.kind() == SyntaxKind::L_PAREN);
            if !called {
                self.values.insert(name.clone());
            }
            self.all.insert(name);
        }
    }
}

/// The value of an option, as text.
pub(super) fn option(
    options: impl Iterator<Item = ast::OperatorOption>,
    name: &str,
) -> Option<String> {
    let mut options = options.filter(|o| o.name().is_some_and(|t| t.text() == name));
    let value = options.next()?.value()?;
    let value = value.value()?;
    Some(name_of(&value))
}

fn mv_value(of: &ast::MvOption) -> Option<String> {
    of.value().and_then(|v| v.value()).map(|t| name_of(&t))
}

/// The type that `typeof(…)` names, in any letter case.
fn asked_type(of: &ast::Type) -> Type {
    of.name().map_or(Type::Unknown, |t| Type::asked(t.text()))
}

/// The type a declaration writes.
fn type_of(of: Option<&ast::Type>) -> Type {
    of.and_then(ast::Type::name)
        .map_or(Type::Unknown, |t| Type::named(t.text()))
}

fn declared(of: impl Iterator<Item = ast::DatatableColumn>) -> Vec<(String, Type)> {
    of.filter_map(|c| Some((name_of(&c.name()?), type_of(c.r#type().as_ref()))))
        .collect()
}

/// Whether one of the items is a function that makes several columns
/// (`series_stats(a)`), which nothing here lowers. In parentheses, and under
/// no name, it is one column.
fn several_columns(items: &[tree::Item]) -> bool {
    items.iter().any(|item| {
        !matches!(&item.gives, Gives::Unnamed(of) if of.is_in_parentheses())
            && item
                .call()
                .is_some_and(|(call, _)| opentide_kql::schema::returns_several_columns(&call.name))
    })
}

fn unread(name: &str) -> Says {
    Says::Unread(name.to_owned())
}

fn no_table(name: &str) -> Primary {
    Primary::Unread(name.to_owned())
}

fn unlowered(name: &str, keeps: Keeps) -> Does {
    Does::Unread(name.to_owned(), keeps)
}

fn sign(token: &SyntaxToken) -> Sign {
    match token.text() {
        "+" => Sign::Plus,
        "-" => Sign::Minus,
        "*" => Sign::Times,
        "/" => Sign::Over,
        _ => Sign::Modulo,
    }
}

// unproved(pending #5243)
fn literal_of(of: &ast::Literal) -> tree::Literal {
    tree::Literal {
        value: literal::constant(of),
        key: of.value().map(|t| key_of(&t)).unwrap_or_default(),
        strings: literal::strings(of),
    }
}

fn dynamic(of: &ast::DynamicLiteral) -> Says {
    let Some(value) = literal::dynamic(of) else {
        return unread("dynamic");
    };
    Says::Dynamic(match value.kind {
        opentide_mir::Kind::Null => Constant::Missing,
        opentide_mir::Kind::Real(bits) => Constant::Real(f64::from_bits(bits)),
        _ => Constant::Json(value),
    })
}

/// One reading of a query.
struct Reader<'q> {
    source: &'q str,
    catalog: &'q Catalog,
    /// The names in reach. Before `lets`, to be dropped before it.
    reach: Reach,
    /// The numbers that stand for tables.
    tables: BTreeSet<usize>,
    numbers: usize,
    /// Those that an `as` gave.
    named: BTreeSet<usize>,
    /// What [`listed_lets`] says of each `let`.
    listed: LetLists,
    /// What the tables read so far make rows of in each `let` that they read, also those in a
    /// value, as in a `toscalar`.
    read: LetLists,
    /// The columns that lose a list of one in each `let`.
    lost: LostLets<'q>,
    lets: tree::Lets,
}

impl Reader<'_> {
    fn file(
        mut self,
        file: &ast::SourceFile,
        last: &ast::Query,
    ) -> Result<(tree::Query, LetLists), Refused> {
        let (mut own, mut parameters, mut before) = (Vec::new(), Vec::new(), Vec::new());
        for part in file.syntax().children() {
            if let Some(of) = ast::LetStatement::cast(part.clone()) {
                own.extend(self.let_statement(&of));
            } else if let Some(of) = ast::QueryParametersStatement::cast(part.clone()) {
                self.query_parameters(&of, &mut parameters);
            } else if let Some(query) = ast::Query::cast(part)
                && query != *last
            {
                before.push(span(query.syntax()));
            }
        }
        let body = self.tabular(&last.body().ok_or(Refused::Empty)?);
        let query = tree::Query {
            body,
            own,
            parameters,
            names: names(file.syntax()),
            made: made_by_lists(file.syntax()),
            before,
            lets: self.lets,
        };
        Ok((query, self.read))
    }

    fn text(&self, node: &SyntaxNode) -> &str {
        let at = span(node);
        self.source.get(at.start..at.end).unwrap_or_default()
    }

    fn name(&self, token: &SyntaxToken, at: ByteSpan) -> tree::Name {
        let name = name_of(token);
        let stands = self.reach.find(&name).clone();
        tree::Name {
            text: name,
            at,
            stands,
        }
    }

    /// The name of a table: one of the workspace has the name that the query writes.
    // unproved(pending #5243)
    fn table_name(&self, token: &SyntaxToken, at: ByteSpan) -> tree::Name {
        let mut name = self.name(token, at);
        if matches!(name.stands, Stands::Nothing) {
            name.text = written(token);
        }
        name
    }

    /// A name where a value stands, which is never the rows that an `as` names:
    /// it is what the name was before.
    fn value_name(&self, token: &SyntaxToken, at: ByteSpan) -> tree::Name {
        let name = name_of(token);
        let rows = |stands: &Stands| match stands {
            Stands::Given(number) => self.named.contains(number),
            _ => false,
        };
        let stands = self.reach.find_but(&name, rows).clone();
        tree::Name {
            text: name,
            at,
            stands,
        }
    }

    /// An expression where a table may stand too: a name alone is the rows that
    /// an `as` gave it.
    fn expr_or_rows(&mut self, of: &ast::Expr) -> tree::Expr {
        let inner = bare(of);
        let ast::Expr::NameRef(name) = &inner else {
            return self.expr(of);
        };
        let Some(token) = name.name() else {
            return self.expr(of);
        };
        let at = span(inner.syntax());
        tree::Expr {
            at,
            outer: span(of.syntax()),
            says: Says::Name(self.name(&token, at)),
        }
    }

    fn number(&mut self) -> usize {
        self.numbers += 1;
        self.numbers
    }

    fn define(&mut self, name: String, at: ByteSpan, of: Of) -> Rc<tree::Let> {
        let one = Rc::new(tree::Let { name, at, of });
        self.lets.0.push(Rc::clone(&one));
        self.reach.give(&one.name, Stands::Let(Rc::clone(&one)));
        one
    }

    // unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
    fn let_statement(&mut self, of: &ast::LetStatement) -> Option<Rc<tree::Let>> {
        let (name, value) = (of.name()?, of.value()?);
        let outer = self.reach.clone();
        let mut is = match value {
            LetValue::Expr(value) => Of::Value(self.expr(&value)),
            // The grammar reads `ago(1d)` as a table: a call may give one.
            LetValue::TabularExpression(value) => match self.alone(&value) {
                Some(call) => Of::Value(call),
                None => Of::Table(self.tabular(&value)),
            },
            LetValue::FunctionDefinition(value) => Of::Function(self.function(&value)),
        };
        // What an `as` names is known to the end of its statement.
        self.reach = outer;
        let at = span(of.syntax());
        if let Some(wanted) = self.listed.get(&at.start) {
            match &mut is {
                Of::Table(table) => list_for(table, wanted),
                Of::Function(function) => {
                    if let Body::Table(table) = &mut function.body {
                        list_for(table, wanted);
                    }
                }
                _ => {}
            }
        }
        Some(self.define(name_of(&name), at, is))
    }

    /// The call, or the name of a value, that the table of a `let` or of a function
    /// is only by the grammar. A value in brackets parses as a value: no `let` is read as a
    /// table of one.
    fn alone(&mut self, of: &ast::TabularExpression) -> Option<tree::Expr> {
        if of.tabular_operators().next().is_some() {
            return None;
        }
        match of.tabular_source()?.tabular_primary()? {
            TabularPrimary::FunctionCall(call) => {
                let name = name_of(&call.name()?);
                if self.kinds(|kinds| kinds.may_be_table(&name, self.reach.find(&name))) {
                    return None;
                }
                Some(self.expr(&ast::Expr::from(call)))
            }
            TabularPrimary::TableRef(of) => {
                let at = span(of.syntax());
                let name = self.name(&of.table()?, at);
                if self.names_table(&name) {
                    return None;
                }
                let says = Says::Name(name);
                Some(tree::Expr {
                    at,
                    outer: at,
                    says,
                })
            }
            TabularPrimary::ParenTabular(of) => self.alone(&of.tabular_expression()?),
            _ => None,
        }
    }

    /// Whether a name alone is of a table: one that the query does not define
    /// is, and so is what it defines as one.
    fn names_table(&self, name: &tree::Name) -> bool {
        matches!(name.stands, Stands::Nothing)
            || self.kinds(|kinds| kinds.is_table(&name.text, &name.stands))
    }

    /// What `ask` makes of the answers to whether a name or a call is of a table.
    fn kinds<R>(&self, ask: impl FnOnce(Kinds<'_>) -> R) -> R {
        ask(Kinds {
            catalog: self.catalog,
            is_table_given: &|number| self.tables.contains(&number),
        })
    }

    /// `declare query_parameters`. A rule gives none, so each is its default.
    fn query_parameters(&mut self, of: &ast::QueryParametersStatement, names: &mut Vec<String>) {
        for parameter in of.parameters() {
            let Some(name) = parameter.name().map(|t| name_of(&t)) else {
                continue;
            };
            let is = match parameter.default() {
                Some(value) => Of::Value(self.expr(&value)),
                None => Of::Unset(parameter.r#type().map_or(Type::Unknown, |ty| {
                    Type::named(ty.syntax().text().to_string().trim())
                })),
            };
            self.define(name.clone(), span(parameter.syntax()), is);
            names.push(name);
        }
    }

    fn function(&mut self, of: &ast::FunctionDefinition) -> tree::Function {
        let outer = self.reach.clone();
        // Before any of them is in reach: a default is a literal.
        let read = Read::by(of);
        let takes: Vec<tree::Parameter> =
            of.parameters().map(|p| self.parameter(&p, &read)).collect();
        for parameter in &takes {
            self.reach
                .give(&parameter.name, Stands::Given(parameter.number));
        }
        let lets = of
            .let_statements()
            .filter_map(|one| self.let_statement(&one))
            .collect();
        let body = match of.body() {
            Some(LetValue::Expr(body)) => Body::Value(self.expr(&body)),
            Some(LetValue::TabularExpression(body)) => match self.alone(&body) {
                Some(value) => Body::Value(value),
                None => Body::Table(self.tabular(&body)),
            },
            Some(LetValue::FunctionDefinition(_)) | None => Body::Nothing,
        };
        self.reach = outer;
        let is_view = of.view().is_some();
        tree::Function {
            takes,
            lets,
            body,
            is_view,
        }
    }

    fn parameter(&mut self, of: &ast::Parameter, read: &Read) -> tree::Parameter {
        let name = of.name().map(|t| name_of(&t)).unwrap_or_default();
        let ty = of.r#type();
        let number = self.number();
        let is_table = ty.as_ref().is_some_and(|t| t.table_type().is_some());
        if is_table {
            self.tables.insert(number);
        }
        tree::Parameter {
            is_read: read.values.contains(&name),
            name,
            number,
            ty: ty.and_then(|t| t.name()).map(|t| Type::named(t.text())),
            is_table,
            default: of.default().map(|value| self.expr(&value)),
        }
    }

    fn expr(&mut self, of: &ast::Expr) -> tree::Expr {
        let inner = bare(of);
        let outer = span(of.syntax());
        let at = span(inner.syntax());
        let says = self.says(&inner);
        tree::Expr { at, outer, says }
    }

    fn exprs(&mut self, of: impl Iterator<Item = ast::Expr>) -> Vec<tree::Expr> {
        of.map(|one| self.expr(&one)).collect()
    }

    fn boxed(&mut self, of: &ast::Expr) -> Box<tree::Expr> {
        Box::new(self.expr(of))
    }

    /// What an expression without parentheses says.
    fn says(&mut self, of: &ast::Expr) -> Says {
        match outline::connective(of) {
            Some((Connective::All, parts)) => Says::All(self.exprs(parts.into_iter())),
            Some((Connective::Any, parts)) => Says::Any(self.exprs(parts.into_iter())),
            connective => self.single(of, connective.is_some()),
        }
    }

    /// The same for one that joins nothing; `negates` for `not(…)`.
    fn single(&mut self, of: &ast::Expr, negates: bool) -> Says {
        use ast::Expr as E;
        match of {
            E::ComparisonExpr(of) => self.comparison(of),
            E::InExpr(of) => self.membership(of),
            E::BetweenExpr(of) => self.between(of),
            E::AdditiveExpr(of) => self.chain(of.exprs(), &of.op()),
            E::MultiplicativeExpr(of) => self.chain(of.exprs(), &of.op()),
            E::UnaryExpr(of) => self.unary(of),
            E::MemberExpr(of) => self.member(of),
            E::IndexExpr(of) => self.index(of),
            E::FunctionCall(of) => match self.call(of) {
                Some(call) if negates => Says::Not(call),
                Some(call) => Says::Call(call),
                None => unread("a call"),
            },
            E::MemberCallExpr(_) => unread("a call of a member"),
            E::ToscalarExpr(of) => match of.body() {
                Some(body) => Says::Scalar(Box::new(self.tabular(&body))),
                None => unread("toscalar"),
            },
            E::NameRef(of) => match of.name() {
                Some(name) => Says::Name(self.value_name(&name, span(of.syntax()))),
                None => unread("a name"),
            },
            E::Literal(of) => Says::Literal(literal_of(of)),
            E::DynamicLiteral(of) => dynamic(of),
            E::StarExpr(_) => Says::Star,
            // Parentheses with nothing in them: the others are gone.
            E::ParenExpr(_) => unread("()"),
            E::OrExpr(_) | E::AndExpr(_) => unread("a connective"),
        }
    }

    fn comparison(&mut self, of: &ast::ComparisonExpr) -> Says {
        let (Some(lhs), Some(rhs)) = (of.lhs(), of.rhs()) else {
            return unread("a comparison");
        };
        let written = if of.matches_token().is_some() {
            "matches regex".to_owned()
        } else {
            of.op().map(|t| t.text().to_owned()).unwrap_or_default()
        };
        Says::Compare(written, self.boxed(&lhs), self.boxed(&rhs))
    }

    fn membership(&mut self, of: &ast::InExpr) -> Says {
        let (Some(lhs), Some(set)) = (of.lhs(), of.set()) else {
            return unread("in");
        };
        let written = of.op().map(|t| t.text().to_owned()).unwrap_or_default();
        let lhs = self.boxed(&lhs);
        let set = match set.tabular_expression() {
            Some(table) => tree::Set::Table(Box::new(self.tabular(&table))),
            None => tree::Set::Listed(set.exprs().map(|one| self.expr_or_rows(&one)).collect()),
        };
        Says::Among(written, lhs, set)
    }

    fn between(&mut self, of: &ast::BetweenExpr) -> Says {
        let written = of.op().map(|t| t.text().to_owned()).unwrap_or_default();
        let range = of.range();
        let ends = range.and_then(|range| Some((range.from()?, range.to()?)));
        let (Some(lhs), Some((from, to))) = (of.lhs(), ends) else {
            return unread("between");
        };
        let lhs = self.boxed(&lhs);
        Says::Between(written, lhs, self.boxed(&from), self.boxed(&to))
    }

    fn chain(&mut self, parts: impl Iterator<Item = ast::Expr>, signs: &[SyntaxToken]) -> Says {
        let mut all = self.exprs(parts).into_iter();
        let Some(first) = all.next() else {
            return unread("+");
        };
        let rest = signs.iter().map(sign).zip(all).collect();
        Says::Chain(Box::new(first), rest)
    }

    fn unary(&mut self, of: &ast::UnaryExpr) -> Says {
        let Some(operand) = of.operand() else {
            return unread("-");
        };
        let operand = self.boxed(&operand);
        if of.op().is_some_and(|t| t.text() == "+") {
            Says::Plus(operand)
        } else {
            Says::Minus(operand)
        }
    }

    fn member(&mut self, of: &ast::MemberExpr) -> Says {
        let (Some(object), Some(member)) = (of.object(), of.member()) else {
            return unread(".");
        };
        // `$left.a` is of a join's `on`: anywhere else nothing has a side.
        if let ast::Expr::NameRef(side) = &object
            && let Some(side) = side.name()
            && matches!(side.text(), "$left" | "$right")
        {
            return Says::Side(side.text() == "$left", name_of(&member));
        }
        // A member is a key of a value, no column.
        Says::Member(self.boxed(&object), written(&member))
    }

    fn index(&mut self, of: &ast::IndexExpr) -> Says {
        let (Some(object), Some(index)) = (of.object(), of.index()) else {
            return unread("[]");
        };
        let object = self.boxed(&object);
        Says::Index(object, self.boxed(&index))
    }

    /// A call; none for one without a name.
    fn call(&mut self, of: &ast::FunctionCall) -> Option<tree::Call> {
        let token = of.name()?;
        let stands = self.reach.find(&name_of(&token)).clone();
        let name = written(&token);
        // Nobody knows what a function of the workspace takes.
        let of_table = match stands.function() {
            Some((_, of)) => of.takes.iter().any(|one| one.is_table),
            None => self.catalog.function(&name).is_none(),
        };
        let args: Vec<_> = of
            .arguments()
            .map(|a| self.argument(&a, of_table))
            .collect();
        if of_table && stands.function().is_some() {
            read_by_function(&args, &mut self.lost, &mut self.read);
        }
        let reach = if name == "table" {
            self.reach.clone()
        } else {
            Reach::default()
        };
        let mut call = tree::Call {
            at: span(of.syntax()),
            name,
            stands,
            args,
            reach,
        };
        put_together(&mut call);
        Some(call)
    }

    /// An argument, of a function that may take a table or takes none.
    fn argument(&mut self, of: &ast::Argument, of_table: bool) -> tree::Argument {
        match of {
            ast::Argument::Expr(value) if of_table => tree::Argument::Of(self.expr_or_rows(value)),
            ast::Argument::Expr(value) => tree::Argument::Of(self.expr(value)),
            ast::Argument::NamedArgument(one) => {
                let name = one.name().map(|t| name_of(&t)).unwrap_or_default();
                let value = one.value().map(|value| {
                    if of_table {
                        self.expr_or_rows(&value)
                    } else {
                        self.expr(&value)
                    }
                });
                tree::Argument::Named(name, value, span(one.syntax()))
            }
            ast::Argument::StarArg(one) => tree::Argument::Star(span(one.syntax())),
            other => tree::Argument::Other(span(other.syntax())),
        }
    }

    fn tabular(&mut self, of: &ast::TabularExpression) -> tree::Tabular {
        let at = span(of.syntax());
        let mut source = match of.tabular_source() {
            Some(source) => self.source(&source),
            None => tree::Source {
                at,
                is: no_table("a table"),
            },
        };
        let mut stages = self.stages(of.tabular_operators());
        keep_asked(&source, &mut stages, &mut self.lost);
        mark_copied(&mut source, &mut stages);
        let called = called_by(&source, &mut stages);
        let table = tree::Tabular {
            at,
            source: Box::new(source),
            stages,
            called,
        };
        read_by_table(&table, BTreeSet::new(), &mut self.read);
        table
    }

    fn source(&mut self, of: &ast::TabularSource) -> tree::Source {
        let is = match of.tabular_primary() {
            Some(primary) => self.primary(&primary),
            None => no_table("a table"),
        };
        tree::Source {
            at: span(of.syntax()),
            is,
        }
    }

    fn primary(&mut self, of: &TabularPrimary) -> Primary {
        use TabularPrimary as P;
        match of {
            P::TableRef(of) => match of.table() {
                Some(name) => Primary::Named(self.table_name(&name, span(of.syntax()))),
                None => no_table("a table"),
            },
            P::QualifiedTable(of) => self.qualified(of),
            P::ParenTabular(of) => self.parenthesised(of),
            P::PrintOperator(of) if nameless(of.syntax()) => no_table("print"),
            P::PrintOperator(of) => {
                let items = self.items(of.column_items());
                if several_columns(&items) {
                    Primary::PrintsSeveral
                } else {
                    Primary::Print(items)
                }
            }
            P::UnionOperator(of) => Primary::Union(self.union(of)),
            P::DatatableExpression(of) => {
                Primary::Written(declared(of.datatable_columns()), self.exprs(of.exprs()))
            }
            P::ExternaldataExpression(of) => {
                Primary::External(declared(of.datatable_columns()), self.exprs(of.exprs()))
            }
            P::RangeOperator(of) => self.range(of),
            P::FunctionCall(of) => Primary::Call(self.boxed(&of.clone().into())),
            P::MaterializeExpression(of) => match of.body() {
                Some(body) => Primary::Once(self.tabular(&body)),
                None => no_table("materialize"),
            },
            P::SearchSource(of) => Primary::Search(self.search(of)),
            P::ScalarSource(of) => match of.expr() {
                Some(value) => Primary::Value(self.expr(&value)),
                None => no_table("a value"),
            },
        }
    }

    fn parenthesised(&mut self, of: &ast::ParenTabular) -> Primary {
        match of.tabular_expression() {
            Some(inner) => Primary::Of(self.tabular(&inner)),
            None => no_table("()"),
        }
    }

    fn range(&mut self, of: &ast::RangeOperator) -> Primary {
        let name = of.column().map(|t| name_of(&t)).unwrap_or_default();
        let (Some(from), Some(to), Some(step)) = (of.from(), of.to(), of.step()) else {
            return no_table("range");
        };
        let from = self.boxed(&from);
        let to = self.boxed(&to);
        Primary::Points(name, from, to, self.boxed(&step))
    }

    /// `workspace("w").T`: a table of another place, by the whole name.
    fn qualified(&mut self, of: &ast::QualifiedTable) -> Primary {
        let mut parts = of.syntax().descendants().filter_map(ast::Expr::cast);
        if parts.any(|part| outline::connective(&part).is_some()) {
            // A place that a condition names is no name.
            return no_table("a table");
        }
        let name = self.text(of.syntax()).to_owned();
        if let Some(last) = of.table_ref().and_then(|t| t.table()) {
            return Primary::Elsewhere(name, written(&last));
        }
        if let Some(pattern) = of.table_pattern() {
            let last = self.text(pattern.syntax()).to_owned();
            return Primary::Elsewhere(name, last);
        }
        let mut calls: Vec<ast::FunctionCall> = of.function_calls().collect();
        match (calls.pop(), calls.is_empty()) {
            (Some(call), true) => Primary::Qualified(self.boxed(&call.into())),
            // `workspace("w").f(…)` is a function of that place, and not the one
            // of this name here.
            (Some(call), false) => {
                let name = call.name().map_or_else(String::new, |t| written(&t));
                no_table(if name.is_empty() { "a call" } else { &name })
            }
            (None, _) => no_table("a table"),
        }
    }

    fn union(&mut self, of: &ast::UnionOperator) -> tree::Union {
        let tag = option(of.operator_options(), "withsource")
            .or_else(|| option(of.operator_options(), "with_source"));
        let inner = option(of.operator_options(), "kind").as_deref() == Some("inner");
        let legs = of.union_legs().map(|leg| self.leg(&leg)).collect();
        tree::Union { inner, tag, legs }
    }

    fn leg(&mut self, of: &UnionLeg) -> tree::Leg {
        let at = span(of.syntax());
        let (is, called) = match of {
            UnionLeg::TableRef(of) => match of.table() {
                Some(name) => {
                    let name = self.table_name(&name, at);
                    let own = matches!(name.stands, Stands::Nothing);
                    let called = own.then(|| name.text.clone());
                    (Primary::Named(name), called)
                }
                None => (no_table("a table"), None),
            },
            UnionLeg::TablePattern(of) => {
                let name = self.text(of.syntax()).to_owned();
                (Primary::Elsewhere(name.clone(), name.clone()), Some(name))
            }
            UnionLeg::QualifiedTable(of) => {
                let name = self.text(of.syntax()).to_owned();
                (self.qualified(of), Some(name))
            }
            UnionLeg::FunctionCall(of) => (Primary::Call(self.boxed(&of.clone().into())), None),
            UnionLeg::ParenTabular(of) => (self.parenthesised(of), None),
        };
        tree::Leg {
            of: tree::Source { at, is },
            called,
        }
    }

    /// `search` and `find` at the beginning of a pipeline. The tables written by
    /// name come first, then the patterns, then those of other places.
    fn search(&mut self, of: &ast::SearchSource) -> tree::Search {
        let mut tables = Vec::new();
        for token in of.table() {
            let name = self.table_name(&token, token_span(&token));
            tables.push((name.text.clone(), name));
        }
        for pattern in of.table_patterns() {
            let written = self.text(pattern.syntax()).to_owned();
            tables.push(self.searched_table(written.clone(), written, pattern.syntax()));
        }
        for table in of.qualified_tables() {
            let whole = self.text(table.syntax()).to_owned();
            let last = table
                .table_ref()
                .and_then(|t| t.table())
                .map_or_else(|| whole.clone(), |t| written(&t));
            tables.push(self.searched_table(whole, last, table.syntax()));
        }
        // `find` says which table a row is of in a column, `search` in `$table`.
        let finds =
            of.find_project().is_some() || self.text(of.syntax()).trim_start().starts_with("find");
        let exact = option(of.operator_options(), "kind").as_deref() == Some("case_sensitive");
        let asks = of.predicate().map(|p| self.expr(&p));
        let gives = of.find_project().map(|project| {
            project
                .find_columns()
                .filter_map(|c| Some((name_of(&c.name()?), type_of(c.r#type().as_ref()))))
                .collect()
        });
        tree::Search {
            finds,
            tables,
            exact,
            tag: option(of.operator_options(), "withsource"),
            asks,
            gives,
        }
    }

    fn searched_table(
        &self,
        written: String,
        name: String,
        node: &SyntaxNode,
    ) -> (String, tree::Name) {
        let stands = self.reach.find(&stored(&name)).clone();
        let at = span(node);
        (
            written,
            tree::Name {
                text: name,
                at,
                stands,
            },
        )
    }

    fn items(&mut self, of: impl Iterator<Item = ast::ColumnItem>) -> Vec<tree::Item> {
        of.map(|one| self.item(&one)).collect()
    }

    fn item(&mut self, of: &ast::ColumnItem) -> tree::Item {
        let gives = match of {
            ast::ColumnItem::Assignment(of) => {
                let name = of.name().and_then(|n| n.name());
                let name = name.map(|t| name_of(&t)).unwrap_or_default();
                Gives::Named(name, of.value().map(|value| self.expr(&value)))
            }
            ast::ColumnItem::Expr(of) => Gives::Unnamed(self.expr(of)),
            ast::ColumnItem::TupleAssignment(of) => {
                let names = of
                    .name_tuple()
                    .into_iter()
                    .flat_map(|t| t.name_refs())
                    .filter_map(|n| Some(name_of(&n.name()?)))
                    .collect();
                Gives::Several(names, of.value().map(|value| self.expr(&value)))
            }
        };
        tree::Item {
            at: span(of.syntax()),
            gives,
        }
    }

    /// The stages of a pipeline. Each sees what an `as` names that is written
    /// before it in the statement, also in another pipeline.
    fn stages(&mut self, of: impl Iterator<Item = TabularOperator>) -> Vec<tree::Stage> {
        let mut of = of.peekable();
        let mut stages = Vec::new();
        while let Some(stage) = of.next() {
            let at = span(stage.syntax());
            let first = of.peek().and_then(|next| first_by(&stage, next));
            stages.push(
                if let (Some((keys, count)), Some(last)) = (first, of.peek()) {
                    let at = ByteSpan::new(at.start, span(last.syntax()).end);
                    of.next();
                    let count = self.expr(&count);
                    tree::Stage {
                        at,
                        is: Does::Top(Some(count), keys.iter().map(|key| self.sort(key)).collect()),
                    }
                } else {
                    let is = self.does(&stage);
                    tree::Stage { at, is }
                },
            );
        }
        stages
    }

    fn does(&mut self, of: &TabularOperator) -> Does {
        use TabularOperator as O;
        let node = of.syntax();
        if let O::AsOperator(of) = of {
            return self.named_as(of);
        }
        if nameless(node) {
            let called = node.first_token().map(|t| t.text().to_owned());
            return unlowered(&called.unwrap_or_default(), Keeps::Any);
        }
        match of {
            O::WhereOperator(of) => Does::Where(of.predicate().map(|p| self.expr(&p))),
            O::FilterOperator(of) => Does::Where(of.predicate().map(|p| self.expr(&p))),
            O::ExtendOperator(of) => {
                self.listed("extend", Keeps::Each, of.column_items(), Does::Extend)
            }
            O::SerializeOperator(of) => {
                self.listed("serialize", Keeps::Each, of.column_items(), |items| {
                    if items.is_empty() {
                        Does::Serialize
                    } else {
                        Does::Extend(items)
                    }
                })
            }
            O::ProjectOperator(of) => {
                self.listed("project", Keeps::Any, of.column_items(), Does::Project)
            }
            O::DistinctOperator(of) => {
                let all = of.star_args().next().is_some();
                self.listed("distinct", Keeps::Any, of.column_items(), |items| {
                    Does::Distinct(all, items)
                })
            }
            O::SummarizeOperator(of) => self.summarize(of),
            O::ProjectAwayOperator(of) => self.fewer(of.column_refs(), false),
            O::ProjectKeepOperator(of) => self.fewer(of.column_refs(), true),
            O::ProjectReorderOperator(of) => self.reorder(of),
            O::ProjectRenameOperator(of) => Self::rename(of),
            O::CountOperator(of) => Does::Count(
                of.name()
                    .map_or_else(|| "Count".to_owned(), |t| t.text().to_owned()),
            ),
            O::TakeOperator(of) => self.take("take", of.count()),
            O::LimitOperator(of) => self.take("limit", of.count()),
            O::TopOperator(of) => {
                let count = of.count().map(|n| self.expr(&n));
                Does::Top(
                    count,
                    of.sort_item().iter().map(|item| self.sort(item)).collect(),
                )
            }
            O::SortOperator(of) => {
                Does::Sort(of.sort_items().map(|item| self.sort(&item)).collect())
            }
            O::SampleDistinctOperator(of) => {
                let count = of.count().map(|n| self.expr(&n));
                Does::SampleDistinct(count, of.column().map(|c| self.expr(&c)))
            }
            O::RenderOperator(_) => Does::Render,
            O::UnionOperator(of) => Does::Union(self.union(of)),
            O::JoinOperator(of) => self.join(of),
            O::LookupOperator(of) => self.lookup(of),
            O::MvExpandOperator(of) => Does::Expand(self.mv_expand(of)),
            O::MvApplyOperator(of) => self.mv_apply(of),
            O::ParseOperator(of) => {
                let parts = of.parse_parts();
                self.parse(of.operator_options(), of.column(), parts, false)
            }
            O::ParseWhereOperator(of) => {
                let parts = of.parse_parts();
                self.parse(of.operator_options(), of.column(), parts, true)
            }
            O::ParseKvOperator(of) => Does::ParseKv(declared(of.datatable_columns())),
            O::SearchOperator(of) => {
                let kind = option(of.operator_options(), "kind");
                let asks = of.predicate().map(|p| self.expr(&p));
                // A stage of a pipeline is given what it calls the rows before
                // it, by `called_by`; one of `mv-apply` is of no table.
                let called = no_table_called();
                Does::Search(kind.as_deref() == Some("case_sensitive"), asks, called)
            }
            O::KeywordOperator(of) => self.keyword(of),
            O::EvaluateOperator(of) => {
                let plugin = of.plugin().and_then(|p| p.name());
                let name = plugin.map_or_else(|| "evaluate".to_owned(), |t| t.text().to_owned());
                let keeps = match name.as_str() {
                    "bag_unpack" => Keeps::Each,
                    _ => Keeps::Any,
                };
                unlowered(&name, keeps)
            }
            _ => {
                let first = self.text(node).split_whitespace().next();
                let token = node.first_token().map(|t| t.text().to_owned());
                let name = first.map(str::to_owned).or(token).unwrap_or_default();
                unlowered(&name, Keeps::Any)
            }
        }
    }

    /// `as X`: it names the rows where something may read the name.
    fn named_as(&mut self, of: &ast::AsOperator) -> Does {
        let Some(name) = of.name().map(|t| written(&t)) else {
            return Does::As(String::new(), None);
        };
        if self.source.matches(name.as_str()).count() < 2 {
            return Does::As(name, None);
        }
        let number = self.number();
        self.tables.insert(number);
        self.named.insert(number);
        self.reach.give(&stored(&name), Stands::Given(number));
        Does::As(name, Some(number))
    }

    /// A stage of a list of columns, unless one of them makes several.
    fn listed(
        &mut self,
        name: &str,
        keeps: Keeps,
        items: impl Iterator<Item = ast::ColumnItem>,
        stage: impl FnOnce(Vec<tree::Item>) -> Does,
    ) -> Does {
        let items = self.items(items);
        if several_columns(&items) {
            unlowered(name, keeps)
        } else {
            stage(items)
        }
    }

    /// `summarize`: its items are split where `by` stands.
    fn summarize(&mut self, of: &ast::SummarizeOperator) -> Does {
        let by = of.by_token().map(|t| t.text_range().start());
        let (aggs, keys): (Vec<ast::ColumnItem>, Vec<ast::ColumnItem>) = of
            .column_items()
            .partition(|i| by.is_none_or(|by| i.syntax().text_range().start() < by));
        // Kusto reads the keys first: what an `as` in an aggregate names is not
        // known in them, and what one in a key names is known in the aggregates.
        let keys = self.items(keys.into_iter());
        let aggs = self.items(aggs.into_iter());
        if several_columns(&aggs) || several_columns(&keys) {
            unlowered("summarize", Keeps::Any)
        } else {
            Does::Summarize(aggs, keys)
        }
    }

    fn column(&self, one: &ast::ColumnRef) -> Option<tree::Column> {
        match one {
            ast::ColumnRef::NameRef(of) => of.name().map(|t| tree::Column::Named(name_of(&t))),
            ast::ColumnRef::ColumnPattern(of) => {
                Some(tree::Column::Like(self.text(of.syntax()).to_owned()))
            }
        }
    }

    fn fewer(&self, of: impl Iterator<Item = ast::ColumnRef>, keeps: bool) -> Does {
        Does::Fewer(keeps, of.filter_map(|one| self.column(&one)).collect())
    }

    fn reorder(&self, of: &ast::ProjectReorderOperator) -> Does {
        let items = of.reorder_items().filter_map(|item| {
            let ranks = item.order().map(|word| tree::Ranks {
                down: word.text().ends_with("desc"),
                numbers: word.text().starts_with("granny"),
            });
            Some((self.column(&item.column_ref()?)?, ranks))
        });
        let (columns, ranks) = items.unzip();
        Does::Reorder(columns, ranks)
    }

    fn rename(of: &ast::ProjectRenameOperator) -> Does {
        use ast::ColumnRef::NameRef;
        let mut pairs = Vec::new();
        for item in of.rename_items() {
            let (Some(NameRef(new)), Some(NameRef(old))) = (item.new(), item.old()) else {
                return unlowered("project-rename", Keeps::Each);
            };
            if let (Some(new), Some(old)) = (new.name(), old.name()) {
                pairs.push((name_of(&new), name_of(&old)));
            }
        }
        Does::Rename(pairs)
    }

    fn take(&mut self, word: &str, count: Option<ast::Expr>) -> Does {
        Does::Take(word.to_owned(), count.map(|n| self.expr(&n)))
    }

    fn sort(&mut self, of: &ast::SortItem) -> tree::Sort {
        let by = of.expr().map(|e| self.expr(&e));
        let order = of.order();
        let nulls_first = match of.nulls().as_ref().map(SyntaxToken::text) {
            Some("first") => Some(true),
            Some("last") => Some(false),
            _ => None,
        };
        tree::Sort {
            by,
            up: matches!(
                order.as_ref().map(SyntaxToken::text),
                Some("asc" | "granny-asc")
            ),
            nulls_first,
        }
    }

    fn join(&mut self, of: &ast::JoinOperator) -> Does {
        let right = of.tabular_source().map(|s| self.source(&s));
        // `join R where P`: a condition, not pairs of keys.
        let on = self.exprs(of.exprs());
        Does::Join(tree::Join {
            looks_up: false,
            kind: option(of.operator_options(), "kind"),
            right,
            on: of.where_token().is_none().then_some(on),
        })
    }

    fn lookup(&mut self, of: &ast::LookupOperator) -> Does {
        let right = of.tabular_source().map(|s| self.source(&s));
        Does::Join(tree::Join {
            looks_up: true,
            kind: option(of.operator_options(), "kind"),
            right,
            on: Some(self.exprs(of.exprs())),
        })
    }

    fn lists(
        &mut self,
        of: impl Iterator<Item = ast::MvExpandItem>,
    ) -> Vec<(tree::Item, Option<Type>)> {
        of.filter_map(|one| {
            let item = self.item(&one.column_item()?);
            Some((item, one.r#type().map(|t| asked_type(&t))))
        })
        .collect()
    }

    // unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
    fn mv_expand(&mut self, of: &ast::MvExpandOperator) -> tree::Expand {
        let (mut as_arrays, mut index) = (false, None);
        for one in of.mv_options() {
            let name = one.name().map(|t| t.text().to_owned()).unwrap_or_default();
            match (name.as_str(), mv_value(&one)) {
                ("kind" | "bagexpansion", Some(value)) if value == "array" => as_arrays = true,
                ("with_itemindex", Some(value)) => index = Some(value),
                _ => {}
            }
        }
        tree::Expand {
            as_arrays,
            index,
            lists: self.lists(of.mv_expand_items()),
            limit: of.limit().map(|n| self.expr(&n)),
            copied: true,
            later: Vec::new(),
            shown: shown_before(of.syntax()),
            asked: None,
        }
    }

    /// `mv-apply`: of its options it reads `with_itemindex` alone.
    // unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
    fn mv_apply(&mut self, of: &ast::MvApplyOperator) -> Does {
        let Some(inner) = of.subquery() else {
            return unlowered("mv-apply", Keeps::Any);
        };
        let mut index = None;
        for one in of.mv_options() {
            if one.name().is_some_and(|t| t.text() == "with_itemindex") {
                index = mv_value(&one);
            }
        }
        let lists = tree::Expand {
            as_arrays: false,
            index,
            lists: self.lists(of.mv_expand_items()),
            limit: of.limit().map(|n| self.expr(&n)),
            copied: true,
            later: Vec::new(),
            shown: shown_before(of.syntax()),
            asked: self.asked_alone(of.syntax()),
        };
        let names = self.mentioned(inner.syntax());
        let stages = self.stages(inner.tabular_operators());
        Does::Apply(lists, stages, names)
    }

    /// Every name that an `mv-apply` writes, where neither its lists nor its pipeline can read
    /// another table: none has a `toscalar` or a set that may be a table, and what its names
    /// stand for is a written value.
    // unproved(pending #5243): what of the tree it reads; the walk asks at its end whether a plan
    // got a name all the same
    fn asked_alone(&self, of: &SyntaxNode) -> Option<Vec<tree::Name>> {
        let reads_table = of.descendants().any(|node| {
            ast::ToscalarExpr::can_cast(node.kind())
                || ast::InExpr::cast(node).is_some_and(|one| {
                    one.set().is_some_and(|set| {
                        let mut each = set.exprs();
                        let alone = match (each.next(), each.next()) {
                            (Some(only), None) => matches!(bare(&only), ast::Expr::NameRef(_)),
                            _ => false,
                        };
                        alone || set.tabular_expression().is_some()
                    })
                })
        });
        if reads_table {
            return None;
        }
        let names = self.mentioned(of);
        let all_written = names.iter().all(|name| match &name.stands {
            Stands::Nothing => true,
            Stands::Let(one) => match &one.of {
                Of::Value(value) => matches!(value.says, Says::Literal(_) | Says::Dynamic(_)),
                _ => false,
            },
            Stands::Given(_) => false,
        });
        all_written.then_some(names)
    }

    /// Each name a pipeline writes, once, in the order of the text.
    fn mentioned(&self, of: &SyntaxNode) -> Vec<tree::Name> {
        let mut seen = BTreeSet::new();
        tokens(of)
            .filter(is_name)
            .filter(|token| seen.insert(name_of(token)))
            .map(|token| self.value_name(&token, token_span(&token)))
            .collect()
    }

    fn parse(
        &mut self,
        options: impl Iterator<Item = ast::OperatorOption> + Clone,
        of: Option<ast::Expr>,
        parts: impl Iterator<Item = ast::ParsePart>,
        only: bool,
    ) -> Does {
        let kind = option(options.clone(), "kind");
        Does::Parse(tree::Parse {
            only,
            of: of.map(|e| self.expr(&e)),
            regex: kind.as_deref() == Some("regex"),
            relaxed: kind.as_deref() == Some("relaxed"),
            flags: option(options, "flags").unwrap_or_default(),
            parts: parts.map(|part| piece(&part)).collect(),
        })
    }

    fn keyword(&mut self, of: &ast::KeywordOperator) -> Does {
        let name = of.name().map(|t| t.text().to_owned()).unwrap_or_default();
        match (name.as_str(), of.args()) {
            ("sample", count) => self.take("sample", count),
            ("invoke", Some(ast::Expr::FunctionCall(call))) => match self.call(&call) {
                Some(call) => Does::Invoke(call),
                None => unlowered(&name, Keeps::Any),
            },
            _ => unlowered(&name, Keeps::Any),
        }
    }
}

/// A piece of a pattern of `parse`.
fn piece(of: &ast::ParsePart) -> tree::Piece {
    match of {
        ast::ParsePart::ParsePiece(of) => match of.piece() {
            Some(token) if token.text() == "*" => tree::Piece::Skip,
            Some(token) => tree::Piece::Text(opentide_kql::string_token_value(token.text())),
            None => tree::Piece::Unread,
        },
        ast::ParsePart::ParseColumn(of) => {
            let Some(name) = of.name() else {
                return tree::Piece::Unread;
            };
            let ty = of.r#type();
            let read = ty.as_ref().and_then(ast::Type::name);
            let read = read.map_or(Type::Str, |t| Type::named(t.text()));
            let declared = ty.as_ref().map_or(Type::Str, |t| type_of(Some(t)));
            tree::Piece::Column(name_of(&name), read, declared)
        }
    }
}

/// What `search` calls rows that are no table of the workspace.
fn no_table_called() -> Called {
    Called::Named("search_arg0".to_owned())
}

/// Gives each `search` stage what it calls the rows before it, and says what
/// one after the last stage would. A `search` before it changes nothing.
// unproved(pending #5243): a search of the row is said of nothing yet.
fn called_by(source: &tree::Source, stages: &mut [tree::Stage]) -> Called {
    let mut called = source_called(source);
    for stage in stages {
        match &mut stage.is {
            Does::Search(_, _, of) => *of = called.clone(),
            Does::As(name, _) => called = Called::Named(name.clone()),
            Does::Union(union) => called = union_called(Some(&called), union),
            _ => called = no_table_called(),
        }
    }
    called
}

/// Gives `array_concat` and `set_union` the lists that such a call among their arguments is given,
/// in place of it: that nests less, and gives the same. A union of a union is one union, and so is
/// one of lists put together. Only a null is told apart: `array_concat` counts one that such a call
/// gives as `[]`, so the call that had one is given a `[]` too, and is never null.
// unproved(pending #5243): how the query is read
fn put_together(call: &mut tree::Call) {
    let puts = |of: &tree::Call| {
        matches!(of.stands, Stands::Nothing)
            && matches!(of.name.as_str(), "array_concat" | "set_union")
    };
    let inner = |of: &tree::Argument| match of {
        tree::Argument::Of(of) => match &of.says {
            Says::Call(inner) if puts(inner) => Some(of.at),
            _ => None,
        },
        _ => None,
    };
    if !puts(call) {
        return;
    }
    let Some(at) = call.args.iter().find_map(inner) else {
        return;
    };
    let is_union = call.name == "set_union";
    let plain = |of: &tree::Call| {
        (is_union || of.name == "array_concat")
            && !of.args.is_empty()
            && (of.args.iter()).all(|one| matches!(one, tree::Argument::Of(_)))
    };
    let mut all = Vec::with_capacity(call.args.len());
    for one in call.args.drain(..) {
        match one {
            tree::Argument::Of(tree::Expr {
                says: Says::Call(inner),
                ..
            }) if puts(&inner) && plain(&inner) => all.extend(inner.args),
            one => all.push(one),
        }
    }
    if !is_union && !all.iter().any(is_empty_list) {
        all.push(tree::Argument::Of(tree::Expr {
            at,
            outer: at,
            says: Says::Dynamic(Constant::Json(list(Vec::new()))),
        }));
    }
    call.args = all;
}

/// Whether an argument is written as a list of nothing.
fn is_empty_list(of: &tree::Argument) -> bool {
    match of {
        tree::Argument::Of(of) => match &of.says {
            Says::Dynamic(Constant::Json(value)) => {
                matches!(&value.kind, opentide_mir::Kind::List(all) if all.is_empty())
            }
            _ => false,
        },
        _ => false,
    }
}

/// What `search` calls the rows that a pipeline begins with. A pipeline that
/// stands in it, or in a `let` of it, has said its own.
// unproved(pending #5243): a search of the row is said of nothing yet.
fn source_called(of: &tree::Source) -> Called {
    match &of.is {
        Primary::Named(name) => name_called(&name.text, &name.stands),
        Primary::Of(of) => of.called.clone(),
        Primary::Union(union) => union_called(None, union),
        Primary::Value(value) => match &value.says {
            Says::Name(name) => name_called(&name.text, &name.stands),
            _ => no_table_called(),
        },
        Primary::Call(of) => match of.call() {
            Some(call) if call.name == "table" && matches!(call.stands, Stands::Nothing) => {
                match call.args.as_slice() {
                    [tree::Argument::Of(name)] => {
                        match name.literal().and_then(|l| l.value.as_ref()) {
                            Some((Constant::Text(name), _)) => {
                                name_called(name, call.reach.find(&stored(name)))
                            }
                            _ => Called::Unsaid,
                        }
                    }
                    _ => Called::Unsaid,
                }
            }
            Some(call) => match call.stands.function() {
                Some((_, function)) => body_called(&function.body),
                None => no_table_called(),
            },
            None => no_table_called(),
        },
        // `union T*` reads tables of the workspace; of a table of another place
        // nothing here says.
        Primary::Elsewhere(written, name) if written == name && name.contains('*') => {
            Called::OfEvent
        }
        Primary::Elsewhere(..) | Primary::Unread(_) => Called::Unsaid,
        _ => no_table_called(),
    }
}

/// The same of a name.
// unproved(pending #5243): a search of the row is said of nothing yet.
fn name_called(name: &str, stands: &Stands) -> Called {
    match stands {
        Stands::Nothing => Called::Table(name.to_owned()),
        Stands::Let(one) => match &one.of {
            Of::Table(of) => of.called.clone(),
            Of::Function(function) => body_called(&function.body),
            _ => no_table_called(),
        },
        // Kusto knows the table that was handed in, or the name of an `as`.
        Stands::Given(_) => Called::Unsaid,
    }
}

/// The same of a function that the query defines: that of its body.
// unproved(pending #5243): a search of the row is said of nothing yet.
fn body_called(of: &Body) -> Called {
    match of {
        Body::Table(of) => of.called.clone(),
        _ => no_table_called(),
    }
}

/// The same of a `union`, after the rows before it where it is a stage: each
/// row by its own leg.
// unproved(pending #5243): a search of the row is said of nothing yet.
fn union_called(before: Option<&Called>, of: &tree::Union) -> Called {
    if of.tag.is_some() || of.inner {
        return no_table_called();
    }
    let of_a_table = |called: &Called| matches!(called, Called::Table(_) | Called::OfEvent);
    if before.is_none_or(of_a_table)
        && of
            .legs
            .iter()
            .all(|leg| of_a_table(&source_called(&leg.of)))
    {
        Called::OfEvent
    } else {
        Called::Unsaid
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use opentide_core::ByteSpan;

    use super::{deeper, query};
    use crate::kql::tree::{Does, Expr, Let, Lets, Of, Reach, Says, Stands};
    use crate::kql::{Catalog, Dialect, profile};
    use crate::session::Session;
    #[test]
    fn a_tree_is_too_deep_only_past_the_most_levels() {
        let tree = opentide_kql::inspect::syntax_tree("T | where a == 1").unwrap();
        let levels = tree.descendants().map(|node| node.ancestors().count());
        let levels = levels.max().unwrap();
        assert!(deeper(&tree, levels - 1));
        assert!(!deeper(&tree, levels));
        assert!(!deeper(&tree, levels + 1));
    }

    fn on_a_small_stack(run: impl FnOnce() + Send + 'static) {
        let thread = std::thread::Builder::new().stack_size(128 * 1024);
        thread.spawn(run).unwrap().join().unwrap();
    }

    /// The name of a table alone is a table, and that of a value is a value: the meaning
    /// of a `let` asks which it is.
    #[test]
    fn a_let_of_a_name_is_what_the_name_is() {
        let text = "let a = SecurityEvent; let b = (a); let c = 5; let d = c; \
                    let e = materialize(a); b";
        let catalog = Catalog::for_workspace(Dialect::Sentinel, text);
        let mut session = Session::new(profile().unwrap(), text);
        let read = query(&mut session, text, Dialect::Sentinel, &catalog).unwrap();
        let tables = read.own.iter().filter(|one| matches!(one.of, Of::Table(_)));
        let tables: Vec<&str> = tables.map(|one| one.name.as_str()).collect();
        assert_eq!(tables, ["a", "b", "e"]);
    }

    /// A member or an element of a column is no copy of it, also where the column is one.
    #[test]
    fn a_member_of_a_copy_is_no_copy() {
        let is_copied = |list: &str| {
            let text = format!("AuditLogs | extend d = TargetResources | mv-expand x = {list}");
            let catalog = Catalog::for_workspace(Dialect::Sentinel, &text);
            let mut session = Session::new(profile().unwrap(), &text);
            let read = query(&mut session, &text, Dialect::Sentinel, &catalog).unwrap();
            let last = read.body.stages.last().unwrap();
            let Does::Expand(of) = &last.is else {
                panic!("an mv-expand");
            };
            of.copied
        };
        assert!(is_copied("d"));
        assert!(!is_copied("TargetResources"));
        assert!(!is_copied("d.a"));
        assert!(!is_copied("d[0]"));
        assert!(!is_copied("d[0].a"));
    }

    /// `toscalar` is a word that reads the order only where the order says which row is first:
    /// of a query without one, and of one that takes its value of a `summarize`, the sort may
    /// still be left out.
    #[test]
    fn a_toscalar_reads_the_order_where_it_says_the_first_row() {
        let reads = |text: &str| {
            let catalog = Catalog::for_workspace(Dialect::Sentinel, text);
            let mut session = Session::new(profile().unwrap(), text);
            let read = query(&mut session, text, Dialect::Sentinel, &catalog).unwrap();
            read.names.contains("toscalar")
        };
        for body in [
            "T",
            "T | sort by n",
            "T | top 3 by n",
            "T | sort by n | where n > 1 | project s",
            "T | summarize n = count() by s | sort by n",
            "T | distinct s | top 1 by s",
            "T | count | top 1 by Count",
        ] {
            assert!(reads(&format!("print toscalar({body})")), "{body}");
        }
        for body in [
            "T | count",
            "T | sort by n | count",
            "T | top 3 by n | summarize max(n) | project max_n",
            "T | sort by n | distinct s",
        ] {
            let query = format!("T | where n > toscalar({body}) | sort by n");
            assert!(!reads(&query), "{query}");
        }
        assert!(!reads("T | sort by n"));
        assert!(reads("print toscalar(T | count), toscalar(T)"));
    }

    /// Each `let` holds the one before it: dropped by recursion, they would
    /// overflow this stack.
    #[test]
    fn a_long_chain_of_lets_is_dropped_on_a_small_stack() {
        on_a_small_stack(|| {
            let mut lets = Lets::default();
            let mut reach = Reach::default();
            for _ in 0..100_000 {
                let at = ByteSpan::new(0, 0);
                let stands = reach.find("a").clone();
                let name = crate::kql::tree::Name {
                    text: "a".to_owned(),
                    at,
                    stands,
                };
                let of = Of::Value(Expr {
                    at,
                    outer: at,
                    says: Says::Name(name),
                });
                let one = Rc::new(Let {
                    name: "a".to_owned(),
                    at,
                    of,
                });
                lets.0.push(Rc::clone(&one));
                reach.give("a", Stands::Let(one));
            }
        });
    }

    #[test]
    fn ten_thousand_lets_are_read_and_dropped_on_a_small_stack() {
        let mut text = "let a0 = 1;\n".to_owned();
        for n in 1..10_000 {
            text += &format!("let a{n} = a{};\n", n - 1);
        }
        text += "T | where x == a9999";
        on_a_small_stack(move || {
            let profile = crate::kql::profile().unwrap();
            let dialect = opentide_kql::Dialect::Sentinel;
            let catalog = opentide_kql::Catalog::for_workspace(dialect, &text);
            let mut session = Session::new(profile, &text);
            let read = query(&mut session, &text, dialect, &catalog).unwrap();
            assert_eq!(read.own.len(), 10_000);
        });
    }
}
