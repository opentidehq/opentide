//! KQL as Microsoft Sentinel and Defender run it (#4518).
//!
//! What each operator and function means is in the profile,
//! `data/catalogs/kql/mir/`, measured on Microsoft's own Kusto engine where the
//! documentation is silent. What is here reads the tree, follows names and types,
//! and puts the plans together.
//!
//! One rule runs through all of it: a value of type `string` is never missing. An
//! absent string is `""` in KQL, so it is made one directly above the source, and
//! again above each node that can make a value missing; every function that gives a
//! string gives `""` where it has none. A test on a string so has no missing side.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks
//! what comes out

mod aggregate;
mod literal;
mod outline;
mod parse;
mod scalar;
mod tabular;
mod texts;
mod types;

use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::OnceLock;

use opentide_core::ByteSpan;
use opentide_kql::ast::{
    Expr, FunctionDefinition, LetStatement, LetValue, Query, QueryParametersStatement, SourceFile,
    TabularExpression, TabularPrimary,
};
use opentide_kql::{CatalogRef, Dialect, SyntaxKind, SyntaxNode, SyntaxToken};
use opentide_mir::{Json, Kind as Is};
use opentide_parse::ast::AstNode as _;
use rowan::{NodeOrToken, WalkEvent};

use crate::form::{Argument as BoxArgument, Boxed, Plan, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
use crate::words::{Dir, Place};
use types::{Columns, Table, Type};

/// The most expansions inside one another: Kusto's functions do not call
/// themselves, so a deeper one is a mistake.
const MOST_EXPANSIONS: usize = 40;

/// The most functions and values expanded in one query. Two calls in each of
/// thirty functions are a thousand million.
const MOST_CALLS: usize = 2_000;

/// The most expressions and tables inside one another. Each of them takes stack,
/// of which a host may give little, and a module has no room for more.
const MOST_LEVELS: usize = 40;

/// The profile's texts.
fn texts() -> [&'static str; 2] {
    [
        opentide_dataset::text!("data/catalogs/kql/mir/profile.toml"),
        opentide_dataset::text!("data/catalogs/kql/mir/functions.toml"),
    ]
}

/// KQL's profile.
///
/// # Errors
///
/// What is wrong with its texts; a test says that nothing is.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: OnceLock<Result<Profile, Wrong>> = OnceLock::new();
    PROFILE.get_or_init(|| Profile::read(&texts())).as_ref()
}

/// A query as a module, its tables and columns those of a product.
///
/// # Errors
///
/// When it does not parse, or has no query.
pub fn lower(source: &str, dialect: Dialect) -> Result<Lowered, Refused> {
    lower_for(source, dialect, &[])
}

/// [`lower`] for a rule whose alert level reads some columns of the result: they
/// count as columns that the query names, so that a text among them is `""` where
/// an event has none, as it is on the platform.
///
/// # Errors
///
/// As [`lower`].
pub fn lower_for(source: &str, dialect: Dialect, reads: &[&str]) -> Result<Lowered, Refused> {
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.to_string()))?;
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
    let file = SourceFile::cast(root).ok_or(Refused::Empty)?;
    let queries: Vec<Query> = file.queries().collect();
    let Some(last) = queries.last() else {
        return Err(Refused::Empty);
    };
    let mut names: BTreeSet<String> = reads.iter().map(|name| (*name).to_owned()).collect();
    for token in file
        .syntax()
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
    {
        if matches!(token.text(), "take" | "limit" | "scan") {
            names.insert(token.text().to_owned());
        }
        if matches!(token.kind(), SyntaxKind::IDENT | SyntaxKind::QUOTED_IDENT) {
            names.insert(name_of(&token));
        }
    }
    let mut session = Session::new(profile, source);
    outline::draw(&mut session, &file);
    let mut kql = Kql {
        s: session,
        source,
        catalog: opentide_kql::Catalog::for_workspace(dialect, source),
        ordered: reads_order(&names),
        names,
        bound: BTreeSet::new(),
        calls: 0,
        level: 0,
        plans: 0,
        used: BTreeSet::new(),
        lets: Vec::new(),
    };
    let mut env = Env::root();
    for part in file.syntax().children() {
        if let Some(of) = LetStatement::cast(part.clone()) {
            env = kql.bind(&of, &env, 0);
        } else if let Some(of) = QueryParametersStatement::cast(part.clone()) {
            env = kql.parameters(&of, env);
        } else if let Some(query) = Query::cast(part)
            && query != *last
        {
            kql.s.leave_out(
                span(query.syntax()),
                "a rule's rows are those of its last query",
            );
        }
    }
    let body = last.body().ok_or(Refused::Empty)?;
    let table = kql.tabular(&body, &env);
    let table = Kql::unordered(table);
    kql.unused();
    kql.s.finish_boxing(table.plan)
}

/// How deep the tree of a query may be. The parser counts brackets, and not the
/// members of `a.b.c`, each of which is a level too.
const DEEPEST_TREE: usize = 600;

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

/// How deep an expression may nest, and how much of one there may be: what is
/// past either is a box, so that the rest of the query keeps its meaning. A
/// module nests 64 deep, and its plans take some of that.
const DEEPEST: usize = 45;
const LARGEST: usize = 20_000;

/// Whether an expression is within both.
fn fits(of: &Json) -> bool {
    let mut left = LARGEST;
    let mut level = vec![of];
    for _ in 0..=DEEPEST {
        if level.is_empty() {
            return true;
        }
        let Some(rest) = left.checked_sub(level.len()) else {
            return false;
        };
        left = rest;
        level = level
            .into_iter()
            .flat_map(|one| match &one.kind {
                Is::List(items) => items.iter().collect(),
                Is::Object(members) => members.iter().map(|(_, item)| item).collect(),
                _ => Vec::new(),
            })
            .collect();
    }
    level.is_empty()
}

/// Whether a name of a query is of something that reads the order of the rows.
fn reads_order(names: &BTreeSet<String>) -> bool {
    names.iter().any(|name| {
        matches!(name.as_str(), "take" | "limit" | "scan" | "prev" | "next")
            || ["make_list", "make_set", "makelist", "makeset", "row_"]
                .iter()
                .any(|start| name.starts_with(start))
    })
}

/// A lowering of one query.
struct Kql<'q> {
    s: Session<'q>,
    source: &'q str,
    catalog: CatalogRef,
    /// Every name the query writes: which columns of a table it can read.
    names: BTreeSet<String>,
    /// The names its `let`s bind.
    bound: BTreeSet<String>,
    /// Whether something may read the order of the rows.
    ordered: bool,
    calls: usize,
    /// How many expressions and tables this one is inside.
    level: usize,
    plans: usize,
    /// The places of the `let`s something uses.
    used: BTreeSet<usize>,
    /// Every `let`, by the name it binds.
    lets: Vec<(String, ByteSpan)>,
}

/// The names in reach, the innermost first.
struct Env {
    parent: Option<Rc<Self>>,
    name: String,
    bound: Bound,
}
type Scope = Rc<Env>;

/// What a name stands for.
enum Bound {
    /// Nothing: the outermost.
    Root,
    /// A `let` of a value, read where its names are.
    Scalar(Expr, Scope, ByteSpan),
    /// A `let` of a table, in how many expansions it stands, and what was made of
    /// it at its first use.
    Tabular(TabularExpression, Scope, ByteSpan, usize, OnceCell<Made>),
    /// A `let` of a function.
    Function(FunctionDefinition, Scope, ByteSpan),
    /// An argument, or a name a stage gives.
    Value(Term, Type),
    /// A table that is made already.
    Plan(Plan, Vec<(String, Type)>, bool),
}

/// What a `let` of a table became.
struct Made {
    plan: String,
    columns: Columns,
    open: bool,
    order: Vec<(String, Dir, Place)>,
}

impl Env {
    fn root() -> Scope {
        Rc::new(Self {
            parent: None,
            name: String::new(),
            bound: Bound::Root,
        })
    }

    fn with(name: &str, bound: Bound, parent: &Scope) -> Scope {
        Rc::new(Self {
            parent: Some(Rc::clone(parent)),
            name: name.to_owned(),
            bound,
        })
    }

    fn find<'e>(self: &'e Rc<Self>, name: &str) -> Option<&'e Bound> {
        let mut at = Some(self);
        while let Some(env) = at {
            if env.name == name && !matches!(env.bound, Bound::Root) {
                return Some(&env.bound);
            }
            at = env.parent.as_ref();
        }
        None
    }
}

impl Drop for Env {
    /// One after another: a query of ten thousand `let`s would else run out of
    /// stack.
    fn drop(&mut self) {
        let mut next = self.parent.take();
        while let Some(env) = next {
            match Rc::try_unwrap(env) {
                Ok(mut env) => next = env.parent.take(),
                Err(_) => break,
            }
        }
    }
}

impl Kql<'_> {
    /// The names in reach after `declare query_parameters`. A rule gives none, so
    /// each has its default; one without a default is a box.
    fn parameters(&mut self, of: &QueryParametersStatement, env: Scope) -> Scope {
        let mut env = env;
        for parameter in of.parameters() {
            let Some(name) = parameter.name().map(|t| name_of(&t)) else {
                continue;
            };
            let at = span(parameter.syntax());
            let bound = match parameter.default() {
                Some(value) => Bound::Scalar(value, Rc::clone(&env), at),
                None => {
                    let ty = parameter.r#type().map_or(Type::Unknown, |ty| {
                        Type::named(ty.syntax().text().to_string().trim())
                    });
                    let of = Boxed::new(
                        "a parameter of the query",
                        Why::Unresolved,
                        vec![BoxArgument::Of(Term::text(&name))],
                    );
                    Bound::Value(Term::boxed(of), ty)
                }
            };
            env = Env::with(&name, bound, &env);
            self.bound.insert(name);
        }
        env
    }

    /// The names in reach after a `let` that stands in so many expansions.
    fn bind(&mut self, of: &LetStatement, env: &Scope, depth: usize) -> Scope {
        let (Some(name), Some(value)) = (of.name(), of.value()) else {
            return Rc::clone(env);
        };
        let at = span(of.syntax());
        self.lets.push((name_of(&name), at));
        let bound = match value {
            LetValue::Expr(value) => Bound::Scalar(value, Rc::clone(env), at),
            // The grammar reads `ago(1d)` as a table: a call may give one.
            LetValue::TabularExpression(value) if self.alone(&value, env).is_some() => {
                match self.alone(&value, env) {
                    Some(value) => Bound::Scalar(value, Rc::clone(env), at),
                    None => return Rc::clone(env),
                }
            }
            LetValue::TabularExpression(value) => {
                Bound::Tabular(value, Rc::clone(env), at, depth, OnceCell::new())
            }
            LetValue::FunctionDefinition(value) => Bound::Function(value, Rc::clone(env), at),
        };
        let name = name_of(&name);
        let env = Env::with(&name, bound, env);
        self.bound.insert(name);
        env
    }

    /// The call that a `let`'s table is only by the grammar. A value in brackets
    /// parses as a value: no `let` is read as a table of one.
    fn alone(&self, of: &TabularExpression, env: &Scope) -> Option<Expr> {
        if of.tabular_operators().next().is_some() {
            return None;
        }
        match of.tabular_source()?.tabular_primary()? {
            TabularPrimary::FunctionCall(call) if !self.may_be_table(&call, env) => {
                Some(Expr::from(call))
            }
            TabularPrimary::ParenTabular(of) => self.alone(&of.tabular_expression()?, env),
            _ => None,
        }
    }

    /// Says that a `let` is used.
    fn uses(&mut self, at: ByteSpan) {
        self.used.insert(at.start);
    }

    /// The arguments of a box for a part that is not lowered: its text, the
    /// `let`s it reads, of which its text has the names alone, and in the body of
    /// a function the calls, which say what its parameters are.
    fn whole_text(&mut self, node: &SyntaxNode) -> Vec<BoxArgument> {
        let text = self.source.get(span(node).start..span(node).end);
        let text = text.unwrap_or_default();
        let mut of = vec![BoxArgument::Of(Term::text(text))];
        of.extend(self.definitions(text, span(node).start));
        for call in self.s.via() {
            let Some(at) = call.at else { continue };
            let text = self.called(at);
            if !text.is_empty() {
                let call = Term::boxed(Boxed::new("call", Why::Unsupported, text));
                of.push(BoxArgument::Of(call.at(at, &[])));
            }
        }
        of
    }

    /// The text of a call, for a box that has the function's name alone. A name
    /// that is no call says no more.
    fn called(&self, at: ByteSpan) -> Vec<BoxArgument> {
        let text = self.source.get(at.start..at.end).unwrap_or_default();
        let call = text
            .ends_with(')')
            .then(|| BoxArgument::Of(Term::text(text)));
        call.into_iter().collect()
    }

    /// The `let`s that a text reads, of those that end before a place, and the
    /// ones that these read: each a box with its text.
    fn definitions(&mut self, text: &str, before: usize) -> Vec<BoxArgument> {
        let source = self.source;
        let word = |c: char| c.is_alphanumeric() || c == '_';
        let mut found: Vec<ByteSpan> = Vec::new();
        let mut parts = vec![(text, before)];
        while let Some((text, before)) = parts.pop() {
            let words: BTreeSet<&str> = text.split(|c| !word(c)).collect();
            for (name, at) in &self.lets {
                let named = words.contains(name.as_str())
                    || (!name.chars().all(word) && text.contains(name.as_str()));
                if named && at.end <= before && !found.contains(at) {
                    found.push(*at);
                    parts.push((source.get(at.start..at.end).unwrap_or_default(), at.start));
                }
            }
        }
        found.sort_by_key(|at| at.start);
        let of = found.into_iter().map(|at| {
            self.uses(at);
            let text = source.get(at.start..at.end).unwrap_or_default();
            let text = vec![BoxArgument::Of(Term::text(text))];
            let of = Term::boxed(Boxed::new("let", Why::Unsupported, text));
            BoxArgument::Of(of.at(self.s.place(at), self.s.via()))
        });
        of.collect()
    }

    /// Says which `let`s nothing uses.
    fn unused(&mut self) {
        for (_, at) in std::mem::take(&mut self.lets) {
            if !self.used.contains(&at.start) {
                self.s.leave_out(at, "nothing uses this `let`");
            }
        }
    }

    /// Whether one more expansion fits.
    fn may_expand(&mut self) -> bool {
        self.calls += 1;
        has_room(self.calls, self.s.expansions())
    }

    /// A number for a plan that has no name.
    fn number(&mut self) -> usize {
        self.plans += 1;
        self.plans
    }

    /// The text of a node.
    fn text(&self, node: &SyntaxNode) -> &str {
        let at = span(node);
        self.source.get(at.start..at.end).unwrap_or_default()
    }

    /// A table with no columns known.
    fn nowhere(plan: Plan) -> Table {
        Table::new(plan, Vec::new(), true)
    }
}

/// Whether an expansion fits that is one of so many `calls` and stands in so
/// many others. The levels of the tree stop every chain the grammar can write
/// today before the second number does: it holds whatever the grammar becomes.
const fn has_room(calls: usize, expansions: usize) -> bool {
    calls < MOST_CALLS && expansions < MOST_EXPANSIONS
}

/// Where a node is, without the white space and the comments at its ends.
fn span(node: &SyntaxNode) -> ByteSpan {
    let mut tokens = node
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| !matches!(t.kind(), SyntaxKind::WHITESPACE | SyntaxKind::COMMENT));
    let Some(first) = tokens.next() else {
        let at = usize::from(node.text_range().start());
        return ByteSpan::new(at, at);
    };
    let last = tokens.last().unwrap_or_else(|| first.clone());
    ByteSpan::new(
        first.text_range().start().into(),
        last.text_range().end().into(),
    )
}

/// The name a token writes: `['my col']` is `my col`.
fn name_of(token: &SyntaxToken) -> String {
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
fn bare(of: &Expr) -> Expr {
    let mut of = of.clone();
    while let Expr::ParenExpr(paren) = &of {
        match paren.expr() {
            Some(inner) => of = inner,
            None => break,
        }
    }
    of
}

#[cfg(test)]
mod tests {
    use super::{Bound, Env, MOST_CALLS, MOST_EXPANSIONS, deeper, has_room};

    #[test]
    fn an_expansion_has_room_below_both_limits_only() {
        assert!(has_room(MOST_CALLS - 1, MOST_EXPANSIONS - 1));
        assert!(!has_room(MOST_CALLS, MOST_EXPANSIONS - 1));
        assert!(!has_room(MOST_CALLS - 1, MOST_EXPANSIONS));
    }

    #[test]
    fn a_tree_is_too_deep_only_past_the_most_levels() {
        let tree = opentide_kql::inspect::syntax_tree("T | where a == 1").unwrap();
        let levels = tree.descendants().map(|node| node.ancestors().count());
        let levels = levels.max().unwrap();
        assert!(deeper(&tree, levels - 1));
        assert!(!deeper(&tree, levels));
        assert!(!deeper(&tree, levels + 1));
    }

    /// A chain that is dropped by recursion would overflow this stack.
    #[test]
    fn a_long_chain_of_lets_is_dropped_on_a_small_stack() {
        let thread = std::thread::Builder::new().stack_size(128 * 1024);
        let done = thread.spawn(|| {
            let mut env = Env::root();
            for _ in 0..100_000 {
                env = Env::with("a", Bound::Root, &env);
            }
        });
        done.unwrap().join().unwrap();
    }
}
