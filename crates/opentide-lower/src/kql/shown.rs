//! Which columns a query shows that the rows before a stage have, by reading them there: of
//! `where k > 0 | mv-expand a`, `k`. It says more than the columns of a [`Table`] only where not
//! all of a table's columns are known.
//!
//! A name counts when the same rows are read by it: not as a member, `a.k`, not in a subquery's
//! own table, and not when it is a `let` of the query. It counts no more once its column goes, in
//! a `project-away` or as the old name of a `project-rename`.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees
//!
//! [`Table`]: super::types::Table

use std::collections::{BTreeMap, BTreeSet};

use opentide_kql::ast::{self, ColumnRef, Expr, LetValue, TabularOperator, TabularPrimary};
use opentide_kql::{SyntaxNode, SyntaxToken};
use opentide_parse::ast::AstNode as _;
use rowan::{TextSize, WalkEvent};

use super::read::{bare, name_of, option};
use super::tabular::columns::like;

/// How many `let`s deep a table is followed. Beyond that nothing is shown.
const DEEPEST_LET: usize = 32;

/// The columns that a query reads of the rows of an `mv-expand` or `mv-apply`, before the stage
/// or in its lists.
pub(super) fn shown_before(stage: &SyntaxNode) -> BTreeSet<String> {
    let mut reader = Reader::default();
    let mut shown = reader.before(stage);
    for item in stage.children().filter_map(ast::MvExpandItem::cast) {
        let value = match item.column_item() {
            Some(ast::ColumnItem::Assignment(one)) => one.value(),
            Some(ast::ColumnItem::TupleAssignment(one)) => one.value(),
            Some(ast::ColumnItem::Expr(of)) => Some(of),
            None => None,
        };
        shown.extend(value.iter().flat_map(|value| columns_in(value.syntax())));
    }
    shown
}

/// What the tables that the `let`s name show, each read once.
#[derive(Default)]
struct Reader {
    lets: BTreeMap<TextSize, BTreeSet<String>>,
    depth: usize,
}

impl Reader {
    /// What the stages before one show, also those before the subquery it is in.
    fn before(&mut self, stage: &SyntaxNode) -> BTreeSet<String> {
        let Some(parent) = stage.parent() else {
            return BTreeSet::new();
        };
        let start = stage.text_range().start();
        if let Some(of) = ast::TabularExpression::cast(parent.clone()) {
            return self.pipeline(&of, start);
        }
        let Some((of, outer)) = ast::Subquery::cast(parent).and_then(|of| {
            let outer = of.syntax().parent()?;
            Some((of, outer))
        }) else {
            return BTreeSet::new();
        };
        let mut shown = self.before(&outer);
        shown.extend(columns_in(&outer));
        self.stages(of.tabular_operators(), start, &mut shown);
        shown
    }

    /// What the stages of a pipeline that start before a place show.
    fn pipeline(&mut self, of: &ast::TabularExpression, end: TextSize) -> BTreeSet<String> {
        let mut shown = match of.tabular_source().and_then(|of| of.tabular_primary()) {
            Some(source) => self.source(&source),
            None => BTreeSet::new(),
        };
        self.stages(of.tabular_operators(), end, &mut shown);
        shown
    }

    fn whole(&mut self, of: Option<ast::TabularExpression>) -> BTreeSet<String> {
        of.map_or_else(BTreeSet::new, |of| {
            self.pipeline(&of, of.syntax().text_range().end())
        })
    }

    fn source(&mut self, of: &TabularPrimary) -> BTreeSet<String> {
        match of {
            TabularPrimary::ParenTabular(of) => self.whole(of.tabular_expression()),
            TabularPrimary::MaterializeExpression(of) => self.whole(of.body()),
            TabularPrimary::UnionOperator(of) => self.legs(of),
            TabularPrimary::TableRef(of) => self.named(of.table()),
            TabularPrimary::FunctionCall(of) => self.named(of.name()),
            TabularPrimary::ScalarSource(of) => match of.expr() {
                Some(of) => self.value(&of),
                None => BTreeSet::new(),
            },
            _ => columns_in(of.syntax()),
        }
    }

    fn legs(&mut self, of: &ast::UnionOperator) -> BTreeSet<String> {
        let mut shown = BTreeSet::new();
        for leg in of.union_legs() {
            shown.extend(match leg {
                ast::UnionLeg::ParenTabular(of) => self.whole(of.tabular_expression()),
                ast::UnionLeg::TableRef(of) => self.named(of.table()),
                ast::UnionLeg::FunctionCall(of) => self.named(of.name()),
                ast::UnionLeg::TablePattern(_) | ast::UnionLeg::QualifiedTable(_) => continue,
            });
        }
        shown
    }

    /// What the table of a `let` shows.
    fn named(&mut self, name: Option<SyntaxToken>) -> BTreeSet<String> {
        let Some(of) = name.and_then(|name| let_of(&name)) else {
            return BTreeSet::new();
        };
        let at = of.syntax().text_range().start();
        if let Some(shown) = self.lets.get(&at) {
            return shown.clone();
        }
        if self.depth == DEEPEST_LET {
            return BTreeSet::new();
        }
        self.depth += 1;
        let value = match of.value() {
            Some(LetValue::FunctionDefinition(of)) => of.body(),
            value => value,
        };
        let shown = match value {
            Some(LetValue::TabularExpression(of)) => self.whole(Some(of)),
            Some(LetValue::Expr(of)) => self.value(&of),
            Some(LetValue::FunctionDefinition(_)) | None => BTreeSet::new(),
        };
        self.depth -= 1;
        self.lets.insert(at, shown.clone());
        shown
    }

    /// A table that is written as a value: `let t = u;`, `let t = f();`.
    fn value(&mut self, of: &Expr) -> BTreeSet<String> {
        match bare(of) {
            Expr::NameRef(of) => self.named(of.name()),
            Expr::FunctionCall(of) => self.named(of.name()),
            _ => BTreeSet::new(),
        }
    }

    fn stages(
        &mut self,
        of: impl Iterator<Item = TabularOperator>,
        end: TextSize,
        shown: &mut BTreeSet<String>,
    ) {
        for stage in of.take_while(|stage| stage.syntax().text_range().start() < end) {
            self.stage(&stage, shown);
        }
    }

    fn stage(&mut self, of: &TabularOperator, shown: &mut BTreeSet<String>) {
        use TabularOperator as O;
        match of {
            O::ProjectAwayOperator(of) => {
                let gone: Vec<_> = of.column_refs().collect();
                shown.retain(|name| !gone.iter().any(|one| is_of(one, name)));
            }
            O::ProjectKeepOperator(of) => {
                let kept: Vec<_> = of.column_refs().collect();
                shown.retain(|name| kept.iter().any(|one| is_of(one, name)));
            }
            O::ProjectRenameOperator(of) => {
                let (old, new): (Vec<_>, Vec<_>) =
                    of.rename_items().map(|one| (one.old(), one.new())).unzip();
                shown.retain(|name| !old.iter().flatten().any(|one| is_of(one, name)));
                shown.extend(
                    new.iter()
                        .flatten()
                        .flat_map(|one| columns_in(one.syntax())),
                );
            }
            // What these give is known, but for the columns that a `*` stands for.
            O::ProjectOperator(_) | O::DistinctOperator(_) | O::SummarizeOperator(_)
                if !has_star(of.syntax()) =>
            {
                shown.clear();
            }
            O::UnionOperator(of) => shown.extend(self.legs(of)),
            O::JoinOperator(join) => {
                let kind = option(join.operator_options(), "kind").unwrap_or_default();
                let (left, right) = match kind.as_str() {
                    "leftsemi" | "leftanti" | "anti" | "leftantisemi" => (true, false),
                    "rightsemi" | "rightanti" | "rightantisemi" => (false, true),
                    _ => (true, true),
                };
                self.beside(of.syntax(), join.tabular_source(), (left, right), shown);
            }
            O::LookupOperator(lookup) => {
                self.beside(of.syntax(), lookup.tabular_source(), (true, true), shown);
            }
            O::MvApplyOperator(apply) => {
                shown.extend(columns_in(of.syntax()));
                if let Some(inner) = apply.subquery() {
                    let mut within = BTreeSet::new();
                    let end = inner.syntax().text_range().end();
                    self.stages(inner.tabular_operators(), end, &mut within);
                    shown.extend(within);
                }
            }
            _ => shown.extend(columns_in(of.syntax())),
        }
    }

    /// A `join` or `lookup`: what each side shows that gives its columns.
    fn beside(
        &mut self,
        stage: &SyntaxNode,
        other: Option<ast::TabularSource>,
        (left, right): (bool, bool),
        shown: &mut BTreeSet<String>,
    ) {
        if !left {
            shown.clear();
        }
        if right && let Some(source) = other.and_then(|of| of.tabular_primary()) {
            shown.extend(self.source(&source));
        }
        shown.extend(columns_in(stage));
        for side in [(left, "$left"), (right, "$right")] {
            if side.0 {
                shown.extend(keys_of(stage, side.1));
            }
        }
    }
}

/// The nodes of a stage or a value that read its own rows: none of a subquery or another table.
fn own_nodes(of: &SyntaxNode) -> impl Iterator<Item = SyntaxNode> {
    let mut walk = of.preorder();
    std::iter::from_fn(move || {
        loop {
            let WalkEvent::Enter(node) = walk.next()? else {
                continue;
            };
            let kind = node.kind();
            if ast::TabularExpression::can_cast(kind)
                || ast::TabularSource::can_cast(kind)
                || ast::Subquery::can_cast(kind)
            {
                walk.skip_subtree();
                continue;
            }
            return Some(node);
        }
    })
}

/// The names of columns that a stage or a value reads.
fn columns_in(of: &SyntaxNode) -> BTreeSet<String> {
    own_nodes(of)
        .filter_map(ast::NameRef::cast)
        .filter_map(|of| of.name())
        .filter(|name| let_of(name).is_none())
        .map(|name| name_of(&name))
        .collect()
}

/// The keys of one side of a `join`: `k` of `$left.k`.
fn keys_of(of: &SyntaxNode, side: &str) -> Vec<String> {
    own_nodes(of)
        .filter_map(ast::MemberExpr::cast)
        .filter(|of| of.object().is_some_and(|of| of.syntax().text() == side))
        .filter_map(|of| of.member())
        .map(|name| name_of(&name))
        .collect()
}

fn has_star(of: &SyntaxNode) -> bool {
    own_nodes(of)
        .any(|node| ast::StarArg::can_cast(node.kind()) || ast::StarExpr::can_cast(node.kind()))
}

/// Whether a name or a pattern of columns is of this one.
fn is_of(one: &ColumnRef, name: &str) -> bool {
    match one {
        ColumnRef::NameRef(of) => of.name().is_some_and(|of| name_of(&of) == name),
        ColumnRef::ColumnPattern(of) => like(&of.syntax().text().to_string(), name),
    }
}

/// The `let` that a name stands for: the last one before it that it can see.
fn let_of(name: &SyntaxToken) -> Option<ast::LetStatement> {
    let (text, at) = (name_of(name), name.text_range().start());
    let mut scopes = name.parent_ancestors().filter(|around| {
        ast::SourceFile::can_cast(around.kind()) || ast::FunctionDefinition::can_cast(around.kind())
    });
    scopes.find_map(|around| {
        around
            .children()
            .take_while(|one| one.text_range().end() <= at)
            .filter_map(ast::LetStatement::cast)
            .filter(|one| one.name().is_some_and(|name| name_of(&name) == text))
            .last()
    })
}
