//! A function body, rewritten from `verus!` syntax to plain Rust with ghost
//! parts in macros.
//!
//! `proof { .. }` becomes `proof! { .. }`; a statement that is ghost by what
//! it is (`assert`, `assert forall`, `assume`, `reveal`, `calc!`, ..) goes in
//! `proof! { .. }`; `let ghost` and `let tracked` go in `proof_decl! { .. }`;
//! a loop's `invariant`, `decreases` and `ensures` become the attribute
//! `#[cfg_attr(verus_keep_ghost, verus_spec(..))]` on the loop. Anything the
//! rewrite cannot say outside `verus!` is a blocker, and the function stays.

#![expect(
    clippy::string_slice,
    reason = "every range is a span of the parsed source or a line start, which are char boundaries"
)]

use super::attr;
use super::source::{Edit, Source};
use proc_macro2::Span;
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Assert, AssertForall, Assume, BigAnd, BigOr, Block, Expr, ExprClosure, ExprFinal, ExprForLoop,
    ExprGetField, ExprHas, ExprHasNot, ExprIs, ExprIsNot, ExprLoop, ExprMatches, ExprUnary,
    ExprWhile, Local, RevealHide, Stmt, UnOp, View,
};

/// The macros that are ghost wherever they stand in exec code.
const GHOST_MACROS: [&str; 6] = [
    "calc",
    "assert_by_contradiction",
    "assert_seqs_equal",
    "assert_sets_equal",
    "assert_maps_equal",
    "assert_multisets_equal",
];

/// Rewrites one body, collecting its edits.
pub struct Body<'a> {
    src: &'a Source<'a>,
    /// What to change, in the coordinates of the whole source.
    pub edits: Vec<Edit>,
    /// Why the function cannot move, when it cannot.
    pub blockers: Vec<String>,
    /// Whether a loop attribute was written (the crate then needs
    /// `proc_macro_hygiene` under Verus).
    pub loops: bool,
}

impl<'a> Body<'a> {
    /// A rewriter over `src`.
    pub fn new(src: &'a Source<'a>) -> Self {
        Self {
            src,
            edits: Vec::new(),
            blockers: Vec::new(),
            loops: false,
        }
    }

    /// Rewrites the statements of `block`.
    pub fn rewrite(&mut self, block: &Block) {
        self.visit_block(block);
    }

    fn block(&mut self, why: impl Into<String>) {
        let why = why.into();
        if !self.blockers.contains(&why) {
            self.blockers.push(why);
        }
    }

    /// The clause text and the attribute of a loop, and the edit that takes
    /// the clauses out of its head.
    #[allow(clippy::too_many_arguments)]
    fn loop_spec(
        &mut self,
        what: &str,
        start: usize,
        head_end: usize,
        clauses: &[Option<usize>],
        body_open: Span,
        iter_name: Option<(usize, usize, String)>,
        invariant_ensures: bool,
    ) {
        let clause_start = clauses.iter().flatten().min().copied();
        if invariant_ensures {
            self.block(format!("`invariant_ensures` on a `{what}` loop"));
            return;
        }
        let Some(body_open) = self.src.span(body_open).map(|r| r.start) else {
            self.block(format!("a `{what}` loop whose body has no position"));
            return;
        };
        let Some(clause_start) = clause_start else {
            if iter_name.is_some() {
                self.block("a named `for` iterator without a loop contract");
            }
            return;
        };
        let text = self.src.text;
        if !text[head_end..clause_start].trim().is_empty() {
            self.block(format!(
                "a comment between a `{what}` loop and its contract"
            ));
            return;
        }
        let end = clause_start + text[clause_start..body_open].trim_end().len();
        let indent = self.src.indent_of(start);
        let region_start = if self.src.starts_line(clause_start) {
            self.src.line_start(clause_start)
        } else {
            clause_start
        };
        let region = if region_start == clause_start {
            format!("{indent}    {}", &text[clause_start..end])
        } else {
            text[region_start..end].to_string()
        };
        let pattern = iter_name.as_ref().map(|(_, _, name)| name.as_str());
        let attribute = attr::contract_attr(
            "#[cfg_attr(verus_keep_ghost, verus_spec(",
            "))]",
            pattern,
            &region,
            indent,
        );
        let attribute = if self.src.starts_line(start) {
            format!("{attribute}\n{indent}")
        } else if attribute.contains('\n') {
            self.block(format!(
                "a `{what}` loop with a long contract that does not start a line"
            ));
            return;
        } else {
            format!("{attribute} ")
        };
        self.edits.push(Edit::replace(head_end..body_open, " "));
        if let Some((from, to, _)) = iter_name {
            self.edits.push(Edit::replace(from..to, ""));
        }
        self.edits.push(Edit::insert(start, attribute));
        self.loops = true;
    }

    /// A statement that is ghost, in `macro_name! { .. }`.
    fn wrap(&mut self, macro_name: &str, range: std::ops::Range<usize>) {
        let text = self.src.slice(&range);
        let replacement = if text.contains('\n') && self.src.starts_line(range.start) {
            let indent = self.src.indent_of(range.start);
            let inner: Vec<String> = text
                .lines()
                .enumerate()
                .map(|(at, line)| {
                    if at == 0 || line.is_empty() {
                        line.to_string()
                    } else {
                        format!("    {line}")
                    }
                })
                .collect();
            format!(
                "{macro_name}! {{\n{indent}    {}\n{indent}}}",
                inner.join("\n")
            )
        } else {
            format!("{macro_name}! {{ {text} }}")
        };
        self.edits.push(Edit::replace(range, replacement));
    }

    fn stmt(&mut self, stmt: &'_ Stmt) {
        match stmt {
            Stmt::Local(local) if local.ghost.is_some() || local.tracked.is_some() => {
                match self.src.range(local) {
                    Some(range) => self.wrap("proof_decl", range),
                    None => self.block("a ghost `let` with no position"),
                }
            }
            Stmt::Expr(expr, semi) => match expr {
                Expr::Unary(ExprUnary {
                    op: UnOp::Proof(token),
                    ..
                }) => match self.src.span(token.span) {
                    Some(range) => self.edits.push(Edit::replace(range, "proof!")),
                    None => self.block("a `proof` block with no position"),
                },
                Expr::Assert(_) | Expr::AssertForall(_) | Expr::Assume(_) | Expr::RevealHide(_) => {
                    let Some(mut range) = self.src.range(expr) else {
                        self.block("a ghost statement with no position");
                        return;
                    };
                    if let Some(semi) = semi
                        && let Some(end) = self.src.span(semi.span).map(|r| r.end)
                    {
                        range.end = end;
                    }
                    self.wrap("proof", range);
                }
                other => self.visit_expr(other),
            },
            Stmt::Macro(mac) => {
                let name = mac
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if GHOST_MACROS.contains(&name.as_str()) {
                    match self.src.range(mac) {
                        Some(range) => self.wrap("proof", range),
                        None => self.block("a ghost macro with no position"),
                    }
                } else {
                    self.visit_stmt_macro(mac);
                }
            }
            Stmt::Item(item) => {
                let what = match item {
                    verus_syn::Item::BroadcastUse(_) => "`broadcast use` in a body",
                    _ => "an item inside the body",
                };
                self.block(what);
            }
            other @ Stmt::Local(_) => visit::visit_stmt(self, other),
        }
    }
}

impl<'ast> Visit<'ast> for Body<'_> {
    fn visit_block(&mut self, block: &'ast Block) {
        for stmt in &block.stmts {
            self.stmt(stmt);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast ExprWhile) {
        self.check_loop_attrs(&node.attrs);
        let (Some(whole), Some(cond)) = (self.src.range(node), self.src.range(&*node.cond)) else {
            self.block("a `while` loop with no position");
            return;
        };
        let start = node
            .label
            .as_ref()
            .and_then(|label| self.src.range(label))
            .map_or(whole.start, |label| label.start.min(whole.start));
        let clauses = [
            first(self.src, node.invariant_except_break.as_ref()),
            first(self.src, node.invariant.as_ref()),
            first(self.src, node.ensures.as_ref()),
            first(self.src, node.decreases.as_ref()),
        ];
        self.loop_spec(
            "while",
            start,
            cond.end,
            &clauses,
            node.body.brace_token.span.open(),
            None,
            node.invariant_ensures.is_some(),
        );
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
    }

    fn visit_expr_loop(&mut self, node: &'ast ExprLoop) {
        self.check_loop_attrs(&node.attrs);
        let (Some(whole), Some(token)) =
            (self.src.range(node), self.src.span(node.loop_token.span))
        else {
            self.block("a `loop` with no position");
            return;
        };
        let start = node
            .label
            .as_ref()
            .and_then(|label| self.src.range(label))
            .map_or(whole.start, |label| label.start.min(whole.start));
        let clauses = [
            first(self.src, node.invariant_except_break.as_ref()),
            first(self.src, node.invariant.as_ref()),
            first(self.src, node.ensures.as_ref()),
            first(self.src, node.decreases.as_ref()),
        ];
        self.loop_spec(
            "loop",
            start,
            token.end,
            &clauses,
            node.body.brace_token.span.open(),
            None,
            node.invariant_ensures.is_some(),
        );
        self.visit_block(&node.body);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast ExprForLoop) {
        self.check_loop_attrs(&node.attrs);
        let (Some(whole), Some(expr)) = (self.src.range(node), self.src.range(&*node.expr)) else {
            self.block("a `for` loop with no position");
            return;
        };
        let start = node
            .label
            .as_ref()
            .and_then(|label| self.src.range(label))
            .map_or(whole.start, |label| label.start.min(whole.start));
        let clauses = [
            first(self.src, node.invariant_except_break.as_ref()),
            first(self.src, node.invariant.as_ref()),
            first(self.src, node.ensures.as_ref()),
            first(self.src, node.decreases.as_ref()),
        ];
        let name = node.expr_name.as_ref().and_then(|named| {
            let ident = self.src.span(named.0.span())?;
            Some((ident.start, expr.start, named.0.to_string()))
        });
        self.loop_spec(
            "for",
            start,
            expr.end,
            &clauses,
            node.body.brace_token.span.open(),
            name,
            false,
        );
        self.visit_expr(&node.expr);
        self.visit_block(&node.body);
    }

    fn visit_expr_closure(&mut self, node: &'ast ExprClosure) {
        if node.requires.is_some()
            || node.ensures.is_some()
            || node.invariants.is_some()
            || node.proof_fn.is_some()
        {
            self.block("a closure with a contract");
        }
        visit::visit_expr_closure(self, node);
    }

    fn visit_expr_unary(&mut self, node: &'ast ExprUnary) {
        match node.op {
            UnOp::Proof(_) => self.block("a `proof` block that is not a statement"),
            UnOp::Forall(_) | UnOp::Exists(_) | UnOp::Choose(_) => {
                self.block("a quantifier in exec code");
            }
            _ => visit::visit_expr_unary(self, node),
        }
    }

    fn visit_local(&mut self, node: &'ast Local) {
        visit::visit_local(self, node);
    }

    fn visit_attribute(&mut self, attr: &'ast verus_syn::Attribute) {
        match attr::classify(self.src, attr) {
            attr::Kind::Verify(name) => {
                self.block(format!("`#[verifier::{name}]` inside the body"));
            }
            attr::Kind::Blocked(what) => self.block(format!("`{what}` inside the body")),
            attr::Kind::Doc | attr::Kind::Keep => {}
        }
    }

    fn visit_assert(&mut self, _: &'ast Assert) {
        self.block("a ghost `assert` outside a statement");
    }
    fn visit_assert_forall(&mut self, _: &'ast AssertForall) {
        self.block("a ghost `assert forall` outside a statement");
    }
    fn visit_assume(&mut self, _: &'ast Assume) {
        self.block("an `assume` outside a statement");
    }
    fn visit_reveal_hide(&mut self, _: &'ast RevealHide) {
        self.block("a `reveal` outside a statement");
    }
    fn visit_view(&mut self, _: &'ast View) {
        self.block("a view `@` in exec code");
    }
    fn visit_big_and(&mut self, _: &'ast BigAnd) {
        self.block("`&&&` in exec code");
    }
    fn visit_big_or(&mut self, _: &'ast BigOr) {
        self.block("`|||` in exec code");
    }
    fn visit_expr_is(&mut self, _: &'ast ExprIs) {
        self.block("`is` in exec code");
    }
    fn visit_expr_is_not(&mut self, _: &'ast ExprIsNot) {
        self.block("`!is` in exec code");
    }
    fn visit_expr_has(&mut self, _: &'ast ExprHas) {
        self.block("`has` in exec code");
    }
    fn visit_expr_has_not(&mut self, _: &'ast ExprHasNot) {
        self.block("`!has` in exec code");
    }
    fn visit_expr_matches(&mut self, _: &'ast ExprMatches) {
        self.block("`matches` in exec code");
    }
    fn visit_expr_get_field(&mut self, _: &'ast ExprGetField) {
        self.block("`->` in exec code");
    }
    fn visit_expr_final(&mut self, _: &'ast ExprFinal) {
        self.block("`final` in exec code");
    }
}

impl Body<'_> {
    fn check_loop_attrs(&mut self, attrs: &[verus_syn::Attribute]) {
        for attr in attrs {
            if let attr::Kind::Verify(_) | attr::Kind::Blocked(_) = attr::classify(self.src, attr) {
                self.block("a `#[verifier::..]` attribute on a loop");
            }
        }
    }
}

/// Where a clause starts.
fn first(src: &Source<'_>, clause: Option<&impl quote::ToTokens>) -> Option<usize> {
    clause.and_then(|c| src.range(c)).map(|r| r.start)
}
