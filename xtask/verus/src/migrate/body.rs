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
use super::source::{Edit, Source, remove_list_items};
use super::world::Ctx;
use proc_macro2::Span;
use std::ops::Range;
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Assert, AssertForall, Assume, BigAnd, BigOr, Block, Expr, ExprClosure, ExprFinal, ExprForLoop,
    ExprGetField, ExprHas, ExprHasNot, ExprIs, ExprIsNot, ExprLoop, ExprMatches, ExprUnary,
    ExprWhile, Local, RevealHide, Stmt, UnOp, View,
};
use verus_syn::{ExprAssign, ExprCall, ExprField, ExprMethodCall, ExprStruct, Member, PatStruct};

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
    ctx: &'a Ctx,
    /// The type of the `impl` the function is in, for `Self { .. }`.
    self_name: Option<String>,
    /// The start of the expression that a parent needs in parentheses if it
    /// is rewritten into an attribute form.
    paren_at: Option<usize>,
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
    pub fn new(src: &'a Source<'a>, ctx: &'a Ctx, self_name: Option<String>) -> Self {
        Self {
            src,
            ctx,
            self_name,
            paren_at: None,
            edits: Vec::new(),
            blockers: Vec::new(),
            loops: false,
        }
    }

    /// Rewrites the statements of `block`.
    pub fn rewrite(&mut self, block: &Block) {
        self.visit_block(block);
    }

    fn block_at(&mut self, node: &impl quote::ToTokens, why: impl Into<String>) {
        let line = self
            .src
            .range(node)
            .map_or(0, |range| self.src.line_of(range.start));
        self.block(format!("{} (line {line})", why.into()));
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
        let region = attr::loop_clauses_in_order(&region);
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
            Stmt::Local(local) if self.local_site(local) => {}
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
                Expr::Assign(assign) if self.assigns_ghost_field(assign) => {
                    let Some(mut range) = self.src.range(expr) else {
                        self.block("a ghost field assignment with no position");
                        return;
                    };
                    if let Some(semi) = semi
                        && let Some(end) = self.src.span(semi.span).map(|r| r.end)
                    {
                        range.end = end;
                    }
                    self.wrap("proof", range);
                }
                other => {
                    if !self.stmt_site(other) {
                        self.visit_expr(other);
                    }
                }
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
            Stmt::Item(item @ verus_syn::Item::BroadcastUse(_)) => match self.src.range(item) {
                Some(range) => self.wrap("proof", range),
                None => self.block("a `broadcast use` with no position"),
            },
            Stmt::Item(_) => self.block("an item inside the body"),
            other @ Stmt::Local(_) => visit::visit_stmt(self, other),
        }
    }
}

/// A call or literal whose ghost parts move into a `with` clause.
struct Site {
    /// Where the expression starts.
    start: usize,
    /// Where it ends.
    end: usize,
    /// The ghost inputs, as written, comma separated.
    inputs: Vec<String>,
    /// What takes them out of the expression.
    edits: Vec<Edit>,
    /// The parts of the expression that stay, to be rewritten themselves.
    keep: Vec<usize>,
}

impl Body<'_> {
    /// Whether `expr` is `Ghost(..)` or `Tracked(..)`.
    fn is_wrapper_call(expr: &Expr) -> bool {
        let Expr::Call(call) = expr else {
            return false;
        };
        let Expr::Path(path) = &*call.func else {
            return false;
        };
        path.path
            .get_ident()
            .is_some_and(|name| name == "Ghost" || name == "Tracked")
    }

    fn list_site(
        &mut self,
        node_range: &Range<usize>,
        args: &[&Expr],
        open_end: usize,
        close_start: usize,
    ) -> Option<Site> {
        let flags: Vec<bool> = args.iter().map(|arg| Self::is_wrapper_call(arg)).collect();
        if !flags.contains(&true) {
            return None;
        }
        let mut ranges = Vec::new();
        for arg in args {
            ranges.push(self.src.range(*arg)?);
        }
        let Some(edits) = remove_list_items(self.src, &ranges, &flags, open_end, close_start)
        else {
            self.block("a comment among the arguments of a call with ghost arguments");
            return None;
        };
        let inputs = ranges
            .iter()
            .zip(&flags)
            .filter(|(_, ghost)| **ghost)
            .map(|(range, _)| self.src.slice(range).to_string())
            .collect();
        let keep = flags
            .iter()
            .enumerate()
            .filter(|(_, ghost)| !**ghost)
            .map(|(at, _)| at)
            .collect();
        Some(Site {
            start: node_range.start,
            end: node_range.end,
            inputs,
            edits,
            keep,
        })
    }

    fn call_site(&mut self, node: &ExprCall) -> Option<Site> {
        let Expr::Path(path) = &*node.func else {
            return None;
        };
        let name = path.path.segments.last()?.ident.to_string();
        if !self.ctx.with_fns.contains(&name) {
            return None;
        }
        let range = self.src.range(node)?;
        let open = self.src.span(node.paren_token.span.open())?.end;
        let close = self.src.span(node.paren_token.span.close())?.start;
        let args: Vec<&Expr> = node.args.iter().collect();
        self.list_site(&range, &args, open, close)
    }

    fn method_site(&mut self, node: &ExprMethodCall) -> Option<Site> {
        if !self.ctx.with_fns.contains(&node.method.to_string()) {
            return None;
        }
        let range = self.src.range(node)?;
        let open = self.src.span(node.paren_token.span.open())?.end;
        let close = self.src.span(node.paren_token.span.close())?.start;
        let args: Vec<&Expr> = node.args.iter().collect();
        self.list_site(&range, &args, open, close)
    }

    fn struct_site(&mut self, node: &ExprStruct) -> Option<Site> {
        let last = node.path.segments.last()?.ident.to_string();
        let name = if last == "Self" {
            self.self_name.clone()?
        } else {
            last
        };
        let ghosts = self.ctx.structs.get(&name)?;
        let flags: Vec<bool> = node
            .fields
            .iter()
            .map(|field| matches!(&field.member, Member::Named(id) if ghosts.contains(&id.to_string())))
            .collect();
        if !flags.contains(&true) {
            return None;
        }
        if node.rest.is_some() {
            self.block(format!("a `{name}` literal with `..` and ghost fields"));
            return None;
        }
        let range = self.src.range(node)?;
        let open = self.src.span(node.brace_token.span.open())?.end;
        let close = self.src.span(node.brace_token.span.close())?.start;
        let mut ranges = Vec::new();
        let mut inputs = Vec::new();
        let mut keep = Vec::new();
        for (at, (field, ghost)) in node.fields.iter().zip(&flags).enumerate() {
            let range = self.src.range(field)?;
            if *ghost {
                if field.colon_token.is_none() || !Self::is_wrapper_call(&field.expr) {
                    self.block(format!(
                        "a ghost field of `{name}` that is not `Ghost(..)` or `Tracked(..)` in a literal"
                    ));
                    return None;
                }
                inputs.push(self.src.slice(&range).to_string());
            } else {
                keep.push(at);
            }
            ranges.push(range);
        }
        let Some(edits) = remove_list_items(self.src, &ranges, &flags, open, close) else {
            self.block("a comment among the fields of a literal with ghost fields");
            return None;
        };
        Some(Site {
            start: range.start,
            end: range.end,
            inputs,
            edits,
            keep,
        })
    }

    fn site_of(&mut self, expr: &Expr) -> Option<Site> {
        match expr {
            Expr::Call(node) => self.call_site(node),
            Expr::MethodCall(node) => self.method_site(node),
            Expr::Struct(node) => self.struct_site(node),
            _ => None,
        }
    }

    /// Visits what stays of a site's expression.
    fn walk_site(&mut self, expr: &Expr, keep: &[usize]) {
        match expr {
            Expr::Call(node) => {
                self.visit_expr(&node.func);
                for (at, arg) in node.args.iter().enumerate() {
                    if keep.contains(&at) {
                        self.visit_expr(arg);
                    }
                }
            }
            Expr::MethodCall(node) => {
                self.paren_at = self.src.range(&*node.receiver).map(|r| r.start);
                self.visit_expr(&node.receiver);
                for (at, arg) in node.args.iter().enumerate() {
                    if keep.contains(&at) {
                        self.visit_expr(arg);
                    }
                }
            }
            Expr::Struct(node) => {
                for (at, field) in node.fields.iter().enumerate() {
                    if keep.contains(&at) {
                        self.visit_expr(&field.expr);
                    }
                }
            }
            _ => {}
        }
    }

    /// Writes a site at the front of its statement (`proof_with!`), or on
    /// the expression itself.
    fn emit(&mut self, site: &Site, statement: Option<usize>) {
        self.edits.extend(site.edits.iter().cloned());
        let inputs = site.inputs.join(", ");
        if let Some(at) = statement {
            let indent = self.src.indent_of(at);
            self.edits.push(Edit::insert(
                at,
                format!("proof_with! {{ {inputs} }}\n{indent}"),
            ));
        } else {
            let wrap = self.paren_at.take() == Some(site.start);
            let open = if wrap { "(" } else { "" };
            self.edits.push(Edit::insert(
                site.start,
                format!("{open}#[cfg_attr(verus_keep_ghost, verus_spec(with {inputs}))] "),
            ));
            if wrap {
                self.edits.push(Edit::insert(site.end, ")"));
            }
        }
        self.loops = true;
    }

    /// A `let` whose initialiser is a site: `proof_with!` before it.
    fn local_site(&mut self, local: &Local) -> bool {
        let Some(init) = &local.init else {
            return false;
        };
        if init.diverge.is_some() {
            return false;
        }
        let Some(range) = self.src.range(local) else {
            return false;
        };
        if !self.src.starts_line(range.start) {
            return false;
        }
        let Some(site) = self.site_of(&init.expr) else {
            return false;
        };
        self.emit(&site, Some(range.start));
        self.walk_site(&init.expr, &site.keep);
        true
    }

    /// An expression statement that is a site: `proof_with!` before it.
    fn stmt_site(&mut self, expr: &Expr) -> bool {
        let Some(range) = self.src.range(expr) else {
            return false;
        };
        if !self.src.starts_line(range.start) {
            return false;
        }
        let Some(site) = self.site_of(expr) else {
            return false;
        };
        self.emit(&site, Some(range.start));
        self.walk_site(expr, &site.keep);
        true
    }

    /// An assignment to a ghost field of a struct that moves.
    fn assigns_ghost_field(&mut self, assign: &ExprAssign) -> bool {
        let Expr::Field(ExprField {
            member: Member::Named(name),
            ..
        }) = &*assign.left
        else {
            return false;
        };
        let name = name.to_string();
        if !self.ctx.is_ghost_field(&name) {
            return false;
        }
        if self.ctx.is_only_ghost_field(&name) {
            return true;
        }
        self.block_at(
            assign,
            format!("an assignment to `{name}`, a ghost field of one struct and an exec field of another"),
        );
        false
    }

    /// The node `expr` is a site, in a position that is not a statement.
    fn nested_site(&mut self, expr: &Expr) -> bool {
        let Some(site) = self.site_of(expr) else {
            return false;
        };
        self.emit(&site, None);
        self.walk_site(expr, &site.keep);
        true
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

    fn visit_expr(&mut self, node: &'ast Expr) {
        match node {
            Expr::Call(_) | Expr::MethodCall(_) | Expr::Struct(_) => {
                if !self.nested_site(node) {
                    if let Expr::MethodCall(call) = node {
                        self.paren_at = self.src.range(&*call.receiver).map(|r| r.start);
                    }
                    visit::visit_expr(self, node);
                }
            }
            Expr::Field(field) => {
                if let Member::Named(name) = &field.member
                    && self.ctx.is_only_ghost_field(&name.to_string())
                {
                    self.block_at(node, format!("the ghost field `{name}` read in exec code"));
                    return;
                }
                self.paren_at = self.src.range(&*field.base).map(|r| r.start);
                visit::visit_expr(self, node);
            }
            Expr::Index(index) => {
                self.paren_at = self.src.range(&*index.expr).map(|r| r.start);
                visit::visit_expr(self, node);
            }
            Expr::Try(inner) => {
                self.paren_at = self.src.range(&*inner.expr).map(|r| r.start);
                visit::visit_expr(self, node);
            }
            Expr::Reference(inner) => {
                self.paren_at = self.src.range(&*inner.expr).map(|r| r.start);
                visit::visit_expr(self, node);
            }
            Expr::Unary(inner) => {
                self.paren_at = self.src.range(&*inner.expr).map(|r| r.start);
                visit::visit_expr(self, node);
            }
            _ => visit::visit_expr(self, node),
        }
    }

    fn visit_pat_struct(&mut self, node: &'ast PatStruct) {
        if let Some(last) = node.path.segments.last()
            && let Some(ghosts) = self.ctx.structs.get(&last.ident.to_string())
            && node.fields.iter().any(
                |field| matches!(&field.member, Member::Named(id) if ghosts.contains(&id.to_string())),
            )
        {
            self.block_at(node, "a pattern that names a ghost field");
        }
        visit::visit_pat_struct(self, node);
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
    fn visit_view(&mut self, node: &'ast View) {
        self.block_at(node, "a view `@` in exec code");
    }
    fn visit_big_and(&mut self, node: &'ast BigAnd) {
        self.block_at(node, "`&&&` in exec code");
    }
    fn visit_big_or(&mut self, node: &'ast BigOr) {
        self.block_at(node, "`|||` in exec code");
    }
    fn visit_expr_is(&mut self, node: &'ast ExprIs) {
        self.block_at(node, "`is` in exec code");
    }
    fn visit_expr_is_not(&mut self, node: &'ast ExprIsNot) {
        self.block_at(node, "`!is` in exec code");
    }
    fn visit_expr_has(&mut self, node: &'ast ExprHas) {
        self.block_at(node, "`has` in exec code");
    }
    fn visit_expr_has_not(&mut self, node: &'ast ExprHasNot) {
        self.block_at(node, "`!has` in exec code");
    }
    fn visit_expr_matches(&mut self, node: &'ast ExprMatches) {
        self.block_at(node, "`matches` in exec code");
    }
    fn visit_expr_get_field(&mut self, node: &'ast ExprGetField) {
        self.block_at(node, "`->` in exec code");
    }
    fn visit_expr_final(&mut self, node: &'ast ExprFinal) {
        self.block_at(node, "`final` in exec code");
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
