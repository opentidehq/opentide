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
use super::source::{Edit, Source, has_comment, remove_list_items};
use super::world::{Ctx, FnShape};
use proc_macro2::Span;
use std::collections::{BTreeMap, BTreeSet};
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Assert, AssertForall, Assume, BigAnd, BigOr, Block, Expr, ExprClosure, ExprFinal, ExprForLoop,
    ExprGetField, ExprHas, ExprHasNot, ExprIs, ExprIsNot, ExprLoop, ExprMatches, ExprUnary,
    ExprWhile, Local, ReturnType, RevealHide, Stmt, UnOp, View,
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

/// A call that may be of a trait method with ghost parts.
#[derive(Debug, Clone, Copy)]
enum TraitCall {
    /// It can be a call to a function outside the trait too.
    Ambiguous,
    /// A ghost argument is a plain expression, which a normal build may not
    /// have.
    Unmarked,
    /// Every ghost argument says so: Verus syntax can write the call.
    Verus,
}

/// Rewrites one body, collecting its edits.
pub struct Body<'a> {
    src: &'a Source<'a>,
    ctx: &'a Ctx,
    /// The type of the `impl` the function is in, for `Self { .. }`.
    self_name: Option<String>,
    /// What to change, in the coordinates of the whole source.
    pub edits: Vec<Edit>,
    /// Why the function cannot move, when it cannot.
    pub blockers: Vec<String>,
    /// The first of them that a call to a trait method's name gave.
    pub trait_blocker: Option<String>,
    /// Whether a loop attribute was written (the crate then needs
    /// `proc_macro_hygiene` under Verus).
    pub loops: bool,
    /// The ghost references and ghost locals in scope (`reads: &mut
    /// Ghost<int>`, `let mut taken: Ghost<int>`): an assignment to one is a
    /// ghost statement.
    pub ghost_names: BTreeSet<String>,
    /// How many elements the function's result tuple has, when its last is
    /// a `Ghost<..>`.
    pub ghost_result: Option<usize>,
    /// Whether the function returns a `Ghost<..>` alone, so each `Ghost(..)`
    /// it builds goes in `verus_exec_expr!`.
    pub ghost_value: bool,
    /// The closures with a contract that are written where they are: the
    /// arguments of a call, by where they start and end.
    inline_closures: BTreeSet<(usize, usize)>,
    /// The result tuples at the function's exits (where each starts), and
    /// whether each is the last expression of a block.
    result_tuples: BTreeMap<usize, bool>,
    /// The calls with ghost arguments that were taken out of their statement
    /// into a `let` of their own, by where they were.
    hoisted: BTreeSet<(usize, usize)>,
    /// How many temporaries the function has.
    temps: usize,
}

impl<'a> Body<'a> {
    /// A rewriter over `src`.
    pub fn new(src: &'a Source<'a>, ctx: &'a Ctx, self_name: Option<String>) -> Self {
        Self {
            src,
            ctx,
            self_name,
            edits: Vec::new(),
            blockers: Vec::new(),
            trait_blocker: None,
            loops: false,
            ghost_names: BTreeSet::new(),
            ghost_result: None,
            ghost_value: false,
            inline_closures: BTreeSet::new(),
            result_tuples: BTreeMap::new(),
            hoisted: BTreeSet::new(),
            temps: 0,
        }
    }

    /// Rewrites the statements of `block`.
    pub fn rewrite(&mut self, block: &Block) {
        if self.ghost_result.is_some() {
            self.result_tail_block(block);
            ResultExits::find(self, block);
        }
        let headers = self.hide_header(block);
        for stmt in &block.stmts[headers..] {
            self.stmt(stmt);
        }
    }

    /// The `hide(f);` statements that start a body are Verus headers, which
    /// `proof!` cannot hold (and `verus_syn` prints without their `hide`):
    /// they stay as they are written, together, in one `verus_exec_expr!`
    /// that is the first statement. How many statements it took.
    fn hide_header(&mut self, block: &Block) -> usize {
        let mut hides = Vec::new();
        let mut whole: Option<std::ops::Range<usize>> = None;
        for stmt in &block.stmts {
            let Stmt::Expr(expr @ Expr::RevealHide(hidden), Some(semi)) = stmt else {
                break;
            };
            // `verus_syn` prints a `hide` without its keyword, so the range
            // of the statement starts at the keyword's own span.
            let Some(keyword) = hidden.hide_token else {
                break;
            };
            let (Some(rest), Some(keyword), Some(end)) = (
                self.src.range(expr),
                self.src.span(keyword.span),
                self.src.span(semi.span),
            ) else {
                break;
            };
            let range = keyword.start..rest.end;
            if let Some(before) = &whole
                && !self.src.text[before.end..range.start].trim().is_empty()
            {
                self.block("a comment between two `hide` statements");
            }
            whole = Some(whole.map_or(range.start, |w| w.start)..end.end);
            hides.push(self.src.slice(&(range.start..end.end)).to_string());
        }
        let Some(whole) = whole else {
            return 0;
        };
        let text = if let [one] = hides.as_slice() {
            format!("verus_exec_expr! {{ {{ {one} }} }};")
        } else {
            let indent = self.src.indent_of(whole.start);
            let line = format!("\n{indent}    ");
            let lines = hides.join(&line);
            format!("verus_exec_expr! {{ {{{line}{lines}\n{indent}}} }};")
        };
        self.edits.push(Edit::replace(whole, text));
        hides.len()
    }

    /// `expr`, which only Verus syntax can write, in `verus_exec_expr!`.
    fn exec_expr(&mut self, expr: &Expr) {
        let Some(range) = self.src.range(expr) else {
            self.block("an expression with ghost parts that has no position");
            return;
        };
        self.edits
            .push(Edit::insert(range.start, "verus_exec_expr!("));
        self.edits.push(Edit::insert(range.end, ")"));
    }

    /// What a call that may be of a trait method with ghost parts is, when
    /// `expr` is one: its name, and whether it can be written.
    fn trait_call(&self, expr: &Expr) -> Option<(String, TraitCall)> {
        let (name, args, method): (String, Vec<&Expr>, bool) = match expr {
            Expr::MethodCall(node) => (node.method.to_string(), node.args.iter().collect(), true),
            Expr::Call(node) => {
                let Expr::Path(path) = &*node.func else {
                    return None;
                };
                let last = path.path.segments.last()?;
                (last.ident.to_string(), node.args.iter().collect(), false)
            }
            _ => return None,
        };
        // A method call leaves the receiver out of its arguments.
        let receiver = usize::from(method);
        let ghosts = self
            .ctx
            .trait_fns
            .get(&(name.clone(), args.len() + receiver))?;
        let wrapped = |at: &usize| {
            at.checked_sub(receiver)
                .and_then(|at| args.get(at))
                .is_none_or(|arg| Self::is_wrapper_call(arg))
        };
        let call = if self.ctx.shape_of(&name, args.len(), method).is_some()
            || self.ctx.is_stuck(&name, args.len(), method)
        {
            TraitCall::Ambiguous
        } else if ghosts.is_empty() {
            return None;
        } else if ghosts.iter().all(wrapped) {
            TraitCall::Verus
        } else {
            TraitCall::Unmarked
        };
        Some((name, call))
    }

    /// Notes the closures with a contract among a call's arguments and writes
    /// each one's contract as an attribute on it.
    fn closure_args(&mut self, expr: &Expr) {
        let args: Vec<&Expr> = match expr {
            Expr::Call(node) => node.args.iter().collect(),
            Expr::MethodCall(node) => node.args.iter().collect(),
            _ => return,
        };
        for arg in args {
            if let Expr::Closure(closure) = arg
                && (closure.requires.is_some() || closure.ensures.is_some())
                && closure.invariants.is_none()
                && closure.proof_fn.is_none()
            {
                self.closure_contract(closure);
            }
        }
    }

    /// `|a| -> (k: T) ensures .. { .. }` is
    /// `#[cfg_attr(verus_keep_ghost, verus_spec(k => ensures ..))] |a| -> T { .. }`.
    /// The result's type stays on the closure: a normal build, which does not
    /// see the attribute, would otherwise infer one of its own.
    fn closure_contract(&mut self, node: &ExprClosure) {
        let (Some(whole), Some(body)) = (self.src.range(node), self.src.range(&*node.body)) else {
            self.block("a closure with no position");
            return;
        };
        // Verus's attribute form names each parameter in a signature of its
        // own, which only a name or a typed pattern can be.
        if !node.inputs.iter().all(|input| {
            matches!(
                input.pat,
                verus_syn::Pat::Ident(_) | verus_syn::Pat::Type(_)
            )
        }) {
            self.block("a closure with a contract and a parameter pattern without a type");
            return;
        }
        let ReturnType::Type(_, tracked, named, ty) = &node.output else {
            self.block(
                "a closure with a contract and no result type: write `-> T`, which Verus needs on the attribute form",
            );
            return;
        };
        let (Some(ty), None) = (self.src.range(&**ty), tracked) else {
            self.block("a closure with a `tracked` result");
            return;
        };
        let clause_start = [
            first(self.src, node.requires.as_ref()),
            first(self.src, node.ensures.as_ref()),
        ]
        .into_iter()
        .flatten()
        .min();
        let Some(clause_start) = clause_start else {
            self.block("a closure's contract with no position");
            return;
        };
        // What the attribute names, the parentheses of a named result, and
        // where the signature ends.
        let (pattern, parens, sig_end) = match named {
            Some(named) => {
                let (paren, pat, _) = &**named;
                let (Some(pat), Some(open), Some(close)) = (
                    self.src.range(pat),
                    self.src.span(paren.span.open()),
                    self.src.span(paren.span.close()),
                ) else {
                    self.block("a closure's result with no position");
                    return;
                };
                let around = [open.end..pat.start, pat.end..ty.start, ty.end..close.start];
                if around
                    .into_iter()
                    .any(|range| self.src.text[range].contains('/'))
                {
                    self.block("a comment in a closure's named result");
                    return;
                }
                (
                    Some(self.src.slice(&pat).to_string()),
                    Some(open.start..ty.start),
                    close.end,
                )
            }
            None => (None, None, ty.end),
        };
        let text = self.src.text;
        if !text[sig_end..clause_start].trim().is_empty() {
            self.block("a comment between a closure and its contract");
            return;
        }
        let end = clause_start + text[clause_start..body.start].trim_end().len();
        let start = whole.start;
        let indent = self.src.indent_of(start);
        let region = if self.src.starts_line(clause_start) {
            text[self.src.line_start(clause_start)..end].to_string()
        } else {
            format!("{indent}    {}", &text[clause_start..end])
        };
        let attribute = attr::contract_attr(
            "#[cfg_attr(verus_keep_ghost, verus_spec(",
            "))]",
            pattern.as_deref(),
            &region,
            indent,
        );
        let attribute = if self.src.starts_line(start) {
            format!("{attribute}\n{indent}")
        } else if attribute.contains('\n') {
            self.block("a closure with a long contract that does not start a line");
            return;
        } else {
            format!("{attribute} ")
        };
        // A result's name moves into the attribute; its type stays.
        if let Some(parens) = parens {
            self.edits.push(Edit::replace(parens, ""));
        }
        self.edits.push(Edit::replace(ty.end..body.start, " "));
        self.edits.push(Edit::insert(start, attribute));
        self.inline_closures.insert((whole.start, whole.end));
        self.loops = true;
    }

    /// Notes the tuple an exit returns, or says why it cannot be written.
    fn result_exit(&mut self, expr: &Expr, in_block: bool) {
        let Some(n) = self.ghost_result else {
            return;
        };
        let Expr::Tuple(tuple) = expr else {
            self.block_at(
                expr,
                "a function with a ghost result returns something that is not a tuple ending in `Ghost(..)`",
            );
            return;
        };
        let Some(range) = self.src.range(tuple) else {
            self.block("a result tuple with no position");
            return;
        };
        if tuple.elems.len() != n {
            self.block_at(
                expr,
                "a function with a ghost result returns a tuple of another length",
            );
            return;
        }
        self.result_tuples.insert(range.start, in_block);
    }

    /// The exits at the end of a block: its last expression, and the ends of
    /// the `if`, `match` and blocks it is.
    fn result_tail_block(&mut self, block: &Block) {
        if let Some(Stmt::Expr(expr, None)) = block.stmts.last() {
            self.result_tail(expr, true);
        }
    }

    /// The exits of `expr`, which is returned.
    fn result_tail(&mut self, expr: &Expr, in_block: bool) {
        match expr {
            Expr::If(node) => {
                self.result_tail_block(&node.then_branch);
                if let Some((_, other)) = &node.else_branch {
                    self.result_tail(other, false);
                }
            }
            Expr::Block(node) => self.result_tail_block(&node.block),
            Expr::Match(node) => {
                for arm in &node.arms {
                    self.result_tail(&arm.body, false);
                }
            }
            other => self.result_exit(other, in_block),
        }
    }

    /// `f(..).0` on a call that returns `(A, Ghost<T>)`: the exec value, so
    /// `f(..)`. Whether `field` was one (and so is handled).
    fn result_field(&mut self, field: &ExprField) -> bool {
        let shape = match &*field.base {
            Expr::Call(node) => {
                let Expr::Path(path) = &*node.func else {
                    return false;
                };
                let Some(last) = path.path.segments.last() else {
                    return false;
                };
                self.ctx
                    .shape_of(&last.ident.to_string(), node.args.len(), false)
                    .cloned()
            }
            Expr::MethodCall(node) => self
                .ctx
                .shape_of(&node.method.to_string(), node.args.len(), true)
                .cloned(),
            _ => return false,
        };
        let Some(shape) = shape.filter(|shape| shape.result) else {
            return false;
        };
        let Member::Unnamed(index) = &field.member else {
            return false;
        };
        let index = index.index as usize;
        if index >= shape.exec_len {
            self.block_at(field, "the ghost value of a call, read in exec code");
            return true;
        }
        if let (Some(base), Some(whole)) = (self.src.range(&*field.base), self.src.range(field)) {
            if shape.exec_len == 1 {
                // `f(..).0` of `(A, Ghost<T>)` is `f(..)`.
                self.edits.push(Edit::replace(base.end..whole.end, ""));
            }
            self.visit_expr_no_result(&field.base);
        }
        true
    }

    /// Visits a call whose ghost result has already been dealt with.
    fn visit_expr_no_result(&mut self, expr: &Expr) {
        let Some(site) = self.site_of(expr) else {
            self.visit_expr(expr);
            return;
        };
        if !site.inputs.is_empty() || site.outputs.is_some() {
            self.block_nested(expr);
        }
        self.emit(&site, None);
        self.walk_site(expr, &site.keep);
    }

    /// A call that needs `with`, inside a larger expression: an attribute
    /// there is `stmt_expr_attributes`, which a normal build does not have.
    fn block_nested(&mut self, expr: &Expr) {
        self.block_at(
            expr,
            "a call with ghost arguments inside a larger expression (an attribute on an expression needs a nightly feature)",
        );
    }

    /// The calls with ghost arguments that a statement evaluates first, taken
    /// out of it into `let`s of their own: an attribute on an expression
    /// needs a nightly feature, and a `let` is where `proof_with!` goes. Only
    /// a call that nothing with an effect, or that it could change, is
    /// evaluated before in the statement moves: the scrutinee of a `match`
    /// or an `if`, the right side of an assignment, an argument after
    /// arguments that read variables only. A call could change what is read
    /// behind a name it is passed, a `&mut` variable being passed by its
    /// name alone, so it does not move before a field or a `*` of one.
    fn hoist(&mut self, start: usize, expr: &Expr) {
        if !self.src.starts_line(start) {
            return;
        }
        let mut walk = Hoist::default();
        self.first_sites(expr, &mut walk);
        let indent = self.src.indent_of(start);
        for found in walk.found {
            let Some(site) = self.site_of(found) else {
                return;
            };
            let Some(range) = self.src.range(found) else {
                return;
            };
            let before = (self.edits.len(), self.blockers.len());
            self.walk_site(found, &site.keep);
            if (self.edits.len(), self.blockers.len()) != before {
                self.edits.truncate(before.0);
                self.blockers.truncate(before.1);
                return;
            }
            let Some(call) = super::source::apply(self.src.text, &range, &site.edits) else {
                return;
            };
            self.temps += 1;
            let name = format!("call_{}", self.temps);
            self.hoisted.insert((range.start, range.end));
            self.edits.push(Edit::replace(range, name.clone()));
            self.edits.push(Edit::insert(
                start,
                format!(
                    "proof_with! {{ {} }}\n{indent}let {name} = {call};\n{indent}",
                    site.inputs.join(", ")
                ),
            ));
            self.loops = true;
        }
    }

    /// Whether `expr` is a call that moves out of its statement, and
    /// whether what follows it is evaluated straight after it.
    #[expect(
        clippy::too_many_lines,
        reason = "one match over the kinds of expression, in the order Rust evaluates them"
    )]
    fn first_sites<'e>(&mut self, expr: &'e Expr, walk: &mut Hoist<'e>) -> bool {
        match expr {
            Expr::Call(_) | Expr::MethodCall(_) | Expr::Struct(_) => {
                if let Some(site) = self.site_of(expr)
                    && !site.inputs.is_empty()
                    && site.outputs.is_none()
                    && !site.result
                {
                    if !walk.pure {
                        return false;
                    }
                    let kept = self.kept_tokens(expr, &site.keep);
                    if !kept.roots_mutated.is_disjoint(&walk.earlier)
                        || !kept.names.is_disjoint(&walk.read_through)
                    {
                        return false;
                    }
                    walk.found.push(expr);
                    return true;
                }
                match expr {
                    Expr::Call(call) => {
                        if !self.first_sites(&call.func, walk) {
                            return false;
                        }
                        for arg in &call.args {
                            if !self.child(arg, walk) {
                                return false;
                            }
                        }
                    }
                    Expr::MethodCall(call) => {
                        if !self.child(&call.receiver, walk) {
                            return false;
                        }
                        for arg in &call.args {
                            if !self.child(arg, walk) {
                                return false;
                            }
                        }
                    }
                    Expr::Struct(node) => {
                        for field in &node.fields {
                            if !self.child(&field.expr, walk) {
                                return false;
                            }
                        }
                        if node.rest.is_some() {
                            return false;
                        }
                        return true;
                    }
                    _ => {}
                }
                walk.pure = false;
                true
            }
            Expr::Match(node) => {
                self.child(&node.expr, walk);
                false
            }
            Expr::If(node) => {
                match &*node.cond {
                    Expr::Let(cond) => self.child(&cond.expr, walk),
                    other => self.child(other, walk),
                };
                false
            }
            Expr::Binary(node) => {
                if !self.child(&node.left, walk) {
                    return false;
                }
                if matches!(node.op, verus_syn::BinOp::And(_) | verus_syn::BinOp::Or(_)) {
                    return false;
                }
                self.child(&node.right, walk)
            }
            Expr::Unary(node) => self.first_sites(&node.expr, walk),
            Expr::Reference(node) => self.first_sites(&node.expr, walk),
            Expr::Paren(node) => self.first_sites(&node.expr, walk),
            Expr::Cast(node) => self.first_sites(&node.expr, walk),
            Expr::Field(node) => self.first_sites(&node.base, walk),
            Expr::Try(node) => {
                self.first_sites(&node.expr, walk);
                false
            }
            Expr::Assign(node) => {
                self.child(&node.right, walk);
                false
            }
            Expr::Return(node) => {
                if let Some(inner) = &node.expr {
                    self.child(inner, walk);
                }
                false
            }
            Expr::Tuple(node) => {
                for elem in &node.elems {
                    if !self.child(elem, walk) {
                        return false;
                    }
                }
                true
            }
            Expr::Index(node) => self.child(&node.expr, walk) && self.child(&node.index, walk),
            Expr::Lit(_) | Expr::Path(_) => true,
            _ => false,
        }
    }

    /// A part of an expression evaluated in order: its calls that can move,
    /// then whether what follows is still evaluated straight after it.
    fn child<'e>(&mut self, expr: &'e Expr, walk: &mut Hoist<'e>) -> bool {
        if !self.first_sites(expr, walk) {
            return false;
        }
        walk.pure = walk.pure && effect_free(expr, &walk.found);
        walk.earlier.extend(idents(expr));
        read_through(expr, &mut walk.read_through);
        true
    }

    /// Whether the arguments of a call that goes into `verus_exec_expr!` hold
    /// a call with ghost arguments of their own.
    fn has_site_inside(&mut self, expr: &Expr) -> bool {
        let parts: Vec<&Expr> = match expr {
            Expr::Call(node) => node.args.iter().collect(),
            Expr::MethodCall(node) => std::iter::once(&*node.receiver)
                .chain(node.args.iter())
                .collect(),
            _ => Vec::new(),
        };
        parts.into_iter().any(|part| {
            let mut found = false;
            let mut finder = Finder {
                body: self,
                found: &mut found,
            };
            finder.visit_expr(part);
            found
        })
    }

    /// The variables the arguments of a site that stay may change: those
    /// behind a `&mut`, and a method's receiver.
    fn kept_tokens(&self, expr: &Expr, keep: &[usize]) -> Kept {
        let mut roots = BTreeSet::new();
        let mut parts: Vec<&Expr> = Vec::new();
        match expr {
            Expr::Call(node) => parts.extend(
                node.args
                    .iter()
                    .enumerate()
                    .filter(|(at, _)| keep.contains(at))
                    .map(|(_, arg)| arg),
            ),
            Expr::MethodCall(node) => {
                roots.extend(idents(&node.receiver));
                parts.extend(
                    node.args
                        .iter()
                        .enumerate()
                        .filter(|(at, _)| keep.contains(at))
                        .map(|(_, arg)| arg),
                );
            }
            Expr::Struct(node) => parts.extend(
                node.fields
                    .iter()
                    .enumerate()
                    .filter(|(at, _)| keep.contains(at))
                    .map(|(_, field)| &field.expr),
            ),
            _ => {}
        }
        for &part in &parts {
            mutated_roots(part, &mut roots);
        }
        let names = parts.iter().copied().flat_map(idents).collect();
        Kept {
            roots_mutated: roots,
            names,
        }
    }

    /// A result tuple `(a, b, Ghost(g))` at an exit: `proof_with! { |=
    /// Ghost(g) }` before `(a, b)`.
    fn emit_result(&mut self, tuple: &verus_syn::ExprTuple, in_block: bool) {
        let n = tuple.elems.len();
        let elems: Vec<&Expr> = tuple.elems.iter().collect();
        let (Some(whole), Some(last), Some(open)) = (
            self.src.range(tuple),
            self.src.range(elems[n - 1]),
            self.src.range(elems[0]),
        ) else {
            self.block("a result tuple with no position");
            return;
        };
        let mut ghost = self.src.slice(&last).to_string();
        // `|=` takes a pattern: a value that is not a name or a literal is
        // bound first.
        let mut decl = String::new();
        if let Expr::Call(call) = elems[n - 1]
            && let Expr::Path(path) = &*call.func
            && path.path.is_ident("Ghost")
            && call.args.len() == 1
            && !matches!(call.args[0], Expr::Path(_) | Expr::Lit(_))
            && let Some(inner) = self.src.range(&call.args[0])
        {
            decl = format!(
                "proof_decl! {{ let ghost ghost_out = {}; }}",
                self.src.slice(&inner)
            );
            ghost = "Ghost(ghost_out)".to_string();
        }
        let (prefix, suffix) = if in_block && self.src.starts_line(whole.start) {
            let indent = self.src.indent_of(whole.start);
            let decl = if decl.is_empty() {
                decl
            } else {
                format!("{decl}\n{indent}")
            };
            (
                format!("{decl}proof_with! {{ |= {ghost} }}\n{indent}"),
                String::new(),
            )
        } else {
            let decl = if decl.is_empty() {
                decl
            } else {
                format!("{decl} ")
            };
            (
                format!("{{ {decl}proof_with! {{ |= {ghost} }} "),
                " }".to_string(),
            )
        };
        let cut = if n == 2 {
            // `(a, Ghost(g))` is `a`.
            if has_comment(&self.src.text[whole.start..open.start]) {
                self.block("a comment in a result tuple");
            }
            self.edits
                .push(Edit::replace(whole.start..open.start, prefix));
            whole.end
        } else {
            // `(a, b, Ghost(g))` is `(a, b)`.
            self.edits.push(Edit::insert(whole.start, prefix));
            let Some(before) = self.src.range(elems[n - 2]) else {
                self.block("a result tuple with no position");
                return;
            };
            let close = self.src.text[..whole.end].rfind(')').unwrap_or(whole.end);
            self.edits.push(Edit::replace(before.end..close, ""));
            if has_comment(&self.src.text[before.end..close]) {
                self.block("a comment in a result tuple");
            }
            self.edits.push(Edit::insert(whole.end, suffix));
            for elem in &elems[..n - 1] {
                self.visit_expr(elem);
            }
            return;
        };
        if has_comment(&self.src.text[open.end..cut]) {
            self.block("a comment in a result tuple");
        }
        self.edits.push(Edit::replace(open.end..cut, suffix));
        self.visit_expr(elems[0]);
    }

    fn block_at(&mut self, node: &impl quote::ToTokens, why: impl Into<String>) {
        let line = self
            .src
            .range(node)
            .map_or(0, |range| self.src.line_of(range.start));
        self.block(format!("{} (line {line})", why.into()));
    }

    fn block_trait_call(&mut self, node: &Expr, why: String) {
        self.block_at(node, why);
        if self.trait_blocker.is_none() {
            self.trait_blocker = self.blockers.last().cloned();
        }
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
        let text = self.src.slice(&range).to_string();
        self.wrap_text(macro_name, range, &text);
    }

    /// `text`, which replaces the statement at `range`, in `macro_name! { .. }`.
    fn wrap_text(&mut self, macro_name: &str, range: std::ops::Range<usize>, text: &str) {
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
            Stmt::Local(local) if self.ghost_local(local) => {}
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
                    // `hide(f)` is a Verus header: `proof!` cannot hold it, and
                    // only the ones that start the body are kept (`hide_header`).
                    if let Expr::RevealHide(hidden) = expr
                        && hidden.hide_token.is_some()
                    {
                        self.block(
                            "a `hide` statement that does not start the body, which `proof!` cannot hold",
                        );
                        return;
                    }
                    if let Some(semi) = semi
                        && let Some(end) = self.src.span(semi.span).map(|r| r.end)
                    {
                        range.end = end;
                    }
                    self.wrap("proof", range);
                }
                Expr::Assign(assign)
                    if self.assigns_ghost_name(assign) || self.assigns_ghost_field(assign) =>
                {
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
                        if let Some(range) = self.src.range(other) {
                            self.hoist(range.start, other);
                        }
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
            other @ Stmt::Local(local) => {
                if let (Some(init), Some(range)) = (&local.init, self.src.range(local)) {
                    self.hoist(range.start, &init.expr);
                }
                visit::visit_stmt(self, other);
            }
        }
    }
}

/// What the walk over a statement's evaluation order has found.
struct Hoist<'e> {
    /// The calls that move out, in order.
    found: Vec<&'e Expr>,
    /// Whether nothing evaluated so far has an effect.
    pure: bool,
    /// The names read by what was evaluated so far.
    earlier: BTreeSet<String>,
    /// Those of them a field or a `*` was read of.
    read_through: BTreeSet<String>,
}

impl Default for Hoist<'_> {
    fn default() -> Self {
        Self {
            found: Vec::new(),
            pure: true,
            earlier: BTreeSet::new(),
            read_through: BTreeSet::new(),
        }
    }
}

/// What a site's arguments that stay may change.
struct Kept {
    roots_mutated: BTreeSet<String>,
    /// Every name in the arguments that stay.
    names: BTreeSet<String>,
}

/// Finds a call with ghost arguments in an expression.
struct Finder<'b, 'a> {
    body: &'b mut Body<'a>,
    found: &'b mut bool,
}

impl<'ast> Visit<'ast> for Finder<'_, '_> {
    fn visit_expr(&mut self, node: &'ast Expr) {
        if matches!(node, Expr::Call(_) | Expr::MethodCall(_) | Expr::Struct(_))
            && let Some(site) = self.body.site_of(node)
            && (!site.inputs.is_empty() || site.outputs.is_some())
        {
            *self.found = true;
            return;
        }
        visit::visit_expr(self, node);
    }
}

/// Whether evaluating `expr` has no effect and reads nothing a call could
/// change but its own variables: a literal, a name, a field, an operator on
/// those, or a call that has moved out.
fn effect_free(expr: &Expr, moved: &[&Expr]) -> bool {
    if moved.iter().any(|m| std::ptr::eq(*m, expr)) {
        return true;
    }
    match expr {
        Expr::Lit(_) | Expr::Path(_) => true,
        Expr::Field(node) => effect_free(&node.base, moved),
        Expr::Reference(node) => node.mutability.is_none() && effect_free(&node.expr, moved),
        Expr::Unary(node) => {
            matches!(node.op, UnOp::Not(_) | UnOp::Neg(_) | UnOp::Deref(_))
                && effect_free(&node.expr, moved)
        }
        Expr::Binary(node) => {
            !matches!(
                node.op,
                verus_syn::BinOp::AddAssign(_)
                    | verus_syn::BinOp::SubAssign(_)
                    | verus_syn::BinOp::MulAssign(_)
                    | verus_syn::BinOp::DivAssign(_)
                    | verus_syn::BinOp::RemAssign(_)
                    | verus_syn::BinOp::BitXorAssign(_)
                    | verus_syn::BinOp::BitAndAssign(_)
                    | verus_syn::BinOp::BitOrAssign(_)
                    | verus_syn::BinOp::ShlAssign(_)
                    | verus_syn::BinOp::ShrAssign(_)
            ) && effect_free(&node.left, moved)
                && effect_free(&node.right, moved)
        }
        Expr::Paren(node) => effect_free(&node.expr, moved),
        Expr::Cast(node) => effect_free(&node.expr, moved),
        _ => false,
    }
}

/// The names in an expression's tokens.
fn idents(expr: &Expr) -> BTreeSet<String> {
    fn walk(tokens: proc_macro2::TokenStream, out: &mut BTreeSet<String>) {
        for tree in tokens {
            match tree {
                proc_macro2::TokenTree::Ident(name) => {
                    out.insert(name.to_string());
                }
                proc_macro2::TokenTree::Group(group) => walk(group.stream(), out),
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    walk(quote::ToTokens::to_token_stream(expr), &mut out);
    out
}

/// The names behind a `&mut` in an expression.
fn mutated_roots(expr: &Expr, out: &mut BTreeSet<String>) {
    struct Roots<'o>(&'o mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for Roots<'_> {
        fn visit_expr_reference(&mut self, node: &'ast verus_syn::ExprReference) {
            if node.mutability.is_some() {
                self.0.extend(idents(&node.expr));
            }
            visit::visit_expr_reference(self, node);
        }
    }
    Roots(out).visit_expr(expr);
}

/// The names an expression reads a field or a `*` of.
fn read_through(expr: &Expr, out: &mut BTreeSet<String>) {
    struct Through<'o>(&'o mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for Through<'_> {
        fn visit_expr_field(&mut self, node: &'ast ExprField) {
            self.0.extend(idents(&node.base));
        }
        fn visit_expr_unary(&mut self, node: &'ast ExprUnary) {
            if matches!(node.op, UnOp::Deref(_)) {
                self.0.extend(idents(&node.expr));
            }
            visit::visit_expr_unary(self, node);
        }
    }
    Through(out).visit_expr(expr);
}

/// A call or literal whose ghost parts move into a `with` clause.
struct Site {
    /// The ghost inputs, as written, comma separated.
    inputs: Vec<String>,
    /// What takes them out of the expression.
    edits: Vec<Edit>,
    /// The parts of the expression that stay, to be rewritten themselves.
    keep: Vec<usize>,
    /// Whether the callee returns `(A, .., Ghost<T>)`.
    result: bool,
    /// The ghost value a `let` binds from it, as written: `Ghost(x)`.
    outputs: Option<String>,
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
        args: &[&Expr],
        open_end: usize,
        close_start: usize,
        shape: &FnShape,
        method: bool,
    ) -> Option<Site> {
        let flags: Vec<bool> = args
            .iter()
            .enumerate()
            .map(|(at, arg)| Self::is_wrapper_call(arg) || shape.is_ref_arg(at, method))
            .collect();
        if !flags.contains(&true) {
            return shape.result.then(|| Site {
                inputs: Vec::new(),
                edits: Vec::new(),
                keep: (0..args.len()).collect(),
                result: true,
                outputs: None,
            });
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
            .enumerate()
            .filter(|(_, (_, ghost))| **ghost)
            .map(|(at, (range, _))| {
                let text = self.src.slice(range).to_string();
                if shape.is_ref_arg(at, method) {
                    format!("Tracked({text})")
                } else {
                    text
                }
            })
            .collect();
        let keep = flags
            .iter()
            .enumerate()
            .filter(|(_, ghost)| !**ghost)
            .map(|(at, _)| at)
            .collect();
        Some(Site {
            inputs,
            edits,
            keep,
            result: shape.result,
            outputs: None,
        })
    }

    fn call_site(&mut self, node: &ExprCall) -> Option<Site> {
        let Expr::Path(path) = &*node.func else {
            return None;
        };
        let name = path.path.segments.last()?.ident.to_string();
        let shape = self.shape_for(node, &name, node.args.len(), false)?;
        self.src.range(node)?;
        let open = self.src.span(node.paren_token.span.open())?.end;
        let close = self.src.span(node.paren_token.span.close())?.start;
        let args: Vec<&Expr> = node.args.iter().collect();
        self.list_site(&args, open, close, &shape, false)
    }

    /// The shape of the function a call names, when it is one that moves;
    /// a call to one that takes ghost parameters and stays blocks the caller.
    fn shape_for(
        &mut self,
        node: &impl quote::ToTokens,
        name: &str,
        args: usize,
        method: bool,
    ) -> Option<FnShape> {
        if let Some(shape) = self.ctx.shape_of(name, args, method) {
            return Some(shape.clone());
        }
        if self.ctx.is_stuck(name, args, method) {
            self.block_at(
                node,
                format!("a call to `{name}`, which takes ghost parameters and stays in `verus!`"),
            );
        }
        None
    }

    fn method_site(&mut self, node: &ExprMethodCall) -> Option<Site> {
        let shape = self.shape_for(node, &node.method.to_string(), node.args.len(), true)?;
        self.src.range(node)?;
        let open = self.src.span(node.paren_token.span.open())?.end;
        let close = self.src.span(node.paren_token.span.close())?.start;
        let args: Vec<&Expr> = node.args.iter().collect();
        self.list_site(&args, open, close, &shape, true)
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
        self.src.range(node)?;
        let open = self.src.span(node.brace_token.span.open())?.end;
        let close = self.src.span(node.brace_token.span.close())?.start;
        let mut ranges = Vec::new();
        let mut inputs = Vec::new();
        let mut keep = Vec::new();
        for (at, (field, ghost)) in node.fields.iter().zip(&flags).enumerate() {
            let range = self.src.range(field)?;
            if *ghost {
                if !Self::is_wrapper_call(&field.expr) {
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
            inputs,
            edits,
            keep,
            result: false,
            outputs: None,
        })
    }

    fn site_of(&mut self, expr: &Expr) -> Option<Site> {
        if self.trait_call(expr).is_some() {
            return None;
        }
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

    /// Writes a site's edits, and `proof_with!` at the front of its
    /// statement when it is one.
    fn emit(&mut self, site: &Site, statement: Option<usize>) {
        self.edits.extend(site.edits.iter().cloned());
        let inputs = site.inputs.join(", ");
        if site.inputs.is_empty() && site.outputs.is_none() {
            return;
        }
        if let Some(at) = statement {
            let indent = self.src.indent_of(at);
            let clause = match &site.outputs {
                Some(outputs) if inputs.is_empty() => format!("=> {outputs}"),
                Some(outputs) => format!("{inputs} => {outputs}"),
                None => inputs,
            };
            self.edits.push(Edit::insert(
                at,
                format!("proof_with! {{ {clause} }}\n{indent}"),
            ));
        }
        // A site that is no statement is written nowhere: its function stays
        // (`block_nested`), since an attribute on an expression needs a
        // nightly feature.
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
        let Some(mut site) = self.site_of(&init.expr) else {
            return false;
        };
        if site.result {
            self.result_pattern(&local.pat, &mut site);
        }
        self.emit(&site, Some(range.start));
        self.walk_site(&init.expr, &site.keep);
        true
    }

    /// `let (a, Ghost(g)) = f(..)` is `let a = f(..)` under
    /// `proof_with! { => Ghost(g) }`; `let (a, _) = ..` just drops the
    /// ghost value.
    fn result_pattern(&mut self, pat: &verus_syn::Pat, site: &mut Site) {
        let verus_syn::Pat::Tuple(tuple) = pat else {
            self.block_at(
                pat,
                "a call that returns a ghost value, bound by a pattern that is not a tuple",
            );
            return;
        };
        let elems: Vec<&verus_syn::Pat> = tuple.elems.iter().collect();
        let Some(&last) = elems.last() else {
            return;
        };
        let (Some(whole), Some(last_range)) = (self.src.range(tuple), self.src.range(last)) else {
            self.block("a pattern with no position");
            return;
        };
        match last {
            verus_syn::Pat::Wild(_) => {}
            verus_syn::Pat::TupleStruct(inner)
                if inner.path.is_ident("Ghost") && inner.elems.len() == 1 =>
            {
                site.outputs = Some(self.src.slice(&last_range).to_string());
            }
            // The ghost value bound by name: it stays a `Ghost<T>`.
            verus_syn::Pat::Ident(_) => {
                site.outputs = Some(self.src.slice(&last_range).to_string());
            }
            _ => {
                self.block_at(
                    pat,
                    "a call that returns a ghost value, bound by a pattern whose last part is neither `Ghost(..)`, a name nor `_`",
                );
                return;
            }
        }
        let mut kept = Vec::new();
        for elem in &elems[..elems.len() - 1] {
            let Some(range) = self.src.range(*elem) else {
                self.block("a pattern with no position");
                return;
            };
            kept.push(self.src.slice(&range).to_string());
        }
        if has_comment(self.src.slice(&whole)) {
            self.block("a comment in a pattern that binds a ghost result");
            return;
        }
        let text = if kept.len() == 1 {
            kept.remove(0)
        } else {
            format!("({})", kept.join(", "))
        };
        site.edits.push(Edit::replace(whole, text));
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
        if site.result {
            self.block_at(
                expr,
                "a call that returns a ghost value, outside a `let` of a tuple",
            );
        }
        self.emit(&site, Some(range.start));
        self.walk_site(expr, &site.keep);
        true
    }

    /// `let x = Ghost(..)` or `let x: Ghost<T> = ..`: a ghost local of exec
    /// code, which is `let tracked x` in `proof_decl!` (a tracked place can be
    /// borrowed mutably and passed to a function's `with` clause).
    fn ghost_local(&mut self, local: &Local) -> bool {
        let (pat, ty) = match &local.pat {
            verus_syn::Pat::Type(typed) => (&*typed.pat, Some(&*typed.ty)),
            other => (other, None),
        };
        let verus_syn::Pat::Ident(ident) = pat else {
            return false;
        };
        let by_type = ty.is_some_and(|ty| super::world::wrapper_of(ty) == Some("Ghost"));
        let by_init = local.init.as_ref().is_some_and(|init| {
            matches!(&*init.expr, Expr::Call(call)
                if matches!(&*call.func, Expr::Path(path) if path.path.is_ident("Ghost")))
        });
        if !by_type && !by_init {
            return false;
        }
        let Some(range) = self.src.range(local) else {
            return false;
        };
        let text = self.src.slice(&range).to_string();
        let Some(rest) = text.strip_prefix("let ") else {
            return false;
        };
        self.ghost_names.insert(ident.ident.to_string());
        self.wrap_text("proof_decl", range, &format!("let tracked {rest}"));
        true
    }

    /// An assignment to a ghost reference or a ghost local: `*reads = ..`.
    fn assigns_ghost_name(&self, assign: &ExprAssign) -> bool {
        let mut left = &*assign.left;
        if let Expr::Unary(ExprUnary {
            op: UnOp::Deref(_),
            expr,
            ..
        }) = left
        {
            left = expr;
        }
        let Expr::Path(path) = left else {
            return false;
        };
        path.path
            .get_ident()
            .is_some_and(|name| self.ghost_names.contains(&name.to_string()))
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
        if self.ctx.is_only_ghost_field(&name) || Self::is_wrapper_call(&assign.right) {
            // A ghost field of one struct is an exec field of another, but
            // only the ghost one is assigned a `Ghost(..)`.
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
        if site.result {
            self.block_at(
                expr,
                "a call that returns a ghost value, outside a `let` of a tuple",
            );
        }
        if !site.inputs.is_empty() || site.outputs.is_some() {
            self.block_nested(expr);
        }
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
        match self.trait_call(node) {
            Some((name, TraitCall::Ambiguous)) => self.block_trait_call(
                node,
                format!(
                    "a call to `{name}`, which a trait method and another function with ghost parts both are: a call by name cannot tell them apart"
                ),
            ),
            Some((name, TraitCall::Unmarked)) => self.block_trait_call(
                node,
                format!(
                    "a call to `{name}`, a trait method with ghost parameters, that passes one without `Ghost(..)` or `Tracked(..)`"
                ),
            ),
            found => {
                if found.is_some() || (self.ghost_value && Self::is_wrapper_call(node)) {
                    if self.has_site_inside(node) {
                        self.block_at(
                            node,
                            "a call with ghost arguments inside an expression with ghost parts",
                        );
                    }
                    self.exec_expr(node);
                    return;
                }
            }
        }
        self.closure_args(node);
        match node {
            Expr::Tuple(tuple)
                if self
                    .src
                    .range(tuple)
                    .is_some_and(|r| self.result_tuples.contains_key(&r.start)) =>
            {
                let at = self.src.range(tuple).map_or(0, |r| r.start);
                let in_block = self.result_tuples.get(&at).copied().unwrap_or(false);
                self.emit_result(tuple, in_block);
            }
            Expr::Call(_) | Expr::MethodCall(_) | Expr::Struct(_)
                if self
                    .src
                    .range(node)
                    .is_some_and(|r| self.hoisted.contains(&(r.start, r.end))) => {}
            Expr::Call(_) | Expr::MethodCall(_) | Expr::Struct(_) => {
                if !self.nested_site(node) {
                    visit::visit_expr(self, node);
                }
            }
            Expr::Field(field)
                if matches!(field.member, Member::Unnamed(_)) && self.result_field(field) => {}
            Expr::Field(field) => {
                if let Member::Named(name) = &field.member
                    && self.ctx.is_only_ghost_field(&name.to_string())
                {
                    self.block_at(node, format!("the ghost field `{name}` read in exec code"));
                    return;
                }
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
        let inline = self
            .src
            .range(node)
            .is_some_and(|r| self.inline_closures.contains(&(r.start, r.end)));
        if node.invariants.is_some() || node.proof_fn.is_some() {
            self.block("a closure with `opens_invariants` or `proof_fn`");
        } else if !inline && (node.requires.is_some() || node.ensures.is_some()) {
            self.block_at(
                node,
                "a closure with a contract that is not a call's argument (an attribute there needs a nightly feature): pass it inline, or name it as a `fn`",
            );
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
            attr::Kind::Blocked(what) | attr::Kind::Cfg(what) => {
                self.block(format!("`{what}` inside the body"));
            }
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
        self.block_at(node, "`isnt` in exec code");
    }
    fn visit_expr_has(&mut self, node: &'ast ExprHas) {
        self.block_at(node, "`has` in exec code");
    }
    fn visit_expr_has_not(&mut self, node: &'ast ExprHasNot) {
        self.block_at(node, "`hasnt` in exec code");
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
            if let attr::Kind::Verify(_) | attr::Kind::Blocked(_) | attr::Kind::Cfg(_) =
                attr::classify(self.src, attr)
            {
                self.block("a `#[verifier::..]` attribute on a loop");
            }
        }
    }
}

/// The `return`s of a function body, outside its closures.
struct ResultExits<'b, 'a> {
    body: &'b mut Body<'a>,
}

impl<'b, 'a> ResultExits<'b, 'a> {
    fn find(body: &'b mut Body<'a>, block: &Block) {
        let mut finder = Self { body };
        finder.visit_block(block);
    }
}

impl<'ast> Visit<'ast> for ResultExits<'_, '_> {
    fn visit_expr_return(&mut self, node: &'ast verus_syn::ExprReturn) {
        match &node.expr {
            Some(expr) => self.body.result_tail(expr, false),
            None => self
                .body
                .block("a `return` with no value in a function with a ghost result"),
        }
        visit::visit_expr_return(self, node);
    }

    fn visit_expr_closure(&mut self, _: &'ast ExprClosure) {}
}

/// Where a clause starts.
fn first(src: &Source<'_>, clause: Option<&impl quote::ToTokens>) -> Option<usize> {
    clause.and_then(|c| src.range(c)).map(|r| r.start)
}
