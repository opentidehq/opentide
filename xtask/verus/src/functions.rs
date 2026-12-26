//! The functions of a source file, and what each says of its proof (#5275).
//!
//! [`read`] parses a file with the syntax crate of Verus's own macros, inside `verus!` and out, and
//! gives each function that runs with:
//!
//! - its [`State`]: under a contract, checked by Verus without one, trusted, or not proved;
//! - whether it [decides](Function::decides) something. One step with no branch, loop, arithmetic
//!   or index has nothing to prove, and is never asked;
//! - its `// unproved(<cause>): <reason>`, when it has one ([`crate::reasons`]).
//!
//! Left out: ghost functions (`spec`, `proof`), tests, declarations without a body, and what a
//! `macro_rules!` writes, which is no function until it is expanded.

use crate::reasons::{self, Form, Reason, Unreadable};
use quote::ToTokens;
use verus_syn::parse::Parser;
use verus_syn::punctuated::Punctuated;
use verus_syn::spanned::Spanned;
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Attribute, BinOp, Block, Expr, FnMode, ImplItemFn, Item, ItemFn, ItemImpl, ItemMod, ItemTrait,
    Local, Macro, Meta, Signature, Stmt, Token, TraitItemFn, Type,
};

/// Why a function has no proof: the four causes of `.agents/skills/verus/SKILL.md` section 1.
pub const CAUSES: [&str; 4] = ["no-promise", "vendor", "library", "no-decision"];

/// `// unproved(<cause>): <reason>`.
pub const FORM: Form<'static> = Form {
    tag: "unproved",
    causes: &CAUSES,
    pending: true,
    comment: "//",
};

/// What Verus says of a function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum State {
    /// Verus proves its body against a contract that says something of the result.
    Proved,
    /// Verus proves that its body never panics and ends; nothing says what the result is.
    Checked,
    /// It has a contract Verus takes on trust (`external_body`).
    Trusted,
    /// Verus does not read it.
    Unproved,
}

/// A function that runs.
#[derive(Debug, Clone)]
pub struct Function {
    /// Its name, after its type and modules in the file: `Reader::next`.
    pub name: String,
    /// The line of its `fn`, from 1.
    pub line: usize,
    /// What Verus says of it.
    pub state: State,
    /// Whether it is a trait's method, in an `impl` of the trait: the trait has the contract.
    pub of_trait: bool,
    /// Whether there is something to decide in it.
    pub decides: bool,
    /// Its signature and body without comments, contract or attributes, when [`read`] is asked for
    /// it: two functions with the same name and code are one.
    pub code: String,
    /// Its reason for having no proof.
    pub reason: Option<Reason>,
}

/// The functions of a file, and the reasons in it that do not hold.
#[derive(Debug, Default)]
pub struct File {
    /// In the order of the file.
    pub functions: Vec<Function>,
    /// A line and what is wrong there: a reason that does not read, or stands above no function.
    pub problems: Vec<(usize, String)>,
    /// The modules it declares for tests only, whose files are tests.
    pub test_modules: Vec<String>,
}

/// Reads the functions of `text`, each with its code when `with_code`, which costs more than the
/// parse.
pub fn read(text: &str, with_code: bool) -> anyhow::Result<File> {
    let parsed = verus_syn::parse_file(text).map_err(unreadable)?;
    let mut file = File::default();
    if test_only(&parsed.attrs) {
        return Ok(file);
    }
    let mut walk = Walk {
        with_code,
        ..Walk::default()
    };
    walk.visit_file(&parsed);
    if let Some(error) = walk.error {
        return Err(unreadable(error));
    }
    file.test_modules = walk.test_modules;
    let mut found = walk.found;
    found.sort_by_key(|(first, function)| (function.line, *first));
    let mut reasons = Vec::new();
    for read in reasons_of(text) {
        match read {
            Ok(reason) => reasons.push(reason),
            Err(wrong) => file.problems.push((wrong.line, wrong.message)),
        }
    }
    for reason in reasons {
        // Above the function's `fn`, among its docs and attributes or right before them.
        let owner = found
            .iter_mut()
            .find(|(_, function)| function.line > reason.last_line)
            .filter(|(first, _)| *first <= reason.last_line + 1);
        match owner {
            Some((_, function)) if function.reason.is_none() => function.reason = Some(reason),
            Some((_, function)) => file.problems.push((
                reason.line,
                format!(
                    "{} has two `unproved` reasons: one is enough",
                    function.name
                ),
            )),
            None => file.problems.push((
                reason.line,
                "this `unproved` reason stands above no function that is asked: put it directly \
                 above its function, or remove it"
                    .to_owned(),
            )),
        }
    }
    file.functions = found.into_iter().map(|(_, function)| function).collect();
    Ok(file)
}

/// Code that runs and Verus does not read: a function, a constant or a static.
#[derive(Debug, Clone)]
pub struct Plain {
    /// Its name, as [`Function::name`].
    pub name: String,
    /// The line of its `fn`, or of its value.
    pub line: usize,
    /// The type of the `impl` around it.
    pub of: Option<String>,
    /// Its signature, for a function.
    pub sig: Option<Signature>,
    /// Its body.
    pub body: Expr,
}

/// What Verus does not read of `text`, tests left out ([`crate::invariants`]).
pub fn unread(text: &str) -> anyhow::Result<Vec<Plain>> {
    let parsed = verus_syn::parse_file(text).map_err(unreadable)?;
    if test_only(&parsed.attrs) {
        return Ok(Vec::new());
    }
    let mut walk = Walk {
        unread: Some(Vec::new()),
        ..Walk::default()
    };
    walk.visit_file(&parsed);
    match walk.error {
        Some(error) => Err(unreadable(error)),
        None => Ok(walk.unread.unwrap_or_default()),
    }
}

/// The `unproved` comments of `text`.
#[must_use]
pub fn reasons_of(text: &str) -> Vec<Result<Reason, Unreadable>> {
    if text.to_ascii_lowercase().contains(FORM.tag) {
        reasons::read(text, &FORM, &reasons::lines_in_literals(text))
    } else {
        Vec::new()
    }
}

/// Where the syntax crate stops, for a person: rustc takes the file, so it is a word of Verus's.
pub(crate) fn unreadable(error: verus_syn::Error) -> anyhow::Error {
    let at = error.span().start();
    anyhow::anyhow!(
        "line {}, column {}: {error}: is a name there a word Verus keeps for itself (`tracked`, \
         `ghost`, `proof`, `choose`, ..)? Give it another",
        at.line,
        at.column + 1
    )
}

/// What the items around a function say of it.
#[derive(Debug, Clone, Copy, Default)]
struct Around {
    /// Inside a `verus!` block or a `#[verus_verify] impl`, whose functions Verus reads by default.
    verus: bool,
    /// Inside the `impl` of a trait.
    of_trait: bool,
    /// Inside an `impl` or a trait that Verus takes on trust or does not read.
    external: bool,
}

/// The walk over a file's items.
#[derive(Default)]
struct Walk {
    /// Whether to write each function's code.
    with_code: bool,
    /// The modules, types and functions around.
    path: Vec<String>,
    around: Around,
    /// The type of the `impl` around.
    of: Option<String>,
    /// Whether to keep what Verus does not read, and what was found of it.
    unread: Option<Vec<Plain>>,
    /// Each function with the first line of its docs and attributes.
    found: Vec<(usize, Function)>,
    test_modules: Vec<String>,
    error: Option<verus_syn::Error>,
}

impl Walk {
    fn inside(&mut self, name: String, walk: impl FnOnce(&mut Self)) {
        self.path.push(name);
        walk(self);
        self.path.pop();
    }

    /// Walks an `impl` or a trait, whose attributes are its functions' too.
    fn marked(&mut self, attrs: &[Attribute], name: String, walk: impl FnOnce(&mut Self)) {
        let marks = Marks::of(attrs);
        let around = self.around;
        self.around.verus |= marks.reads;
        self.around.external = marks.unread.is_some();
        self.inside(name, walk);
        self.around = around;
    }

    fn function(&mut self, attrs: &[Attribute], first: usize, sig: &Signature, block: &Block) {
        if test_only(attrs) || ghost_only(attrs) || is_test_function(attrs) {
            return;
        }
        if !matches!(sig.mode, FnMode::Exec(_) | FnMode::Default) {
            return;
        }
        let name = sig.ident.to_string();
        let code = if self.with_code {
            let mut bare = sig.clone();
            bare.erase_spec_fields();
            format!("{} {}", bare.to_token_stream(), block.to_token_stream())
        } else {
            String::new()
        };
        let mut full = self.path.join("::");
        if !full.is_empty() {
            full.push_str("::");
        }
        full.push_str(&name);
        let state = self.state(attrs, sig);
        if state == State::Unproved
            && let Some(unread) = &mut self.unread
        {
            unread.push(Plain {
                name: full.clone(),
                line: sig.fn_token.span.start().line,
                of: self.of.clone(),
                sig: Some(sig.clone()),
                body: Expr::Block(verus_syn::ExprBlock {
                    attrs: Vec::new(),
                    label: None,
                    block: block.clone(),
                }),
            });
        }
        self.found.push((
            first,
            Function {
                name: full,
                line: sig.fn_token.span.start().line,
                state,
                of_trait: self.around.of_trait,
                decides: Decisions::of(block),
                code,
                reason: None,
            },
        ));
        // The functions written inside its body.
        let of_trait = std::mem::replace(&mut self.around.of_trait, false);
        self.inside(name, |walk| visit::visit_block(walk, block));
        self.around.of_trait = of_trait;
    }

    /// Keeps the value of a constant or a static that Verus does not read.
    fn value(&mut self, attrs: &[Attribute], name: &verus_syn::Ident, value: &Expr) {
        let marks = Marks::of(attrs);
        let read = (self.around.verus || marks.reads) && marks.unread.is_none();
        if read || test_only(attrs) || ghost_only(attrs) {
            return;
        }
        let mut full = self.path.clone();
        full.push(name.to_string());
        if let Some(unread) = &mut self.unread {
            unread.push(Plain {
                name: full.join("::"),
                line: name.span().start().line,
                of: self.of.clone(),
                sig: None,
                body: value.clone(),
            });
        }
    }

    fn state(&self, attrs: &[Attribute], sig: &Signature) -> State {
        let marks = Marks::of(attrs);
        if marks.unread == Some(Unread::All) {
            State::Unproved
        } else if marks.unread == Some(Unread::Body) {
            State::Trusted
        } else if self.around.external && !marks.reads {
            State::Unproved
        } else if self.around.verus || marks.reads {
            let promises = sig.spec.ensures.is_some() || sig.spec.returns.is_some();
            if promises || marks.promises {
                State::Proved
            } else {
                State::Checked
            }
        } else {
            State::Unproved
        }
    }
}

impl<'ast> Visit<'ast> for Walk {
    fn visit_item_mod(&mut self, module: &'ast ItemMod) {
        if test_only(&module.attrs) {
            if module.content.is_none() {
                self.test_modules.push(module.ident.to_string());
            }
        } else {
            self.inside(module.ident.to_string(), |walk| {
                visit::visit_item_mod(walk, module);
            });
        }
    }

    fn visit_item_impl(&mut self, item: &'ast ItemImpl) {
        if test_only(&item.attrs) || ghost_only(&item.attrs) {
            return;
        }
        let of = item
            .trait_
            .as_ref()
            .and_then(|(_, path, _)| path.segments.last());
        let name = match of {
            Some(of) => format!("<{} as {}>", type_name(&item.self_ty), of.to_token_stream()),
            None => type_name(&item.self_ty),
        };
        let trait_around = std::mem::replace(&mut self.around.of_trait, of.is_some());
        let of = self.of.replace(type_name(&item.self_ty));
        self.marked(&item.attrs, name, |walk| visit::visit_item_impl(walk, item));
        self.of = of;
        self.around.of_trait = trait_around;
    }

    fn visit_item_trait(&mut self, item: &'ast ItemTrait) {
        if test_only(&item.attrs) || ghost_only(&item.attrs) {
            return;
        }
        self.marked(&item.attrs, item.ident.to_string(), |walk| {
            visit::visit_item_trait(walk, item);
        });
    }

    fn visit_item_fn(&mut self, item: &'ast ItemFn) {
        self.function(&item.attrs, first_line(item), &item.sig, &item.block);
    }

    fn visit_impl_item_fn(&mut self, item: &'ast ImplItemFn) {
        self.function(&item.attrs, first_line(item), &item.sig, &item.block);
    }

    fn visit_trait_item_fn(&mut self, item: &'ast TraitItemFn) {
        if let Some(block) = &item.default {
            self.function(&item.attrs, first_line(item), &item.sig, block);
        }
    }

    fn visit_item_const(&mut self, item: &'ast verus_syn::ItemConst) {
        if let Some(value) = &item.expr {
            self.value(&item.attrs, &item.ident, value);
        }
        visit::visit_item_const(self, item);
    }

    fn visit_item_static(&mut self, item: &'ast verus_syn::ItemStatic) {
        if let Some(value) = &item.expr {
            self.value(&item.attrs, &item.ident, value);
        }
        visit::visit_item_static(self, item);
    }

    fn visit_impl_item_const(&mut self, item: &'ast verus_syn::ImplItemConst) {
        if let Some(value) = &item.expr {
            self.value(&item.attrs, &item.ident, value);
        }
        visit::visit_impl_item_const(self, item);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        if !mac.path.is_ident("verus") {
            return;
        }
        match verus_syn::parse2::<verus_syn::File>(mac.tokens.clone()) {
            Ok(block) => {
                let around = std::mem::replace(&mut self.around.verus, true);
                self.visit_file(&block);
                self.around.verus = around;
            }
            Err(error) => self.error = Some(error),
        }
    }
}

/// The first line of an item with its docs and attributes.
fn first_line(item: &impl Spanned) -> usize {
    item.span().start().line
}

/// The name of an `impl`'s type, without its path and arguments.
pub(crate) fn type_name(of: &Type) -> String {
    match of {
        Type::Path(of) => of
            .path
            .segments
            .last()
            .map_or_else(String::new, |last| last.ident.to_string()),
        Type::Reference(of) => type_name(&of.elem),
        other => other.to_token_stream().to_string(),
    }
}

/// What the attributes of an item say to Verus, a `cfg_attr(verus_keep_ghost, ..)` read as the
/// attribute in it.
#[derive(Default)]
struct Marks {
    /// `#[verus_spec(..)]` or `#[verus_verify]`: Verus reads it.
    reads: bool,
    /// A `#[verus_spec(..)]` with an `ensures` or a `returns`.
    promises: bool,
    /// What Verus is told to leave unread.
    unread: Option<Unread>,
}

/// What `external` and `external_body` leave unread; the wider one wins.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Unread {
    /// The body, whose contract is taken on trust.
    Body,
    /// The item.
    All,
}

impl Marks {
    fn of(attrs: &[Attribute]) -> Self {
        let mut marks = Self::default();
        for attr in attrs {
            marks.read(&attr.meta);
        }
        marks
    }

    fn leave(&mut self, unread: Option<Unread>) {
        self.unread = self.unread.max(unread);
    }

    fn read(&mut self, meta: &Meta) {
        let path = meta.path();
        let name = path.segments.last().map(|last| last.ident.to_string());
        let holds = |word: &str| match meta {
            Meta::List(list) => holds(list.tokens.clone(), word),
            _ => false,
        };
        match name.as_deref() {
            Some("cfg_attr") => {
                let Meta::List(list) = meta else { return };
                let inner = Punctuated::<Meta, Token![,]>::parse_terminated
                    .parse2(list.tokens.clone())
                    .unwrap_or_default();
                for meta in inner.iter().skip(1) {
                    self.read(meta);
                }
            }
            Some("verus_spec") => {
                self.reads = true;
                self.promises |= holds("ensures") || holds("returns");
            }
            Some("verus_verify") => {
                self.reads = true;
                self.leave(holds("external_body").then_some(Unread::Body));
                self.leave(holds("external").then_some(Unread::All));
            }
            Some("external_body") => self.leave(Some(Unread::Body)),
            Some("external") => self.leave(Some(Unread::All)),
            // `#[verifier(external_body)]`, the older form.
            Some("verifier") => {
                self.leave(holds("external_body").then_some(Unread::Body));
                self.leave(holds("external").then_some(Unread::All));
            }
            _ => {}
        }
    }
}

/// Whether `tokens` has the identifier `word`, outside any bracket.
fn holds(tokens: proc_macro2::TokenStream, word: &str) -> bool {
    tokens
        .into_iter()
        .any(|token| matches!(token, proc_macro2::TokenTree::Ident(ident) if ident == word))
}

/// Whether `attrs` keeps the item out of every build but a test's: `#[cfg(test)]`, or an `all(..)`
/// with `test` in it.
pub(crate) fn test_only(attrs: &[Attribute]) -> bool {
    under(attrs, "test")
}

/// Whether `attrs` keeps the item out of every build but a proof run.
pub(crate) fn ghost_only(attrs: &[Attribute]) -> bool {
    under(attrs, "verus_keep_ghost")
}

fn under(attrs: &[Attribute], cfg: &str) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("cfg") && attr.parse_args::<Meta>().is_ok_and(|on| needs(&on, cfg))
    })
}

/// Whether the condition `on` holds only where `cfg` does.
fn needs(on: &Meta, cfg: &str) -> bool {
    match on {
        Meta::Path(path) => path.is_ident(cfg),
        Meta::List(list) => {
            let parts = Punctuated::<Meta, Token![,]>::parse_terminated
                .parse2(list.tokens.clone())
                .unwrap_or_default();
            if list.path.is_ident("all") {
                parts.iter().any(|part| needs(part, cfg))
            } else {
                list.path.is_ident("any")
                    && !parts.is_empty()
                    && parts.iter().all(|part| needs(part, cfg))
            }
        }
        Meta::NameValue(_) => false,
    }
}

/// `#[test]`, `#[tokio::test]` and the like.
fn is_test_function(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path()
            .segments
            .last()
            .is_some_and(|last| last.ident == "test")
    })
}

/// Whether a body has something to decide or to get wrong: a branch, a loop, a closure (each
/// element's answer), arithmetic, a comparison, a cast, an index, or a second step, whose order
/// matters. A `?` alone passes an error on, and `self.field = value; self` is one step.
#[derive(Default)]
struct Decisions {
    found: bool,
}

impl Decisions {
    fn of(block: &Block) -> bool {
        let steps = match block.stmts.split_last() {
            Some((Stmt::Expr(Expr::Path(_), None), before)) => before.len(),
            _ => block.stmts.len(),
        };
        let mut decisions = Self { found: steps > 1 };
        decisions.visit_block(block);
        decisions.found
    }
}

impl<'ast> Visit<'ast> for Decisions {
    // A function inside a function is asked on its own.
    fn visit_item(&mut self, _: &'ast Item) {}

    fn visit_expr(&mut self, expr: &'ast Expr) {
        let decides = match expr {
            Expr::If(_)
            | Expr::Match(_)
            | Expr::While(_)
            | Expr::ForLoop(_)
            | Expr::Loop(_)
            | Expr::Closure(_)
            | Expr::Cast(_)
            | Expr::Index(_)
            | Expr::Let(_) => true,
            Expr::Binary(binary) => !matches!(binary.op, BinOp::BitOr(_)),
            _ => false,
        };
        if decides {
            self.found = true;
        } else {
            visit::visit_expr(self, expr);
        }
    }

    fn visit_local(&mut self, local: &'ast Local) {
        // `let .. else`.
        self.found |= local
            .init
            .as_ref()
            .is_some_and(|init| init.diverge.is_some());
        visit::visit_local(self, local);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        if mac.path.is_ident("matches") {
            self.found = true;
            return;
        }
        // The arguments of `format!`, `vec!` and the like are expressions.
        if let Ok(arguments) =
            Punctuated::<Expr, Token![,]>::parse_terminated.parse2(mac.tokens.clone())
        {
            for argument in &arguments {
                self.visit_expr(argument);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reasons::Cause;

    fn functions(text: &str) -> Vec<Function> {
        read(text, true).unwrap().functions
    }

    fn states(text: &str) -> Vec<(String, State)> {
        functions(text)
            .into_iter()
            .map(|function| (function.name, function.state))
            .collect()
    }

    fn decides(body: &str) -> bool {
        let text = format!("fn f() {{ {body} }}");
        functions(&text)[0].decides
    }

    #[test]
    fn a_function_is_named_after_what_holds_it() {
        let text = "mod m { impl<T> Reader<T> { fn next(&self) { fn inner() {} } } }\n\
                    impl fmt::Display for &a::Kind { fn fmt(&self) {} }\n\
                    trait T { fn given(&self) {} fn asked(&self); }\n\
                    verus! { fn exec() {} }\n";
        let names: Vec<_> = functions(text).into_iter().map(|f| f.name).collect();
        assert_eq!(
            names,
            [
                "m::Reader::next",
                "m::Reader::next::inner",
                "<Kind as Display>::fmt",
                "T::given",
                "exec"
            ]
        );
    }

    #[test]
    fn what_verus_says_of_a_function_is_read_from_its_attributes() {
        use State::{Checked, Proved, Trusted, Unproved};
        for (text, state) in [
            ("fn f() {}", Unproved),
            (
                "#[verus_spec(r => requires x, ensures y)] fn f() {}",
                Proved,
            ),
            ("#[verus_spec(returns y)] fn f() {}", Proved),
            (
                "#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures y))] fn f() {}",
                Proved,
            ),
            // A contract that promises nothing.
            ("#[verus_spec(requires x)] fn f() {}", Checked),
            (
                "#[verus_spec(r => requires holds(|ensures| x))] fn f() {}",
                Checked,
            ),
            ("#[verus_verify] fn f() {}", Checked),
            (
                "#[verus_verify(external_body)] #[verus_spec(r => ensures y)] fn f() {}",
                Trusted,
            ),
            (
                "#[verifier::external_body] #[verus_spec(r => ensures y)] fn f() {}",
                Trusted,
            ),
            ("#[verus_verify(external)] fn f() {}", Unproved),
            ("verus! { fn f() -> (r: u8) ensures r > 0 { 1 } }", Proved),
            ("verus! { fn f() -> (r: u8) returns 1u8 { 1 } }", Proved),
            ("verus! { fn f() -> u8 { 1 } }", Checked),
            (
                "verus! { #[verifier::external] fn f() -> u8 { 1 } }",
                Unproved,
            ),
            (
                "verus! { #[verifier(external_body)] fn f() -> (r: u8) ensures r > 0 { 1 } }",
                Trusted,
            ),
            ("#[verus_verify] impl A { fn f() {} }", Checked),
            ("impl A { fn f() {} }", Unproved),
            (
                "verus! { #[verifier::external] impl A { fn f() {} } }",
                Unproved,
            ),
        ] {
            let found = states(text);
            assert_eq!(found.len(), 1, "{text}");
            assert_eq!(found[0].1, state, "{text}");
        }
    }

    #[test]
    fn an_impls_marks_end_with_it() {
        assert_eq!(
            states("#[verus_verify] impl A { fn a() {} }\nimpl B { fn b() {} }"),
            [
                ("A::a".to_owned(), State::Checked),
                ("B::b".to_owned(), State::Unproved)
            ]
        );
        let of_trait: Vec<_> =
            functions("impl T for A { fn a() { fn i() {} } }\nimpl A { fn b() {} }")
                .into_iter()
                .map(|f| (f.name, f.of_trait))
                .collect();
        assert_eq!(
            of_trait,
            [
                ("<A as T>::a".to_owned(), true),
                ("<A as T>::a::i".to_owned(), false),
                ("A::b".to_owned(), false)
            ]
        );
    }

    #[test]
    fn ghost_code_and_tests_do_not_run() {
        for text in [
            "verus! { spec fn s() -> bool { true } proof fn p() { } }",
            "#[cfg(test)] mod t { fn f() {} }",
            "#[cfg(all(test, unix))] fn f() {}",
            "#[cfg(any(test))] impl A { fn f() {} }",
            "#[test] fn f() {}",
            "#[tokio::test] async fn f() {}",
            "#[cfg(verus_keep_ghost)] fn f() {}",
            "#![cfg(test)]\nfn f() {}",
            "macro_rules! m { () => { fn f() {} } }",
        ] {
            assert_eq!(states(text), [], "{text}");
        }
        for text in [
            "#[cfg(any(test, feature = \"x\"))] fn f() {}",
            "#[cfg(not(test))] fn f() {}",
            "#[cfg(any())] fn f() {}",
        ] {
            assert_eq!(states(text).len(), 1, "{text}");
        }
        assert_eq!(
            read("#[cfg(test)] mod support;\nmod real;", false)
                .unwrap()
                .test_modules,
            ["support"]
        );
    }

    #[test]
    fn one_step_with_no_branch_decides_nothing() {
        for body in [
            "",
            "self.len",
            "Self { a: 1, b: Vec::new() }",
            "inner(source, offset)",
            "Ok(read(path)?.into())",
            "self.cwd = Some(cwd.into()); self",
            "format!(\"{a} {b}\")",
            "fn helper() { if a { b } }",
        ] {
            assert!(!decides(body), "{body}");
        }
    }

    #[test]
    fn a_branch_a_loop_arithmetic_or_a_second_step_decides() {
        for body in [
            "if a { b } else { c }",
            "match a { A => 1, B => 2 }",
            "while a { b() }",
            "loop { b() }",
            "for a in b { c() }",
            "a + b",
            "a == b",
            "!a && b",
            "a[1]",
            "&a[1..]",
            "a as u32",
            "a.iter().any(|x| x.is_empty())",
            "matches!(a, A)",
            "format!(\"{}\", a - b)",
            "let Some(a) = b else { return };",
            "back_up(); delete()",
            "let a = b(); c(a)",
            "call(if a { b } else { c })",
        ] {
            assert!(decides(body), "{body}");
        }
    }

    #[test]
    fn the_code_leaves_out_comments_contracts_and_attributes() {
        let code = |text: &str| functions(text)[0].code.clone();
        let plain = code("fn f(x: u8) -> u8 { x + 1 }");
        assert_eq!(
            plain,
            code("/// Docs.\n#[inline]\npub fn f(x: u8)\n  -> u8 { /* why */ x + 1 }")
        );
        assert_eq!(
            plain,
            code("verus! { fn f(x: u8) -> u8 requires x < 9 { x + 1 } }")
        );
        assert_ne!(plain, code("fn f(x: u8) -> u8 { x + 2 }"));
        assert_ne!(plain, code("fn f(x: u16) -> u8 { x + 1 }"));
        assert_eq!(read("fn f() {}", false).unwrap().functions[0].code, "");
    }

    #[test]
    fn a_reason_belongs_to_the_function_under_it() {
        let text = "// unproved(vendor): only the vendor knows\n/// Docs.\n#[inline]\nfn a() {}\n\
                    /// Docs.\n// unproved(pending #4)\nfn b() {}\nfn c() {}\n\
                    impl X {\n    // unproved(library): serde reads the text\n    fn d() {}\n}\n";
        let causes: Vec<_> = functions(text)
            .into_iter()
            .map(|f| f.reason.map(|reason| reason.cause))
            .collect();
        assert_eq!(
            causes,
            [
                Some(Cause::Named("vendor".to_owned())),
                Some(Cause::Pending(4)),
                None,
                Some(Cause::Named("library".to_owned()))
            ]
        );
        assert!(read(text, false).unwrap().problems.is_empty());
    }

    #[test]
    fn a_reason_above_no_function_is_a_problem() {
        for (text, line, says) in [
            (
                "// unproved(vendor): only the vendor knows\n\nfn a() {}\n",
                1,
                "above no function",
            ),
            (
                "fn a() {}\n// unproved(vendor): only the vendor knows\nstruct S;\nfn b() {}\n",
                2,
                "above no function",
            ),
            (
                "fn a() {}\n// unproved(vendor): only the vendor knows\n",
                2,
                "above no function",
            ),
            (
                "fn a() {\n    // unproved(vendor): only the vendor knows\n    b();\n}\n",
                2,
                "above no function",
            ),
            (
                "// unproved(vendor): only the vendor knows\n// unproved(pending #4)\nfn a() {}\n",
                1,
                "above no function",
            ),
            (
                "// unproved(vendor): only the vendor knows\n#[inline]\n// unproved(pending #4)\nfn a() {}\n",
                3,
                "two `unproved` reasons",
            ),
            (
                "// unproved(soon): when there is time\nfn a() {}\n",
                1,
                "`soon` is no cause",
            ),
        ] {
            let file = read(text, false).unwrap();
            assert_eq!(file.problems.len(), 1, "{text}: {:?}", file.problems);
            assert_eq!(file.problems[0].0, line, "{text}");
            assert!(
                file.problems[0].1.contains(says),
                "{text}: {:?}",
                file.problems
            );
        }
    }

    #[test]
    fn a_reason_on_the_line_of_a_fn_is_not_above_it() {
        // Only a block comment can put both on one line.
        let file = read(
            "/*\n// unproved(vendor): only the vendor knows */ fn a() {}\n",
            false,
        )
        .unwrap();
        assert!(file.functions[0].reason.is_none());
        assert_eq!(
            file.problems
                .iter()
                .map(|(line, _)| *line)
                .collect::<Vec<_>>(),
            [2]
        );
    }

    /// The names of what Verus does not read.
    fn unread_names(text: &str) -> Vec<String> {
        unread(text).unwrap().into_iter().map(|p| p.name).collect()
    }

    #[test]
    fn a_constant_is_unread_unless_verus_or_no_normal_build_reads_it() {
        let text = "const PLAIN: u8 = { fn inner() {} 1 };\n\
                    verus! { const READ: u8 = 1; }\n\
                    #[cfg(test)] const TESTED: u8 = 1;\n\
                    #[cfg(verus_keep_ghost)] const GHOST: u8 = 1;\n";
        // And the function inside one is a function of its own.
        assert_eq!(unread_names(text), ["PLAIN", "inner"]);
    }

    #[test]
    fn a_trait_of_the_tests_or_of_a_proof_run_has_no_function_to_ask() {
        let text = "#[cfg(test)] trait T { fn t(&self) {} }\n\
                    #[cfg(verus_keep_ghost)] trait G { fn g(&self) {} }\n\
                    trait K { fn k(&self) {} }\n";
        let names: Vec<_> = functions(text).into_iter().map(|f| f.name).collect();
        assert_eq!(names, ["K::k"]);
    }

    #[test]
    fn a_word_of_verus_is_named_in_the_message() {
        for text in [
            "fn f() {\n    let tracked = 1;\n}",
            "verus! { fn f() { let tracked = 1; } }",
        ] {
            let error = read(text, false).unwrap_err().to_string();
            assert!(
                error.starts_with("line ") && error.contains("a word Verus keeps"),
                "{error}"
            );
        }
    }
}
