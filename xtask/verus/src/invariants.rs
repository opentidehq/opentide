//! What Verus does not read cannot break a type's invariant (#5275).
//!
//! A `#[verifier::type_invariant]` holds of every value of its type, and each proof takes it as
//! given. Verus checks it where the code it reads builds or changes one. A plain function that can
//! see the private fields may build a value without it, and no proof run says so. [`check`], a part
//! of `cargo xtask verify-scope`, finds the code that Verus does not read and that
//!
//! - builds such a type: `T { .. }`, `T(..)`, `Self { .. }` in its `impl`;
//! - may change a field of one: `x.field = ..`, `&mut x.field`, `x.field.push(..)` where `x` is not
//!   known to be shared;
//! - is written by a derive that fills the fields from nothing or from a text (`Default`,
//!   `Deserialize`).
//!
//! Only the fields the invariant speaks of count: all of them, when it hands `self` on. It reads the
//! module of the type and those below it, or the whole crate when such a field is visible outside. It has names and no types, so it does not see a type under another name, a
//! field changed through a function that names neither the type nor a field only this type has in
//! the file, nor what a `macro_rules!` writes. A function on trust (`external_body`) is in the
//! trusted base, which review holds.

use crate::asked::Named;
use crate::functions::{self, Plain, ghost_only, test_only, type_name, unreadable};
use anyhow::Result;
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use verus_syn::parse::Parser;
use verus_syn::punctuated::Punctuated;
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Attribute, BinOp, Expr, FnArgKind, ImplItem, Item, ItemEnum, ItemImpl, ItemStruct, Macro,
    Member, Meta, Pat, Signature, Token, Type, Visibility,
};

/// The derives that build a value with no regard for an invariant.
const BUILDING_DERIVES: [&str; 3] = ["Default", "Deserialize", "Arbitrary"];

/// The methods of the standard library that change nothing, whatever they are called on.
const READING_METHODS: [&str; 22] = [
    "as_bytes",
    "as_deref",
    "as_ref",
    "as_slice",
    "as_str",
    "binary_search",
    "clone",
    "contains",
    "contains_key",
    "copied",
    "ends_with",
    "first",
    "get",
    "is_empty",
    "is_none",
    "is_some",
    "iter",
    "keys",
    "last",
    "len",
    "starts_with",
    "to_vec",
];

/// A type with an invariant, and where its fields are seen.
#[derive(Debug, Clone, Default)]
struct Guarded {
    krate: String,
    path: String,
    name: String,
    line: usize,
    /// The fields its invariant speaks of, by name or place.
    fields: BTreeSet<String>,
    /// The fields visible outside the module.
    visible: BTreeSet<String>,
    /// The fields no other type of its file has.
    own: BTreeSet<String>,
    /// Its variants, for an enum.
    variants: BTreeSet<String>,
    /// Whether code outside the module may build or change it.
    open: bool,
    /// Its derives that build a value.
    derives: Vec<String>,
}

/// Each place where code that Verus does not read may break a type's invariant.
pub fn check(sources: &Named) -> Result<Vec<String>> {
    let mut guarded = Vec::new();
    let mut problems = Vec::new();
    for (krate, source) in sources {
        if source.text.contains("type_invariant") {
            let Ok(found) = types(&source.text) else {
                // `asked::read` names a file that does not parse.
                continue;
            };
            guarded.extend(found.into_iter().map(|of| Guarded {
                krate: krate.clone(),
                path: source.path.clone(),
                ..of
            }));
        }
    }
    for of in &guarded {
        for derive in &of.derives {
            problems.push(format!(
                "{}:{}: `{}` has a type invariant and derives `{derive}`, which builds it with no \
                 proof: write the impl under `#[verus_verify]`",
                of.path, of.line, of.name
            ));
        }
    }
    for (krate, source) in sources {
        let near: Vec<&Guarded> = guarded
            .iter()
            .filter(|of| {
                of.krate == *krate
                    && (of.open || of.path == source.path || below(&source.path, &of.path))
                    && source.text.contains(&of.name)
            })
            .collect();
        if near.is_empty() {
            continue;
        }
        let Ok(unread) = functions::unread(&source.text) else {
            continue;
        };
        for code in &unread {
            for of in &near {
                if let Some(touch) = touch(code, of, of.path == source.path) {
                    problems.push(format!(
                        "{}:{}: `{}` {touch}, a type with an invariant, and Verus does not read \
                         it: put it under `#[verus_verify]`, or let a proved function do that step",
                        source.path, code.line, code.name
                    ));
                }
            }
        }
    }
    Ok(problems)
}

/// Whether the file `path` holds a module below that of the file `of`.
fn below(path: &str, of: &str) -> bool {
    path.strip_prefix(crate::asked::module_dir(of))
        .is_some_and(|rest| rest.starts_with('/'))
}

/// The types of a file, and those with an invariant.
#[derive(Default)]
struct Types {
    all: BTreeMap<String, Guarded>,
    /// How many types of the file have each field.
    shared: BTreeMap<String, usize>,
    /// The types with an invariant, each with the fields it speaks of: `None` for all.
    held: BTreeMap<String, Option<BTreeSet<String>>>,
    error: Option<verus_syn::Error>,
}

fn types(text: &str) -> Result<Vec<Guarded>> {
    let parsed = verus_syn::parse_file(text).map_err(unreadable)?;
    let mut types = Types::default();
    types.visit_file(&parsed);
    if let Some(error) = types.error {
        return Err(unreadable(error));
    }
    let Types {
        all, shared, held, ..
    } = types;
    Ok(all
        .into_values()
        .filter_map(|of| Some((held.get(&of.name)?, of)))
        .map(|(spoken, mut of)| {
            if let Some(spoken) = spoken {
                of.fields.retain(|field| spoken.contains(field));
            }
            of.open |= of.fields.iter().any(|field| of.visible.contains(field));
            // A place (`.0`) is a tuple's too.
            of.own = of
                .fields
                .iter()
                .filter(|field| shared.get(*field) == Some(&1) && field.parse::<usize>().is_err())
                .cloned()
                .collect();
            of
        })
        .collect())
}

/// The fields of `this` that *body* reads, or `None` when it uses `this` in another way.
fn spoken(this: &str, body: &verus_syn::Block) -> Option<BTreeSet<String>> {
    struct Spoken<'a> {
        this: &'a str,
        fields: BTreeSet<String>,
        whole: bool,
    }
    impl<'ast> Visit<'ast> for Spoken<'_> {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            let is_this = |of: &Expr| matches!(of, Expr::Path(of) if of.path.is_ident(self.this));
            match expr {
                Expr::Field(field) if is_this(&field.base) => {
                    self.fields.insert(member(&field.member));
                }
                Expr::Path(_) if is_this(expr) => self.whole = true,
                // Its arguments may hold `self`, unparsed.
                Expr::Macro(_) => self.whole = true,
                _ => visit::visit_expr(self, expr),
            }
        }
    }
    let mut spoken = Spoken {
        this,
        fields: BTreeSet::new(),
        whole: false,
    };
    spoken.visit_block(body);
    (!spoken.whole).then_some(spoken.fields)
}

fn member(of: &Member) -> String {
    match of {
        Member::Named(name) => name.to_string(),
        Member::Unnamed(at) => at.index.to_string(),
    }
}

fn is_invariant(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path()
            .segments
            .last()
            .is_some_and(|last| last.ident == "type_invariant")
    })
}

/// The derives of *attrs* among [`BUILDING_DERIVES`].
fn derives(attrs: &[Attribute]) -> Vec<String> {
    attrs
        .iter()
        .filter(|attr| attr.path().is_ident("derive"))
        .filter_map(|attr| {
            attr.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
                .ok()
        })
        .flatten()
        .filter_map(|derive| Some(derive.path().segments.last()?.ident.to_string()))
        .filter(|name| BUILDING_DERIVES.contains(&name.as_str()))
        .collect()
}

/// The name or the place of each field.
fn places(fields: &verus_syn::Fields) -> Vec<String> {
    fields
        .iter()
        .enumerate()
        .map(|(at, field)| {
            field
                .ident
                .as_ref()
                .map_or_else(|| at.to_string(), ToString::to_string)
        })
        .collect()
}

impl<'ast> Visit<'ast> for Types {
    fn visit_item_struct(&mut self, item: &'ast ItemStruct) {
        // A stand-in for another crate's type.
        if test_only(&item.attrs) || ghost_only(&item.attrs) {
            return;
        }
        let fields: BTreeSet<String> = places(&item.fields).into_iter().collect();
        for field in &fields {
            *self.shared.entry(field.clone()).or_default() += 1;
        }
        let name = item.ident.to_string();
        let visible = item
            .fields
            .iter()
            .zip(places(&item.fields))
            .filter(|(field, _)| !matches!(field.vis, Visibility::Inherited))
            .map(|(_, place)| place)
            .collect();
        self.all.insert(
            name.clone(),
            Guarded {
                name,
                line: item.ident.span().start().line,
                visible,
                derives: derives(&item.attrs),
                fields,
                ..Guarded::default()
            },
        );
    }

    fn visit_item_enum(&mut self, item: &'ast ItemEnum) {
        if test_only(&item.attrs) || ghost_only(&item.attrs) {
            return;
        }
        let name = item.ident.to_string();
        self.all.insert(
            name.clone(),
            Guarded {
                name,
                line: item.ident.span().start().line,
                variants: item.variants.iter().map(|v| v.ident.to_string()).collect(),
                // An enum's variants are as visible as the enum.
                open: !matches!(item.vis, Visibility::Inherited),
                derives: derives(&item.attrs),
                ..Guarded::default()
            },
        );
    }

    fn visit_item_impl(&mut self, item: &'ast ItemImpl) {
        for inner in &item.items {
            if let ImplItem::Fn(inner) = inner
                && is_invariant(&inner.attrs)
            {
                self.held
                    .insert(type_name(&item.self_ty), spoken("self", &inner.block));
            }
        }
    }

    fn visit_item_fn(&mut self, item: &'ast verus_syn::ItemFn) {
        if is_invariant(&item.attrs)
            && let Some(FnArgKind::Typed(first)) = item.sig.inputs.first().map(|arg| &arg.kind)
        {
            let fields = match &*first.pat {
                Pat::Ident(name) => spoken(&name.ident.to_string(), &item.block),
                _ => None,
            };
            self.held.insert(type_name(&first.ty), fields);
        }
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        if mac.path.is_ident("verus") {
            match verus_syn::parse2::<verus_syn::File>(mac.tokens.clone()) {
                Ok(block) => self.visit_file(&block),
                Err(error) => self.error = Some(error),
            }
        }
    }
}

/// What *code* does to the type *of* that Verus should see, as the words before its name end a
/// sentence. *home* says that it stands in the type's own file.
fn touch(code: &Plain, of: &Guarded, home: bool) -> Option<String> {
    let mut words = Words::default();
    if let Some(sig) = &code.sig {
        words.tokens(sig.to_token_stream());
    }
    words.tokens(code.body.to_token_stream());
    let inside = code.of.as_deref() == Some(of.name.as_str());
    let named = inside || words.0.contains(&of.name);
    let fields = match (named, home) {
        (true, _) => &of.fields,
        (false, true) => &of.own,
        (false, false) => return None,
    };
    let mut touches = Touches {
        of,
        inside,
        fields,
        shared: code.sig.as_ref().map(shared).unwrap_or_default(),
        found: None,
    };
    touches.visit_expr(&code.body);
    touches.found
}

/// The identifiers of a piece of code.
#[derive(Default)]
struct Words(BTreeSet<String>);

impl Words {
    fn tokens(&mut self, tokens: proc_macro2::TokenStream) {
        for token in tokens {
            match token {
                proc_macro2::TokenTree::Ident(ident) => {
                    self.0.insert(ident.to_string());
                }
                proc_macro2::TokenTree::Group(group) => self.tokens(group.stream()),
                _ => {}
            }
        }
    }
}

/// The parameters through which nothing can be changed: `&self`, `x: &T`, and one held by value
/// and not `mut`.
fn shared(sig: &Signature) -> BTreeSet<String> {
    let fixed = |ty: &Type| match ty {
        Type::Reference(of) => of.mutability.is_none(),
        Type::Path(_) => true,
        _ => false,
    };
    sig.inputs
        .iter()
        .filter_map(|arg| match &arg.kind {
            FnArgKind::Receiver(this) => {
                (this.mutability.is_none() && fixed(&this.ty)).then(|| "self".to_owned())
            }
            FnArgKind::Typed(arg) => match &*arg.pat {
                Pat::Ident(name) if name.mutability.is_none() && fixed(&arg.ty) => {
                    Some(name.ident.to_string())
                }
                _ => None,
            },
        })
        .collect()
}

/// The walk over a body.
struct Touches<'a> {
    of: &'a Guarded,
    /// Whether `Self` is the type.
    inside: bool,
    fields: &'a BTreeSet<String>,
    shared: BTreeSet<String>,
    /// The first thing found.
    found: Option<String>,
}

impl Touches<'_> {
    /// Whether *path* names the type's fields to build it: `T`, `Self`, `T::Variant`.
    fn builds(&self, path: &verus_syn::Path) -> bool {
        let own = |name: &str| name == self.of.name || (self.inside && name == "Self");
        let mut names = path.segments.iter().rev().map(|s| s.ident.to_string());
        match (names.next(), names.next()) {
            (Some(last), Some(before)) if self.of.variants.contains(&last) => own(&before),
            // `Kind::T` is a variant of another type.
            (Some(last), before) => {
                self.of.variants.is_empty()
                    && own(&last)
                    && before.is_none_or(|of| !of.starts_with(char::is_uppercase))
            }
            _ => false,
        }
    }

    fn build(&mut self) {
        let name = &self.of.name;
        self.found.get_or_insert_with(|| format!("builds `{name}`"));
    }

    /// The field of the type that *place* is in, unless what holds it is shared.
    fn change(&mut self, place: &Expr) {
        let mut at = place;
        let mut field = None;
        loop {
            at = match at {
                Expr::Field(inner) => {
                    let name = member(&inner.member);
                    if self.fields.contains(&name) {
                        field = Some(name);
                    }
                    &inner.base
                }
                Expr::Index(inner) => &inner.expr,
                Expr::Paren(inner) => &inner.expr,
                Expr::Unary(inner) => &inner.expr,
                Expr::Path(root) => {
                    if root
                        .path
                        .get_ident()
                        .is_some_and(|name| self.shared.contains(&name.to_string()))
                    {
                        return;
                    }
                    break;
                }
                _ => break,
            };
        }
        if let Some(field) = field {
            let name = &self.of.name;
            self.found
                .get_or_insert_with(|| format!("may change `{field}` of `{name}`"));
        }
    }
}

impl<'ast> Visit<'ast> for Touches<'_> {
    // A function inside a function is read on its own.
    fn visit_item(&mut self, _: &'ast Item) {}

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match expr {
            Expr::Struct(of) if self.builds(&of.path) => self.build(),
            // A tuple struct's name is its constructor, called or passed on.
            Expr::Path(of) if self.builds(&of.path) => self.build(),
            Expr::Assign(of) => self.change(&of.left),
            Expr::Binary(of) if assigns(&of.op) => self.change(&of.left),
            Expr::Reference(of) if of.mutability.is_some() => self.change(&of.expr),
            Expr::MethodCall(of) if !READING_METHODS.contains(&of.method.to_string().as_str()) => {
                self.change(&of.receiver);
            }
            _ => {}
        }
        visit::visit_expr(self, expr);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        if let Ok(arguments) =
            Punctuated::<Expr, Token![,]>::parse_terminated.parse2(mac.tokens.clone())
        {
            for argument in &arguments {
                self.visit_expr(argument);
            }
        }
    }
}

fn assigns(op: &BinOp) -> bool {
    matches!(
        op,
        BinOp::AddAssign(_)
            | BinOp::SubAssign(_)
            | BinOp::MulAssign(_)
            | BinOp::DivAssign(_)
            | BinOp::RemAssign(_)
            | BinOp::BitXorAssign(_)
            | BinOp::BitAndAssign(_)
            | BinOp::BitOrAssign(_)
            | BinOp::ShlAssign(_)
            | BinOp::ShrAssign(_)
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scope::Source;

    /// A type with an invariant on `at` and `ends`, and none on `note`.
    const HELD: &str = "#[verus_verify]\n#[derive(Debug)]\npub struct Held { at: usize, \
                        ends: Vec<usize>, pub note: u8 }\nstruct Other { at: u8 }\n\
                        verus! { impl Held { #[verifier::type_invariant] spec fn wf(self) -> bool \
                        { self.at < 9 && forall|i: int| 0 <= i < self.ends.len() ==> \
                        self.ends[i] > 0 } } }\n";

    fn found(files: &[(&str, &str)]) -> Vec<String> {
        let sources = files
            .iter()
            .map(|(path, text)| {
                (
                    "a".to_owned(),
                    Source {
                        path: format!("crates/a/src/{path}"),
                        text: (*text).to_owned(),
                    },
                )
            })
            .collect();
        check(&sources).unwrap()
    }

    /// What is found of `code` in the file of [`HELD`], up to the comma.
    fn beside(code: &str) -> Vec<String> {
        found(&[("x.rs", &format!("{HELD}{code}"))])
            .iter()
            .map(|problem| {
                let (_, said) = problem.split_once(": ").unwrap();
                said.split_once(", a type").map_or(said, |(said, _)| said)
            })
            .map(str::to_owned)
            .collect()
    }

    #[test]
    fn a_problem_says_where_and_what_to_do() {
        assert_eq!(
            found(&[("x.rs", &format!("{HELD}fn f() {{ Held {{ ..o }}; }}"))]),
            [
                "crates/a/src/x.rs:6: `f` builds `Held`, a type with an invariant, and Verus does \
                 not read it: put it under `#[verus_verify]`, or let a proved function do that step"
            ]
        );
    }

    #[test]
    fn unread_code_that_builds_the_type_is_found() {
        for code in [
            "fn f() -> Held { Held { at: 1, ends: v, note: 0 } }",
            "fn f() -> Held { self::Held { at: 1, ends: v, note: 0 } }",
            "impl Held { fn f() -> Self { Self { at: 1, ends: v, note: 0 } } }",
            "fn f() { vec![Held { at: 1, ends: v, note: 0 }] }",
            "#[verus_verify(external)] fn f() -> Held { Held { at: 1, ends: v, note: 0 } }",
        ] {
            let said = beside(code);
            assert_eq!(said.len(), 1, "{code}");
            assert!(
                said[0].ends_with("`f` builds `Held`") || said[0].contains("::f` builds `Held`")
            );
        }
        assert_eq!(
            beside("static S: Held = Held { at: 1, ends: v, note: 0 };"),
            ["`S` builds `Held`"]
        );
        assert_eq!(
            beside("impl Held { const S: Self = Self { at: 1, ends: v, note: 0 }; }"),
            ["`Held::S` builds `Held`"]
        );
    }

    #[test]
    fn unread_code_that_may_change_a_field_is_found() {
        for (code, field) in [
            ("fn f(h: &mut Held) { h.at = 3; }", "at"),
            ("fn f(h: &mut Held) { h.at += 3; }", "at"),
            ("fn f(h: &mut Held) { h.ends[0] = 3; }", "ends"),
            ("fn f(h: &mut Held) { h.ends.push(3); }", "ends"),
            ("fn f(mut h: Held) { std::mem::take(&mut h.ends); }", "ends"),
            (
                "fn f(h: &mut Held) { for e in h.ends.iter_mut() { *e = 0; } }",
                "ends",
            ),
            // Through another type: only `Held` has an `ends` in the file.
            ("fn f(w: &mut Wrap) { (w.held).ends.clear(); }", "ends"),
            ("fn f(h: &mut Held) { (h.ends).clear(); }", "ends"),
            ("fn f(h: &mut Held) { *h.at = 3; }", "at"),
        ] {
            assert_eq!(
                beside(code),
                [format!("`f` may change `{field}` of `Held`")],
                "{code}"
            );
        }
        // A receiver is shared only when neither it nor its type lets it change.
        for receiver in ["&mut self", "mut self", "self: &mut Self"] {
            assert_eq!(
                beside(&format!(
                    "impl Held {{ fn f({receiver}) {{ self.at = 3; }} }}"
                )),
                ["`Held::f` may change `at` of `Held`"],
                "{receiver}"
            );
        }
    }

    #[test]
    fn what_cannot_break_the_invariant_is_left_alone() {
        for code in [
            // Read by Verus, or on trust.
            "#[verus_verify] fn f() -> Held { Held { at: 1, ends: v, note: 0 } }",
            "#[verus_spec(r => ensures r.wf())] fn f() -> Held { Held { at: 1, ends: v, note: 0 } }",
            "#[verus_verify(external_body)] fn f(h: &mut Held) { h.at = 3; }",
            "#[verus_verify] impl Held { fn f(&mut self) { self.at = 3; } }",
            "verus! { fn f(h: &mut Held) { h.at = 3; } }",
            "verus! { const C: Held = Held { at: 1, ends: v, note: 0 }; }",
            // Reads.
            "fn f(h: &Held) -> usize { h.at + h.ends.len() }",
            "fn f(h: &Held) { h.ends.custom(); }",
            "fn f(h: &mut Held) -> usize { h.at + 1 }",
            "fn f(h: &mut Held) { g(&h.at); }",
            // Another type's literal.
            "fn f() -> Other { Other { at: 1 } }",
            "fn f(h: Held) { h.ends.into_iter(); }",
            "fn f() { given().ends.iter(); }",
            "impl fmt::Debug for Held { fn fmt(&self, f: &mut F) { f.pad(self.ends.text()) } }",
            "fn f(h: Held) { let Held { at, .. } = h; }",
            "fn f() { Held::new(1); Kind::Held(1); }",
            // A field the invariant says nothing of, and another type's of the same name.
            "fn f(h: &mut Held) { h.note = 3; }",
            "fn f(o: &mut Other) { o.at = 3; }",
            // Tests.
            "#[cfg(test)] mod tests { fn f() -> Held { Held { at: 1, ends: v, note: 0 } } }",
        ] {
            assert_eq!(beside(code), Vec::<String>::new(), "{code}");
        }
    }

    #[test]
    fn an_invariant_that_hands_self_on_speaks_of_every_field() {
        let held = |body: &str| {
            format!(
                "struct Held {{ at: usize, note: u8 }}\nverus! {{ impl Held {{ \
                 #[verifier::type_invariant] spec fn wf(self) -> bool {{ {body} }} }} }}\n\
                 fn f(h: &mut Held) {{ h.note = 3; }}"
            )
        };
        assert_eq!(found(&[("x.rs", &held("self.at < 9"))]).len(), 0);
        assert_eq!(found(&[("x.rs", &held("self.small()"))]).len(), 1);
        assert_eq!(found(&[("x.rs", &held("small(self)"))]).len(), 1);
        // A macro's arguments are not read, so they may hold all of it.
        assert_eq!(
            found(&[("x.rs", &held("matches!(self, Held { at: 0, .. })"))]).len(),
            1
        );
        // The other way to write one.
        let free = "struct Held { at: usize, note: u8 }\nverus! { #[verifier::type_invariant] \
                    spec fn wf(h: Held) -> bool { h.at < 9 } }\n\
                    fn f(h: &mut Held) { h.note = 3; }\nfn g(h: &mut Held) { h.at = 3; }";
        let said = found(&[("x.rs", free)]);
        assert_eq!(said.len(), 1);
        assert!(said[0].contains("`g` may change `at`"));
    }

    #[test]
    fn a_tuple_struct_and_an_enum_are_built_by_name() {
        let tuple = "struct Id(u8);\nverus! { impl Id { #[verifier::type_invariant] spec fn \
                     wf(self) -> bool { self.0 < 9 } } }\n";
        for (code, count) in [
            ("fn f() { Id(3) }", 1),
            ("fn f() { x.map(Id) }", 1),
            ("fn f(i: &mut Id) { i.0 = 3; }", 1),
            // A tuple's place, in code that does not name the type.
            ("fn f(p: &mut (u8, u8)) { p.0 = 3; }", 0),
            ("fn f() { Kind::Id(3) }", 0),
        ] {
            assert_eq!(
                found(&[("x.rs", &format!("{tuple}{code}"))]).len(),
                count,
                "{code}"
            );
        }
        let of_enum = "enum End { At(u8), None }\nverus! { impl End { \
                       #[verifier::type_invariant] spec fn wf(self) -> bool { small(self) } } }\n";
        for (code, count) in [
            ("fn f() { End::At(3) }", 1),
            ("impl End { fn f() { Self::At(3) } }", 1),
            ("fn f() { End::new(3) }", 0),
            ("fn f() { Other::At(3) }", 0),
        ] {
            assert_eq!(
                found(&[("x.rs", &format!("{of_enum}{code}"))]).len(),
                count,
                "{code}"
            );
        }
    }

    #[test]
    fn an_invariant_that_reads_into_a_field_speaks_of_that_field() {
        let held = "struct Held { span: Span, note: u8 }\nverus! { impl Held { \
                    #[verifier::type_invariant] spec fn wf(self) -> bool { self.span.start < 9 } \
                    } }\n";
        let found = |code: &str| found(&[("x.rs", &format!("{held}{code}"))]).len();
        assert_eq!(found("fn f(h: &mut Held) { h.span = s; }"), 1);
        assert_eq!(found("fn f(h: &mut Held) { h.note = 3; }"), 0);
    }

    #[test]
    fn a_derive_is_reported_at_the_line_of_its_struct_or_enum() {
        let text = "#[derive(Default)]\nstruct Held { at: u8 }\n\
                    #[derive(Default)]\nenum End { None }\n\
                    verus! { impl Held { #[verifier::type_invariant] spec fn wf(self) -> bool \
                    { self.at < 9 } }\n\
                    impl End { #[verifier::type_invariant] spec fn wf(self) -> bool { true } } }\n";
        let said = |line: u8, name: &str| {
            format!(
                "crates/a/src/x.rs:{line}: `{name}` has a type invariant and derives `Default`, \
                 which builds it with no proof: write the impl under `#[verus_verify]`"
            )
        };
        assert_eq!(found(&[("x.rs", text)]), [said(4, "End"), said(2, "Held")]);
    }

    #[test]
    fn a_type_of_the_tests_or_of_a_proof_run_alone_is_not_held() {
        for only in ["test", "verus_keep_ghost"] {
            for item in ["struct Held { at: u8 }", "enum Held { None }"] {
                let text = format!(
                    "#[cfg({only})]\n#[derive(Default)]\n{item}\nverus! {{ impl Held {{ \
                     #[verifier::type_invariant] spec fn wf(self) -> bool {{ true }} }} }}\n"
                );
                assert_eq!(found(&[("x.rs", &text)]), Vec::<String>::new(), "{text}");
            }
        }
    }

    #[test]
    fn an_enum_is_read_outside_its_module_only_when_it_is_visible_there() {
        let of_enum = |vis: &str| {
            format!(
                "{vis}enum End {{ At(u8) }}\nverus! {{ impl End {{ \
                 #[verifier::type_invariant] spec fn wf(self) -> bool {{ true }} }} }}\n"
            )
        };
        let found = |vis: &str| {
            found(&[("x.rs", &of_enum(vis)), ("lib.rs", "fn f() { End::At(3) }")]).len()
        };
        assert_eq!(found("pub "), 1);
        assert_eq!(found("pub(crate) "), 1);
        assert_eq!(found(""), 0);
    }

    #[test]
    fn a_derive_that_builds_the_type_is_found() {
        let derived = HELD.replace(
            "derive(Debug)",
            "derive(Debug, serde::Deserialize, Default)",
        );
        let said = found(&[("x.rs", &derived)]);
        assert_eq!(said.len(), 2);
        assert!(said[0].contains("derives `Deserialize`") && said[1].contains("derives `Default`"));
    }

    #[test]
    fn the_modules_that_see_the_fields_are_read_and_no_others() {
        let builds = "fn f() { Held { at: 1, ends: v, note: 0 } }";
        let changes = "fn f(h: &mut Held) { h.at = 3; }";
        let paths = |files: &[(&str, &str)]| -> Vec<String> {
            found(files)
                .iter()
                .map(|said| said.split(':').next().unwrap().to_owned())
                .collect()
        };
        assert_eq!(
            paths(&[
                ("x.rs", HELD),
                ("x/below.rs", builds),
                ("x/deep/below.rs", changes),
                ("xy.rs", builds),
                ("lib.rs", builds),
                // Another type's field, in a file that never names this one.
                ("x/unnamed.rs", "fn f(o: &mut O) { o.at = 3; }"),
            ]),
            ["crates/a/src/x/below.rs", "crates/a/src/x/deep/below.rs"]
        );
        // `note` is visible outside, and the invariant says nothing of it; `at` is another matter.
        let open = HELD.replace("at: usize", "pub(crate) at: usize");
        assert_eq!(
            paths(&[("x.rs", &open), ("lib.rs", changes)]),
            ["crates/a/src/lib.rs"]
        );
    }
}
