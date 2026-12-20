//! What the files of a run say about each other.
//!
//! A function with ghost parameters moves out of `verus!` only when every
//! caller does too: a caller still inside the block cannot pass the ghost
//! arguments of a `#[verus_spec(with ..)]` function, and a struct literal
//! that names a ghost field cannot be written in plain Rust. So the tool
//! reads every file of the run (and the `--world` files, which it never
//! changes) before it moves anything: [`Ctx`] holds the names that may move,
//! and the driver takes a name out of it when a function or struct that
//! needs it stays, or when a caller that stays uses it.

use std::collections::{BTreeMap, BTreeSet};
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Expr, ExprCall, ExprMethodCall, ExprStruct, FnArgKind, Item, ItemFn, ItemImpl, Pat, Type,
};

/// The names that may move, by what they need.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Ctx {
    /// A struct with ghost fields (`Ghost<..>` or `Tracked<..>`), and the
    /// names of those fields.
    pub structs: BTreeMap<String, BTreeSet<String>>,
    /// A function or method with ghost parameters.
    pub with_fns: BTreeSet<String>,
    /// The names of the exec fields of every struct read: a name that is a
    /// ghost field of one struct and an exec field of another cannot be told
    /// apart by name.
    pub exec_fields: BTreeSet<String>,
}

impl Ctx {
    /// Adds what the items of one `verus!` block hold.
    pub fn index(&mut self, items: &[Item]) {
        for item in items {
            match item {
                Item::Struct(data) if matches!(data.mode, verus_syn::DataMode::Default) => {
                    let ghosts = ghost_fields(&data.fields);
                    for field in &data.fields {
                        if let Some(name) = &field.ident
                            && !is_ghost_type(&field.ty)
                        {
                            self.exec_fields.insert(name.to_string());
                        }
                    }
                    if let Some(ghosts) = ghosts {
                        self.structs.insert(data.ident.to_string(), ghosts);
                    }
                }
                Item::Fn(function) if is_exec(&function.sig) => {
                    if has_ghost_params(&function.sig) {
                        self.with_fns.insert(function.sig.ident.to_string());
                    }
                }
                Item::Impl(block) if block.trait_.is_none() => {
                    for member in &block.items {
                        if let verus_syn::ImplItem::Fn(function) = member
                            && is_exec(&function.sig)
                            && has_ghost_params(&function.sig)
                        {
                            self.with_fns.insert(function.sig.ident.to_string());
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Whether `field` is a ghost field of some struct that may move.
    pub fn is_ghost_field(&self, field: &str) -> bool {
        self.structs.values().any(|fields| fields.contains(field))
    }

    /// Whether `field` is a ghost field, and no struct has an exec field of
    /// the name.
    pub fn is_only_ghost_field(&self, field: &str) -> bool {
        self.is_ghost_field(field) && !self.exec_fields.contains(field)
    }
}

fn is_exec(sig: &verus_syn::Signature) -> bool {
    matches!(sig.mode, verus_syn::FnMode::Default)
        && matches!(sig.publish, verus_syn::Publish::Default)
        && sig.broadcast.is_none()
}

fn has_ghost_params(sig: &verus_syn::Signature) -> bool {
    sig.inputs.iter().any(|arg| ghost_param(arg).is_some())
}

/// The names of a struct's ghost fields, when it has some and all of them
/// can be written with `#[cfg(verus_keep_ghost_body)]`.
fn ghost_fields(fields: &verus_syn::Fields) -> Option<BTreeSet<String>> {
    let verus_syn::Fields::Named(named) = fields else {
        return None;
    };
    let mut ghosts = BTreeSet::new();
    for field in &named.named {
        if !matches!(field.mode, verus_syn::DataMode::Default) {
            return None;
        }
        if is_ghost_type(&field.ty) {
            ghosts.insert(field.ident.as_ref()?.to_string());
        }
    }
    (!ghosts.is_empty()).then_some(ghosts)
}

/// `Ghost<..>` or `Tracked<..>`, as a whole type.
pub fn is_ghost_type(ty: &Type) -> bool {
    wrapper_of(ty).is_some()
}

/// `"Ghost"` or `"Tracked"` for a type of that name.
pub fn wrapper_of(ty: &Type) -> Option<&'static str> {
    let Type::Path(path) = ty else {
        return None;
    };
    let last = path.path.segments.last()?;
    match last.ident.to_string().as_str() {
        "Ghost" => Some("Ghost"),
        "Tracked" => Some("Tracked"),
        _ => None,
    }
}

/// A parameter written `Ghost(x): Ghost<T>` (or `Tracked`): the `with`
/// clause's own form.
pub fn ghost_param(arg: &verus_syn::FnArg) -> Option<&'static str> {
    if arg.tracked.is_some() {
        return None;
    }
    let FnArgKind::Typed(typed) = &arg.kind else {
        return None;
    };
    let Pat::TupleStruct(pattern) = &*typed.pat else {
        return None;
    };
    let name = pattern.path.get_ident()?.to_string();
    let wrapper = wrapper_of(&typed.ty)?;
    (name == wrapper && pattern.elems.len() == 1).then_some(wrapper)
}

/// What a function that stays calls and builds.
#[derive(Debug, Default)]
pub struct Refs {
    /// The names called, as `f(..)` or `.f(..)`.
    pub calls: BTreeSet<String>,
    /// The structs built by a literal.
    pub literals: BTreeSet<String>,
}

impl Refs {
    /// Adds what `other` holds.
    pub fn merge(&mut self, other: Self) {
        self.calls.extend(other.calls);
        self.literals.extend(other.literals);
    }

    /// What the exec members of an impl read.
    pub fn of_impl(block: &ItemImpl) -> Self {
        let mut refs = Self::default();
        refs.walk_impl(block);
        refs
    }

    /// What one method of an impl on `self_name` reads.
    pub fn of_impl_fn(function: &verus_syn::ImplItemFn, self_name: Option<String>) -> Self {
        let mut refs = Self::default();
        let mut walker = Walker {
            refs: &mut refs,
            self_name,
        };
        walker.visit_impl_item_fn(function);
        refs
    }

    /// What an item reads, if it is exec code.
    pub fn of_item(item: &Item) -> Self {
        let mut refs = Self::default();
        match item {
            Item::Fn(function) if is_exec(&function.sig) => refs.walk_fn(function, None),
            Item::Impl(block) => refs.walk_impl(block),
            Item::Const(constant) if matches!(constant.mode, verus_syn::FnMode::Default) => {
                let mut walker = Walker {
                    refs: &mut refs,
                    self_name: None,
                };
                walker.visit_item_const(constant);
            }
            _ => {}
        }
        refs
    }

    fn walk_fn(&mut self, function: &ItemFn, self_name: Option<String>) {
        let mut walker = Walker {
            refs: self,
            self_name,
        };
        walker.visit_item_fn(function);
    }

    fn walk_impl(&mut self, block: &ItemImpl) {
        let name = type_name(&block.self_ty);
        for member in &block.items {
            let mut walker = Walker {
                refs: self,
                self_name: name.clone(),
            };
            match member {
                verus_syn::ImplItem::Fn(function) if is_exec(&function.sig) => {
                    walker.visit_impl_item_fn(function);
                }
                verus_syn::ImplItem::Const(constant)
                    if matches!(constant.mode, verus_syn::FnMode::Default) =>
                {
                    walker.visit_impl_item_const(constant);
                }
                _ => {}
            }
        }
    }
}

/// The last identifier of a path type.
pub fn type_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(path) => path.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    }
}

struct Walker<'a> {
    refs: &'a mut Refs,
    self_name: Option<String>,
}

impl<'ast> Visit<'ast> for Walker<'_> {
    fn visit_expr_call(&mut self, node: &'ast ExprCall) {
        if let Expr::Path(path) = &*node.func
            && let Some(last) = path.path.segments.last()
        {
            self.refs.calls.insert(last.ident.to_string());
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
        self.refs.calls.insert(node.method.to_string());
        visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_struct(&mut self, node: &'ast ExprStruct) {
        if let Some(last) = node.path.segments.last() {
            let name = last.ident.to_string();
            if name == "Self" {
                if let Some(own) = &self.self_name {
                    self.refs.literals.insert(own.clone());
                }
            } else {
                self.refs.literals.insert(name);
            }
        }
        visit::visit_expr_struct(self, node);
    }
}
