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
    /// A function or method with ghost parameters, by name: which of its
    /// parameters are ghost references (`reads: &mut Ghost<int>`), whose
    /// arguments carry no `Ghost(..)` mark at a call.
    pub with_fns: BTreeMap<String, Vec<FnShape>>,
    /// Names defined twice with different ghost parameters: a name cannot
    /// tell the definitions apart, so none of them moves and no call to them
    /// is rewritten.
    pub conflicts: BTreeSet<String>,
    /// Functions with ghost parameters that stay in `verus!`, or are defined
    /// in files that are read but never changed: a call to one cannot be
    /// written in plain Rust.
    pub stuck: BTreeMap<String, Vec<FnShape>>,
    /// The names of the exec fields of every struct read: a name that is a
    /// ghost field of one struct and an exec field of another cannot be told
    /// apart by name.
    pub exec_fields: BTreeSet<String>,
    /// For each struct with ghost fields, the names of its `pub` fields and
    /// whether all of them are: another crate can name no other field of it
    /// and cannot build it by a literal unless all are.
    pub public_fields: BTreeMap<String, (BTreeSet<String>, bool)>,
}

impl Ctx {
    /// Puts `other`'s definitions over this one's: a name `other` defines, as
    /// a function that may move, one that stays or a struct, replaces what this
    /// holds under the name.
    pub fn overlay(&mut self, other: &Self) {
        for name in other.with_fns.keys().chain(other.stuck.keys()) {
            self.with_fns.remove(name);
            self.stuck.remove(name);
        }
        for name in other.structs.keys() {
            self.structs.remove(name);
            self.public_fields.remove(name);
        }
        self.public_fields.extend(other.public_fields.clone());
        self.with_fns.extend(other.with_fns.clone());
        self.stuck.extend(other.stuck.clone());
        self.structs.extend(other.structs.clone());
        self.conflicts.extend(other.conflicts.iter().cloned());
        self.exec_fields.extend(other.exec_fields.iter().cloned());
    }

    /// Notes the exec fields of the structs outside `verus!`: a field of
    /// one is never ghost.
    pub fn index_plain(&mut self, items: &[Item]) {
        for item in items {
            match item {
                Item::Struct(data) => {
                    for field in &data.fields {
                        if let Some(name) = &field.ident {
                            self.exec_fields.insert(name.to_string());
                        }
                    }
                }
                Item::Mod(module) => {
                    if let Some((_, inner)) = &module.content {
                        self.index_plain(inner);
                    }
                }
                _ => {}
            }
        }
    }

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
                        let public: BTreeSet<String> = data
                            .fields
                            .iter()
                            .filter(|field| matches!(field.vis, verus_syn::Visibility::Public(_)))
                            .filter_map(|field| field.ident.as_ref().map(ToString::to_string))
                            .collect();
                        let whole = data
                            .fields
                            .iter()
                            .all(|field| matches!(field.vis, verus_syn::Visibility::Public(_)));
                        self.public_fields
                            .insert(data.ident.to_string(), (public, whole));
                        self.structs.insert(data.ident.to_string(), ghosts);
                    }
                }
                Item::Fn(function) if is_exec(&function.sig) => {
                    self.index_fn(&function.sig);
                }
                Item::Impl(block) if block.trait_.is_none() => {
                    for member in &block.items {
                        if let verus_syn::ImplItem::Fn(function) = member
                            && is_exec(&function.sig)
                        {
                            self.index_fn(&function.sig);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn index_fn(&mut self, sig: &verus_syn::Signature) {
        if !has_ghost_params(sig) {
            return;
        }
        let name = sig.ident.to_string();
        let shape = FnShape::of(sig);
        let shapes = self.with_fns.entry(name.clone()).or_default();
        if let Some(same) = shapes.iter().find(|known| known.arity == shape.arity) {
            if *same != shape {
                self.conflicts.insert(name);
            }
        } else {
            shapes.push(shape);
        }
    }

    /// Moves `name` from the functions that may move to the ones that
    /// stay.
    pub fn stick(&mut self, name: &str) {
        if let Some(shapes) = self.with_fns.remove(name) {
            let stuck = self.stuck.entry(name.to_string()).or_default();
            for shape in shapes {
                if !stuck.contains(&shape) {
                    stuck.push(shape);
                }
            }
        }
    }

    /// The shape of the function `name` that a call with `args` arguments
    /// can mean, in the functions that may move.
    pub fn shape_of(&self, name: &str, args: usize, method: bool) -> Option<&FnShape> {
        self.with_fns
            .get(name)?
            .iter()
            .find(|shape| shape.takes(args, method))
    }

    /// Whether a call with `args` arguments can mean a function with ghost
    /// parameters that stays in `verus!`.
    pub fn is_stuck(&self, name: &str, args: usize, method: bool) -> bool {
        self.conflicts.contains(name)
            || self
                .stuck
                .get(name)
                .is_some_and(|shapes| shapes.iter().any(|shape| shape.takes(args, method)))
    }

    /// Adds the functions with ghost parameters of files that stay as they
    /// are.
    pub fn index_world(&mut self, items: &[Item]) {
        let mut other = Self::default();
        other.index(items);
        for (name, shapes) in other.with_fns {
            let stuck = self.stuck.entry(name).or_default();
            for shape in shapes {
                if !stuck.contains(&shape) {
                    stuck.push(shape);
                }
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
    matches!(
        sig.mode,
        verus_syn::FnMode::Default | verus_syn::FnMode::Exec(_)
    ) && matches!(sig.publish, verus_syn::Publish::Default)
        && sig.broadcast.is_none()
}

fn has_ghost_params(sig: &verus_syn::Signature) -> bool {
    ghost_result_tuple(sig).is_some()
        || sig
            .inputs
            .iter()
            .any(|arg| ghost_param(arg).is_some() || ghost_ref_param(arg).is_some())
}

/// The result type `(A, .., Ghost<T>)`: the exec values, then one ghost
/// value, which a `with` clause returns as `-> out: Ghost<T>`.
pub fn ghost_result_tuple(sig: &verus_syn::Signature) -> Option<&verus_syn::TypeTuple> {
    let verus_syn::ReturnType::Type(_, tracked, _, ty) = &sig.output else {
        return None;
    };
    if tracked.is_some() {
        return None;
    }
    let Type::Tuple(tuple) = &**ty else {
        return None;
    };
    (tuple.elems.len() >= 2 && wrapper_of(tuple.elems.last()?) == Some("Ghost")).then_some(tuple)
}

/// Which parameters of a function are ghost references.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnShape {
    /// Whether the first parameter is `self`.
    pub receiver: bool,
    /// How many parameters it has, `self` included.
    pub arity: usize,
    /// Whether it returns `(A, .., Ghost<T>)`.
    pub result: bool,
    /// How many exec values that result holds before its ghost one.
    pub exec_len: usize,
    /// The positions (among all the parameters, `self` first) of the
    /// parameters written `name: &mut Ghost<T>`.
    pub refs: BTreeSet<usize>,
}

impl FnShape {
    /// The shape of one signature.
    pub fn of(sig: &verus_syn::Signature) -> Self {
        Self {
            receiver: sig
                .inputs
                .first()
                .is_some_and(|arg| matches!(arg.kind, FnArgKind::Receiver(_))),
            arity: sig.inputs.len(),
            result: ghost_result_tuple(sig).is_some(),
            exec_len: ghost_result_tuple(sig).map_or(0, |tuple| tuple.elems.len() - 1),
            refs: sig
                .inputs
                .iter()
                .enumerate()
                .filter(|(_, arg)| ghost_ref_param(arg).is_some())
                .map(|(at, _)| at)
                .collect(),
        }
    }

    /// Whether a call with `args` arguments can be a call to it.
    pub fn takes(&self, args: usize, method: bool) -> bool {
        self.arity
            == if method && self.receiver {
                args + 1
            } else {
                args
            }
    }

    /// Whether the argument at `at` of a call is a ghost reference: `method`
    /// says the call is `x.f(..)`, which leaves the receiver out of the
    /// arguments.
    pub fn is_ref_arg(&self, at: usize, method: bool) -> bool {
        let at = if method && self.receiver { at + 1 } else { at };
        self.refs.contains(&at)
    }
}

/// A parameter written `name: &mut Ghost<T>` (a ghost counter, passed on and
/// assigned through) or `name: Ghost<T>`, bound by name, which a `with`
/// clause takes as `Tracked(name): Tracked<&mut Ghost<T>>` (`Tracked<Ghost<T>>`):
/// the value is passed as it is, and the body reads it as it did. The name.
pub fn ghost_ref_param(arg: &verus_syn::FnArg) -> Option<String> {
    if arg.tracked.is_some() {
        return None;
    }
    let FnArgKind::Typed(typed) = &arg.kind else {
        return None;
    };
    let Pat::Ident(name) = &*typed.pat else {
        return None;
    };
    let ghost = match &*typed.ty {
        Type::Reference(reference) => {
            reference.mutability.is_some() && wrapper_of(&reference.elem) == Some("Ghost")
        }
        // `g: Ghost<T>`, bound by name: the whole `Ghost<T>` is passed.
        other => wrapper_of(other) == Some("Ghost"),
    };
    ghost.then(|| name.ident.to_string())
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
    /// The fields named in the exec code (not in a proof block, an assert, a
    /// contract or an invariant): a ghost field among them is named in code
    /// that a normal build still compiles.
    pub fields: BTreeSet<String>,
}

impl Refs {
    /// Adds what `other` holds.
    pub fn merge(&mut self, other: Self) {
        self.calls.extend(other.calls);
        self.literals.extend(other.literals);
        self.fields.extend(other.fields);
    }

    /// The names an item defines: its functions and methods in `calls`, its
    /// structs and enums in `literals`.
    pub fn defined_by(item: &Item) -> Self {
        let mut refs = Self::default();
        match item {
            Item::Fn(function) => {
                refs.calls.insert(function.sig.ident.to_string());
            }
            Item::Struct(data) => {
                refs.literals.insert(data.ident.to_string());
            }
            Item::Enum(data) => {
                refs.literals.insert(data.ident.to_string());
            }
            Item::Impl(block) => {
                for member in &block.items {
                    if let verus_syn::ImplItem::Fn(function) = member {
                        refs.calls.insert(function.sig.ident.to_string());
                    }
                }
            }
            _ => {}
        }
        refs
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

    fn visit_expr_field(&mut self, node: &'ast verus_syn::ExprField) {
        if let verus_syn::Member::Named(name) = &node.member {
            self.refs.fields.insert(name.to_string());
        }
        visit::visit_expr_field(self, node);
    }

    // What a normal build does not compile.
    fn visit_signature_spec(&mut self, _: &'ast verus_syn::SignatureSpec) {}

    fn visit_assert(&mut self, _: &'ast verus_syn::Assert) {}

    fn visit_assert_forall(&mut self, _: &'ast verus_syn::AssertForall) {}

    fn visit_assume(&mut self, _: &'ast verus_syn::Assume) {}

    fn visit_local(&mut self, node: &'ast verus_syn::Local) {
        if node.ghost.is_none() && node.tracked.is_none() {
            visit::visit_local(self, node);
        }
    }

    fn visit_expr_unary(&mut self, node: &'ast verus_syn::ExprUnary) {
        if !matches!(node.op, verus_syn::UnOp::Proof(_)) {
            visit::visit_expr_unary(self, node);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast verus_syn::ExprWhile) {
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
    }

    fn visit_expr_loop(&mut self, node: &'ast verus_syn::ExprLoop) {
        self.visit_block(&node.body);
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
