//! One `verus!` item, moved out as plain Rust with Verus attributes, or left.
//!
//! An item moves when every part of it has a plain-Rust form the tool can
//! write; otherwise it stays in the contract block and a [`Finding`] says
//! why. Ghost items (`spec fn`, `proof fn`, broadcast groups, specifications
//! of other crates' items) always stay: that is what the contract block is.

#![expect(
    clippy::string_slice,
    reason = "every range is a span of the parsed source or a line start, which are char boundaries"
)]

use super::attr::{self, Kind};
use super::body::Body;
use super::source::{Edit, Source, apply, remove_list_items};
use super::validate::{Shape, ghost_use, plain_rust};
use super::world::{
    Ctx, Refs, ghost_param, ghost_ref_param, ghost_result_tuple, is_ghost_type, type_name,
    wrapper_of,
};
use std::collections::BTreeSet;
use std::ops::Range;
use verus_syn::{
    Attribute, Block, FnMode, ImplItem, Item, ItemConst, ItemFn, ItemImpl, Publish, ReturnType,
    Signature, Visibility,
};

/// Why a trait method with ghost parts stays: a limit of Verus, not of the
/// tool.
pub const TRAIT_WITH: &str =
    "a trait method with ghost parameters or a ghost result: Verus refuses `with` on trait methods";

/// Why a function with ghost parameters that a staying caller passes stays.
const UNPLACED: &str =
    "ghost parameters, and a caller that stays in `verus!` (or elsewhere) passes them";

/// Why an item stays.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kept {
    /// The tool cannot write it.
    Tool,
    /// It is ghost: it stays by design.
    Ghost,
    /// Verus has no plain-Rust form for it: it stays by design, and is listed.
    Upstream,
}

/// Why an item is not outside `verus!`.
#[derive(Debug, Clone)]
pub struct Finding {
    /// The line of the item, from 1.
    pub line: usize,
    /// What the item is.
    pub what: String,
    /// Why it stays.
    pub why: String,
    /// Whether it stays by design (it is ghost) rather than because the tool
    /// cannot write it.
    pub by_design: bool,
    /// Whether it is exec code that stays by design because Verus has no
    /// form for it outside `verus!`: listed with the items not converted.
    pub upstream: bool,
}

/// Where a piece of output goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dest {
    /// Outside `verus!`, in place.
    Main,
    /// The contract block.
    Stay,
}

/// A piece of output text (no leading blank lines or comments).
#[derive(Debug, Clone)]
pub struct Piece {
    /// Where it goes.
    pub dest: Dest,
    /// Its text.
    pub text: String,
}

/// The part of a function the conversion reads, whichever item it is.
struct FnParts<'a> {
    attrs: &'a [Attribute],
    vis: &'a Visibility,
    sig: &'a Signature,
    block: &'a Block,
    item: Range<usize>,
    /// The type of the impl the function is in.
    self_name: Option<String>,
    /// Whether the impl is of a trait, whose methods take no `with` clause.
    in_trait: bool,
}

/// The converter of one file's items.
pub struct Converter<'a> {
    src: &'a Source<'a>,
    ctx: &'a Ctx,
    /// What stayed and why.
    pub findings: Vec<Finding>,
    /// Whether an attribute on an expression or a loop was written, which
    /// needs `proc_macro_hygiene` under Verus.
    pub loops: bool,
    /// The functions and structs that could not move, though they could
    /// have: whatever needed them moved must stay too.
    pub failed: BTreeSet<String>,
    /// What the functions that stayed call and build.
    pub stay_refs: Refs,
}

/// What `attributes` read.
struct Attrs {
    /// The `#[verus_verify(..)]` arguments.
    verify: Vec<String>,
    /// Whether an attribute already says them.
    placed: bool,
    /// Where the first attribute that is neither a doc comment nor one of
    /// those starts.
    first_other: Option<usize>,
}

type Stay = (String, Kept);

fn unhandled<T>(why: impl Into<String>) -> Result<T, Stay> {
    Err((why.into(), Kept::Tool))
}

fn ghost<T>(why: impl Into<String>) -> Result<T, Stay> {
    Err((why.into(), Kept::Ghost))
}

impl<'a> Converter<'a> {
    /// A converter over `src`.
    pub fn new(src: &'a Source<'a>, ctx: &'a Ctx) -> Self {
        Self {
            src,
            ctx,
            findings: Vec::new(),
            loops: false,
            failed: BTreeSet::new(),
            stay_refs: Refs::default(),
        }
    }

    /// Notes that `name` stayed for a reason of its own.
    fn failure(&mut self, name: &str, why: &Stay) {
        if why.1 == Kept::Tool {
            self.failed.insert(name.to_string());
        }
    }

    fn finding(&mut self, at: usize, what: String, (why, kept): Stay) {
        self.findings.push(Finding {
            line: self.src.line_of(at),
            what,
            why,
            by_design: kept != Kept::Tool,
            upstream: kept == Kept::Upstream,
        });
    }

    fn stay(&mut self, range: &Range<usize>, what: String, why: Stay) -> Vec<Piece> {
        self.finding(range.start, what, why);
        vec![Piece {
            dest: Dest::Stay,
            text: self.src.slice(range).to_string(),
        }]
    }

    fn moved(text: String) -> Vec<Piece> {
        vec![Piece {
            dest: Dest::Main,
            text,
        }]
    }

    /// Converts one item of a `verus!` block; `range` is its text.
    pub fn item(&mut self, item: &Item, range: &Range<usize>) -> Vec<Piece> {
        match item {
            Item::Fn(function) => {
                let what = format!("fn {}", function.sig.ident);
                match self.free_fn(function, range) {
                    Ok(text) => Self::moved(text),
                    Err(why) => {
                        self.failure(&function.sig.ident.to_string(), &why);
                        self.stay_refs.merge(Refs::of_item(item));
                        self.stay(range, what, why)
                    }
                }
            }
            Item::Struct(data) => {
                let what = format!("struct {}", data.ident);
                let head = self.head(&data.vis, &data.struct_token);
                let ghosts = self.ctx.structs.get(&data.ident.to_string());
                let field_edits = match (&data.fields, ghosts) {
                    (verus_syn::Fields::Named(named), Some(ghosts)) => {
                        self.ghost_field_edits(named, ghosts)
                    }
                    _ => Ok(Vec::new()),
                };
                let shape = if ghosts.is_some() {
                    Shape::Data
                } else {
                    Shape::Item
                };
                let result = field_edits.and_then(|field_edits| {
                    self.data(
                        &data.attrs,
                        range,
                        head,
                        matches!(data.mode, verus_syn::DataMode::Default),
                        || ghosts.is_none() && fields_have_ghost(&data.fields),
                        field_edits,
                        shape,
                    )
                });
                match result {
                    Ok(text) => Self::moved(text),
                    Err(why) => {
                        self.failure(&data.ident.to_string(), &why);
                        self.stay(range, what, why)
                    }
                }
            }
            Item::Enum(data) => {
                let what = format!("enum {}", data.ident);
                let head = self.head(&data.vis, &data.enum_token);
                // `#[verus_verify]` gives an enum `is`, not the `->` accessors
                // of `verus!`: a file that reads a variant's field with `->`
                // keeps the enum.
                let arrows = data.variants.iter().any(|v| {
                    !v.fields.is_empty() && self.src.text.contains(&format!("->{}_", v.ident))
                });
                match self.data(
                    &data.attrs,
                    range,
                    head,
                    matches!(data.mode, verus_syn::DataMode::Default) && !arrows,
                    || data.variants.iter().any(|v| fields_have_ghost(&v.fields)),
                    Vec::new(),
                    Shape::Item,
                ) {
                    Ok(text) => Self::moved(text),
                    Err(why) => self.stay(range, what, why),
                }
            }
            Item::Const(constant) => {
                let what = format!("const {}", constant.ident);
                match self.constant(constant, range) {
                    Ok(text) => Self::moved(text),
                    Err(why) => self.stay(range, what, why),
                }
            }
            Item::Impl(block) => self.impl_block(block, range),
            Item::Use(_) => self.stay(
                range,
                "use".into(),
                ("a `use` stays beside what needs it".into(), Kept::Ghost),
            ),
            other => {
                let (what, why) = describe(other);
                self.stay(range, what, (why, Kept::Ghost))
            }
        }
    }

    // ---- attributes ------------------------------------------------------

    /// Reads the attributes of an item: the `#[verifier::..]` ones are
    /// written as one `#[verus_verify(..)]`, in place of the first of them.
    fn attributes(
        &self,
        attrs: &[Attribute],
        edits: &mut Vec<Edit>,
        drop_dead_code: bool,
        drop_unused: bool,
        is_fn: bool,
    ) -> Result<Attrs, Stay> {
        let mut verify: Vec<(String, Range<usize>)> = Vec::new();
        let mut first_other = None;
        for attribute in attrs {
            let Some(range) = self.src.range(attribute) else {
                return unhandled("an attribute with no position");
            };
            match attr::classify(self.src, attribute) {
                Kind::Doc => {}
                Kind::Keep => {
                    let text = self.src.slice(&range);
                    // The expectation that a ghost field is read by the
                    // proof only: the field is gone from a normal build.
                    if drop_dead_code
                        && text.contains("verus_keep_ghost")
                        && text.contains("dead_code")
                    {
                        edits.push(self.remove(&range));
                    } else if drop_unused
                        && text.contains("not(verus_keep_ghost)")
                        && text.contains("unused_")
                    {
                        // The ghost parameter it excused is gone from a normal build.
                        edits.push(self.remove(&range));
                    } else if is_fn
                        && text.matches("clippy::").count() == 1
                        && text.contains("clippy::semicolon_if_nothing_returned")
                        && text.contains("proof")
                    {
                        // `proof!` is not the statement `proof { .. }` was.
                        edits.push(self.remove(&range));
                    } else if is_fn
                        && text.contains("clippy::semicolon_if_nothing_returned")
                        && text.contains("proof")
                        && let Some(part) = lint_part(text, "clippy::semicolon_if_nothing_returned")
                    {
                        // The same, one lint among others: the rest stays.
                        edits.push(Edit::replace(
                            range.start + part.start..range.start + part.end,
                            "",
                        ));
                        first_other.get_or_insert(range.start);
                    } else {
                        first_other.get_or_insert(range.start);
                    }
                }
                Kind::Cfg(text) => {
                    edits.push(Edit::replace(range, text));
                }
                Kind::Verify(arg) => verify.push((arg, range)),
                Kind::Blocked(what) => {
                    return unhandled(format!("`{what}`: not written outside verus! yet"));
                }
            }
        }
        // `verus_verify` refuses `external` or `external_body` beside
        // `rlimit`, `spinoff_prover`, `external_derive` or `ext_equal`: those
        // are written as `verifier` attributes of their own.
        if verify.iter().any(|(arg, _)| attr::is_external(arg)) {
            verify.retain(|(arg, range)| {
                let apart = !attr::is_external(arg) && !attr::is_modifier(arg);
                if apart {
                    edits.push(Edit::replace(
                        range.clone(),
                        format!("#[cfg_attr(verus_keep_ghost, verifier::{arg})]"),
                    ));
                }
                !apart
            });
        }
        let args: Vec<String> = verify.iter().map(|(arg, _)| arg.clone()).collect();
        let placed = !verify.is_empty();
        for (at, (_, range)) in verify.iter().enumerate() {
            if at == 0 {
                edits.push(Edit::replace(range.clone(), attr::verus_verify(&args)));
            } else {
                edits.push(self.remove(range));
            }
        }
        Ok(Attrs {
            verify: args,
            placed,
            first_other,
        })
    }

    /// The edit that removes the attribute at `range`, and its line when it
    /// has the line to itself.
    fn remove(&self, range: &Range<usize>) -> Edit {
        let text = self.src.text;
        let line_start = self.src.line_start(range.start);
        let after = &text[range.end..];
        let rest = after.find('\n').unwrap_or(after.len());
        if text[line_start..range.start].trim().is_empty() && after[..rest].trim().is_empty() {
            let end = (range.end + rest + 1).min(text.len());
            Edit::replace(line_start..end, "")
        } else {
            let space = usize::from(after.starts_with(' '));
            Edit::replace(range.start..range.end + space, "")
        }
    }

    // ---- structs, enums, consts -------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn data(
        &mut self,
        attrs: &[Attribute],
        range: &Range<usize>,
        head: Option<Range<usize>>,
        exec: bool,
        has_ghost_field: impl FnOnce() -> bool,
        mut edits: Vec<Edit>,
        shape: Shape,
    ) -> Result<String, Stay> {
        if !exec {
            return ghost("a ghost or tracked type");
        }
        if attrs.iter().any(|a| {
            a.path()
                .segments
                .last()
                .is_some_and(|s| s.ident == "external_type_specification")
        }) {
            return ghost("a specification of a type declared elsewhere");
        }
        if has_ghost_field() {
            return unhandled("a type with a ghost or tracked field");
        }
        let read = self.attributes(
            attrs,
            &mut edits,
            matches!(shape, Shape::Data),
            false,
            false,
        )?;
        if !read.placed {
            let at = read
                .first_other
                .or(head.map(|h| h.start))
                .unwrap_or(range.start);
            let indent = self.src.indent_of(range.start);
            edits.push(Edit::insert(at, format!("#[verus_verify]\n{indent}")));
        }
        self.finish(range, &edits, shape)
    }

    fn constant(&mut self, constant: &ItemConst, range: &Range<usize>) -> Result<String, Stay> {
        if !matches!(constant.mode, FnMode::Default)
            || !matches!(constant.publish, Publish::Default)
        {
            return ghost("a spec const");
        }
        if constant.ensures.is_some() || constant.block.is_some() {
            return unhandled("a const with an `ensures`");
        }
        let head = self.head(&constant.vis, &constant.const_token);
        self.data(
            &constant.attrs,
            range,
            head,
            true,
            || false,
            Vec::new(),
            Shape::Item,
        )
    }

    /// The `#[cfg(verus_keep_ghost_body)]` of each ghost field: a normal
    /// build has no such field, so a literal that leaves it out is plain Rust.
    fn ghost_field_edits(
        &self,
        fields: &verus_syn::FieldsNamed,
        ghosts: &BTreeSet<String>,
    ) -> Result<Vec<Edit>, Stay> {
        let src = self.src;
        let cfg = "#[cfg(verus_keep_ghost_body)]";
        let mut edits = Vec::new();
        for field in &fields.named {
            let Some(name) = field.ident.as_ref().map(ToString::to_string) else {
                continue;
            };
            if !ghosts.contains(&name) {
                continue;
            }
            let Some(range) = src.range(field) else {
                return unhandled("a ghost field with no position");
            };
            let mut dead = None;
            let mut first = None;
            for attribute in &field.attrs {
                let Some(at) = src.range(attribute) else {
                    return unhandled("a field attribute with no position");
                };
                if matches!(attr::classify(src, attribute), Kind::Doc) {
                    continue;
                }
                let text = src.slice(&at);
                if text.contains("verus_keep_ghost") && text.contains("dead_code") {
                    dead = Some(at.clone());
                }
                first.get_or_insert(at.start);
            }
            if let Some(at) = dead {
                edits.push(Edit::replace(at, cfg));
            } else {
                let at = first.unwrap_or_else(|| {
                    let ident = field.ident.as_ref().and_then(|id| src.range(id));
                    let start = if matches!(field.vis, Visibility::Inherited) {
                        ident
                    } else {
                        src.range(&field.vis)
                    };
                    start.map_or(range.start, |r| r.start)
                });
                let indent = src.indent_of(range.start);
                edits.push(Edit::insert(at, format!("{cfg}\n{indent}")));
            }
        }
        Ok(edits)
    }

    /// Where an item's own tokens start: its visibility, or else `keyword`.
    fn head(&self, vis: &Visibility, keyword: &impl quote::ToTokens) -> Option<Range<usize>> {
        if matches!(vis, Visibility::Inherited) {
            self.src.range(keyword)
        } else {
            self.src.range(vis)
        }
    }

    /// An associated constant that is plain Rust as it stands.
    fn assoc_const(
        &self,
        c: &verus_syn::ImplItemConst,
        range: &Range<usize>,
    ) -> Result<String, Stay> {
        if !matches!(c.mode, FnMode::Default) || !matches!(c.publish, Publish::Default) {
            return ghost("a spec const");
        }
        // The parser gives a const with an `ensures` a block and no `= value`,
        // and every other const a value and no block.
        if c.ensures.is_some() || c.defaultness.is_some() {
            return unhandled("an associated const with an `ensures` or no value");
        }
        if c.attrs
            .iter()
            .any(|a| !matches!(attr::classify(self.src, a), Kind::Doc | Kind::Keep))
        {
            return unhandled("an associated const with a verifier attribute");
        }
        let text = self.src.slice(range).to_string();
        match plain_rust(&text, Shape::ImplItem) {
            None => Ok(text),
            Some(why) => unhandled(why),
        }
    }

    /// `range` with `edits`, when the result is plain Rust.
    fn finish(&self, range: &Range<usize>, edits: &[Edit], shape: Shape) -> Result<String, Stay> {
        let Some(text) = apply(self.src.text, range, edits) else {
            return unhandled("overlapping rewrites");
        };
        match plain_rust(&text, shape) {
            None => Ok(text),
            Some(why) => {
                if std::env::var_os("VERUS_MIGRATE_DUMP").is_some() {
                    eprintln!("dump: {why}\n{text}\n----");
                }
                unhandled(why)
            }
        }
    }

    // ---- functions --------------------------------------------------------

    fn free_fn(&mut self, function: &ItemFn, range: &Range<usize>) -> Result<String, Stay> {
        require_exec(&function.sig)?;
        let parts = FnParts {
            attrs: &function.attrs,
            vis: &function.vis,
            sig: &function.sig,
            block: &function.block,
            item: range.clone(),
            self_name: None,
            in_trait: false,
        };
        self.function(&parts, false)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one pass over a function's attributes, signature and contract, each step a guard that keeps it in `verus!`"
    )]
    fn function(&mut self, parts: &FnParts<'_>, in_verified_impl: bool) -> Result<String, Stay> {
        let sig = parts.sig;
        if sig.unsafety.is_some() || sig.abi.is_some() || sig.asyncness.is_some() {
            return unhandled("an `unsafe`, `async` or `extern` fn");
        }
        if sig.spec.with.is_some() {
            return unhandled("a `with` clause: Ghost or Tracked parameters are not written yet");
        }
        if sig.spec.atomic_spec.is_some() {
            return unhandled("an atomic specification");
        }
        if sig.inputs.iter().any(|arg| arg.tracked.is_some())
            || matches!(&sig.output, ReturnType::Type(_, tracked, ..) if tracked.is_some())
        {
            return unhandled("a tracked parameter or result");
        }
        let bare_ghost =
            matches!(&sig.output, ReturnType::Type(_, _, _, ty) if wrapper_of(ty) == Some("Ghost"));
        let ghost_params = ghost_params_of(sig)?;
        let mut ghost_names: Vec<String> = Vec::new();
        let result_tuple = ghost_result_tuple(sig);
        if parts.in_trait && (!ghost_params.is_empty() || result_tuple.is_some()) {
            return Err((TRAIT_WITH.into(), Kept::Upstream));
        }
        if (!ghost_params.is_empty() || result_tuple.is_some())
            && self
                .ctx
                .trait_fns
                .contains_key(&(sig.ident.to_string(), sig.inputs.len()))
        {
            return unhandled(
                "its name and parameter count are also a trait method's with ghost parts: a call by name cannot tell them apart",
            );
        }
        // Whether a caller keeps this function: said below, after what the body
        // itself keeps it for.
        let unplaced = (!ghost_params.is_empty() || result_tuple.is_some())
            && (self.ctx.conflicts.contains(&sig.ident.to_string())
                || self
                    .ctx
                    .shape_of(&sig.ident.to_string(), sig.inputs.len(), false)
                    .is_none());
        let src = self.src;
        let range = &parts.item;
        let mut edits = Vec::new();
        // `exec` is Verus's word for the mode plain Rust has without one.
        if let FnMode::Exec(mode) = &sig.mode
            && let Some(word) = src.span(mode.exec_token.span)
        {
            let after = src.text[word.end..].len() - src.text[word.end..].trim_start().len();
            edits.push(Edit::replace(word.start..word.end + after, ""));
        }
        let read = self.attributes(
            parts.attrs,
            &mut edits,
            false,
            !ghost_params.is_empty(),
            true,
        )?;
        let indent = src.indent_of(range.start);

        // The signature's last token before the contract.
        let mut sig_end = src.span(sig.paren_token.span.close()).map(|r| r.end);
        if let ReturnType::Type(..) = &sig.output {
            sig_end = sig_end.max(src.range(&sig.output).map(|r| r.end));
        }
        if let Some(clause) = &sig.generics.where_clause {
            sig_end = sig_end.max(src.range(clause).map(|r| r.end));
        }
        let Some(sig_end) = sig_end else {
            return unhandled("a signature with no position");
        };

        // The return value's name goes into the attribute.
        let mut ret_name = None;
        let mut result_line = None;
        let mut result_names = None;
        if let Some(tuple) = result_tuple {
            // `(A, .., Ghost<T>)` is `A` and `-> out: Ghost<T>`.
            let elems: Vec<&verus_syn::Type> = tuple.elems.iter().collect();
            let count = elems.len();
            let mut exec = Vec::new();
            for elem in &elems[..count - 1] {
                let Some(range) = src.range(*elem) else {
                    return unhandled("a result type with no position");
                };
                exec.push(src.slice(&range).to_string());
            }
            let (Some(whole), Some(ghost)) = (src.range(tuple), src.range(elems[count - 1])) else {
                return unhandled("a result type with no position");
            };
            let name = match &sig.output {
                ReturnType::Type(_, _, Some(named), _) => {
                    src.range(&named.1).map(|r| src.slice(&r).to_string())
                }
                _ => None,
            };
            let out = name
                .as_ref()
                .map_or("ghost_out".to_string(), |n| format!("{n}_ghost"));
            result_line = Some(format!("-> {out}: {}", src.slice(&ghost)));
            result_names = Some((name, out, count));
            let text = if exec.len() == 1 {
                exec.remove(0)
            } else {
                format!("({})", exec.join(", "))
            };
            edits.push(Edit::replace(whole, text));
        }
        if let ReturnType::Type(_, _, Some(named), ty) = &sig.output {
            let (paren, pat, _) = &**named;
            let (Some(open), Some(close), Some(ty_range), Some(pat_range)) = (
                src.span(paren.span.open()),
                src.span(paren.span.close()),
                src.range(&**ty),
                src.range(pat),
            ) else {
                return unhandled("a named result with no position");
            };
            ret_name = Some(src.slice(&pat_range).to_string());
            edits.push(Edit::replace(open.start..ty_range.start, ""));
            edits.push(Edit::replace(ty_range.end..close.end, ""));
        }

        // The contract.
        let spec = &sig.spec;
        let starts: Vec<usize> = [
            spec.prover.as_ref().and_then(|c| src.range(c)),
            spec.requires.as_ref().and_then(|c| src.range(c)),
            spec.recommends.as_ref().and_then(|c| src.range(c)),
            spec.ensures.as_ref().and_then(|c| src.range(c)),
            spec.default_ensures.as_ref().and_then(|c| src.range(c)),
            spec.returns.as_ref().and_then(|c| src.range(c)),
            spec.decreases.as_ref().and_then(|c| src.range(c)),
            spec.invariants.as_ref().and_then(|c| src.range(c)),
            spec.unwind.as_ref().and_then(|c| src.range(c)),
        ]
        .into_iter()
        .flatten()
        .map(|r| r.start)
        .collect();
        let mut contract = None;
        let with_clause = {
            let mut items = Vec::new();
            for arg in &sig.inputs {
                items.push(src.range(arg));
            }
            if ghost_params.is_empty() {
                result_line.as_ref().map(|_| Vec::new())
            } else {
                let Some(open) = src.span(sig.paren_token.span.open()).map(|r| r.end) else {
                    return unhandled("a signature with no position");
                };
                let Some(close) = src.span(sig.paren_token.span.close()).map(|r| r.start) else {
                    return unhandled("a signature with no position");
                };
                let ranges: Option<Vec<Range<usize>>> = items.into_iter().collect();
                let Some(ranges) = ranges else {
                    return unhandled("a parameter with no position");
                };
                let flags: Vec<bool> = (0..ranges.len())
                    .map(|at| ghost_params.contains(&at))
                    .collect();
                let Some(removals) = remove_list_items(src, &ranges, &flags, open, close) else {
                    return unhandled(
                        "a comment among the parameters of a function with ghost parameters",
                    );
                };
                edits.extend(removals);
                let mut texts = Vec::new();
                for &at in &ghost_params {
                    let arg = &sig.inputs[at];
                    if let Some(name) = ghost_ref_param(arg) {
                        let verus_syn::FnArgKind::Typed(typed) = &arg.kind else {
                            return unhandled("a ghost reference that is not a typed parameter");
                        };
                        let Some(ty) = src.range(&*typed.ty) else {
                            return unhandled("a ghost reference with no position");
                        };
                        texts.push(format!("Tracked({name}): Tracked<{}>", src.slice(&ty)));
                        ghost_names.push(name);
                    } else {
                        texts.push(src.slice(&ranges[at]).to_string());
                    }
                }
                Some(texts)
            }
        };
        if let Some(clause_start) = starts.iter().min().copied() {
            let Some(body_open) = src
                .span(parts.block.brace_token.span.open())
                .map(|r| r.start)
            else {
                return unhandled("a body with no position");
            };
            if !src.text[sig_end..clause_start].trim().is_empty() {
                return unhandled("a comment between the signature and its contract");
            }
            let end = clause_start + src.text[clause_start..body_open].trim_end().len();
            if src.text[clause_start..end].contains("///")
                || src.text[clause_start..end].contains("//!")
            {
                return unhandled("a doc comment inside the contract");
            }
            let mut region = if src.starts_line(clause_start) {
                src.text[src.line_start(clause_start)..end].to_string()
            } else {
                format!("{indent}    {}", &src.text[clause_start..end])
            };
            if let Some((name, out, count)) = &result_names {
                region = result_refs(&region, name.as_deref(), out, *count)?;
            }
            edits.push(Edit::replace(sig_end..body_open, " "));
            contract = Some(match &with_clause {
                Some(texts) => format!(
                    "{}\n{region}",
                    with_lines(texts, result_line.as_deref(), indent)
                ),
                None => region,
            });
        } else if let Some(texts) = &with_clause {
            contract = Some(with_lines(texts, result_line.as_deref(), indent));
        }

        // The body.
        let mut body = Body::new(src, self.ctx, parts.self_name.clone());
        body.ghost_names.extend(ghost_names);
        body.ghost_result = result_tuple.map(|tuple| tuple.elems.len());
        body.ghost_value = bare_ghost;
        // The body of a trusted function is plain Rust, whatever it holds.
        if !read.verify.iter().any(|arg| attr::is_external(arg)) {
            body.rewrite(parts.block);
        }
        if let Some(why) = body.blockers.first() {
            return unhandled(match (unplaced, &body.trait_blocker) {
                (false, _) => why.clone(),
                (true, Some(why)) => why.clone(),
                (true, None) => UNPLACED.into(),
            });
        }
        edits.extend(body.edits);
        let ghost_values = body.ghost_names;
        let wrote_loops = body.loops;

        // The attributes the function now carries.
        let head = {
            let start = if matches!(parts.vis, Visibility::Inherited) {
                src.range(sig)
            } else {
                src.range(parts.vis)
            };
            start.map_or(range.start, |r| r.start)
        };
        // A free fn with no contract is still proved: `#[verus_verify]` says so.
        let need_verify = !read.verify.is_empty() || (!in_verified_impl && contract.is_none());
        if need_verify && !read.placed {
            let at = read.first_other.unwrap_or(head);
            edits.push(Edit::insert(at, format!("#[verus_verify]\n{indent}")));
        }
        if let Some(region) = contract {
            let attribute =
                attr::contract_attr("#[verus_spec(", ")]", ret_name.as_deref(), &region, indent);
            edits.push(Edit::insert(head, format!("{attribute}\n{indent}")));
        }

        let text = self.finish(
            range,
            &edits,
            if in_verified_impl {
                Shape::ImplItem
            } else {
                Shape::Item
            },
        )?;
        if let Some(name) = ghost_use(&text, &ghost_values) {
            return unhandled(format!(
                "`{name}`, a ghost value, used in exec code: a normal build would not have it"
            ));
        }
        if unplaced {
            return unhandled(UNPLACED);
        }
        self.loops |= wrote_loops;
        Ok(text)
    }

    // ---- impl blocks ------------------------------------------------------

    #[expect(
        clippy::too_many_lines,
        reason = "one pass over an impl's members, deciding for each where it goes and in what order"
    )]
    fn impl_block(&mut self, block: &ItemImpl, range: &Range<usize>) -> Vec<Piece> {
        let src = self.src;
        let what = format!("impl {}", impl_name(block));
        if block.defaultness.is_some() || block.unsafety.is_some() || block.constness.is_some() {
            self.stay_refs.merge(Refs::of_impl(block));
            return self.stay(range, what, ("an unusual impl".into(), Kept::Tool));
        }
        if block
            .attrs
            .iter()
            .any(|a| !matches!(attr::classify(src, a), Kind::Doc))
        {
            if ghost_impl(block) {
                // Spec functions and type invariants (a `*SpecImpl` under
                // `cfg(verus_keep_ghost)`, a lifetime named for Verus): ghost
                // by nature, with whatever attributes they carry.
                return self.stay(
                    range,
                    what,
                    ("an impl of ghost items alone".into(), Kept::Ghost),
                );
            }
            self.stay_refs.merge(Refs::of_impl(block));
            return self.stay(range, what, ("an impl with attributes".into(), Kept::Tool));
        }
        let Some(open) = src.span(block.brace_token.span.open()) else {
            return self.stay(range, what, ("an impl with no position".into(), Kept::Tool));
        };
        let Some(close) = src.span(block.brace_token.span.close()) else {
            return self.stay(range, what, ("an impl with no position".into(), Kept::Tool));
        };

        let findings_before = self.findings.len();
        let mut main = Vec::new();
        let mut stay = Vec::new();
        let mut cursor = open.end;
        for item in &block.items {
            let Some(item_range) = src.range(item) else {
                return self.stay(
                    range,
                    what,
                    ("an impl item with no position".into(), Kept::Tool),
                );
            };
            let trivia = src.text[cursor..item_range.start].to_string();
            cursor = item_range.end;
            let converted = match item {
                ImplItem::Fn(function) => {
                    let name = format!("fn {}::{}", impl_name(block), function.sig.ident);
                    let outcome = require_exec(&function.sig).and_then(|()| {
                        let parts = FnParts {
                            attrs: &function.attrs,
                            vis: &function.vis,
                            sig: &function.sig,
                            block: &function.block,
                            item: item_range.clone(),
                            self_name: type_name(&block.self_ty),
                            in_trait: block.trait_.is_some(),
                        };
                        if function.defaultness.is_some() {
                            return unhandled("a `default` fn");
                        }
                        self.function(&parts, true)
                    });
                    match outcome {
                        Ok(text) => Ok(text),
                        Err(why) => {
                            self.failure(&function.sig.ident.to_string(), &why);
                            if why.1 == Kept::Ghost {
                                // A spec or proof fn calls nothing that runs.
                            } else {
                                self.stay_refs
                                    .merge(Refs::of_impl_fn(function, type_name(&block.self_ty)));
                            }
                            Err((name, why))
                        }
                    }
                }
                ImplItem::Const(c) => {
                    let name = format!("const {}::{}", impl_name(block), c.ident);
                    match self.assoc_const(c, &item_range) {
                        Ok(text) => Ok(text),
                        Err(why) => Err((name, why)),
                    }
                }
                _ => Err((
                    format!("an item of impl {}", impl_name(block)),
                    ("an associated type or macro".to_string(), Kept::Ghost),
                )),
            };
            match converted {
                Ok(text) => main.push((trivia, text)),
                Err((name, why)) => {
                    self.finding(item_range.start, name, why);
                    stay.push((trivia, src.slice(&item_range).to_string()));
                }
            }
        }
        let tail = src.text[cursor..close.start].to_string();
        if block.trait_.is_some() && !stay.is_empty() && !main.is_empty() {
            // An impl of a trait cannot be written as two impls.
            self.findings.truncate(findings_before);
            self.stay_refs.merge(Refs::of_impl(block));
            return self.stay(
                range,
                what,
                (
                    "a trait impl with an item that stays: it stays whole".into(),
                    Kept::Tool,
                ),
            );
        }
        if main.is_empty() {
            // Each item's finding says why; the block stays as it was.
            return vec![Piece {
                dest: Dest::Stay,
                text: src.slice(range).to_string(),
            }];
        }

        // `impl<..> Type where .. {`, as written.
        let header_start = src
            .range(&block.impl_token)
            .map_or(range.start, |r| r.start);
        let header = src.text[header_start..open.start].trim_end().to_string();
        let attrs_end = header_start;
        let docs = &src.text[range.start..attrs_end];
        let indent = src.indent_of(range.start);

        let mut exec = String::new();
        exec.push_str(docs);
        exec.push_str(&format!("#[verus_verify]\n{indent}"));
        exec.push_str(&header);
        exec.push_str(" {");
        for (at, (trivia, text)) in main.iter().enumerate() {
            exec.push_str(&if at == 0 {
                first_trivia(trivia)
            } else {
                trivia.clone()
            });
            exec.push_str(text);
        }
        exec.push_str(&format!("\n{indent}}}"));
        let mut out = vec![Piece {
            dest: Dest::Main,
            text: exec,
        }];
        if !stay.is_empty() {
            let mut rest = String::new();
            rest.push_str(&header);
            rest.push_str(" {");
            for (at, (trivia, text)) in stay.iter().enumerate() {
                rest.push_str(&if at == 0 {
                    first_trivia(trivia)
                } else {
                    trivia.clone()
                });
                rest.push_str(text);
            }
            if tail.contains("//") {
                rest.push_str(tail.trim_end());
            }
            rest.push_str(&format!("\n{indent}}}"));
            out.push(Piece {
                dest: Dest::Stay,
                text: rest,
            });
        }
        out
    }
}

/// An item's leading text, as the first of a block's items: without the
/// blank lines that followed the brace. It starts with a newline and ends
/// with the item's indent.
pub fn first_trivia(trivia: &str) -> String {
    let mut parts: Vec<&str> = trivia.split('\n').collect();
    // `parts[0]` follows the brace; the last is the item's indent.
    let indent = parts.pop().unwrap_or("");
    let head = if parts.is_empty() {
        ""
    } else {
        parts.remove(0)
    };
    while parts.first().is_some_and(|line| line.trim().is_empty()) {
        parts.remove(0);
    }
    let mut out = head.to_string();
    for line in parts {
        out.push('\n');
        out.push_str(line);
    }
    out.push('\n');
    out.push_str(indent);
    out
}

/// Whether every item of `block` is a spec, proof or broadcast function:
/// nothing in it runs, so it stays in `verus!` by design.
pub fn ghost_impl(block: &ItemImpl) -> bool {
    !block.items.is_empty()
        && block.items.iter().all(|item| match item {
            ImplItem::Fn(function) => ghost_fn(&function.sig),
            _ => false,
        })
}

/// Whether `item` holds nothing that runs: a spec, proof or broadcast
/// function, a specification of a type declared elsewhere, a broadcast
/// group or `use`, or an impl of such functions.
pub fn ghost_item(item: &Item) -> bool {
    match item {
        Item::Fn(function) => ghost_fn(&function.sig),
        Item::Struct(data) => {
            !matches!(data.mode, verus_syn::DataMode::Default)
                || data.attrs.iter().any(|a| {
                    a.path()
                        .segments
                        .last()
                        .is_some_and(|s| s.ident == "external_type_specification")
                })
        }
        Item::Impl(block) => ghost_impl(block),
        Item::BroadcastGroup(_) | Item::BroadcastUse(_) | Item::Use(_) => true,
        _ => false,
    }
}

/// A spec, proof or broadcast function, or a published one: never one
/// written `exec`, which runs as a plain one does.
fn ghost_fn(sig: &Signature) -> bool {
    !matches!(sig.mode, FnMode::Default | FnMode::Exec(_))
        || !matches!(sig.publish, Publish::Default)
        || sig.broadcast.is_some()
}

/// An exec fn: not `spec`, `proof`, `broadcast` or published.
fn require_exec(sig: &Signature) -> Result<(), Stay> {
    if !matches!(sig.mode, FnMode::Default | FnMode::Exec(_)) {
        return ghost("a spec, proof or axiom fn");
    }
    if !matches!(sig.publish, Publish::Default) || sig.broadcast.is_some() {
        return ghost("a published or broadcast fn");
    }
    Ok(())
}

/// The indices of the parameters that are `Ghost(x): Ghost<T>` (or
/// `Tracked`), the form a `with` clause takes; an error when the signature
/// holds any other ghost part.
fn ghost_params_of(sig: &Signature) -> Result<Vec<usize>, Stay> {
    use quote::ToTokens;
    let mut found = Vec::new();
    for (at, arg) in sig.inputs.iter().enumerate() {
        if ghost_param(arg).is_some() || ghost_ref_param(arg).is_some() {
            found.push(at);
            continue;
        }
        let verus_syn::FnArgKind::Typed(typed) = &arg.kind else {
            continue;
        };
        if find_ghost(typed.ty.to_token_stream()).is_none()
            && find_ghost(typed.pat.to_token_stream()).is_none()
        {
            continue;
        }
        return unhandled(match &*typed.ty {
            verus_syn::Type::Reference(reference) if is_ghost_type(&reference.elem) => {
                "a `&mut Ghost<..>` parameter (a ghost counter): no `with` form yet"
            }
            ty if is_ghost_type(ty) => "a `Ghost<..>` parameter bound by name, not as `Ghost(x)`",
            _ => "`Ghost` or `Tracked` inside a parameter's type",
        });
    }
    // `(A, .., Ghost<T>)`, which a `with` clause returns, or a `Ghost<T>`
    // alone, which stays the return type.
    let clean_result = ghost_result_tuple(sig).is_some_and(|tuple| {
        tuple
            .elems
            .iter()
            .take(tuple.elems.len() - 1)
            .all(|elem| find_ghost(elem.to_token_stream()).is_none())
    }) || matches!(&sig.output, ReturnType::Type(_, _, _, ty) if wrapper_of(ty) == Some("Ghost"));
    if !clean_result && find_ghost(sig.output.to_token_stream()).is_some() {
        return unhandled(
            "a ghost result (`Ghost` or `Tracked` in the return type): no `with` form yet",
        );
    }
    if find_ghost(sig.generics.to_token_stream()).is_some() {
        return unhandled("`Ghost` or `Tracked` in the generics");
    }
    Ok(found)
}

/// A `with` clause's lines, as the first lines of a contract.
fn with_lines(texts: &[String], result: Option<&str>, indent: &str) -> String {
    let mut out = format!("{indent}    with");
    for (at, text) in texts.iter().enumerate() {
        out.push_str(&format!(
            "\n{indent}        {text}{}",
            if at + 1 < texts.len() || result.is_some() {
                ","
            } else {
                ""
            }
        ));
    }
    if let Some(result) = result {
        out.push_str(&format!("\n{indent}        {result}"));
    }
    out
}

/// A contract over a result `r: (A, Ghost<T>)` says `r.0` and `r.1`; with the
/// ghost value split off it says `r` and `r_ghost`. `count` is the number of
/// elements the tuple had, `name` the result's name.
fn result_refs(
    region: &str,
    name: Option<&str>,
    ghost: &str,
    count: usize,
) -> Result<String, Stay> {
    let Some(name) = name else {
        return Ok(region.to_string());
    };
    let bytes = region.as_bytes();
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut out = String::new();
    let mut at = 0;
    while at < region.len() {
        let rest = &region[at..];
        let starts_name = rest.starts_with(name)
            && (at == 0 || (!word(bytes[at - 1]) && bytes[at - 1] != b'.'))
            && rest.as_bytes().get(name.len()).is_none_or(|c| !word(*c));
        if !starts_name {
            let ch = rest.chars().next().map_or(1, char::len_utf8);
            out.push_str(&rest[..ch]);
            at += ch;
            continue;
        }
        let after = &rest[name.len()..];
        let digits: String = after
            .strip_prefix('.')
            .map(|tail| tail.chars().take_while(char::is_ascii_digit).collect())
            .unwrap_or_default();
        let Ok(field) = digits.parse::<usize>() else {
            return unhandled(
                "a contract that names a ghost-result function's whole result, not a part of it",
            );
        };
        if field == count - 1 {
            out.push_str(ghost);
        } else if count == 2 {
            out.push_str(name);
        } else {
            out.push_str(&format!("{name}.{field}"));
        }
        at += name.len() + 1 + digits.len();
    }
    Ok(out)
}

fn find_ghost(tokens: proc_macro2::TokenStream) -> Option<&'static str> {
    for tree in tokens {
        match tree {
            proc_macro2::TokenTree::Ident(name) if name == "Ghost" => return Some("Ghost"),
            proc_macro2::TokenTree::Ident(name) if name == "Tracked" => return Some("Tracked"),
            proc_macro2::TokenTree::Group(group) => {
                if let Some(found) = find_ghost(group.stream()) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether a type names one of Verus's spec types (`int`, `nat`, `Seq`, `Set`,
/// `Map`, `Multiset`), which a normal build does not have.
fn has_spec_type(stream: proc_macro2::TokenStream) -> bool {
    stream.into_iter().any(|tree| match tree {
        proc_macro2::TokenTree::Ident(name) => {
            matches!(
                name.to_string().as_str(),
                "int" | "nat" | "Seq" | "Set" | "Map" | "Multiset"
            )
        }
        proc_macro2::TokenTree::Group(group) => has_spec_type(group.stream()),
        _ => false,
    })
}

fn fields_have_ghost(fields: &verus_syn::Fields) -> bool {
    use quote::ToTokens;
    fields.iter().any(|field| {
        !matches!(field.mode, verus_syn::DataMode::Default)
            || find_ghost(field.ty.to_token_stream()).is_some()
            || has_spec_type(field.ty.to_token_stream())
    })
}

fn impl_name(block: &ItemImpl) -> String {
    use quote::ToTokens;
    block.self_ty.to_token_stream().to_string().replace(' ', "")
}

/// What a non-function item is, and why it stays.
fn describe(item: &Item) -> (String, String) {
    let (what, why): (String, &str) = match item {
        Item::Mod(m) => (format!("mod {}", m.ident), "a module stays whole"),
        Item::Trait(t) => (
            format!("trait {}", t.ident),
            "a trait stays whole (its specs are ghost)",
        ),
        Item::Type(t) => (
            format!("type {}", t.ident),
            "a type alias stays with its users",
        ),
        Item::Static(s) => (format!("static {}", s.ident), "a static is not written yet"),
        Item::Macro(_) => ("a macro".into(), "a macro stays"),
        Item::BroadcastGroup(_) => ("a broadcast group".into(), "ghost"),
        Item::BroadcastUse(_) => ("a broadcast use".into(), "ghost"),
        Item::AssumeSpecification(_) => (
            "an assume_specification".into(),
            "ghost: a trusted specification",
        ),
        Item::Global(_) => ("a global".into(), "ghost"),
        Item::Union(u) => (format!("union {}", u.ident), "a union is not written yet"),
        _ => ("an item".into(), "an item the tool does not know"),
    };
    (what, why.to_string())
}

/// Where `lint` stands in an `#[expect(a, b, reason = "..")]`, with its
/// comma and the whitespace round it: a line of its own, or among others on
/// one line.
fn lint_part(attribute: &str, lint: &str) -> Option<std::ops::Range<usize>> {
    for pattern in [
        format!("    {lint},\n"),
        format!("{lint}, "),
        format!("{lint},\n"),
    ] {
        if let Some(at) = attribute.find(&pattern) {
            return Some(at..at + pattern.len());
        }
    }
    None
}
