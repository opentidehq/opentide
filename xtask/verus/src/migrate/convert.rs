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
use super::source::{Edit, Source, apply};
use super::validate::{Shape, plain_rust};
use std::ops::Range;
use verus_syn::{
    Attribute, Block, FnMode, ImplItem, Item, ItemConst, ItemFn, ItemImpl, Publish, ReturnType,
    Signature, Visibility,
};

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
}

/// The converter of one file's items.
pub struct Converter<'a> {
    src: &'a Source<'a>,
    /// What stayed and why.
    pub findings: Vec<Finding>,
    /// Whether a loop attribute was written.
    pub loops: bool,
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

type Stay = (String, bool);

fn unhandled<T>(why: impl Into<String>) -> Result<T, Stay> {
    Err((why.into(), false))
}

fn ghost<T>(why: impl Into<String>) -> Result<T, Stay> {
    Err((why.into(), true))
}

impl<'a> Converter<'a> {
    /// A converter over `src`.
    pub fn new(src: &'a Source<'a>) -> Self {
        Self {
            src,
            findings: Vec::new(),
            loops: false,
        }
    }

    fn finding(&mut self, at: usize, what: String, (why, by_design): Stay) {
        self.findings.push(Finding {
            line: self.src.line_of(at),
            what,
            why,
            by_design,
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
                    Err(why) => self.stay(range, what, why),
                }
            }
            Item::Struct(data) => {
                let what = format!("struct {}", data.ident);
                let head = self.head(&data.vis, &data.struct_token);
                match self.data(
                    &data.attrs,
                    range,
                    head,
                    matches!(data.mode, verus_syn::DataMode::Default),
                    || fields_have_ghost(&data.fields),
                ) {
                    Ok(text) => Self::moved(text),
                    Err(why) => self.stay(range, what, why),
                }
            }
            Item::Enum(data) => {
                let what = format!("enum {}", data.ident);
                let head = self.head(&data.vis, &data.enum_token);
                match self.data(
                    &data.attrs,
                    range,
                    head,
                    matches!(data.mode, verus_syn::DataMode::Default),
                    || data.variants.iter().any(|v| fields_have_ghost(&v.fields)),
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
                ("a `use` stays beside what needs it".into(), true),
            ),
            other => {
                let (what, why) = describe(other);
                self.stay(range, what, (why, true))
            }
        }
    }

    // ---- attributes ------------------------------------------------------

    /// Reads the attributes of an item: the `#[verifier::..]` ones are
    /// written as one `#[verus_verify(..)]`, in place of the first of them.
    fn attributes(&self, attrs: &[Attribute], edits: &mut Vec<Edit>) -> Result<Attrs, Stay> {
        let mut verify: Vec<(String, Range<usize>)> = Vec::new();
        let mut first_other = None;
        for attribute in attrs {
            let Some(range) = self.src.range(attribute) else {
                return unhandled("an attribute with no position");
            };
            match attr::classify(self.src, attribute) {
                Kind::Doc => {}
                Kind::Keep => {
                    first_other.get_or_insert(range.start);
                }
                Kind::Verify(arg) => verify.push((arg, range)),
                Kind::Blocked(what) => {
                    return unhandled(format!("`{what}`: not written outside verus! yet"));
                }
            }
        }
        let args: Vec<String> = verify.iter().map(|(arg, _)| arg.clone()).collect();
        if args.iter().any(|v| v == "external_body") && args.iter().any(|v| v != "external_body") {
            return unhandled("`external_body` with `rlimit` or `spinoff_prover`");
        }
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
        let mut edits = Vec::new();
        let read = self.attributes(attrs, &mut edits)?;
        if !read.placed {
            let at = read
                .first_other
                .or(head.map(|h| h.start))
                .unwrap_or(range.start);
            let indent = self.src.indent_of(range.start);
            edits.push(Edit::insert(at, format!("#[verus_verify]\n{indent}")));
        }
        self.finish(range, &edits, Shape::Item)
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
        self.data(&constant.attrs, range, head, true, || false)
    }

    /// Where an item's own tokens start: its visibility, or else `keyword`.
    fn head(&self, vis: &Visibility, keyword: &impl quote::ToTokens) -> Option<Range<usize>> {
        if matches!(vis, Visibility::Inherited) {
            self.src.range(keyword)
        } else {
            self.src.range(vis)
        }
    }

    /// `range` with `edits`, when the result is plain Rust.
    fn finish(&self, range: &Range<usize>, edits: &[Edit], shape: Shape) -> Result<String, Stay> {
        let Some(text) = apply(self.src.text, range, edits) else {
            return unhandled("overlapping rewrites");
        };
        match plain_rust(&text, shape) {
            None => Ok(text),
            Some(why) => unhandled(why),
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
        if let Some(name) = ghost_in_signature(sig) {
            return unhandled(format!(
                "`{name}` in the signature (a `with` clause is not written yet)"
            ));
        }
        let src = self.src;
        let range = &parts.item;
        let mut edits = Vec::new();
        let read = self.attributes(parts.attrs, &mut edits)?;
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
        if let Some(&clause_start) = starts.iter().min() {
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
            let region = if src.starts_line(clause_start) {
                src.text[src.line_start(clause_start)..end].to_string()
            } else {
                format!("{indent}    {}", &src.text[clause_start..end])
            };
            edits.push(Edit::replace(sig_end..body_open, " "));
            contract = Some(region);
        }

        // The body.
        let mut body = Body::new(src);
        body.rewrite(parts.block);
        if let Some(why) = body.blockers.first() {
            return unhandled(why.clone());
        }
        edits.extend(body.edits);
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
        if block.trait_.is_some() {
            return self.stay(range, what, ("a trait impl stays whole".into(), false));
        }
        if block.defaultness.is_some() || block.unsafety.is_some() || block.constness.is_some() {
            return self.stay(range, what, ("an unusual impl".into(), false));
        }
        if block
            .attrs
            .iter()
            .any(|a| !matches!(attr::classify(src, a), Kind::Doc))
        {
            return self.stay(range, what, ("an impl with attributes".into(), false));
        }
        let Some(open) = src.span(block.brace_token.span.open()) else {
            return self.stay(range, what, ("an impl with no position".into(), false));
        };
        let Some(close) = src.span(block.brace_token.span.close()) else {
            return self.stay(range, what, ("an impl with no position".into(), false));
        };

        let mut main = Vec::new();
        let mut stay = Vec::new();
        let mut cursor = open.end;
        for item in &block.items {
            let Some(item_range) = src.range(item) else {
                return self.stay(range, what, ("an impl item with no position".into(), false));
            };
            let trivia = src.text[cursor..item_range.start].to_string();
            cursor = item_range.end;
            let converted = match item {
                ImplItem::Fn(function) => {
                    let name = format!("fn {}::{}", impl_name(block), function.sig.ident);
                    match require_exec(&function.sig).and_then(|()| {
                        let parts = FnParts {
                            attrs: &function.attrs,
                            vis: &function.vis,
                            sig: &function.sig,
                            block: &function.block,
                            item: item_range.clone(),
                        };
                        if function.defaultness.is_some() {
                            return unhandled("a `default` fn");
                        }
                        self.function(&parts, true)
                    }) {
                        Ok(text) => Ok(text),
                        Err(why) => Err((name, why)),
                    }
                }
                ImplItem::Const(c) => Err((
                    format!("const {}::{}", impl_name(block), c.ident),
                    (
                        "an associated const stays beside its type's contract".to_string(),
                        false,
                    ),
                )),
                _ => Err((
                    format!("an item of impl {}", impl_name(block)),
                    ("an associated type or macro".to_string(), true),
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

/// An exec fn: not `spec`, `proof`, `broadcast` or published.
fn require_exec(sig: &Signature) -> Result<(), Stay> {
    if !matches!(sig.mode, FnMode::Default) {
        return ghost("a spec, proof or axiom fn");
    }
    if !matches!(sig.publish, Publish::Default) || sig.broadcast.is_some() {
        return ghost("a published or broadcast fn");
    }
    Ok(())
}

fn ghost_in_signature(sig: &Signature) -> Option<&'static str> {
    use quote::ToTokens;
    let mut tokens = proc_macro2::TokenStream::new();
    sig.inputs.to_tokens(&mut tokens);
    sig.output.to_tokens(&mut tokens);
    sig.generics.to_tokens(&mut tokens);
    find_ghost(tokens)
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

fn fields_have_ghost(fields: &verus_syn::Fields) -> bool {
    use quote::ToTokens;
    fields.iter().any(|field| {
        !matches!(field.mode, verus_syn::DataMode::Default)
            || find_ghost(field.ty.to_token_stream()).is_some()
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
