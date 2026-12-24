//! What the migration writes outside `verus!` must be plain Rust.
//!
//! Rewriting by spans can leave Verus syntax behind: a view `@`, an
//! `==>`, a `Ghost(..)` argument. Each converted item is read again by `syn`,
//! which accepts what `rustc` does and nothing more, and its tokens are
//! scanned for the ghost names that only `proof! { .. }`, `proof_decl! { .. }`
//! `verus_exec_expr!` and an attribute may hold. An item that fails either stays in `verus!`.

use proc_macro2::{Spacing, TokenStream, TokenTree};
use std::collections::BTreeSet;
use std::str::FromStr;

/// The identifiers that mean ghost code when they stand in exec code.
const GHOST_NAMES: [&str; 5] = ["Ghost", "Tracked", "ghost", "tracked", "tracked_new"];

/// What an item is read as.
#[derive(Clone, Copy)]
pub enum Shape {
    /// An item of a module.
    Item,
    /// An item of an `impl` block.
    ImplItem,
    /// A struct whose ghost fields are `#[cfg(verus_keep_ghost_body)]`: only
    /// read as Rust, its `Ghost<..>` types stay.
    Data,
}

/// Why `text` is not plain Rust, or `None` when it is.
pub fn plain_rust(text: &str, shape: Shape) -> Option<String> {
    let parsed = match shape {
        Shape::Item => syn::parse_str::<syn::Item>(text).map(drop),
        Shape::ImplItem => syn::parse_str::<syn::ImplItem>(text).map(drop),
        Shape::Data => syn::parse_str::<syn::Item>(text).map(drop),
    };
    if let Err(error) = parsed {
        return Some(format!("not plain Rust after the rewrite ({error})"));
    }
    if matches!(shape, Shape::Data) {
        return None;
    }
    let Ok(tokens) = TokenStream::from_str(text) else {
        return Some("not tokens after the rewrite".into());
    };
    ghost_name(tokens).map(|name| format!("`{name}` outside a proof block"))
}

/// The first ghost name outside a ghost macro or an attribute.
/// The first of `names` (the ghost references and ghost locals of a
/// function) that its rewritten `text` still reads where a normal build
/// compiles it: outside the attributes, the proof macros and the `Ghost(..)`
/// and `Tracked(..)` of a `verus_exec_expr!`.
pub fn ghost_use(text: &str, names: &BTreeSet<String>) -> Option<String> {
    ghost_read(TokenStream::from_str(text).ok()?, names, false)
}

fn ghost_read(tokens: TokenStream, names: &BTreeSet<String>, in_verus: bool) -> Option<String> {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    let punct =
        |at: usize, c: char| matches!(trees.get(at), Some(TokenTree::Punct(p)) if p.as_char() == c);
    let joint = |at: usize, c: char| matches!(trees.get(at), Some(TokenTree::Punct(p)) if p.as_char() == c && p.spacing() == Spacing::Joint);
    let mut at = 0;
    while at < trees.len() {
        match &trees[at] {
            TokenTree::Punct(hash) if hash.as_char() == '#' => {
                at += if punct(at + 1, '!') { 3 } else { 2 };
                continue;
            }
            TokenTree::Ident(name)
                if (name == "proof" || name == "proof_decl" || name == "proof_with")
                    && punct(at + 1, '!') =>
            {
                at += 3;
                continue;
            }
            TokenTree::Ident(name) if name == "verus_exec_expr" && punct(at + 1, '!') => {
                if let Some(TokenTree::Group(group)) = trees.get(at + 2)
                    && let Some(found) = ghost_read(group.stream(), names, true)
                {
                    return Some(found);
                }
                at += 3;
                continue;
            }
            TokenTree::Ident(name)
                if in_verus
                    && (name == "Ghost" || name == "Tracked")
                    && matches!(trees.get(at + 1), Some(TokenTree::Group(_))) =>
            {
                at += 2;
                continue;
            }
            TokenTree::Ident(name) => {
                let name = name.to_string();
                // A field or method after one `.`, a field before one `:`, a
                // segment of a path: none of them reads a variable.
                let member = at >= 1 && punct(at - 1, '.') && !(at >= 2 && joint(at - 2, '.'));
                let label = punct(at + 1, ':');
                let segment = at >= 2 && joint(at - 2, ':') && punct(at - 1, ':');
                if names.contains(&name) && !member && !label && !segment {
                    return Some(name);
                }
            }
            TokenTree::Group(group) => {
                if let Some(found) = ghost_read(group.stream(), names, in_verus) {
                    return Some(found);
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
        at += 1;
    }
    None
}

fn ghost_name(tokens: TokenStream) -> Option<String> {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    let mut at = 0;
    while at < trees.len() {
        match &trees[at] {
            TokenTree::Punct(hash) if hash.as_char() == '#' => {
                // An attribute: `#[..]` or `#![..]`.
                at += 1;
                if matches!(trees.get(at), Some(TokenTree::Punct(bang)) if bang.as_char() == '!') {
                    at += 1;
                }
                at += 1;
                continue;
            }
            // A result that is a `Ghost<..>` alone: the type is in the
            // signature of an exec function, as it is in a normal build.
            TokenTree::Punct(dash)
                if dash.as_char() == '-'
                    && matches!(trees.get(at + 1), Some(TokenTree::Punct(to)) if to.as_char() == '>')
                    && matches!(trees.get(at + 2), Some(TokenTree::Ident(name)) if name == "Ghost") =>
            {
                at += 3;
                continue;
            }
            TokenTree::Ident(name)
                if (name == "proof"
                    || name == "proof_decl"
                    || name == "proof_with"
                    || name == "verus_exec_expr")
                    && matches!(trees.get(at + 1), Some(TokenTree::Punct(bang)) if bang.as_char() == '!') =>
            {
                at += 3;
                continue;
            }
            TokenTree::Ident(name) => {
                let name = name.to_string();
                if GHOST_NAMES.contains(&name.as_str()) {
                    return Some(name);
                }
            }
            TokenTree::Group(group) => {
                if let Some(name) = ghost_name(group.stream()) {
                    return Some(name);
                }
            }
            _ => {}
        }
        at += 1;
    }
    None
}

#[cfg(test)]
mod ghost_use_tests {
    use super::*;

    #[test]
    fn a_ghost_name_is_found_only_where_a_normal_build_reads_it() {
        let names = BTreeSet::from(["g".to_owned()]);
        let found = |body: &str| ghost_use(&format!("fn f() {{ {body} }}"), &names).is_some();
        for read in [
            "g",
            "take(g);",
            "let a = &mut *g;",
            "x..g",
            "S { g }",
            "S { a: g }",
            // The `!` of `!=` calls no macro.
            "if g != 0 {}",
            "verus_exec_expr!(o.read(g, Tracked(log)));",
        ] {
            assert!(found(read), "{read}");
        }
        for unread in [
            "s.g",
            "s.g()",
            "S { g: 1 }",
            "g::h()",
            "a::g",
            "#[cfg_attr(verus_keep_ghost, verus_spec(invariant g == 0))] loop {}",
            "proof! { assert(g == 0); }",
            "proof_decl! { let tracked g = Ghost(0); }",
            "proof_with! { Tracked(g) } take();",
            "verus_exec_expr!(Ghost((g, 1)))",
            "verus_exec_expr!(o.read(1, Tracked(&mut *g)))",
        ] {
            assert!(!found(unread), "{unread}");
        }
    }
}
