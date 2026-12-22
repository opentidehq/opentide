//! What the migration writes outside `verus!` must be plain Rust.
//!
//! Rewriting by spans can leave Verus syntax behind: a view `@`, an
//! `==>`, a `Ghost(..)` argument. Each converted item is read again by `syn`,
//! which accepts what `rustc` does and nothing more, and its tokens are
//! scanned for the ghost names that only `proof! { .. }`, `proof_decl! { .. }`
//! `verus_exec_expr!` and an attribute may hold. An item that fails either stays in `verus!`.

use proc_macro2::{TokenStream, TokenTree};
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
