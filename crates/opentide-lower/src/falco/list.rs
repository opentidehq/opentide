//! What stands on the right of a comparison: constants, or a field. Falco has
//! put the items of the lists in the places of their names before the condition
//! is read ([`opentide_falco::condition_with`]), so no list is looked up here.
//!
//! What is proved: they are what [`meaning::right_of`](super::meaning) says.
use opentide_falco::expr::{Expr, Span};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;
use super::{Definitions, Text};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;

/// What stands on the right.
#[verus_verify]
pub(super) enum Right<'e> {
    /// A list nobody gave.
    Unresolved(String),
    Texts(Vec<String>),
    /// A field, or a transformer of one.
    Of(&'e Expr),
}

/// The right side of a comparison. `listed` says whether its operator takes a
/// list.
#[verus_spec(r =>
    ensures
        ({
            let of = meaning::right_of(*d, super::page(text), *e, listed);
            match r {
                Right::Unresolved(name) => of == meaning::Right::Unresolved(name@),
                Right::Texts(texts) => of == meaning::Right::Texts(views(texts@)),
                Right::Of(e) => of == meaning::Right::Of(*e),
            }
        }),
)]
pub(super) fn right<'e>(d: &Definitions, e: &'e Expr, text: Text<'_>, listed: bool) -> Right<'e> {
    match e {
        Expr::Value(value, at) => {
            if listed && !d.complete && text.of(*at) == value.as_str() {
                return Right::Unresolved(value.as_str().to_owned());
            }
            let one = vec![value.as_str().to_owned()];
            proof! { assert(views(one@) =~= seq![value@]); }
            Right::Texts(one)
        }
        Expr::List(items, _) => Right::Texts(texts_of(items.as_slice())),
        _ => Right::Of(e),
    }
}

/// The constants of a value list.
#[verus_spec(r =>
    ensures
        views(r@) == meaning::texts_in(items@),
)]
fn texts_of(items: &[(String, Span)]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    proof! { assert(views(all@) =~= meaning::texts_in(items@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            views(all@) == meaning::texts_in(items@.take(i as int)),
        decreases items@.len() - i
    ))]
    while i < items.len() {
        proof_decl! { let ghost before = all@; }
        let one = items[i].0.as_str().to_owned();
        all.push(one);
        proof! {
            assert(views(all@) =~= views(before).push(items@[i as int].0@));
            assert(meaning::texts_in(items@.take(i + 1)) =~= meaning::texts_in(items@.take(i as int)).push(items@[i as int].0@));
        }
        i += 1;
    }
    proof! { assert(items@.take(items@.len() as int) =~= items@); }
    all
}
