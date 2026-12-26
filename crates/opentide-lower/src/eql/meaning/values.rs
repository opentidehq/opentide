//! Values of an EQL query and how a value is matched. Stubs, to be replaced by
//! their definitions: only the names and signatures count.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::Asked;
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::indexed::Written;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Expr, How};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

verus! {

pub uninterp spec fn literal_in(of: Expr) -> Option<Written>;

pub uninterp spec fn names_a_field(of: Expr) -> bool;

pub uninterp spec fn is_field(of: Expr) -> bool;

pub uninterp spec fn reads(of: Expr) -> Seq<(Text, bool)>;

pub uninterp spec fn type_in(q: Asked, of: Expr) -> Ty;

pub uninterp spec fn computed(q: Asked, of: Expr, picks: Seq<Value>) -> Value;

pub uninterp spec fn are_picks(q: Asked, fields: Seq<(Text, bool)>, picks: Seq<Value>) -> bool;

pub uninterp spec fn index_finds(q: Asked, how: How, v: Value, among: Seq<Written>) -> bool;

pub uninterp spec fn script_finds(
    q: Asked,
    how: How,
    v: Value,
    among: Seq<Written>,
    constant: bool,
) -> bool;

pub uninterp spec fn index_holds(
    q: Asked,
    name: Text,
    folded: bool,
    v: Value,
    texts: Seq<Text>,
) -> bool;

pub uninterp spec fn script_holds(q: Asked, name: Text, folded: bool, given: Seq<Value>) -> bool;

pub uninterp spec fn one_text_in(pattern: Text) -> Option<Text>;

pub uninterp spec fn matches_all(pattern: Text) -> bool;

} // verus!
