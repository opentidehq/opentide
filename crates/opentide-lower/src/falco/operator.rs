//! The operators of a condition, with their modifiers.
//!
//! What is proved: each is read as [`meaning::operator_in`](super::meaning) does,
//! and asks of a type what that says it may.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::find;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::field::{Many, Ty};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Sort, allowed, comparable, is_order, join_in, operator_in, sign_in, takes_list, text_in,
};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_find;

/// How the values of a comparison are put together.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Join {
    /// One of them, or more: `in`, and `anyof`.
    Any,
    All,
    /// Exactly one: `oneof`.
    One,
}

/// An operator without its modifier.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// `contains`, or `icontains`, which takes `A` to `Z` in either case.
    Contains(bool),
    Starts,
    Ends,
    HexContains,
    HexStarts,
    /// `glob`, or `iglob`.
    Glob(bool),
    Regex,
    /// `pmatch`.
    Under,
    In,
    Intersects,
}

/// An operator with its modifier.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Operator {
    pub sign: Sign,
    pub modifier: Option<Join>,
}

#[verus_verify]
impl Operator {
    /// An operator as a condition has it: `startswith anyof`.
    #[verus_spec(r =>
        ensures
            r == operator_in(op@),
    )]
    pub(super) fn read(op: &str) -> Option<Self> {
        let (base, modifier) = cut(op);
        let modifier = match modifier {
            None => None,
            Some(of) => Some(Join::read(of.as_str())?),
        };
        let sign = Sign::read(base.as_str())?;
        Some(Self { sign, modifier })
    }
}

/// An operator before and after its first blank.
#[verus_spec(r =>
    ensures
        match find(op@, " "@, 0) {
            Some(at) => r.0@ == op@.take(at as int) && (r.1 matches Some(of) && of@ == op@.skip(at as int + 1)),
            None => r.0@ == op@ && r.1 is None,
        },
)]
pub(super) fn cut(op: &str) -> (String, Option<String>) {
    let mut base = String::new();
    let mut modifier: Option<String> = None;
    proof! { assert(op@.take(0) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == op@,
            is_cut(op@.take(iter.index() as int), base@, text_in(modifier)),
    ))]
    for c in op.chars() {
        proof_decl! { let ghost (n, head, tail) = (iter.index() as int, base@, text_in(modifier)); }
        match &mut modifier {
            Some(of) => of.push(c),
            None if c == ' ' => modifier = Some(String::new()),
            None => base.push(c),
        }
        proof! {
            let (before, now) = (op@.take(n), op@.take(n + 1));
            assert(now =~= before.push(c));
            match tail {
                Some(of) => {
                    assert(now =~= head + seq![' '] + of.push(c));
                },
                None => {
                    assert(now =~= head.push(c));
                    if c == ' ' {
                        assert(now =~= head + seq![' '] + Seq::<char>::empty());
                    }
                },
            }
        }
    }
    proof! {
        assert(op@.take(op@.len() as int) =~= op@);
        lemma_cut(op@, base@, text_in(modifier));
    }
    (base, modifier)
}

#[verus_verify]
impl Join {
    #[verus_spec(r =>
        ensures
            r == join_in(of@),
    )]
    fn read(of: &str) -> Option<Self> {
        if of == "anyof" {
            Some(Self::Any)
        } else if of == "allof" {
            Some(Self::All)
        } else if of == "oneof" {
            Some(Self::One)
        } else {
            None
        }
    }
}

#[verus_verify]
impl Sign {
    #[verus_spec(r =>
        ensures
            r == sign_in(base@),
    )]
    fn read(base: &str) -> Option<Self> {
        let of = if base == "=" || base == "==" {
            Self::Eq
        } else if base == "!=" {
            Self::Ne
        } else if base == "<" {
            Self::Lt
        } else if base == "<=" {
            Self::Le
        } else if base == ">" {
            Self::Gt
        } else if base == ">=" {
            Self::Ge
        } else if base == "contains" {
            Self::Contains(false)
        } else if base == "icontains" {
            Self::Contains(true)
        } else if base == "startswith" {
            Self::Starts
        } else if base == "endswith" {
            Self::Ends
        } else if base == "bcontains" {
            Self::HexContains
        } else if base == "bstartswith" {
            Self::HexStarts
        } else if base == "glob" {
            Self::Glob(false)
        } else if base == "iglob" {
            Self::Glob(true)
        } else if base == "regex" {
            Self::Regex
        } else if base == "pmatch" {
            Self::Under
        } else if base == "in" {
            Self::In
        } else if base == "intersects" {
            Self::Intersects
        } else {
            return None;
        };
        Some(of)
    }

    /// Whether libsinsp compares values of a type so.
    #[verus_spec(r =>
        ensures
            r == comparable(self, ty),
    )]
    pub(super) fn compares(self, ty: Ty) -> bool {
        let equality = matches!(self, Self::Eq | Self::Ne | Self::In | Self::Intersects);
        match ty {
            Ty::Text | Ty::Unknown => !matches!(self, Self::HexContains | Self::HexStarts),
            Ty::Number { .. } | Ty::Port => equality || self.orders(),
            Ty::Bool | Ty::Address | Ty::Network => equality,
            Ty::Bytes => {
                equality
                    || matches!(
                        self,
                        Self::Contains(false)
                            | Self::Starts
                            | Self::Ends
                            | Self::HexContains
                            | Self::HexStarts
                    )
            }
        }
    }

    #[verus_spec(r =>
        ensures
            r == is_order(self),
    )]
    fn orders(self) -> bool {
        matches!(self, Self::Lt | Self::Le | Self::Gt | Self::Ge)
    }
}

#[verus_verify]
impl Operator {
    /// Whether it takes a list: one with a modifier does too.
    #[verus_spec(r =>
        ensures
            r == takes_list(self),
    )]
    pub(super) fn listed(self) -> bool {
        self.modifier.is_some() || matches!(self.sign, Sign::In | Sign::Intersects | Sign::Under)
    }

    /// Whether Falco compares a side of this type and this many values with
    /// constants so.
    #[verus_spec(r =>
        ensures
            forall|sort: Sort| sort.ty == ty && sort.many == many ==> r == #[trigger] allowed(self, sort),
    )]
    pub(super) fn allows(self, ty: Ty, many: Many) -> bool {
        let sign = self.sign;
        let equality = matches!(sign, Sign::Eq | Sign::Ne | Sign::In);
        let fits = match many {
            Many::List => matches!(sign, Sign::In | Sign::Intersects),
            Many::Ends => equality || (sign.orders() && matches!(ty, Ty::Port)),
            Many::One | Many::Ancestors | Many::Nets => true,
        };
        let plain = matches!(sign, Sign::In | Sign::Intersects | Sign::Under) || sign.orders();
        sign.compares(ty) && fits && !(self.modifier.is_some() && plain)
    }
}

verus! {

/// Whether a text is these two with a blank between them, or the first alone,
/// and that has none.
spec fn is_cut(of: Text, base: Text, modifier: Option<Text>) -> bool {
    &&& forall|i: int| 0 <= i < base.len() ==> base[i] != ' '
    &&& of == match modifier {
        Some(modifier) => base + seq![' '] + modifier,
        None => base,
    }
}

/// That is where the first blank is.
proof fn lemma_cut(of: Text, base: Text, modifier: Option<Text>)
    requires
        is_cut(of, base, modifier),
    ensures
        match find(of, " "@, 0) {
            Some(at) => base == of.take(at as int) && modifier == Some(of.skip(at as int + 1)),
            None => base == of && modifier is None,
        },
{
    reveal_strlit(" ");
    assert(" "@ =~= seq![' ']);
    lemma_find(of, ' ', 0);
    if let Some(modifier) = modifier {
        let n = base.len() as int;
        assert(of[n] == ' ');
        assert forall|i: int| 0 <= i < n implies of[i] != ' ' by {
            assert(of[i] == base[i]);
        }
        let at = find(of, " "@, 0)->0;
        assert(at == n);
        assert(of.take(n) =~= base);
        assert(of.skip(n + 1) =~= modifier);
    }
}

} // verus!
