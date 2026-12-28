//! The functions whose lowering goes by what the query writes, and `CASE`.
//!
//! Verus: pending #5242 for `match_called` and `case`.

use opentide_core::ByteSpan;
use opentide_esql::reading::Expr;

use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_case_types, calls, cols_of, gives_box, gives_call, gives_expr, keeps, typed,
};
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use super::fits::with_type;
use crate::form::Term;
use vstd::prelude::*;

verus! {

/// What the box of a `CASE` of one argument is: no `CASE` that is compared.
proof fn lemma_case_alone(l: Lower<'_>, r: Val, args: Seq<Expr>, stands: Stands)
    requires
        args.len() <= 1,
        gives_box(l, r, "case"@, args, stands),
    ensures
        gives_call(l, r, "case"@, args, stands),
{
    assert forall|of: Expr| #[trigger] calls(of, "case"@, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) by {
        reveal_with_fuel(super::fits::everywhere, 1);
        assert(!agrees_case_types(of));
        assert(!typed(cols_of(l.env), of));
    }
}

} // verus!
#[verus_verify]
impl Lower<'_> {
    /// The functions whose lowering goes by what the query writes. `None` where
    /// it does not write what one needs: a box.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, function@, args@, stands),
    )]
    pub(super) fn coded(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Option<Val> {
        if function == "case" {
            if args.len() > 1 {
                Some(self.case(args, stands))
            } else {
                let r = self.boxed(function, args, None, stands);
                proof! { lemma_case_alone(*old(self), r, args@, stands); }
                Some(r)
            }
        } else if function == "match" || function == "match_phrase" {
            self.match_called(args, function == "match_phrase", stands)
        } else if function == "kql" || function == "qstr" {
            self.held(function, args, at)
        } else if function == "greatest" || function == "least" {
            self.extreme(function, args, stands)
        } else if function == "log" {
            self.log(args, stands)
        } else if function == "round" {
            self.rounded(args, stands)
        } else if function == "substring" {
            self.substring(args, stands)
        } else if function == "locate" {
            self.locate(args, stands)
        } else if function == "replace" {
            self.replace(args, stands)
        } else if function == "hash" {
            self.hash(args, stands)
        } else if function == "field_extract" {
            self.field_extract(args, stands)
        } else if function == "mv_union" {
            self.mv_union(args, stands)
        } else if function == "mv_sort" {
            self.mv_sort(args, stands)
        } else if function == "mv_slice" {
            self.mv_slice(args, stands)
        } else if function == "date_diff" {
            self.date_diff(args, stands)
        } else if function == "date_extract" {
            self.date_extract(args, stands)
        } else if function == "date_format" {
            self.date_format(args, stands)
        } else if function == "day_name" {
            self.named_part("%A", args, stands)
        } else if function == "month_name" {
            self.named_part("%B", args, stands)
        } else if function == "date_parse" {
            self.date_parse(args, stands)
        } else if function == "date_trunc" {
            self.date_trunc(args, stands)
        } else if function == "bucket" {
            self.bucket(args, stands)
        } else if function == "tbucket" {
            self.tbucket(args, stands)
        } else if function == "to_dateperiod" || function == "to_timeduration" {
            self.to_span(args)
        } else {
            None
        }
    }

    /// `MATCH` and `MATCH_PHRASE`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(
                    *old(self),
                    v,
                    if phrase { "match_phrase"@ } else { "match"@ },
                    args@,
                    stands,
                ),
    )]
    fn match_called(&mut self, args: &[Expr], phrase: bool, stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let of = self.matches(&args[0], &args[1], phrase, stands);
        Some(Val::one(Term::bool(of), Ty::Bool))
    }

    /// `CASE`: a condition and its value in turn, and the value where none
    /// holds.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            args@.len() > 1 ==> gives_call(*old(self), r, "case"@, args@, stands),
    )]
    fn case(&mut self, args: &[Expr], stands: Stands) -> Val {
        let mut cases = Vec::new();
        let (mut ty, mut one) = (Ty::Null, true);
        let mut i = 0;
        while i + 1 < args.len() {
            let when = self.condition(&args[i], stands);
            let then = self.value(&args[i + 1], stands);
            ty = either(ty, then.ty);
            one = one && then.one;
            cases.push((when, then.term));
            i += 2;
        }
        let mut otherwise = None;
        if i < args.len() {
            let last = self.value(&args[i], stands);
            ty = either(ty, last.ty);
            one = one && last.one;
            otherwise = Some(last.term);
        }
        let term = match otherwise {
            Some(only) if cases.is_empty() => only,
            otherwise => Term::choose(cases, otherwise),
        };
        Val { term, ty, one }
    }
}

/// The type of a value that is one of two.
#[verus_spec(r =>
    ensures
        ty is Null ==> r == other,
        other is Null ==> r == ty,
        !(ty is Null) && !(other is Null) ==> r == ty || r == with_type(ty, other),
)]
fn either(ty: Ty, other: Ty) -> Ty {
    if matches!(ty, Ty::Null) {
        other
    } else if !matches!(other, Ty::Null) && other != ty {
        ty.with(other)
    } else {
        ty
    }
}
