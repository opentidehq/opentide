//! One function for each kind of expression that `made` tells apart: what each says of the
//! whole expression is what `made` says (`made_said`), so that `made` is a dispatch.
//!
//! One that is not proved yet claims only that the lowering stays as it was, and `is_covered`
//! leaves its kind out.

#[cfg(verus_keep_ghost)]
use super::said::{
    lemma_compare_said, lemma_field_said, lemma_macro_said, lemma_number_said, lemma_plus_said,
    lemma_text_said, lemma_unread_said, lemma_value_at, lemma_value_said_stays,
};
use super::{Made, Val, any_value, constant, macro_box, written};
#[cfg(verus_keep_ghost)]
use super::{cut_free, lemma_cut_free_chain, lemma_uncovered, made_said};
use crate::form::{Argument, Term};
use crate::kuery::has_char;
use crate::spl::plain::{Expr, Says};
use crate::spl::table::{Kind, Table, whole};
use crate::spl::{Lowering, settled};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    /// A name without quotes, in which a point puts two fields together.
    #[verus_spec(r =>
        requires
            of.says matches Says::Name(_),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    pub(super) fn name_arm(&self, of: &Expr, table: &Table) -> Val {
        let Says::Name(name) = &of.says else {
            proof! { assert(false); }
            return Val::whole(0);
        };
        if has_char(name.as_str(), '.') {
            proof! { lemma_uncovered(*self, *table, *of); }
            return self.pointed(name.as_str(), table);
        }
        let r = self.field(name.as_str(), table);
        proof! { lemma_field_said(*self, *table, *of, name@, r); }
        r
    }

    /// The fields that the points of a name put together.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    fn pointed(&self, name: &str, table: &Table) -> Val {
        // What follows a point is a number where the whole rest reads as one: Splunk
        // puts `n` and `2.5` together for `n.2.5`, never `n`, `2` and `5`.
        let Some((first, mut rest)) = name.split_once('.') else {
            return self.field(name, table);
        };
        let mut terms = vec![self.field(first, table).plain()];
        loop {
            let number = constant(rest);
            if number.kind == Kind::Num {
                terms.push(number.plain());
                break;
            }
            match rest.split_once('.') {
                Some((part, after)) => {
                    terms.push(self.field(part, table).plain());
                    rest = after;
                }
                None => {
                    terms.push(self.field(rest, table).plain());
                    break;
                }
            }
        }
        Val::made(Term::call("concat", terms), Kind::Str)
    }

    /// A number the search writes. One beyond what a module holds is recorded as a part that
    /// was cut (the meaning gives such a number its own value, which no module has).
    #[verus_spec(r =>
        requires
            of.says matches Says::Number(_),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the table")
    )]
    pub(super) fn number_arm(&mut self, of: &Expr, table: &Table) -> Val {
        proof! { old(self).lemma_aside_self(); }
        let Says::Number(number) = &of.says else {
            proof! { assert(false); }
            return Val::whole(0);
        };
        let made = written(number);
        proof! {
            if made.kind is Num {
                lemma_number_said(*old(self), *table, *of, number@, made);
            }
        }
        if matches!(made.kind, Kind::Str) {
            // A number that a module cannot hold.
            self.session.too_large(of.at.span);
            proof! { self.lemma_aside_large(*old(self)); }
        }
        made
    }

    /// A name in quotes.
    #[verus_spec(r =>
        requires
            of.says matches Says::Field(_),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    pub(super) fn field_arm(&self, of: &Expr, table: &Table) -> Val {
        let Says::Field(name) = &of.says else {
            proof! { assert(false); }
            return Val::whole(0);
        };
        let r = self.field(name.as_str(), table);
        proof! { lemma_field_said(*self, *table, *of, name@, r); }
        r
    }

    /// A text the search writes.
    #[verus_spec(r =>
        requires
            of.says matches Says::Text(_),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the table")
    )]
    pub(super) fn text_arm(&self, of: &Expr, table: &Table) -> Val {
        let Says::Text(text) = &of.says else {
            proof! { assert(false); }
            return Val::whole(0);
        };
        let term = Term::text(text.as_str());
        let r = Val::made(term, Kind::Str);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Str(text@)) by {
                lemma_text_worth(w, term, at, text@);
            }
            lemma_text_said(*self, *table, *of, text@, r);
        }
        r
    }

    /// A macro nobody gave.
    #[verus_spec(r =>
        requires
            of.says matches Says::Macro(_),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the table")
    )]
    pub(super) fn macro_arm(&self, of: &Expr, table: &Table) -> Val {
        let Says::Macro(called) = &of.says else {
            proof! { assert(false); }
            return Val::whole(0);
        };
        let row = vec![Argument::Row];
        proof! { assert(row@ =~= seq![Argument::Row]); }
        let boxed = settled(macro_box(called, row));
        proof_decl! { let ghost asks = boxed; }
        let r = any_value(Term::boxed(boxed));
        proof! { lemma_macro_said(*self, *table, *of, *called, asks, r); }
        r
    }

    /// A part that no module says: a box of what is read there.
    #[verus_spec(r =>
        requires
            of.says matches Says::Unread(..),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    pub(super) fn unread_arm(&self, of: &Expr, table: &Table) -> Val {
        let Says::Unread(name, reads) = &of.says else {
            proof! { assert(false); }
            return Val::whole(0);
        };
        let r = self.unread_box(name, reads.as_slice(), table);
        proof! { lemma_unread_said(*self, *table, *of, name@, reads@, r); }
        r
    }

    /// `-a`.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            of.says matches Says::Minus(_),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn minus_arm(&mut self, of: &Expr, table: &Table) -> Val {
        let Says::Minus(inner) = &of.says else {
            return self.unknown(of, table);
        };
        let value = self.value(inner, table);
        if let Some(n) = value.integer() {
            return Val {
                whole: true,
                ..Val::made(whole(n.saturating_neg()), Kind::Num)
            };
        }
        self.negate(value)
    }

    /// `+a` is `a`, whatever it is.
    #[verus_spec(r =>
        requires
            of.says matches Says::Plus(_),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn plus_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Plus(inner) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Made::Value(Val::whole(0));
        };
        match self.made(inner, table) {
            Made::Value(value) => {
                proof_decl! { let ghost bare = value; }
                let r = Val {
                    term: value.term.at(inner.outer.span, &inner.outer.via),
                    kind: value.kind,
                    list: value.list,
                    types: value.types,
                    whole: value.whole,
                };
                proof! {
                    if cut_free(*self, *old(self)) {
                        lemma_value_at(*old(self), *table, **inner, bare, r);
                        lemma_plus_said(*old(self), *table, *of, **inner, Made::Value(r));
                    }
                }
                Made::Value(r)
            }
            Made::Test(test) => {
                let r = Made::Test(test);
                proof! {
                    if cut_free(*self, *old(self)) {
                        lemma_plus_said(*old(self), *table, *of, **inner, r);
                    }
                }
                r
            }
        }
    }

    /// Operands with `.`, `+` and the other joins between them.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            of.says matches Says::Chain(..),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn chain_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Chain(first, rest) = &of.says else {
            return self.unknown(of, table).into();
        };
        let mut value = self.value(first, table);
        for (join, side) in rest {
            let right = self.value(side, table);
            value = self.operate(of.at.span, *join, value, right);
            let made = value.term.draft();
            if super::parts(made) > 20_000 || super::levels(made) > super::DEEP {
                // A chain too large for a module.
                self.session.too_large(of.at.span);
                return self.unknown(of, table).into();
            }
        }
        value.into()
    }

    /// `a IN (b, c)`.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            of.says matches Says::Among(..),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn among_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Among(tested, values) = &of.says else {
            return self.unknown(of, table).into();
        };
        let tested = self.value(tested, table);
        let values = values.iter().map(|v| self.value(v, table)).collect();
        Made::Test(self.one_of(of.at.span, &tested, values))
    }

    /// `a IN `m``, a macro nobody gave.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            of.says matches Says::AmongMacro(..),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn among_macro_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::AmongMacro(tested, called) = &of.says else {
            return self.unknown(of, table).into();
        };
        let tested = self.value(tested, table);
        let args = vec![Argument::Of(tested.term), Argument::Row];
        Made::Test(self.unsure(macro_box(called, args)))
    }

    /// `a LIKE b`.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            of.says matches Says::Like(..),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn like_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Like(left, right) = &of.says else {
            return self.unknown(of, table).into();
        };
        let tested = self.value(left, table);
        let pattern = self.value(right, table);
        self.like(&tested, &pattern)
            .map_or_else(|| self.unknown(of, table).into(), Made::Test)
    }

    /// `a = b` and the other comparisons.
    #[verus_spec(r =>
        requires
            of.says matches Says::Compare(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn compare_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Compare(sign, written, left, right) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Made::Value(Val::whole(0));
        };
        proof_decl! { let ghost start = *self; }
        let tested = self.value(left, table);
        proof_decl! { let ghost first = *self; }
        let value = self.value(right, table);
        proof_decl! { let ghost second = *self; }
        let bare = self.compare(of.at.span, *sign, &tested, &value);
        proof_decl! { let ghost made = bare; }
        let r = bare.written(written);
        proof! {
            second.lemma_aside_trans(first, start);
            self.lemma_aside_trans(second, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, second, *self);
                lemma_cut_free_chain(start, first, second);
                lemma_value_said_stays(first, start, *table, **right, value);
                lemma_compare_said(start, *table, *of, *sign, (**left, **right), (tested, value), made, r);
            }
        }
        Made::Test(r)
    }
}
