//! One function for each kind of expression that `made` tells apart: what each says of the
//! whole expression is what `made` says (`made_said`), so that `made` is a dispatch.
//!
//! One that is not proved yet claims only that the lowering stays as it was, and `is_covered`
//! leaves its kind out.

#[cfg(verus_keep_ghost)]
use super::among_said::{
    lemma_among_macro_said, lemma_among_said, lemma_item_smaller, lemma_like_said,
};
#[cfg(verus_keep_ghost)]
use super::said::{
    lemma_compare_said, lemma_field_said, lemma_macro_said, lemma_minus_said, lemma_number_said,
    lemma_plus_said, lemma_points_said, lemma_text_said, lemma_unread_said, lemma_value_at,
    lemma_value_said_stays,
};
use super::{Made, Val, any_value, macro_box, written};
#[cfg(verus_keep_ghost)]
use super::{cut_free, lemma_cut_free_chain, lemma_uncovered, made_said, value_said};
use crate::form::{Argument, Term};
use crate::kuery::has_char;
use crate::spl::plain::{Expr, Says};
use crate::spl::table::{Kind, Table};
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
            let r = self.pointed(name.as_str(), table);
            proof! { lemma_points_said(*self, *table, *of, name@, r); }
            return r;
        }
        let r = self.field(name.as_str(), table);
        proof! { lemma_field_said(*self, *table, *of, name@, r); }
        r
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
    #[verus_spec(r =>
        requires
            of.says matches Says::Minus(_),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn minus_arm(&mut self, of: &Expr, table: &Table) -> Val {
        let Says::Minus(inner) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Val::whole(0);
        };
        let value = self.value(inner, table);
        proof_decl! { let ghost before = *self; }
        let r = self.less_than_zero(of.at.span, &value);
        proof! {
            self.lemma_aside_trans(before, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), before, *self);
                lemma_minus_said(*old(self), *table, *of, **inner, value, r);
            }
        }
        r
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
                    check: value.check,
                    whole: value.whole,
                    whole_of: value.whole_of,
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
    #[verus_spec(r =>
        requires
            of.says matches Says::Chain(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn chain_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Chain(first, rest) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Made::Value(Val::whole(0));
        };
        proof! {
            if rest@.len() == 0 {
                lemma_uncovered(*old(self), *table, *of);
            }
        }
        match self.chain(of, first, rest.as_slice(), table) {
            Some(value) => Made::Value(value),
            None => Made::Value(self.unknown(of, table)),
        }
    }

    /// `a IN (b, c)`.
    #[verus_spec(r =>
        requires
            of.says matches Says::Among(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn among_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Among(x, items) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Made::Value(Val::whole(0));
        };
        let tested = self.value(x, table);
        let mut values: Vec<Val> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                of.says matches Says::Among(a, b) && *a == **x && b@ == items@,
                i <= items@.len(),
                values@.len() == i,
                self.stays_but_aside(*old(self)),
                cut_free(*self, *old(self)) ==> value_said(*old(self), *table, **x, tested),
                cut_free(*self, *old(self)) ==> forall|k: int|
                    0 <= k < i ==> value_said(*old(self), *table, items@[k], #[trigger] values@[k]),
            decreases items@.len() - i,
        ))]
        while i < items.len() {
            proof_decl! { let ghost (before, was) = (*self, values@); }
            proof! { lemma_item_smaller(*of, i as int); }
            let one = self.value(&items[i], table);
            values.push(one);
            proof! {
                self.lemma_aside_trans(before, *old(self));
                if cut_free(*self, *old(self)) {
                    lemma_cut_free_chain(*old(self), before, *self);
                    lemma_value_said_stays(before, *old(self), *table, items@[i as int], one);
                    assert forall|k: int| 0 <= k < i + 1 implies value_said(*old(self), *table,
                        items@[k], #[trigger] values@[k]) by {
                        if k < i {
                            assert(values@[k] == was[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost before = *self; }
        let r = self.one_of(of.at.span, &tested, &values);
        proof! {
            self.lemma_aside_trans(before, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), before, *self);
                lemma_among_said(*old(self), *table, *of, (**x, tested), items@, values@, r);
            }
        }
        Made::Test(r)
    }

    /// `a IN `m``, a macro nobody gave.
    #[verus_spec(r =>
        requires
            of.says matches Says::AmongMacro(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn among_macro_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::AmongMacro(x, called) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Made::Value(Val::whole(0));
        };
        let tested = self.value(x, table);
        let first = tested.plain();
        proof_decl! { let ghost given = first; }
        let args = vec![Argument::Of(first), Argument::Row];
        proof! { assert(args@ =~= seq![Argument::Of(given), Argument::Row]); }
        let boxed = settled(macro_box(called, args));
        proof_decl! { let ghost asks = boxed; }
        let r = self.unsure(boxed);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_among_macro_said(*old(self), *table, *of, (**x, tested), *called, given, asks, r);
            }
        }
        Made::Test(r)
    }

    /// `a LIKE b`.
    #[verus_spec(r =>
        requires
            of.says matches Says::Like(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn like_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Like(left, right) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Made::Value(Val::whole(0));
        };
        let Says::Text(pattern) = &right.says else {
            // Only Splunk says what a pattern that a row gives is like.
            proof! {
                lemma_uncovered(*old(self), *table, *of);
                old(self).lemma_aside_self();
            }
            return Made::Value(self.unknown(of, table));
        };
        let tested = self.value(left, table);
        let r = tested.like(pattern);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_like_said(*old(self), *table, *of, (**left, tested), pattern@, r);
            }
        }
        Made::Test(r)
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
