//! One function for each kind of expression that `made` tells apart: what each says of the
//! whole expression is what `made` says (`made_said`), so that `made` is a dispatch.
//!
//! Each is a stub, `// TEMP(spl): proved by T3`, until its proof is in.

#[cfg(verus_keep_ghost)]
use super::connected::{lemma_field_known, lemma_field_made, lemma_text_known, lemma_text_made};
use super::{Made, Val, constant, macro_box};
#[cfg(verus_keep_ghost)]
use super::{cut_free, has, made_said, meant, refused};
use crate::form::{Argument, Term};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning;
use crate::spl::plain::{Expr, Says};
use crate::spl::table::{Kind, Table, whole};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    /// A name without quotes, in which a point puts two fields together.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Name(_),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    pub(super) fn name_arm(&self, of: &Expr, table: &Table) -> Val {
        let Says::Name(name) = &of.says else {
            return self.unknown(of, table);
        };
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
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Number(_),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
    )]
    pub(super) fn number_arm(&mut self, of: &Expr, table: &Table) -> Val {
        let Says::Number(number) = &of.says else {
            return self.unknown(of, table);
        };
        let made = constant(number);
        if made.kind == Kind::Str {
            // A number that a module cannot hold.
            self.session.too_large(of.at.span);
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
        match &of.says {
            Says::Field(name) => {
                let r = self.field(name.as_str(), table);
                proof! {
                    let cols = table.layout(self.elements());
                    assert forall|on: meaning::On, w: World, at: Scope|
                        self.fits(*table, on, w, at) && !refused(cols, *of) implies !(meant(on, *of).ty is Bool)
                        && #[trigger] worth(w, r.term, at, meant(on, *of).v) && has(r.types, meant(on, *of).ty) by {
                        lemma_field_made(on, *of, name@);
                    }
                    lemma_field_known(cols, *of, name@);
                }
                r
            }
            _ => {
                proof! { assert(false); }
                self.field("", table)
            }
        }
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
        match &of.says {
            Says::Text(text) => {
                let term = Term::text(text.as_str());
                let r = Val::made(term, Kind::Str);
                proof! {
                    let cols = table.layout(self.elements());
                    assert forall|on: meaning::On, w: World, at: Scope|
                        self.fits(*table, on, w, at) && !refused(cols, *of) implies !(meant(on, *of).ty is Bool)
                        && #[trigger] worth(w, r.term, at, meant(on, *of).v) && has(r.types, meant(on, *of).ty) by {
                        lemma_text_made(on, *of, text@);
                        lemma_text_worth(w, term, at, text@);
                    }
                    lemma_text_known(cols, *of);
                }
                r
            }
            _ => {
                proof! { assert(false); }
                Val::made(Term::text(""), Kind::Str)
            }
        }
    }

    /// A macro nobody gave.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Macro(_),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    pub(super) fn macro_arm(&self, of: &Expr, table: &Table) -> Val {
        let Says::Macro(called) = &of.says else {
            return self.unknown(of, table);
        };
        let of = macro_box(called, vec![Argument::Row]);
        Val::made(Term::boxed(of), Kind::Text).listed(true)
    }

    /// A part that no module says: a box of what is read there.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Unread(..),
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    pub(super) fn unread_arm(&self, of: &Expr, table: &Table) -> Val {
        self.unknown(of, table)
    }

    /// `-a`.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Minus(_),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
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
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Plus(_),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
    )]
    pub(super) fn plus_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Plus(inner) = &of.says else {
            return self.unknown(of, table).into();
        };
        match self.made(inner, table) {
            Made::Value(value) => Made::Value(Val {
                term: value.term.at(inner.outer.span, &inner.outer.via),
                ..value
            }),
            test @ Made::Test(_) => test,
        }
    }

    /// Operands with `.`, `+` and the other joins between them.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Chain(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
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
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Among(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
    )]
    pub(super) fn among_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Among(tested, values) = &of.says else {
            return self.unknown(of, table).into();
        };
        let tested = self.value(tested, table);
        let values = values.iter().map(|v| self.value(v, table)).collect();
        Made::Test(self.one_of(&tested, values))
    }

    /// `a IN `m``, a macro nobody gave.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::AmongMacro(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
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
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Like(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
    )]
    pub(super) fn like_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Like(left, right) = &of.says else {
            return self.unknown(of, table).into();
        };
        let tested = self.value(left, table);
        let pattern = self.value(right, table);
        self.like(&tested, &pattern, left, right)
            .map_or_else(|| self.unknown(of, table).into(), Made::Test)
    }

    /// `a = b` and the other comparisons.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Compare(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
    )]
    pub(super) fn compare_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Compare(sign, written, left, right) = &of.says else {
            return self.unknown(of, table).into();
        };
        let tested = self.value(left, table);
        let value = self.value(right, table);
        Made::Test(self.compare(*sign, &tested, value).written(written))
    }
}
