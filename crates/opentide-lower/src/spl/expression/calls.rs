//! A call of a function: the profile's row, or the code of a function that has one.
//!
//! What comes here is a call of which the proof says nothing (`is_covered` leaves it out).
//! What is proved is that it ends, and that the lowering stays as it was but for what is
//! left out and said so.

#[cfg(verus_keep_ghost)]
use super::called_said::lemma_argument_smaller;
#[cfg(verus_keep_ghost)]
use super::is_call;
use super::{DEEP, Made, Val, levels};
use crate::form::{Argument, Constant, Predicate, Term};
use crate::profile::{Given, Lowers, Row};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Says;
use crate::spl::table::{Kind, Table};
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    /// A call of a function, `of` being the whole of it.
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
        decreases *of, 2int,
    )]
    pub(super) fn call(&mut self, name: &str, args: &[Expr], of: &Expr, table: &Table) -> Made {
        proof! { old(self).lemma_aside_self(); }
        #[cfg(test)]
        crate::spl::untold::note("call", name);
        let profile = self.session.profile();
        let made = match profile.row("eval", name) {
            Some(row) => match &row.lowers {
                Lowers::Code(_) => self.coded(of, name, args, table),
                Lowers::Term(_) | Lowers::Test(_) => self.filled(of, name, row, args, table),
                Lowers::Box(_) | Lowers::Nothing(_) => None,
            },
            None => None,
        };
        if let Some(made) = made {
            let deep = match &made {
                Made::Value(value) => levels(value.term.draft()) > DEEP,
                Made::Test(_) => false,
            };
            if deep {
                // A call too deep for a module.
                proof_decl! { let ghost before = *self; }
                self.session.too_large(of.at.span);
                proof! {
                    self.lemma_aside_session(before);
                    self.lemma_aside_trans(before, *old(self));
                }
                return Made::Value(self.unknown(of, table));
            }
            return made;
        }
        let args = self.given_to_box(args, of, table);
        let boxed = self.boxed("eval", name, args);
        let bool = match profile.row("eval", name) {
            Some(row) => match &row.gives {
                Some(gives) => gives.as_str() == "bool",
                None => false,
            },
            None => false,
        };
        if bool {
            return Made::Test(self.unsure(boxed));
        }
        Made::Value(Val::made(Term::boxed(boxed), Kind::Text).listed(true))
    }

    /// What a box of a call is given: each argument, a condition as one.
    #[verus_spec(
        requires
            of.says matches Says::Call(_, all) && all@ == args@,
        ensures
            final(self).stays_but_aside(*old(self)),
        decreases *of, 1int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    fn given_to_box(&mut self, args: &[Expr], of: &Expr, table: &Table) -> Vec<Argument> {
        proof! { old(self).lemma_aside_self(); }
        let mut given: Vec<Argument> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                of.says matches Says::Call(_, all) && all@ == args@,
                self.stays_but_aside(*old(self)),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost before = *self; }
            proof! { lemma_argument_smaller(*of, i as int); }
            let one = match self.made(&args[i], table) {
                Made::Value(v) => Argument::Of(v.plain()),
                Made::Test(t) => Argument::Of(Term::bool(t)),
            };
            given.push(one);
            proof! { self.lemma_aside_trans(before, *old(self)); }
            i += 1;
        }
        given
    }

    /// A row whose expression is in the profile.
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
        decreases *of, 1int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn filled(
        &mut self,
        of: &Expr,
        name: &str,
        row: &Row,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        proof! { old(self).lemma_aside_self(); }
        // A row that splices in all it is given would make a call of nothing.
        if args.is_empty() && name == "mvappend" {
            return None;
        }
        let mut given: Vec<Given> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                is_call(*of, name@, args@),
                self.stays_but_aside(*old(self)),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost before = *self; }
            proof! { lemma_argument_smaller(*of, i as int); }
            let takes = if i < row.takes.len() {
                Some(&row.takes[i])
            } else if !row.takes.is_empty() {
                Some(&row.takes[row.takes.len() - 1])
            } else {
                None
            };
            let test = match takes {
                Some(takes) => takes.as_str() == "test",
                None => false,
            };
            if test {
                given.push(Given {
                    term: Term::constant(Constant::Missing),
                    test: Some(self.test(&args[i], table)),
                });
            } else {
                let term = self.value(&args[i], table).plain();
                given.push(Given { term, test: None });
            }
            proof! { self.lemma_aside_trans(before, *old(self)); }
            i += 1;
        }
        let filled = row.fill(given.as_slice())?;
        if matches!(row.lowers, Lowers::Test(_)) {
            return Some(Made::Test(Predicate::from_json(filled)));
        }
        let of = Term::from_json(filled);
        let kind = match &row.gives {
            Some(kind) => kind.as_str(),
            None => "",
        };
        Some(Made::Value(if kind == "number" {
            Val::made(of, Kind::Num)
        } else if kind == "count" {
            Val {
                whole: true,
                ..Val::made(of, Kind::Num)
            }
        } else if kind == "time" {
            Val::made(of, Kind::Time)
        } else if kind == "list" {
            Val::made(of, Kind::Text).listed(true)
        } else {
            Val::made(of, Kind::Str)
        }))
    }

    /// The answer of a function does not depend on this argument. In a macro its
    /// place is that of the whole call, which has other parts: nothing is said.
    #[verus_spec(
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn needless(&mut self, of: &Expr, because: &'static str) {
        proof! { old(self).lemma_aside_self(); }
        if of.outer.via.is_empty() {
            self.session.leave_out(of.outer.span, because);
        }
        proof! { self.lemma_aside_session(*old(self)); }
    }

    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
        decreases *of, 1int,
    )]
    fn coded(&mut self, of: &Expr, name: &str, args: &[Expr], table: &Table) -> Option<Made> {
        proof! { old(self).lemma_aside_self(); }
        if name == "cidrmatch" || name == "match" || name == "like" {
            self.coded_conditions(of, name, args, table)
        } else if name == "urldecode"
            || name == "trim"
            || name == "ltrim"
            || name == "rtrim"
            || name == "substr"
            || name == "tostring"
        {
            self.coded_texts(of, name, args, table)
        } else if name == "mvindex" || name == "mvjoin" {
            self.coded_lists(of, name, args, table)
        } else if name == "round" {
            self.coded_numbers(of, name, args, table)
        } else {
            None
        }
    }
}
