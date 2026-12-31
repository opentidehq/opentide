//! A call of a function: the profile's row, or the code of a function that has one.

use super::{DEEP, Made, Types, Val, levels, plain_kind, reads};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said, value_said};
use crate::form::{Argument, Constant, Predicate, Term};
use crate::profile::{Given, Lowers, Row};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Says;
use crate::spl::plain::{Expr, Read};
use crate::spl::table::{Kind, Table};
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    /// A call of a function, `of` being the whole of it.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn call(&mut self, name: &str, args: &[Expr], of: &Expr, table: &Table) -> Made {
        let profile = self.session.profile;
        let made = match profile.row("eval", name) {
            Some(row) => match &row.lowers {
                Lowers::Code(_) => self.coded(of, name, args, table),
                Lowers::Term(_) | Lowers::Test(_) => self.filled(of, name, row, args, table),
                Lowers::Box(_) | Lowers::Nothing(_) => None,
            },
            None => None,
        };
        if let Some(made) = made {
            return match &made {
                Made::Value(value) if levels(value.term.draft()) > DEEP => {
                    // A call too deep for a module.
                    self.session.too_large(of.at.span);
                    self.unknown(of, table).into()
                }
                _ => made,
            };
        }
        let args = args
            .iter()
            .map(|a| match self.made(a, table) {
                Made::Value(v) => Argument::Of(v.plain()),
                Made::Test(t) => Argument::Of(Term::bool(t)),
            })
            .collect();
        let boxed = self.boxed("eval", name, args);
        let row = profile.row("eval", name);
        if row.is_some_and(|r| r.gives.as_deref() == Some("bool")) {
            return Made::Test(self.unsure(boxed));
        }
        Val::made(Term::boxed(boxed), Kind::Text)
            .listed(true)
            .into()
    }

    /// A row whose expression is in the profile.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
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
        // A row that splices in all it is given would make a call of nothing.
        if args.is_empty() && matches!(name, "coalesce" | "mvappend") {
            return None;
        }
        let mut given = Vec::with_capacity(args.len());
        let mut kinds = Vec::with_capacity(args.len());
        let mut types: Option<Types> = None;
        let mut lists = false;
        for (i, arg) in args.iter().enumerate() {
            let takes = row.takes.get(i).or(row.takes.last()).map_or("any", |t| t);
            if takes == "test" {
                given.push(Given {
                    term: Term::constant(Constant::Missing),
                    test: Some(self.test(arg, table)),
                });
                continue;
            }
            let value = self.value(arg, table);
            lists |= value.list;
            kinds.push(value.kind);
            types = Some(types.map_or(value.types, |t| t.or(value.types)));
            let term = match takes {
                "time" if value.kind != Kind::Time => crate::spl::table::moment(value.term),
                "time" => value.term,
                _ => value.plain(),
            };
            given.push(Given { term, test: None });
        }
        let filled = row.fill(&given)?;
        if matches!(row.lowers, Lowers::Test(_)) {
            return Some(Made::Test(Predicate::from_json(filled)));
        }
        if matches!(name, "sqrt" | "ln") {
            self.digits();
        }
        let of = Term::from_json(filled);
        Some(
            match row.gives.as_deref() {
                Some("number") => Val::made(of, Kind::Num),
                Some("count") => Val {
                    whole: true,
                    ..Val::made(of, Kind::Num)
                },
                Some("time") => Val::made(of, Kind::Time),
                Some("list") => Val::made(of, Kind::Text).listed(true),
                Some("each") => Val::made(of, Kind::Str).listed(lists),
                Some("any") => {
                    let one = kinds.first().copied();
                    let same = one.filter(|k| kinds.iter().all(|other| other == k));
                    let kind = match same {
                        Some(Kind::Num) => Kind::Num,
                        Some(Kind::Str) => Kind::Str,
                        _ => Kind::Text,
                    };
                    Val {
                        types: types.unwrap_or(Types::of(kind)),
                        ..Val::made(of, kind).listed(lists)
                    }
                }
                _ => Val::made(of, Kind::Str),
            }
            .into(),
        )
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

    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    fn coded(&mut self, of: &Expr, name: &str, args: &[Expr], table: &Table) -> Option<Made> {
        match (name, args) {
            ("case", _) if args.len().is_multiple_of(2) && !args.is_empty() => {
                Some(self.cases(of, args, table, false).into())
            }
            ("validate", _) if args.len().is_multiple_of(2) && !args.is_empty() => {
                Some(self.cases(of, args, table, true).into())
            }
            ("nullif" | "cidrmatch" | "match" | "like" | "in" | "isnum" | "isstr" | "isint", _) => {
                self.coded_conditions(of, name, args, table)
            }
            ("urldecode" | "trim" | "ltrim" | "rtrim" | "substr" | "replace" | "tostring", _) => {
                self.coded_texts(of, name, args, table)
            }
            ("split" | "mvindex" | "mvjoin" | "mvfilter" | "mvmap" | "mvfind" | "mvzip", _) => {
                self.coded_lists(of, name, args, table)
            }
            ("tonumber" | "round" | "log" | "min" | "max", _) => {
                self.coded_numbers(of, name, args, table)
            }
            ("strftime" | "relative_time", _) => self.coded_times(of, name, args, table),
            _ => None,
        }
    }

    /// `case`, and `validate`, which gives the value of the first condition that
    /// is not true.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            of.says matches Says::Call(_, a) && a@ == args@,
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn cases(&mut self, of: &Expr, args: &[Expr], table: &Table, not: bool) -> Val {
        let mut cases = Vec::new();
        let mut kinds = Vec::new();
        let mut types: Option<Types> = None;
        let mut list = false;
        for [test, value] in args.as_chunks::<2>().0 {
            let test = self.test(test, table);
            let test = if not {
                Predicate::not(Predicate::settle(test))
            } else {
                test
            };
            let value = self.value(value, table);
            kinds.push(plain_kind(value.kind));
            types = Some(types.map_or(value.types, |t| t.or(value.types)));
            list |= value.list;
            cases.push((test, value.plain()));
        }
        let kind = kinds
            .first()
            .copied()
            .filter(|k| kinds.iter().all(|other| other == k))
            .unwrap_or(Kind::Text);
        Val {
            types: types.unwrap_or(Types::of(kind)),
            ..Val::made(Term::choose(cases, None), kind).listed(list)
        }
    }
}

impl Lowering<'_> {
    /// The one field that the condition of an `mvfilter` reads.
    // unproved(pending #5244)
    pub(super) fn only_field(&self, of: &Expr, table: &Table) -> Option<(String, Val)> {
        let mut name: Option<String> = None;
        for read in reads(of) {
            let (Read::Name(here) | Read::Field(here)) = read else {
                continue;
            };
            if name.as_ref().is_some_and(|n| *n != here) {
                return None;
            }
            name = Some(here);
        }
        let name = name?;
        let of = self.field(&name, table);
        Some((name, of))
    }
}
