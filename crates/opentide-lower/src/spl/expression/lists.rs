//! The functions of several values: `split`, `mvindex`, `mvjoin`, `mvfilter`, `mvmap`, `mvfind`
//! and `mvzip`.

use super::{Made, Val, is, matches};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::{Constant, Op, Term};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::plain::Says;
use crate::spl::table::{Kind, Table, element, full, whole};
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    // TEMP(spl): proved by T4d
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> (r matches Some(m) ==> made_said(*old(self), *table, *of, m)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn coded_lists(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let list = |of: Term| Val::made(full(of), Kind::Text).listed(true);
        let made: Made = match (name, args) {
            ("split", [of, by]) => {
                let of = self.value(of, table);
                let by = self.value(by, table);
                if by.literal()?.is_empty() {
                    return None;
                }
                let cut = Term::call("split", vec![of.plain(), by.term]);
                let any = is(of.plain(), Op::Eq(None), Term::text("")).negated();
                Val::made(Term::choose(vec![(any, cut)], None), Kind::Text)
                    .listed(true)
                    .into()
            }
            ("mvindex", [of, at]) => {
                let of = self.value(of, table);
                let at = self.value(at, table).integer()?;
                Val::made(element(of.plain(), at), of.kind_of_one()).into()
            }
            ("mvindex", [of, from, to]) => {
                let of = self.value(of, table);
                let from = self.value(from, table).integer()?;
                let to = self.value(to, table).integer()?;
                list(piece(&of.plain(), from, to)?).into()
            }
            ("mvjoin", [of, by]) => {
                let of = self.value(of, table);
                let by = self.value(by, table);
                Val::made(Term::call("join", vec![of.plain(), by.plain()]), Kind::Str).into()
            }
            ("mvfilter", [test]) => {
                let (name, of) = self.only_field(test, table)?;
                let inner = self.element.replace((name, "it".to_owned()));
                let test = self.test(test, table);
                self.element = inner;
                let of = Term::call("list_filter", vec![of.plain()])
                    .with("as", "it")
                    .with("where", test);
                list(of).into()
            }
            ("mvmap", [field, each]) => {
                // The element is read by the name, with quotes or without.
                let (Says::Name(name) | Says::Field(name)) = &field.says else {
                    return None;
                };
                let of = self.value(field, table);
                if !of.types.only_field() {
                    return None;
                }
                let inner = self.element.replace((name.clone(), "it".to_owned()));
                let each = self.value(each, table);
                self.element = inner;
                let of = Term::call("list_map", vec![of.plain()])
                    .with("as", "it")
                    .with("do", each.plain());
                list(of).into()
            }
            ("mvfind", [of, regex]) => {
                let of = self.value(of, table);
                let regex = self.value(regex, table);
                let hit = Term::bool(matches(Term::element("it"), regex.literal()?));
                let hits = Term::call("list_map", vec![of.plain()])
                    .with("as", "it")
                    .with("do", hit);
                let first = Term::constant(Constant::Bool(true));
                Val {
                    whole: true,
                    ..Val::made(Term::call("index_of", vec![hits, first]), Kind::Num)
                }
                .into()
            }
            ("mvzip", [a, b, rest @ ..]) if rest.len() < 2 => {
                let a = self.value(a, table);
                let b = self.value(b, table);
                let by = match rest {
                    [by] => self.value(by, table).literal()?.to_owned(),
                    _ => ",".to_owned(),
                };
                let pairs = Term::call("list_zip", vec![a.plain(), b.plain()]);
                let one = Term::call("join", vec![Term::element("it"), Term::text(&by)]);
                let of = Term::call("list_map", vec![pairs])
                    .with("as", "it")
                    .with("do", one);
                Val::made(of, Kind::Text).listed(true).into()
            }
            _ => return None,
        };
        Some(made)
    }
}

/// The values from one place of a list to another, both included.
// unproved(pending #5244)
fn piece(of: &Term, from: i64, to: i64) -> Option<Term> {
    let slice = |of: Term, from: Term, many: Option<Term>| {
        let mut args = vec![of, from];
        args.extend(many);
        Term::call("slice", args)
    };
    let many = to.checked_sub(from)?.checked_add(1)?;
    let upto = |to: i64| {
        let size = Term::call("size", vec![of.again()]);
        Term::call("add", vec![size, whole(to + 1)])
    };
    match (from >= 0, to >= 0) {
        (true, true) | (false, false) if many < 1 => None,
        (true, true) => Some(slice(of.again(), whole(from), Some(whole(many)))),
        (_, false) if to == -1 => Some(slice(of.again(), whole(from), None)),
        (true, false) => {
            let head = slice(of.again(), whole(0), Some(upto(to)));
            Some(slice(head, whole(from), None))
        }
        (false, false) => {
            let head = slice(of.again(), whole(0), Some(upto(to)));
            Some(slice(head, whole(-many), None))
        }
        (false, true) => None,
    }
}

impl Val {
    // unproved(pending #5244)
    fn kind_of_one(&self) -> Kind {
        if self.kind == Kind::Num {
            Kind::Num
        } else {
            Kind::Text
        }
    }
}
