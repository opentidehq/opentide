//! `count`, `take`, `limit` and `sample`: the walk that is proved (#5243). What the proof is
//! said of is in `kql::counted` and `kql::cut`.
//!
//! Verus: pending #5243

use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument as BoxArgument, Boxed, Constant, Keys, Limit, Plan, Term, Why,
};
use crate::kql::Kql;
use crate::kql::convert::whole_of;
#[cfg(verus_keep_ghost)]
use crate::kql::counted::is_counted;
#[cfg(verus_keep_ghost)]
use crate::kql::cut::{is_cut, keeps_so_many, written_count};
use crate::kql::scalar::Row;
use crate::kql::tree::{Expr, Of, Says, Stands};
use crate::kql::types::{Table, Type};
use crate::words::{BoxRows, OnEmpty};

/// The number that the query writes for a stage, or that a `let` does, where 32 bits hold it.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> written_count(*of) == Some(n as int),
        r is None ==> !keeps_so_many(Some(*of)),
    decreases *of,
)]
pub(super) fn count_written(of: &Expr) -> Option<u32> {
    match &of.says {
        Says::Literal(literal) => match &literal.value {
            Some((Constant::Int(n), _)) => u32::try_from(*n).ok(),
            _ => None,
        },
        Says::Name(name) => match &name.stands {
            Stands::Let(one) => match &one.of {
                Of::Value(value) => count_written(value),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// `count`: one row, of how many rows there are.
#[verus_spec(r =>
    ensures
        table.copies.keeps_none() && table.order@.len() == 0 ==> is_counted(table, r, name@),
)]
pub(super) fn counted(table: Table, name: &str) -> Table {
    let table = Kql::unordered(table);
    let aggs = vec![Aggregate::new(name, Agg::Rows)];
    proof_decl! { let ghost (from, of) = (table.plan, aggs@); }
    let plan = table.plan.group(Keys::None, aggs, OnEmpty::Row);
    let columns = vec![(name.to_owned(), Type::Long)];
    proof! {
        assert(crate::made::each(of)->List_0 =~= seq![crate::made::nodes::aggregate_json(name@, Agg::Rows)]);
        assert(crate::made::each_pair(Seq::empty())->List_0 =~= Seq::empty());
        assert(crate::kql::frame::known(columns@) =~= seq![(name@, Type::Long)]);
        let head = seq![
            ("input"@, from.formal()),
            ("keys"@, crate::made::each_pair(Seq::<(String, Term)>::empty())),
        ];
        let (each, on) = (("aggs"@, crate::made::each(of)), ("on_empty"@, OnEmpty::Row.formal()));
        let none = Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty();
        assert(head + none + seq![each] + seq![on] =~= seq![head[0], head[1], each, on]);
    }
    Table::new(plan, columns, false)
}

/// The first rows of a table, in the order it has.
#[verus_spec(r =>
    ensures
        is_cut(table, r, n),
)]
pub(in crate::kql) fn first_of(table: Table, n: u32) -> Table {
    let order = table.order();
    proof_decl! { let ghost (from, by) = (table.plan, order); }
    let plan = table.plan.keep(Limit::stated(n), Keys::None, order);
    proof! {
        assert(crate::made::each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
        assert(crate::kql::cut::orders_by(table.order@, by));
        let head = seq![
            ("input"@, from.formal()),
            ("n"@, n.formal()),
            ("per"@, crate::made::each(Seq::<Term>::empty())),
        ];
        let last = ("order"@, by.formal());
        let none = Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty();
        assert(head + none + seq![last] =~= seq![head[0], head[1], head[2], last]);
    }
    Table { plan, ..table }
}

#[verus_verify]
impl Kql<'_> {
    /// `take`, `limit` and `sample`.
    #[verus_spec(r =>
        ensures
            (n matches Some(e) && keeps_so_many(Some(*e))) && table.copies.keeps_none() && table.order@.len() == 0
                ==> *final(self) == *old(self) && is_cut(table, r, written_count(*n->0)->0 as u32),
            (n matches Some(e) && keeps_so_many(Some(*e))) && word@ != "sample"@
                ==> *final(self) == *old(self) && is_cut(table, r, written_count(*n->0)->0 as u32),
    )]
    pub(super) fn taken(
        &mut self,
        table: Table,
        n: Option<&Expr>,
        word: &str,
        at: ByteSpan,
    ) -> Table {
        // Which rows a sample takes, no order says.
        let table = if word == "sample" {
            Self::unordered(table)
        } else {
            table
        };
        self.first(table, n, word, at)
    }

    /// The first rows, in the order there is.
    #[verus_spec(r =>
        ensures
            (n matches Some(e) && keeps_so_many(Some(*e)))
                ==> *final(self) == *old(self) && is_cut(table, r, written_count(*n->0)->0 as u32),
    )]
    pub(super) fn first(
        &mut self,
        table: Table,
        n: Option<&Expr>,
        name: &str,
        at: ByteSpan,
    ) -> Table {
        let written = match n {
            Some(n) => count_written(n),
            None => None,
        };
        match written {
            Some(n) => first_of(table, n),
            None => self.first_counted(table, n, name, at),
        }
    }

    /// The same of a count that is computed, and a box of one that no number is known of.
    // unproved(pending #5243): a count that the query does not write as a number
    #[verus_verify(external_body)]
    fn first_counted(&mut self, table: Table, n: Option<&Expr>, name: &str, at: ByteSpan) -> Table {
        let count = n.map(|n| self.term(n, &mut Row::nothing()).0);
        let n = count
            .as_ref()
            .and_then(whole_of)
            .and_then(|n| u32::try_from(n).ok());
        let Some(n) = n else {
            let text = Term::text(self.text(at));
            let args = [text]
                .into_iter()
                .chain(count)
                .map(BoxArgument::Of)
                .collect();
            let of = Boxed::new(name, Why::Unsupported, args);
            let table = Self::unordered(table);
            let plan = Plan::boxed(of, vec![table.plan], BoxRows::Some);
            return Table::new(plan, table.columns, true);
        };
        first_of(table, n)
    }
}
