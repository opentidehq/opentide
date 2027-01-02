//! The stages that keep, add, take away or put in order the columns and rows of one table: `where`,
//! `extend`, `project*`, `take`, `top`, `sort`, `distinct`, `as`, `invoke`, `search`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::alone::note;
use super::grouped::percent_title;
use super::union::{apart, fresh};
use super::{Item, SEARCHED, TABLE, reads};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Aggregate, Argument as BoxArgument, Boxed, Constant, Frame, Keys, Plan, Predicate, Term, Why,
};
use crate::kql::convert::shown;
use crate::kql::convert::{custom, text_of};
use crate::kql::copies::Gets;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{goes_on, reads_alike};
#[cfg(verus_keep_ghost)]
use crate::kql::keyed_stage::{is_box_over, lemma_box_over};
#[cfg(verus_keep_ghost)]
use crate::kql::runs::{By, at};
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{lemma_filtered, walks_where};
#[cfg(verus_keep_ghost)]
use crate::kql::topped::{has_no_order, names_order};
use crate::kql::tree::{
    Argument, Call, Called, Column, Expr, Gives, Name, Ranks, Says, Sort, Stands,
};
use crate::kql::types::{Columns, Table, Type, order_of};
use crate::kql::{Held, Kql, tree};
#[cfg(verus_keep_ghost)]
use crate::made::{each, nodes::is_node};
use crate::words::{BoxRows, Dir, MissingKey, OnEmpty, Place};
use opentide_core::ByteSpan;

/// The columns `FileProfile` adds, as its page lists them
/// (<https://learn.microsoft.com/defender-xdr/advanced-hunting-fileprofile-function>).
pub(super) const PROFILE: &[(&str, Type)] = &[
    ("SHA1", Type::Str),
    ("SHA256", Type::Str),
    ("MD5", Type::Str),
    ("FileSize", Type::Long),
    ("GlobalPrevalence", Type::Long),
    ("GlobalFirstSeen", Type::Time),
    ("GlobalLastSeen", Type::Time),
    ("Signer", Type::Str),
    ("Issuer", Type::Str),
    ("SignerHash", Type::Str),
    ("IsCertificateValid", Type::Bool),
    ("IsRootSignerMicrosoft", Type::Bool),
    ("SignatureState", Type::Str),
    ("IsExecutable", Type::Bool),
    ("ThreatName", Type::Str),
    ("Publisher", Type::Str),
    ("SoftwareName", Type::Str),
    ("ProfileAvailability", Type::Str),
];

/// The same columns once more.
#[verus_spec(r =>
    ensures
        r@ == columns@,
)]
fn copied(columns: &Columns) -> Columns {
    let mut of: Columns = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            of@ == columns@.take(i as int),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let (name, ty) = &columns[i];
        of.push((name.clone(), *ty));
        proof! { assert(of@ =~= columns@.take(i + 1)); }
        i += 1;
    }
    proof! { assert(columns@.take(i as int) =~= columns@); }
    of
}

pub(super) fn list_of(names: &[String]) -> crate::form::Json {
    crate::form::list(names.iter().map(|n| crate::form::text(n)).collect())
}

/// Whether a condition asks something of every column: `* has "a"`. A `*` stands
/// at the left of an operator that compares, and nowhere else.
pub(super) fn reads_all(of: &Expr) -> bool {
    let mut left = vec![of];
    while let Some(of) = left.pop() {
        match &of.says {
            Says::Star => return true,
            Says::All(each) | Says::Any(each) => left.extend(each),
            Says::Compare(_, a, b) => left.extend([&**a, &**b]),
            Says::Not(call) | Says::Call(call) => {
                left.extend(call.args.iter().filter_map(|of| match of {
                    Argument::Of(of) => Some(of),
                    _ => None,
                }));
            }
            _ => {}
        }
    }
    false
}

/// The next name Kusto gives a column without one: the first the table lacks.
pub(super) fn unnamed(row: &Row<'_>, count: &mut usize) -> String {
    loop {
        *count += 1;
        let name = format!("Column{count}");
        if row.find(&name).is_none() {
            return name;
        }
    }
}

/// The items with the names their columns get, each name once.
fn numbered(items: Vec<Item>) -> impl Iterator<Item = (Item, String)> {
    let names: Vec<String> = items.iter().map(|item| item.name.clone()).collect();
    items.into_iter().zip(apart(&names))
}

/// Whether a column's name is of a pattern, whose `*` is any text. As measured, no pattern takes
/// one that begins with `$`, so `project-away *` leaves it (#6120).
// unproved(pending #5243): a stage with a pattern is not covered yet.
pub(in crate::kql) fn like(pattern: &str, name: &str) -> bool {
    if name.starts_with('$') {
        return false;
    }
    let mut parts = pattern.split('*');
    let Some(mut rest) = parts.next().and_then(|first| name.strip_prefix(first)) else {
        return false;
    };
    let mut parts: Vec<&str> = parts.collect();
    let Some(last) = parts.pop() else {
        return rest.is_empty();
    };
    for part in parts {
        match rest.split_once(part) {
            Some((_, after)) => rest = after,
            None => return false,
        }
    }
    rest.ends_with(last)
}

/// What `project-reorder` sorts the name of a column by, as Kusto was seen to: signs before
/// digits before letters, upper and lower case alike. With `numbers`, a run of digits is a
/// number, the shorter first of two that are the same, and it ends the text before it.
// unproved(pending #5243): what a pattern of `project-reorder` gives
fn rank_of(name: &str, numbers: bool) -> Vec<(u8, u128, usize, String)> {
    let name = name.to_lowercase();
    if !numbers {
        let of = |c: char| {
            let kind = match c {
                _ if c.is_alphabetic() => 2,
                _ if c.is_ascii_digit() => 1,
                _ => 0,
            };
            (kind, 0, 0, c.to_string())
        };
        return name.chars().map(of).collect();
    }
    let is_digit = |c: char| c.is_ascii_digit();
    let mut parts = Vec::new();
    let mut rest = name.as_str();
    while let Some(first) = rest.chars().next() {
        let digits = is_digit(first);
        let end = rest.find(|c| is_digit(c) != digits).unwrap_or(rest.len());
        let (run, after) = rest.split_at(end);
        parts.push(if digits {
            (
                0,
                run.parse().unwrap_or(u128::MAX),
                run.len(),
                String::new(),
            )
        } else {
            (1, 0, 0, run.to_owned())
        });
        rest = after;
    }
    parts
}

/// The columns that a walk asked of the rows before and after its own.
type Windows = Vec<(String, Aggregate, bool)>;

/// The names of the columns, and what sets them: of all the rows, and of those up to each.
// unproved(pending #5243): no expression that is covered reads another row
#[verus_verify(external_body)]
fn by_frame(windows: Windows) -> (Vec<String>, Vec<Aggregate>, Vec<Aggregate>) {
    let mut gone = Vec::new();
    let (mut whole, mut running) = (Vec::new(), Vec::new());
    for (name, agg, runs) in windows {
        gone.push(name);
        if runs {
            running.push(agg);
        } else {
            whole.push(agg);
        }
    }
    (gone, whole, running)
}

#[verus_verify]
impl Kql<'_> {
    /// `where`: the rows that its condition is true of.
    #[verus_spec(r =>
        ensures
            of matches Some(e) ==> walks_where(*old(self), table, *final(self), r, *e),
            // So it is of rows that have their places ([`super::super::runs`]).
            of matches Some(e) ==> forall|none: By| none@.len() == 0 ==> walks_where(
                *old(self), #[trigger] at(table, none, true), *final(self), at(r, none, true), *e,
            ),
            of is None ==> r == table && *final(self) == *old(self),
            r.order == table.order,
        decreases of,
    )]
    pub(super) fn filtered(&mut self, table: Table, of: Option<&Expr>) -> Table {
        let Some(of) = of else { return table };
        proof_decl! { let ghost was = table; }
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        proof_decl! { let ghost row0 = row; }
        let test = self.test(of, &mut row);
        proof_decl! { let ghost row1 = row; }
        #[expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus has no specification of `Option::unwrap_or_default`"
        )]
        let windows = match row.windows {
            Some(windows) => windows,
            None => Vec::new(),
        };
        let (table, gone) = Self::widened(table, windows);
        proof_decl! { let ghost widened = table; }
        let plan = table.plan.filter(test);
        proof_decl! { let ghost made = plan; }
        let r = Self::dropped(Table { plan, ..table }, gone);
        proof! {
            lemma_filtered(*old(self), was, row0, *self, row1, *of, test, made, r);
            assert forall|none: By| none@.len() == 0 implies walks_where(
                *old(self), #[trigger] at(was, none, true), *self, at(r, none, true), *of,
            ) by {
                lemma_filtered(
                    *old(self), at(was, none, true), row0, *self, row1, *of, test, made,
                    at(r, none, true),
                );
            }
        }
        r
    }

    /// A table with the columns that something asked of the rows before and after, and
    /// their names.
    #[verus_spec(r =>
        ensures
            windows@.len() == 0 ==> r.0 == table && r.1@.len() == 0,
            r.0 == (Table { plan: r.0.plan, ..table }),
    )]
    pub(super) fn widened(table: Table, windows: Windows) -> (Table, Vec<String>) {
        if windows.is_empty() {
            return (table, Vec::new());
        }
        Self::with_windows(table, windows)
    }

    /// A table with the columns that something asked of the rows before and after.
    #[verus_spec(r =>
        ensures
            r.0 == (Table { plan: r.0.plan, ..table }),
    )]
    fn with_windows(table: Table, windows: Windows) -> (Table, Vec<String>) {
        let (gone, whole, running) = by_frame(windows);
        let (order, again) = (order_of(&table.order), order_of(&table.order));
        let mut plan = table.plan;
        if !whole.is_empty() {
            plan = plan.window(Keys::None, order, Frame::All, whole);
        }
        if !running.is_empty() {
            plan = plan.window(Keys::None, again, Frame::Rows(None, Some(0)), running);
        }
        (Table { plan, ..table }, gone)
    }

    /// The rows with columns set, and without some that were there for a while: `made` says
    /// what each is a copy of.
    // unproved(pending #5243): no expression that is covered reads another row
    #[verus_verify(external_body)]
    pub(super) fn put_without(
        mut table: Table,
        set: Vec<(String, Term)>,
        made: Vec<(String, Gets)>,
        gone: Vec<String>,
    ) -> Table {
        table.columns.retain(|(name, _)| !gone.contains(name));
        let held = (table.copies).after(made, |name| !gone.iter().any(|one| one == name));
        let gone: Vec<String> = gone.into_iter().filter(|one| !held.contains(one)).collect();
        table.with(|plan| {
            let plan = plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        })
    }

    /// Without the columns something was put in for a while.
    #[verus_spec(r =>
        ensures
            gone@.len() == 0 ==> r == table,
            r == (Table { plan: r.plan, ..table }),
    )]
    pub(super) fn dropped(table: Table, gone: Vec<String>) -> Table {
        if gone.is_empty() {
            return table;
        }
        let plan = table.plan.without(gone);
        Table { plan, ..table }
    }

    /// Without the columns that are in the rows for a copy of them alone: all of
    /// them, or those that have no copy left.
    #[verus_spec(r =>
        ensures
            table.copies.keeps_none() ==> r == table,
    )]
    pub(in crate::kql) fn let_go(mut table: Table, all: bool) -> Table {
        let gone = table.copies.let_go(all);
        Self::dropped(table, gone)
    }

    /// Without the columns that hold the order, and those that the query took away.
    #[verus_spec(r =>
        ensures
            table.copies.keeps_none() && table.order@.len() == 0 ==> r == table,
            table.copies.keeps_none() && table.order@.len() > 0 ==> has_no_order(table, r),
    )]
    pub(in crate::kql) fn unordered(table: Table) -> Table {
        Self::without_order(Self::let_go(table, true))
    }

    /// Without the columns that hold the order.
    #[verus_spec(r =>
        ensures
            table.order@.len() == 0 ==> r == table,
            table.order@.len() > 0 ==> has_no_order(table, r),
    )]
    pub(super) fn without_order(table: Table) -> Table {
        if table.order.is_empty() {
            return table;
        }
        let mut gone: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= table.order@.len(),
                names_order(gone@, table.order@.take(i as int)),
            decreases table.order@.len() - i,
        ))]
        while i < table.order.len() {
            proof_decl! { let ghost before = gone@; }
            gone.push(table.order[i].0.clone());
            proof! {
                let (less, more) = (table.order@.take(i as int), table.order@.take(i + 1));
                assert forall|j: int| 0 <= j < gone@.len() implies (#[trigger] gone@[j])@ == more[j].0@ by {
                    if j < i {
                        assert(gone@[j] == before[j]);
                        assert(less[j] == more[j]);
                    }
                }
            }
            i += 1;
        }
        proof! { assert(table.order@.take(i as int) =~= table.order@); }
        let plan = table.plan.without(gone);
        Table {
            plan,
            order: Vec::new(),
            ..table
        }
    }
}

#[verus_verify]
impl Kql<'_> {
    /// `as X`: the rows so far, which the stages after it read as `X`. It has a
    /// number where something may read it.
    #[verus_spec(r =>
        ensures
            number is None ==> r == table && goes_on(*old(self), *final(self)),
    )]
    pub(super) fn named_as(
        &mut self,
        at: ByteSpan,
        name: &str,
        number: Option<usize>,
        table: Table,
    ) -> Table {
        self.s.leave_out(at, "it names the rows and changes none");
        match number {
            Some(number) => self.held_as(name, number, table),
            None => table,
        }
    }

    /// The rows so far under a name that a later part of the query reads.
    // unproved(pending #5243): a name that is read
    #[verus_verify(external_body)]
    fn held_as(&mut self, name: &str, number: usize, table: Table) -> Table {
        let plan_name = format!("as::{name}::{}", self.number());
        let plan = self.s.plan(&plan_name, table.plan, true);
        let rows = Self::let_go(
            Table {
                plan: plan.again(),
                columns: table.columns.clone(),
                open: table.open,
                order: table.order.clone(),
                split: Vec::new(),
                copies: table.copies.clone(),
            },
            true,
        );
        self.give(
            number,
            Held::Rows(rows.plan, rows.columns, rows.open, rows.order, rows.copies),
        );
        self.bound.insert(name.to_owned());
        Table { plan, ..table }
    }
}

impl Kql<'_> {
    /// The columns items give, each value reading the row before all of them.
    pub(super) fn items<'i>(
        &mut self,
        of: impl IntoIterator<Item = &'i tree::Item>,
        row: &mut Row<'_>,
    ) -> Vec<Item> {
        self.items_from(of, row, &mut 0)
    }

    /// The same, where `count` columns without a name come before them.
    pub(super) fn items_from<'i>(
        &mut self,
        of: impl IntoIterator<Item = &'i tree::Item>,
        row: &mut Row<'_>,
        count: &mut usize,
    ) -> Vec<Item> {
        let mut out: Vec<Item> = Vec::new();
        for item in of {
            match &item.gives {
                Gives::Named(name, value) => {
                    out.push(self.assignment(name, value.as_ref(), row));
                }
                Gives::Unnamed(of) => {
                    let name = self.title(of, row);
                    let name = name.unwrap_or_else(|| unnamed(row, count));
                    let (term, ty) = self.stored(of, row, false);
                    // `tostring(a)` of a string is the column itself.
                    let plain = reads(&term, &name)
                        && (matches!(of.says, Says::Name(_)) || row.find(&name) == Some(ty));
                    out.push(Item {
                        name,
                        term,
                        ty,
                        plain,
                    });
                }
                Gives::Several(..) => {
                    let name = unnamed(row, count);
                    let made = self.whole_item(item.at, &name);
                    out.push(made);
                }
            }
        }
        out
    }

    pub(super) fn assignment(
        &mut self,
        name: &str,
        value: Option<&Expr>,
        row: &mut Row<'_>,
    ) -> Item {
        let (term, ty) = match value {
            Some(value) => self.stored(value, row, false),
            None => (Term::constant(Constant::Missing), Type::Unknown),
        };
        // `d=d` is the column itself, and `d=todouble(d)` one of another type.
        let plain = reads(&term, name) && row.find(name) == Some(ty);
        Item {
            name: name.to_owned(),
            term,
            ty,
            plain,
        }
    }

    /// An item nobody lowers, as a box.
    pub(super) fn whole_item(&mut self, at: ByteSpan, name: &str) -> Item {
        let mut whole = self.whole_text(at);
        whole.push(BoxArgument::Row);
        let boxed = Boxed::new("(a, b) =", Why::Unsupported, whole);
        let term = Term::boxed(boxed).at(self.s.place(at), self.s.via());
        Item {
            name: name.to_owned(),
            term,
            ty: Type::Unknown,
            plain: false,
        }
    }

    /// The name Kusto gives an expression that has none: a column's own,
    /// `d_a` for `d.a`, a call's as the catalogue says. `None` for `ColumnN`.
    pub(in crate::kql) fn title(&self, of: &Expr, row: &Row<'_>) -> Option<String> {
        match &of.says {
            Says::Name(name) => Some(name.text.clone()),
            Says::Side(left, member) => {
                let side = if *left { "$left" } else { "$right" };
                Some(format!("{side}_{member}"))
            }
            Says::Member(object, member) => {
                let object = self.title(object, row)?;
                Some(format!("{object}_{member}"))
            }
            Says::Index(object, key) => {
                let object = self.title(object, row)?;
                let key = &key.literal()?.key;
                Some(format!("{object}_{key}"))
            }
            Says::Call(call) | Says::Not(call) => self.call_title(call, row),
            _ => None,
        }
    }

    /// The same of a call.
    // unproved(pending #5243)
    fn call_title(&self, of: &Call, row: &Row<'_>) -> Option<String> {
        use opentide_kql::ColumnName;
        let name = of.name.as_str();
        let first = match of.args.first() {
            Some(Argument::Of(first) | Argument::Named(_, Some(first), _)) => Some(first),
            _ => None,
        };
        let argument = || match of.args.first() {
            // `sum(y=c)` is `sum_y`.
            Some(Argument::Named(said, Some(_), _)) => Some(said.clone()),
            _ => first.and_then(|a| self.title(a, row)),
        };
        if row.aggregates.is_some() && self.s.profile.row("aggregate", name).is_some() {
            let first = argument();
            if name == "percentile" {
                let Some(Argument::Of(at)) = of.args.get(1) else {
                    return None;
                };
                let at = percent_title(at, 1);
                return Some(format!(
                    "percentile_{}_{at}",
                    shown(&first.unwrap_or_default())
                ));
            }
            return crate::kql::aggregate::aggregate_title(name, first);
        }
        let known = self.catalog.function(name)?;
        let alone = of.args.len() <= 1;
        let prefix = known.column_prefix.as_deref().unwrap_or(name);
        match known.column? {
            ColumnName::Argument => argument(),
            ColumnName::OnlyArgument if alone => argument(),
            ColumnName::OnlyArgument => None,
            ColumnName::NameAndArgument | ColumnName::PrefixAndArgument => Some(format!(
                "{prefix}_{}",
                shown(&argument().unwrap_or_default())
            )),
            ColumnName::Prefix => Some(stored(prefix)),
            ColumnName::ArgumentValue => first?.literal().map(|of| stored(&of.strings)),
        }
    }

    /// A row with only what items give.
    pub(super) fn projected(table: Table, items: Vec<Item>) -> Table {
        let mut keep: Vec<String> = table.order.iter().map(|(n, ..)| n.clone()).collect();
        let mut set = Vec::new();
        let mut columns: Columns = Vec::new();
        for (item, name) in numbered(items) {
            columns.push((name.clone(), item.ty));
            // Set to itself, a column would lose a list of one.
            if name == item.name && reads(&item.term, &name) {
                keep.push(name);
            } else {
                set.push((name, item.term));
            }
        }
        let (order, mut copies) = (table.order, table.copies);
        let made = copies.made(&set);
        let held = copies.after(made, |name| keep.iter().any(|k| k == name));
        keep.extend(held);
        let mut out = Table::new(table.plan.project(set, keep), columns, false);
        (out.order, out.copies) = (order, copies);
        out
    }

    /// Something made while reading a table's rows; what it asked of the rows
    /// before and after is in new columns, which the caller drops.
    pub(super) fn over<R>(
        &mut self,
        table: Table,
        make: impl FnOnce(&mut Self, &mut Row<'_>) -> R,
    ) -> (Table, R, Vec<String>) {
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        let result = make(self, &mut row);
        let windows = row.windows.take().unwrap_or_default();
        let (table, gone) = Self::widened(table, windows);
        (table, result, gone)
    }

    /// A stage of which only its name is known: a box over the rows before.
    #[verus_spec(r =>
        ensures
            final(self).work >= old(self).work,
            final(self).s == old(self).s,
            reads_alike(*old(self), *final(self)),
            r.open,
            r.order@.len() == 0,
            r.split@.len() == 0,
            r.copies.keeps_none(),
            table.copies.keeps_none() && table.order@.len() == 0 && !(rows is Any) ==> {
                &&& r.columns@ == table.columns@
                &&& is_box_over(r.plan.formal(), name@, table.plan, rows)
            },
    )]
    pub(super) fn unlowered(
        &mut self,
        name: &str,
        at: ByteSpan,
        table: Table,
        rows: BoxRows,
    ) -> Table {
        let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
        proof_decl! { let ghost said = of; }
        let columns = match rows {
            BoxRows::Each | BoxRows::Some => copied(&table.columns),
            BoxRows::Any => Vec::new(),
        };
        let table = Self::unordered(table);
        let at = self.s.place(at);
        proof_decl! { let ghost input = table.plan; }
        let inputs = vec![table.plan];
        proof! { assert(inputs@ =~= seq![input]); }
        let bare = Plan::boxed(of, inputs, rows);
        proof_decl! { let ghost node = bare.formal(); }
        proof! {
            assert(is_node(
                node,
                "box"@,
                said.says().insert(1, ("inputs"@, each(seq![input]))).push(("rows"@, rows.formal())),
            ));
        }
        let plan = bare.at(at, self.s.via());
        proof! { lemma_box_over(said, node, plan.formal(), input, rows); }
        Table::new(plan, columns, true)
    }

    /// `project-reorder`: the columns of each name and pattern in turn, then the others. A
    /// column that a name is of is of no pattern, and the first pattern has a column.
    // unproved(pending #5243): what a pattern of `project-reorder` gives
    pub(super) fn ranked(mut table: Table, of: &[Column], ranks: &[Option<Ranks>]) -> Table {
        let mut rest = std::mem::take(&mut table.columns);
        for one in of {
            if let Column::Named(name) = one
                && table.open
                && !rest.iter().any(|(n, _)| n == name)
            {
                rest.push((name.clone(), Type::Unknown));
            }
        }
        let is_named = |name: &str| {
            of.iter()
                .any(|one| matches!(one, Column::Named(n) if n == name))
        };
        for (one, ranks) in of.iter().zip(ranks) {
            let (mut come, stay): (Columns, Columns) =
                rest.into_iter().partition(|(n, _)| match one {
                    Column::Named(name) => n == name,
                    Column::Like(pattern) => like(pattern, n) && !is_named(n),
                });
            if let Some(ranks) = ranks {
                come.sort_by_cached_key(|(n, _)| rank_of(n, ranks.numbers));
                if ranks.down {
                    come.reverse();
                }
            }
            table.columns.extend(come);
            rest = stay;
        }
        table.columns.extend(rest);
        table
    }

    /// `project-rename`: each new name with the old.
    pub(super) fn renamed(
        &mut self,
        table: Table,
        pairs: &[(String, String)],
        at: ByteSpan,
    ) -> Table {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut drop: Vec<String> = Vec::new();
        for (new, old) in pairs {
            // Kusto refuses a name, or a column, that is given twice.
            if set.iter().any(|(n, _)| n == new) || drop.contains(old) {
                return self.unlowered("project-rename", at, table, BoxRows::Each);
            }
            set.push((new.clone(), Term::field(old, None)));
            drop.push(old.clone());
        }
        // It refuses the name of a column that stays too, but takes that
        // of one renamed beside it: `a=b, b=a`. A column that is here
        // only because the query names it may not be in the table.
        let guessed =
            |name: &str| table.open && name.contains('_') && custom(name) != Type::Unknown;
        let taken = set
            .iter()
            .any(|(new, _)| !drop.contains(new) && !guessed(new) && table.find(new).is_some());
        if taken {
            return self.unlowered("project-rename", at, table, BoxRows::Each);
        }
        let new_of = |old: &str| {
            let at = drop.iter().position(|n| n == old)?;
            set.get(at).map(|(new, _)| new.clone())
        };
        let mut columns: Columns = Vec::new();
        for (name, ty) in &table.columns {
            match new_of(name) {
                Some(new) => columns.push((new, *ty)),
                // One that was guessed, and that this stage makes.
                None if set.iter().any(|(new, _)| new == name) => {}
                None => columns.push((name.clone(), *ty)),
            }
        }
        let unknown = drop.iter().filter(|old| table.find(old).is_none());
        columns.extend(
            unknown
                .filter_map(|old| new_of(old))
                .map(|n| (n, Type::Unknown)),
        );
        drop.retain(|old| !set.iter().any(|(new, _)| new == old));
        let mut table = table;
        let made = table.copies.renamed(&set, &table.columns);
        let held = (table.copies).after(made, |name| !drop.iter().any(|old| old == name));
        drop.retain(|old| !held.contains(old));
        let mut table = table.with(|plan| plan.map(set).with("drop", list_of(&drop)));
        table.columns = columns;
        table
    }

    /// `distinct`, with whether it has a `*`.
    pub(super) fn distinct(
        &mut self,
        table: Table,
        all: bool,
        of: &[tree::Item],
        at: ByteSpan,
    ) -> Table {
        let mut table = Self::unordered(table);
        if all {
            // `distinct *, a`: what the other items name, the star has already, or they
            // make a column of their own.
            if table.open || !of.is_empty() {
                return self.unlowered("distinct", at, table, BoxRows::Some);
            }
            let keys = table
                .columns
                .iter()
                .map(|(n, _)| (n.clone(), Term::field(n, None)))
                .collect();
            return table.with(|plan| {
                plan.group(Keys::by(keys, MissingKey::Same), Vec::new(), OnEmpty::None)
            });
        }
        let items = self.items(of, &mut Row::of(&table));
        let mut columns: Columns = Vec::new();
        let mut keys = Vec::new();
        for (item, name) in numbered(items) {
            columns.push((name.clone(), item.ty));
            keys.push((name, item.term));
        }
        table.plan = table
            .plan
            .group(Keys::by(keys, MissingKey::Same), Vec::new(), OnEmpty::None);
        Table::new(table.plan, columns, false)
    }

    /// `sample-distinct n of column`.
    pub(super) fn sample_distinct(
        &mut self,
        table: Table,
        count: Option<&Expr>,
        column: Option<&Expr>,
        at: ByteSpan,
    ) -> Table {
        let table = Self::unordered(table);
        let Some(column) = column else {
            return self.unlowered("sample-distinct", at, table, BoxRows::Any);
        };
        let mut row = Row::of(&table);
        let name = self
            .title(column, &row)
            .unwrap_or_else(|| "Column1".to_owned());
        let (term, ty) = self.term(column, &mut row);
        let keys = Keys::by(vec![(name.clone(), term)], MissingKey::Same);
        let plan = table.plan.group(keys, Vec::new(), OnEmpty::None);
        let table = Table::new(plan, vec![(name, ty)], false);
        self.first(table, count, "sample-distinct", at)
    }

    /// `extend` with an item that names no column, or may be the column itself.
    pub(super) fn extended(&mut self, table: Table, of: &[tree::Item]) -> Table {
        let (table, items, gone) = self.over(table, |kql, row| kql.items(of, row));
        Self::given(table, items, gone)
    }

    /// The rows with what items give, and without some columns.
    pub(super) fn given(mut table: Table, items: Vec<Item>, gone: Vec<String>) -> Table {
        let mut columns: Columns = Vec::new();
        let mut set: Vec<(String, Term)> = Vec::new();
        for item in items {
            // Set to itself, a column would lose a list of one.
            if reads(&item.term, &item.name) {
                table.typed(&item.name, item.ty);
                continue;
            }
            let name = fresh(&item.name, |n| set.iter().any(|(c, _)| c == n));
            columns.push((name.clone(), item.ty));
            set.push((name, item.term));
        }
        Self::put(table, set, columns, gone)
    }

    /// `project-away` and `project-keep`, whose names may be patterns.
    pub(super) fn fewer(
        &mut self,
        mut table: Table,
        of: &[Column],
        keeps: bool,
        at: ByteSpan,
    ) -> Table {
        let mut names: Vec<&String> = Vec::new();
        let mut patterns: Vec<&String> = Vec::new();
        for one in of {
            match one {
                Column::Named(name) => names.push(name),
                Column::Like(pattern) => patterns.push(pattern),
            }
        }
        let listed =
            |name: &str| names.iter().any(|n| *n == name) || patterns.iter().any(|p| like(p, name));
        let columns: Columns = table
            .columns
            .iter()
            .filter(|(n, _)| listed(n) == keeps)
            .cloned()
            .collect();
        if table.open && !patterns.is_empty() {
            let name = if keeps {
                "project-keep"
            } else {
                "project-away"
            };
            let mut table = self.unlowered(name, at, table, BoxRows::Each);
            table.columns = columns;
            return table;
        }
        let mut list: Vec<String> = if keeps {
            let order = table.order.iter().map(|(n, ..)| n.clone());
            let unknown = names.iter().filter(|n| table.find(n).is_none());
            let unknown = unknown.map(|n| (*n).clone());
            columns
                .iter()
                .map(|(n, _)| n.clone())
                .chain(unknown)
                .chain(order)
                .collect()
        } else {
            let known = table
                .columns
                .iter()
                .map(|(n, _)| n)
                .filter(|n| listed(n))
                .cloned();
            let unknown = names.iter().filter(|n| table.find(n).is_none());
            known.chain(unknown.map(|n| (*n).clone())).collect()
        };
        table.columns = columns;
        let held = (table.copies).after(Vec::new(), |name| {
            list.iter().any(|one| one == name) == keeps
        });
        if keeps {
            list.extend(held);
        } else {
            list.retain(|one| !held.contains(one));
        }
        if keeps {
            table.open = false;
            table.with(|plan| plan.project(Vec::new(), list))
        } else {
            table.with(|plan| plan.without(list))
        }
    }

    /// Rows in an order, whose keys are columns `order::N`.
    pub(super) fn sorted(&mut self, table: Table, items: &[Sort]) -> Table {
        let (mut table, set, gone) = self.over(table, |kql, row| {
            let mut set = Vec::new();
            for item in items {
                let Some(of) = &item.by else { continue };
                let (term, _) = kql.term(of, row);
                let dir = if item.up { Dir::Asc } else { Dir::Desc };
                let first = item.nulls_first.unwrap_or(item.up);
                let place = if first { Place::First } else { Place::Last };
                set.push((format!("order::{}", set.len() + 1), term, dir, place));
            }
            set
        });
        let mut gone = gone;
        gone.extend(
            table
                .order
                .iter()
                .map(|(n, ..)| n.clone())
                .filter(|n| !set.iter().any(|(m, ..)| m == n)),
        );
        table.order = set
            .iter()
            .map(|(n, _, dir, place)| (n.clone(), *dir, *place))
            .collect();
        let set = set.into_iter().map(|(n, term, ..)| (n, term)).collect();
        table.with(|plan| {
            let plan = plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        })
    }

    /// `invoke f(…)`.
    pub(super) fn invoked(&mut self, table: Table, call: &Call, at: ByteSpan) -> Table {
        let name = call.name.as_str();
        if call.stands.function().is_some() {
            let table = Self::let_go(table, true);
            return self.table_function(name, at, call, Some(table));
        }
        let enriches = name == "FileProfile";
        let mut given = Vec::new();
        for arg in &call.args {
            if let Argument::Of(value) = arg {
                let (term, _) = self.term(value, &mut Row::of(&table));
                // Its text names the column whose hashes the function reads.
                let column = (enriches && given.is_empty()).then(|| text_of(&term));
                let read = column.flatten().map(|name| Term::field(name, None));
                given.push(BoxArgument::Of(read.unwrap_or(term)));
            } else {
                given.extend(self.whole_text(arg.at()));
            }
        }
        let known = self.catalog.function(name).is_some() || enriches;
        let why = if known { Why::Closed } else { Why::Unresolved };
        let table = Self::unordered(table);
        // Its page adds columns to the rows, and a row past its limit stays with an
        // empty `ProfileAvailability`. Of the others no page says which rows they keep.
        let rows = if enriches {
            BoxRows::Each
        } else {
            BoxRows::Any
        };
        let plan = Plan::boxed(Boxed::new(name, why, given), vec![table.plan], rows);
        if !enriches {
            return self.never_missing(Table::new(plan, table.columns, true));
        }
        let sets = PROFILE.iter().map(|(n, _)| (*n).to_owned()).collect();
        let mut table = Table::new(plan.sets(sets), table.columns, true);
        for (column, ty) in PROFILE {
            table.set(column, *ty);
        }
        self.never_missing(table)
    }

    /// The tables a `search` or a `find` reads, those it names, or all, each
    /// row with its table's name in [`SEARCHED`]; with `asks`, the rows that it is
    /// true of. Kusto never looks in the column that a `search` adds itself, so it
    /// is none of the table's here.
    // unproved(pending #5243): a search of the row is said of nothing yet.
    pub(super) fn searched_tables(
        &mut self,
        names: &[(String, Name)],
        operator: &str,
        asks: Option<(&Expr, bool)>,
        at: ByteSpan,
    ) -> Table {
        if names.is_empty() {
            let events = self.events("*", "*");
            let test = asks.map(|(of, exact)| self.asked(&events.columns, events.open, of, exact));
            let table = Self::searched_as(events, Term::field("$source", None));
            return match test {
                Some(test) => table.with(|plan| plan.filter(test)),
                None => table,
            };
        }
        let mut columns: Columns = Vec::new();
        let mut plans = Vec::new();
        let mut open = false;
        for (n, (name, table)) in names.iter().enumerate() {
            let own = !matches!(table.stands, Stands::Nothing);
            let of = if name.contains('*') {
                Term::field("$source", None)
            } else if own {
                Term::text(&format!("{operator}_arg{n}"))
            } else {
                Term::text(&table.text)
            };
            let table = if own {
                self.table_named(&table.text, at, &table.stands)
            } else {
                self.events(name, &table.text)
            };
            // As measured, a table that has a `$table` keeps it.
            let is_named = operator == "search" && table.find(TABLE) == Some(Type::Str);
            let of = if is_named {
                Term::field(TABLE, None)
            } else {
                of
            };
            let table = Self::searched_as(Self::unordered(table), of);
            self.takes_looked_up(table.columns.len(), columns.len());
            if self.is_too_much() {
                return Self::nowhere(Plan::values(Vec::new(), Vec::new()));
            }
            for (name, ty) in table.columns {
                if !columns.iter().any(|(n, _)| *n == name) {
                    columns.push((name, ty));
                }
            }
            open |= table.open;
            plans.push(table.plan);
        }
        let test = asks.map(|(of, exact)| self.asked(&columns, open, of, exact));
        let table = match plans.pop() {
            Some(one) if plans.is_empty() => Table::new(one, columns, open),
            last => {
                plans.extend(last);
                self.never_missing(Table::new(Plan::union(plans), columns, open))
            }
        };
        match test {
            Some(test) => table.with(|plan| plan.filter(test)),
            None => table,
        }
    }

    /// The rows with what their table is called, in no column of theirs.
    // unproved(pending #5243): a search of the row is said of nothing yet.
    fn searched_as(table: Table, called: Term) -> Table {
        let mut table = table.with_column(SEARCHED, called, Type::Str);
        table.columns.retain(|(name, _)| name != SEARCHED);
        table
    }

    /// The rows with `$table`, their first column.
    // unproved(pending #5243): a search of the row is said of nothing yet.
    pub(super) fn table_named_first(table: Table, called: Term) -> Table {
        let mut table = table.with_column(TABLE, called, Type::Str);
        table.columns.retain(|(name, _)| name != TABLE);
        table.columns.insert(0, (TABLE.to_owned(), Type::Str));
        table
    }

    /// A `search` that is a stage: the rows it finds, with `$table` where they
    /// have none.
    // unproved(pending #5243): a word alone is proved, in `tabular::alone`.
    pub(super) fn any_search_stage(
        &mut self,
        table: Table,
        of: Option<&Expr>,
        exact: bool,
        called: &Called,
        at: ByteSpan,
    ) -> Table {
        let found = match of {
            Some(of) => self.searched(table, of, exact),
            None => table,
        };
        if found.find(TABLE).is_some() {
            return found;
        }
        let called = note(called).unwrap_or_else(|| {
            let of = Boxed::new(SEARCHED, Why::Unsupported, Vec::new());
            Term::boxed(of).at(self.s.place(at), self.s.via())
        });
        Self::table_named_first(found, called)
    }

    /// What a `search` asks of a row of these columns.
    // unproved(pending #5243): a search of the row is said of nothing yet.
    fn asked(
        &mut self,
        columns: &[(String, Type)],
        open: bool,
        of: &Expr,
        exact: bool,
    ) -> Predicate {
        let mut row = Row::nothing();
        row.columns = columns;
        row.open = open;
        row.search = Some(exact);
        self.test(of, &mut row)
    }

    /// The rows a `search` finds: a text alone is looked for in every column.
    // unproved(pending #5243): a search of the row is said of nothing yet.
    pub(super) fn searched(&mut self, table: Table, of: &Expr, exact: bool) -> Table {
        let test = self.asked(&table.columns, table.open, of, exact);
        table.with(|plan| plan.filter(test))
    }
}
