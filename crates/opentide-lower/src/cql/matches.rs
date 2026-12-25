//! `matchAsArray()`: `match()` that adds the rows it finds to the event, as an
//! array of objects, where `match()` gives an event for each.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;

use crate::form::{Agg, Aggregate, Frame, Keys, Limit, Op, Order, Plan, Predicate, Term};
use crate::words::OnEmpty;

use super::args::Call;
use super::array::flat;
use super::{Flow, Lowerer};

/// The most rows `nrows` may ask for.
const ROWS: u32 = 10;

impl Lowerer<'_> {
    /// `matchAsArray()`, or `!matchAsArray()`.
    pub(super) fn match_array(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) {
        // A negated one adds nothing: it is the `!match()` of the same words.
        if negated.is_some() {
            let same = Call {
                name: call.name.clone(),
                function: call.function,
                at: call.at,
                args: call
                    .args
                    .iter()
                    .filter(|(name, _)| name != "asArray")
                    .cloned()
                    .collect(),
                stray: call.stray,
                negated: true,
            };
            return self.match_table(&same, flow, at, negated);
        }
        if !self.matched_array(call, flow, at) {
            self.box_call(call, flow, at);
        }
    }

    fn matched_array(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let known = [
            "asArray",
            "column",
            "field",
            "file",
            "ignoreCase",
            "include",
            "nrows",
            "strict",
        ];
        if !call.only(&known) {
            return false;
        }
        // The default the page gives for `asArray`, `_now`, is no array's name.
        let array = call
            .literal(self.query, "asArray")
            .and_then(|a| flat(&a).or_else(|| flat(&format!("{a}[]"))));
        let rows = call
            .literal(self.query, "nrows")
            .and_then(|n| n.parse::<u32>().ok())
            .filter(|n| (1..=ROWS).contains(n));
        let (
            Some(array),
            Some(rows),
            Some(file),
            Some(fields),
            Some(columns),
            Some(include),
            Some(strict),
            Some(ignore),
        ) = (
            array,
            rows,
            call.literal(self.query, "file"),
            self.listed(call, "field"),
            self.listed(call, "column"),
            self.listed(call, "include"),
            call.flag(self.query, "strict", true),
            call.flag(self.query, "ignoreCase", false),
        )
        else {
            return false;
        };
        let columns = if columns.is_empty() {
            fields.clone()
        } else {
            columns
        };
        let unnamed = [&fields, &columns, &include]
            .into_iter()
            .flatten()
            .chain([&file])
            .any(String::is_empty);
        if unnamed || fields.is_empty() || fields.len() != columns.len() {
            return false;
        }
        // Without `include`, every column but those of the key: each is named
        // in the fields of the array, so all must be known.
        let include = if include.is_empty() {
            match self.all_columns(&file, at) {
                Some((all, true)) => all.into_iter().filter(|c| !columns.contains(c)).collect(),
                _ => return false,
            }
        } else {
            include
        };
        let mut needed = columns.clone();
        needed.extend(include.iter().filter(|c| !columns.contains(c)).cloned());
        let Some(table) = self.table_rows(&file, needed, at) else {
            return false;
        };

        let mut params = Vec::new();
        let mut tests = Vec::new();
        for (i, (field, column)) in fields.iter().zip(&columns).enumerate() {
            let param = format!("key{i}");
            params.push((param.clone(), self.read(field, &flow.cols, at).0));
            tests.push(self.key_test(&param, column, "string", ignore, at));
        }
        let test = match tests.len() {
            1 => tests.remove(0),
            _ => self.at(Predicate::all(tests), at),
        };
        let Some((inner, made)) = self.numbered_rows(table, test, &array, rows, &include, at)
        else {
            return false;
        };
        self.node(flow, at, |plan| plan.apply(params, inner, !strict));
        for name in &made {
            flow.cols.set(name, false);
        }
        true
    }

    /// The rows of a table that pass, at most so many, as one row that has
    /// each column of each in a field of the array. With it, those fields.
    fn numbered_rows(
        &mut self,
        table: Plan,
        test: Predicate,
        array: &str,
        rows: u32,
        include: &[String],
        at: ByteSpan,
    ) -> Option<(Plan, Vec<String>)> {
        let mut found = Flow::new(table);
        self.node(&mut found, at, |plan| plan.filter(test));
        // The rows of a reference table have no place, so which are the latest
        // of too many is the engine's pick, and so is their order.
        let most = Limit::stated(rows);
        self.node(&mut found, at, |plan| {
            plan.keep(most, Keys::None, Order::default())
        });
        let place = self.name("place");
        let numbered = self.at(Aggregate::new(&place, Agg::RowNumber), at);
        self.node(&mut found, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![numbered])
        });
        let mut aggs = Vec::new();
        let mut made = Vec::new();
        for index in 0..rows {
            for column in include {
                let name = format!("{array}[{index}].{column}");
                let held = self.at(Term::field(&place, None), at);
                let this = self.whole(i64::from(index) + 1, at);
                let this = self.holds(held, Op::Eq(None), this, at);
                let value = self.at(Term::field(column, None), at);
                let value = Aggregate::new(&name, Agg::Any(value)).only(this);
                aggs.push(self.at(value, at));
                made.push(name);
            }
        }
        if aggs.is_empty() {
            return None;
        }
        self.node(&mut found, at, |plan| {
            plan.group(Keys::None, aggs, OnEmpty::None)
        });
        Some((found.plan, made))
    }
}
