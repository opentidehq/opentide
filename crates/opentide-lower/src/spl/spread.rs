//! `mvexpand`: a row for each value of a field.
//!
//! The rows are numbered in their order first, so that the values of one row stay together and in
//! their order where two rows tie.

use super::Lowering;
use super::expression::is;
use super::headed::{count_of, limit_of};
use super::plain::Stage;
use super::table::{Clock, Column, Running, Table, own, read_column};
use crate::form::{Agg, Aggregate, Constant, Frame, Keys, Op, Term};
use crate::words::{DropKeep, Maps};

/// The column that numbers the rows before an `mvexpand`.
const ROW: &str = "$row";
/// The column that has the place of a value in its field.
const PLACE: &str = "$index";

/// `mvexpand`: a row for each value of a field, the first ones where `limit=` says how many. A
/// row without the field stays, with no value or an empty text.
// unproved(pending #5244): that these nodes give the rows of `mvexpand_command` is not proved yet.
pub(super) fn spread(
    me: &Lowering<'_>,
    of: &Stage,
    name: &str,
    table: Table,
) -> Result<Table, Table> {
    let most = match limit_of(of) {
        None => return Err(table),
        Some(None) => 0,
        Some(Some(written)) => match count_of(written) {
            None => return Err(table),
            Some(most) => most,
        },
    };
    if name == "_time" && matches!(table.clock, Clock::Own) || table.is_arrival(name) {
        // The event's own time is one value.
        return Ok(table.with(|plan| plan.map(Vec::new())));
    }
    let field = own(name);
    let known = table.columns.contains_key(name) && table.knows(name);
    let mut table = table;
    if table.columns.contains_key(name) {
        let was = table.column(name);
        table.columns.insert(name, Column { list: false, ..was });
    }
    let mut table = counted(me, table);
    let mut plan = table.plan.expand_numbered(
        vec![(field.clone(), field.clone())],
        PLACE,
        DropKeep::Keep,
        DropKeep::Drop,
        Maps::One,
    );
    if most > 0 {
        let within = is(
            read_column(PLACE),
            Op::Lt,
            Term::constant(Constant::Int(i64::from(most))),
        );
        plan = plan.filter(within);
    }
    // Measured: an empty text where other rows have the field, as rows known to have it do.
    let empty = if known {
        Term::text("")
    } else {
        Term::open(
            &me.session.profile().unknown("mvexpand"),
            Term::constant(Constant::Missing),
            Term::text(""),
        )
    };
    let value = Term::call("coalesce", vec![read_column(&field), empty]);
    table.plan = plan.map(vec![(field, value)]);
    Ok(table)
}

/// The rows numbered in their order, and in the order of the values that will stand in
/// [`PLACE`]. Rows in no known order stay as they are.
// unproved(pending #5244): as `spread`.
fn counted(me: &Lowering<'_>, table: Table) -> Table {
    if !matches!(table.order, Running::By(_)) {
        return table;
    }
    let order = table.running(me.session.profile());
    let number = vec![Aggregate::new(ROW, Agg::RowNumber)];
    Table {
        plan: table.plan.window(Keys::None, order, Frame::All, number),
        order: Running::By(vec![(read_column(ROW), false), (read_column(PLACE), false)]),
        ..table
    }
}
