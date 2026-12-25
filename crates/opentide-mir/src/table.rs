//! Tables and their rows, and the columns a row is given (specs/mir.md,
//! "Traces, rows and environments").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Naming as FormalNaming;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{fits_name, names_it, staying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, over};

use crate::asked::has_name;
#[cfg(verus_keep_ghost)]
use crate::asked::lists;
use crate::columns::is_own;
use crate::constant::set;
use crate::given::Row;
use crate::keyed::{again, map_again};
use crate::module::Naming;
use crate::source::like;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{names_of, naming_of};

/// A row, and "the events behind" it.
#[verus_verify]
pub(crate) struct Line {
    /// Its columns.
    pub(crate) row: Row,
    /// The identities of the events.
    pub(crate) behind: Vec<String>,
}

verus! {

/// Some identities, as the definition has them.
pub open(crate) spec fn ids_of(of: Seq<String>) -> Set<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Set::empty()
    } else {
        ids_of(of.drop_last()).insert(of.last()@)
    }
}

/// A row, to the definition.
pub open(crate) spec fn line_of(of: Line) -> Tuple {
    Tuple { row: record_of(of.row), behind: ids_of(of.behind@) }
}

/// Some rows, likewise.
pub open(crate) spec fn lines_of(of: Seq<Line>) -> Table {
    of.map_values(|x: Line| line_of(x))
}

} // verus!

verus! {

/// Columns and their values.
pub open(crate) spec fn paired(names: Seq<Text>, values: Seq<Means>) -> Record {
    Seq::new(names.len(), |k: int| (names[k], values[k]))
}

} // verus!

/// Gives a row a value for each of some columns, one after the other.
#[verus_spec(
    requires
        names@.len() == values@.len(),
    ensures
        record_of(*final(row)) == over(
            record_of(*old(row)),
            paired(names_of(*names), values_of(*values)),
        ),
)]
pub(crate) fn lay(row: &mut Row, names: &Vec<String>, values: &Vec<Value>) {
    let mut i: usize = 0;
    proof_decl! {
        let ghost was = record_of(*row);
        let ghost new = paired(names_of(*names), values_of(*values));
    }
    proof! { assert(over(was, new.take(0)) == was); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            names@.len() == values@.len(),
            new == paired(names_of(*names), values_of(*values)),
            new.len() == names@.len(),
            record_of(*row) == over(was, new.take(i as int)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! {
            let upto = new.take(i + 1);
            assert(upto.drop_last() =~= new.take(i as int));
            assert(upto.last() == new[i as int]);
            assert(new[i as int] == (names@[i as int]@, value_of(values@[i as int])));
        }
        set(row, names[i].clone(), again(&values[i]));
        i += 1;
    }
    proof! { assert(new.take(i as int) =~= new); }
}

/// Whether a name is one of some.
#[verus_spec(r =>
    ensures
        r == names_of(*names).contains(name@),
)]
pub(crate) fn listed(names: &Vec<String>, name: &str) -> bool {
    proof! {
        let all = names_of(*names);
        assert(all.len() == names@.len());
        if all.contains(name@) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == name@;
            assert(names@[i]@ == name@);
        }
        if lists(names@, name@) {
            let i = choose|i: int| 0 <= i < names@.len() && (#[trigger] names@[i])@ == name@;
            assert(all[i] == name@);
        }
    }
    has_name(names, name)
}

verus! {

/// A name that may not be there, to the definition.
pub open(crate) spec fn tag_of(tag: Option<String>) -> Option<Text> {
    match tag {
        Some(name) => Some(name@),
        None => None,
    }
}

/// The names, where there are any.
pub open(crate) spec fn names_if(of: Option<Vec<String>>) -> Option<Seq<Text>> {
    match of {
        Some(of) => Some(names_of(of)),
        None => None,
    }
}

/// The same of a naming.
pub open(crate) spec fn naming_if(of: Option<Naming>) -> Option<FormalNaming> {
    match of {
        Some(of) => Some(naming_of(of)),
        None => None,
    }
}

} // verus!

/// Whether a `map` names a column: one of its names is the column's, or one of
/// its patterns matches it, which none does with a column of the module's own.
#[verus_spec(r =>
    ensures
        r == names_it(naming_of(*of), column@),
)]
fn is_named(of: &Naming, column: &str) -> bool {
    if listed(&of.names, column) {
        return true;
    }
    if of.like.is_empty() || is_own(column) {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.like@.len(),
            !names_of(of.names).contains(column@),
            !opentide_semantics::value::own(column@),
            forall|k: int| 0 <= k < i ==> !fits_name(#[trigger] naming_of(*of).like[k], column@),
        decreases of.like@.len() - i,
    ))]
    while i < of.like.len() {
        if like(of.like[i].as_str(), column) {
            proof! { assert(fits_name(naming_of(*of).like[i as int], column@)); }
            return true;
        }
        i += 1;
    }
    false
}

/// The columns of some names.
#[verus_spec(r =>
    ensures
        record_of(r) == record_of(*row).filter(|c: (Text, Means)| names_of(*names).contains(c.0)),
)]
pub(crate) fn picked(row: &Row, names: &Vec<String>) -> Row {
    let mut out: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = record_of(*row);
        let ghost of = |c: (Text, Means)| names_of(*names).contains(c.0);
    }
    proof! {
        reveal(Seq::filter);
        assert(record_of(out) =~= all.take(0).filter(of));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
            all == record_of(*row),
            all.len() == row@.len(),
            of == |c: (Text, Means)| names_of(*names).contains(c.0),
            record_of(out) == all.take(i as int).filter(of),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
            assert(all[i as int] == (row@[i as int].0@, value_of(row@[i as int].1)));
        }
        if listed(names, row[i].0.as_str()) {
            proof_decl! { let ghost was = record_of(out); }
            out.push((row[i].0.clone(), again(&row[i].1)));
            proof! { assert(record_of(out) =~= was.push(all[i as int])); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// The columns that stay.
#[verus_spec(r =>
    ensures
        record_of(r) == staying(record_of(*row), naming_if(*keep), naming_of(*drop)),
)]
pub(crate) fn stay(row: &Row, keep: &Option<Naming>, drop: &Naming) -> Row {
    let mut out: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = record_of(*row);
        let ghost (only, less) = (naming_if(*keep), naming_of(*drop));
    }
    proof! {
        reveal(Seq::filter);
        assert(record_of(out) =~= staying(all.take(0), only, less));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
            all == record_of(*row),
            all.len() == row@.len(),
            only == naming_if(*keep),
            less == naming_of(*drop),
            record_of(out) == staying(all.take(i as int), only, less),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
            assert(all[i as int] == (row@[i as int].0@, value_of(row@[i as int].1)));
        }
        let name = row[i].0.as_str();
        let kept = match keep {
            Some(names) => is_named(names, name),
            None => true,
        };
        if kept && !is_named(drop, name) {
            proof_decl! { let ghost was = record_of(out); }
            out.push((row[i].0.clone(), again(&row[i].1)));
            proof! { assert(record_of(out) =~= was.push(all[i as int])); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// Some identities again.
#[verus_spec(r =>
    ensures
        ids_of(r@) == ids_of(of@),
)]
pub(crate) fn same_ids(of: &Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof! { assert(of@.take(0) =~= out@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            ids_of(out@) == ids_of(of@.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost was = out@; }
        out.push(of[i].clone());
        proof! {
            assert(out@.drop_last() =~= was);
            assert(of@.take(i + 1).drop_last() =~= of@.take(i as int));
        }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    out
}

/// A row again.
#[verus_spec(r =>
    ensures
        line_of(r) == line_of(*of),
)]
pub(crate) fn same_line(of: &Line) -> Line {
    Line {
        row: map_again(&of.row),
        behind: same_ids(&of.behind),
    }
}
