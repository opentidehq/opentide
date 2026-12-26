//! The arguments of the stages that drop, rename, keep and fill in fields.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Stage, each_by};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument, items_of, unticked};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Event, rows};

verus! {

// ---- Arguments
/// What the stages of rows are asked of, in a run.
pub open spec fn rows_asked(g: Ground) -> Asked {
    Asked { env: g.env, now: g.run.now, start: g.run.start }
}

/// The text that an argument writes out. A parameter has none here: what it holds is
/// known when the query runs.
pub open spec fn spelled(arg: Arg) -> Option<Text> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Text(s) => Some(s@),
            Kind::Number(s) => Some(s@),
            Kind::Signed(s) => Some(s@),
            Kind::Name(s) => Some(s@),
            Kind::Bool(_, raw) => Some(raw@),
            _ => None,
        },
        Given::Word(_, s) => Some(s@),
        _ => None,
    }
}

/// The field that an argument names, without the backticks that may quote it.
pub open spec fn name_in(arg: Arg) -> Option<Text> {
    match spelled(arg) {
        Some(s) => Some(unticked(s)),
        None => None,
    }
}

/// What is given for a parameter: each argument of it, an array as its items.
pub open spec fn items_given(args: Seq<(Text, Arg)>, parameter: Text) -> Seq<Arg>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else if args.last().0 == parameter {
        items_given(args.drop_last(), parameter) + items_of(args.last().1)
    } else {
        items_given(args.drop_last(), parameter)
    }
}

/// The fields named for a parameter that takes several; none where one of them is no
/// name.
pub open spec fn names_given(args: Seq<(Text, Arg)>, parameter: Text) -> Option<Seq<Text>> {
    let items = items_given(args, parameter);
    if forall|i: int| 0 <= i < items.len() ==> name_in(#[trigger] items[i]) is Some {
        Some(Seq::new(items.len(), |i: int| name_in(items[i])->0))
    } else {
        None
    }
}

/// Whether every argument is one of these parameters.
pub open spec fn of_parameters(args: Seq<(Text, Arg)>, parameters: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < args.len() ==> parameters.contains((#[trigger] args[i]).0)
}

// ---- drop()
/// The fields that `drop()` takes away: those named, or in mode `glob` those that
/// match one of the patterns.
pub open spec fn gone(named: Seq<Text>, glob: bool) -> spec_fn(Text) -> bool {
    |name: Text|
        if glob {
            exists|i: int| 0 <= i < named.len() && rows::glob_name(#[trigger] named[i], name)
        } else {
            named.contains(name)
        }
}

/// `drop()`: "Removes specified fields from each event" (functions-drop). `fields`,
/// which may stand without its name, is required; `mode` is `exact` unless it is
/// `glob`.
pub open spec fn drop_stage(call: Call) -> Option<Stage> {
    let args = args_of(call);
    let glob = match argument(args, "mode"@) {
        None => Some(false),
        Some(arg) => if spelled(arg) == Some("exact"@) {
            Some(false)
        } else if spelled(arg) == Some("glob"@) {
            Some(true)
        } else {
            None
        },
    };
    match (names_given(args, "fields"@), glob) {
        (Some(named), Some(glob)) => if of_parameters(args, seq!["fields"@, "mode"@]) && named.len()
            > 0 {
            Some(
                each_by(
                    |g: Ground, x: Event, y: Event|
                        y == rows::drop_fields(rows_asked(g), x, gone(named, glob)),
                ),
            )
        } else {
            None
        },
        _ => None,
    }
}

} // verus!
