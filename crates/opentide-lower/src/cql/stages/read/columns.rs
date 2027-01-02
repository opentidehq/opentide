//! The arguments of the stages that drop, rename, keep and fill in fields.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Assignment, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{self, Stage, assigns, each_by};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    self, args_of, argument, items_of, parameter_text, unticked, written_number,
};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Event, rows};

verus! {

// ---- Arguments
/// What the stages of rows are asked of, in a run.
pub open spec fn rows_asked(g: Ground) -> Asked {
    Asked { env: g.env, now: g.run.now, start: g.run.start, end: g.run.end }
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

/// The field that an argument names, without backticks around it. No page says what a name in
/// backticks inside a text is, so the lowering leaves such a call or assignment to the vendor
/// (review of #5727, R6) and nothing rests on this reading of it.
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

// ---- rename()
/// Whether no parameter is given twice.
pub open spec fn once_each(args: Seq<(Text, Arg)>) -> bool {
    forall|i: int, j: int|
        #![trigger args[i], args[j]]
        0 <= i < args.len() && 0 <= j < args.len() && args[i].0 == args[j].0 ==> i == j
}

/// An old name and a new one.
pub open spec fn pair_of(items: Seq<Arg>) -> Option<(Text, Text)> {
    if items.len() == 2 && name_in(items[0]) is Some && name_in(items[1]) is Some {
        Some((name_in(items[0])->0, name_in(items[1])->0))
    } else {
        None
    }
}

/// The pairs of an old name and a new one that `rename()` is given: `field` and `as`,
/// or without `as` one pair `[old, new]` or an array of them.
pub open spec fn rename_pairs(args: Seq<(Text, Arg)>) -> Option<Seq<(Text, Text)>> {
    if !of_parameters(args, seq!["field"@, "as"@]) || !once_each(args) {
        None
    } else {
        match (argument(args, "field"@), argument(args, "as"@)) {
            (Some(field), Some(new)) => {
                let items = items_of(field);
                if items.len() == 1 {
                    match pair_of(seq![items[0], new]) {
                        Some(pair) => Some(seq![pair]),
                        None => None,
                    }
                } else {
                    None
                }
            },
            (Some(field), None) => {
                let items = items_of(field);
                if forall|i: int| 0 <= i < items.len() ==> spelled(#[trigger] items[i]) is Some {
                    match pair_of(items) {
                        Some(pair) => Some(seq![pair]),
                        None => None,
                    }
                } else if forall|i: int|
                    0 <= i < items.len() ==> pair_of(items_of(#[trigger] items[i])) is Some {
                    Some(Seq::new(items.len(), |i: int| pair_of(items_of(items[i]))->0))
                } else {
                    None
                }
            },
            _ => None,
        }
    }
}

/// `rename()`: "When a field is renamed to a field that already exists, the existing
/// field and its content is overwritten", and "old fields are removed"
/// (functions-rename). `field` may stand without its name.
pub open spec fn rename_stage(call: Call) -> Option<Stage> {
    match rename_pairs(args_of(call)) {
        Some(pairs) => Some(
            each_by(|g: Ground, x: Event, y: Event| rows::renames(rows_asked(g), x, pairs, y)),
        ),
        None => None,
    }
}

// ---- field := value
/// `field := value`, which "is short for eval" (syntax-fields): "eval(f=expr) only
/// results in an assignment to f when expr yields a result" (functions-eval).
pub open spec fn assign_stage(assignment: Assignment, depth: nat) -> Option<Stage> {
    match name_in(*assignment.field) {
        Some(name) => Some(
            each_by(assigns(name, |q: meaning::Asked| meaning::value(q, *assignment.value, depth))),
        ),
        None => None,
    }
}

// ---- select()
/// `select()`: "Specify a set of fields to select from each event" (functions-select).
/// `fields`, which may stand without its name, is required.
pub open spec fn select_stage(call: Call) -> Option<Stage> {
    let args = args_of(call);
    match names_given(args, "fields"@) {
        Some(names) => if of_parameters(args, seq!["fields"@]) && names.len() > 0 {
            Some(selects(names))
        } else {
            None
        },
        None => None,
    }
}

/// Each event with only these fields of it.
pub open spec fn selects(names: Seq<Text>) -> Stage {
    each_by(|g: Ground, x: Event, y: Event| y == rows::select(rows_asked(g), x, names))
}

// ---- default()
/// Whether an argument writes a value that `default()` may give: a literal or a
/// parameter. Its type is string (functions-default), so an expression is none.
pub open spec fn writes_value(arg: Arg) -> bool {
    arg.is matches Given::Expr(x) && (x.is is Text || x.is is Name || x.is is Number
        || x.is is Signed || x.is is Bool || x.is is Parameter)
}

/// What the run tells of a value that is written: a parameter's text depends on it.
pub open spec fn in_the_run(g: Ground) -> meaning::Asked {
    flow::asked(g, Seq::empty(), arbitrary(), Seq::empty())
}

/// The value written. A bare word is itself, not a field; a number is the number it
/// writes, as everywhere in this reading of CQL.
pub open spec fn value_written(q: meaning::Asked, arg: Arg) -> Value {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Text(s) => Value::Str(s@),
            Kind::Name(s) => Value::Str(s@),
            Kind::Number(s) => written_number(s@),
            Kind::Signed(s) => written_number(s@),
            Kind::Bool(b, _) => Value::Bool(b),
            Kind::Parameter(p) => Value::Str(parameter_text(q, p)),
            _ => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// A boolean parameter written `true` or `false`, with what it is when left out.
pub open spec fn switch(args: Seq<(Text, Arg)>, parameter: Text, left_out: bool) -> Option<bool> {
    match argument(args, parameter) {
        None => Some(left_out),
        Some(arg) => if spelled(arg) == Some("true"@) {
            Some(true)
        } else if spelled(arg) == Some("false"@) {
            Some(false)
        } else {
            None
        },
    }
}

/// `default()`: "If the field already exists on an event the field keeps its existing value",
/// and `replaceEmpty`: "If the field's value is the empty string, override the value
/// with the default" (functions-default). `field` and `value` are required.
pub open spec fn default_stage(call: Call) -> Option<Stage> {
    let args = args_of(call);
    match (
        names_given(args, "field"@),
        switch(args, "replaceEmpty"@, false),
        argument(args, "value"@),
    ) {
        (Some(names), Some(empty), Some(value)) => if of_parameters(
            args,
            seq!["field"@, "value"@, "replaceEmpty"@],
        ) && once_each(args) && names.len() > 0 && writes_value(value) {
            Some(
                each_by(
                    |g: Ground, x: Event, y: Event|
                        y == rows::default_value(
                            rows_asked(g),
                            x,
                            names,
                            value_written(in_the_run(g), value),
                            empty,
                        ),
                ),
            )
        } else {
            None
        },
        _ => None,
    }
}

} // verus!
