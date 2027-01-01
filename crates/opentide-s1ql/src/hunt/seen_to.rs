//! What the reader of a hunt sees to: what the meaning of a hunt and its translation take as
//! given of the plain data.
//!
//! [`seen_to`] is asked of every hunt before it is given, so none of this rests on how a tree is
//! read. What the reader refuses by itself (a name that begins with `$`) never gets so far.

use vstd::prelude::*;

use super::{Agg, Branch, Does, Gives, Group, Hunt, Set, Stage, Start, Top, Whole, Window, Within};
use crate::reading::{Against, Part, Says};

verus! {

/// A text, as its characters.
pub type Text = Seq<char>;

// ---- Names
/// Whether a text starts with another.
pub open spec fn starts(text: Text, with: Text) -> bool {
    with.len() <= text.len() && text.take(with.len() as int) == with
}

/// What is asked of a name that is read: it is one that a query writes, which begins with no `$`,
/// or one that the reader makes: `$time`, `$table0` and `$agg1`. So it is read from no other
/// column of the lowering's own.
pub open spec fn read_name(name: Text) -> bool {
    ||| name.len() == 0
    ||| name[0] != '$'
    ||| name == "$time"@
    ||| (starts(name, "$table"@) || starts(name, "$agg"@)) && !name.contains('.')
}

/// Whether the names that a part reads are such names.
pub open spec fn reads_written(of: Part) -> bool
    decreases of, 1nat,
{
    match of.says {
        Says::Field(name) => read_name(name@),
        Says::Column(name, _) => read_name(name@),
        Says::All(parts)
        | Says::Any(parts)
        | Says::Each(_, parts)
        | Says::Call(_, _, parts) => each_reads_written(parts@),
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => reads_written(*of),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => reads_written(*a)
            && reads_written(*b),
        Says::Choose(when, a, b) => reads_written(*when) && reads_written(*a) && reads_written(*b),
        Says::Compare(of, _, Against::Part(with)) => reads_written(*of) && reads_written(*with),
        Says::Compare(of, _, Against::List(_)) => reads_written(*of),
        _ => true,
    }
}

/// The same of each.
pub open spec fn each_reads_written(of: Seq<Part>) -> bool
    decreases of, 0nat,
{
    forall|i: int| 0 <= i < of.len() ==> reads_written(#[trigger] of[i])
}

/// The same of the values of some assignments.
pub open spec fn sets_read_written(of: Seq<Set>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> reads_written((#[trigger] of[i]).value)
}

// ---- What is read of the whole table
/// Whether an expression reads the column of this name.
pub open spec fn mentions(of: Part, name: Text) -> bool
    decreases of, 1nat,
{
    match of.says {
        Says::Column(column, _) => column@ == name,
        Says::All(parts)
        | Says::Any(parts)
        | Says::Each(_, parts)
        | Says::Call(_, _, parts) => some_mentions(parts@, name),
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => mentions(*of, name),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => mentions(*a, name)
            || mentions(*b, name),
        Says::Choose(when, a, b) => mentions(*when, name) || mentions(*a, name) || mentions(
            *b,
            name,
        ),
        Says::Compare(of, _, Against::Part(with)) => mentions(*of, name) || mentions(*with, name),
        Says::Compare(of, _, Against::List(_)) => mentions(*of, name),
        _ => false,
    }
}

/// Whether one of them does.
pub open spec fn some_mentions(of: Seq<Part>, name: Text) -> bool
    decreases of, 0nat,
{
    exists|i: int| 0 <= i < of.len() && mentions(#[trigger] of[i], name)
}

/// Whether the expression of a window reads another.
pub open spec fn reads_window(of: Seq<Window>, k: int, j: int) -> bool {
    of[k].of matches Some(part) && mentions(part, of[j].column@)
}

/// What the reader sees to of what a command reads of the whole table: each has a column of its
/// own, `$table0` and so on, and reads only those before it. Only a count has no expression
/// (`overall_count()`): every other function is read with its one argument. There is no
/// `running_min` and no `running_max`.
pub open spec fn windows_read(of: Seq<Window>) -> bool {
    &&& forall|k: int|
        0 <= k < of.len() && !((#[trigger] of[k]).gives is Count) ==> of[k].of is Some
    &&& forall|k: int|
        0 <= k < of.len() && ((#[trigger] of[k]).gives is Min || of[k].gives is Max)
            ==> !of[k].so_far
    &&& forall|k: int| 0 <= k < of.len() ==> starts((#[trigger] of[k]).column@, "$table"@)
    &&& forall|j: int, k: int|
        0 <= j < k < of.len() ==> (#[trigger] of[j]).column@ != (#[trigger] of[k]).column@
    &&& forall|k: int, j: int|
        0 <= k < of.len() && 0 <= j < of.len() && #[trigger] reads_window(of, k, j) ==> j < k
}

// ---- `group` and `top`
/// Whether a `by` field has this name.
pub open spec fn is_key(by: Seq<Set>, name: Text) -> bool {
    exists|b: int| 0 <= b < by.len() && (#[trigger] by[b]).name@ == name
}

/// Whether an aggregate's column has this name.
pub open spec fn is_column(aggs: Seq<Agg>, name: Text) -> bool {
    exists|a: int| 0 <= a < aggs.len() && (#[trigger] aggs[a]).column@ == name
}

/// Whether an assignment that reads the aggregates has this name.
pub open spec fn is_set_after(after: Seq<Set>, name: Text) -> bool {
    exists|k: int| 0 <= k < after.len() && (#[trigger] after[k]).name@ == name
}

/// Whether one of the names is this one.
pub open spec fn is_named(names: Seq<String>, name: Text) -> bool {
    exists|i: int| 0 <= i < names.len() && (#[trigger] names[i])@ == name
}

/// Whether what an aggregate reads is of such names, its conditions too.
pub open spec fn agg_reads_written(of: Agg) -> bool {
    gives_reads_written(of.gives) && each_reads_written(of.when@)
}

/// The same of what it gives.
pub open spec fn gives_reads_written(of: Gives) -> bool {
    match of {
        Gives::Count | Gives::Unread(_) => true,
        Gives::MinBy(x, y) | Gives::MaxBy(x, y) => reads_written(x) && reads_written(y),
        Gives::Sum(x)
        | Gives::Mean(x)
        | Gives::Min(x)
        | Gives::Max(x)
        | Gives::Percentile(x, _)
        | Gives::Deviation(x)
        | Gives::Distinct(x)
        | Gives::List(x, _)
        | Gives::Set(x, _)
        | Gives::Any(x)
        | Gives::AnyTrue(x)
        | Gives::AllTrue(x)
        | Gives::First(x)
        | Gives::Last(x)
        | Gives::Oldest(x)
        | Gives::Newest(x) => reads_written(x),
    }
}

/// What the reader sees to of a `group`. Each of its names is that of a key, of an aggregate or of
/// an assignment that reads the aggregates, and of one of them only. An aggregate inside an
/// assignment has a column that no query names, `$agg1` and so on.
pub open spec fn group_read(of: Group) -> bool {
    let (by, aggs, after, names) = (of.by@, of.aggs@, of.after@, of.names@);
    &&& forall|i: int|
        0 <= i < names.len() ==> {
            ||| is_key(by, (#[trigger] names[i])@)
            ||| is_column(aggs, names[i]@)
            ||| is_set_after(after, names[i]@)
        }
    &&& forall|i: int| 0 <= i < by.len() ==> is_named(names, (#[trigger] by[i]).name@)
    &&& forall|i: int| 0 <= i < after.len() ==> is_named(names, (#[trigger] after[i]).name@)
    &&& forall|i: int|
        0 <= i < aggs.len() ==> is_named(names, (#[trigger] aggs[i]).column@) || starts(
            aggs[i].column@,
            "$agg"@,
        )
    &&& forall|i: int, j: int|
        0 <= i < j < by.len() ==> (#[trigger] by[i]).name@ != (#[trigger] by[j]).name@
    &&& forall|i: int, j: int|
        0 <= i < j < aggs.len() ==> (#[trigger] aggs[i]).column@ != (#[trigger] aggs[j]).column@
    &&& forall|i: int, j: int|
        0 <= i < j < after.len() ==> (#[trigger] after[i]).name@ != (#[trigger] after[j]).name@
    &&& forall|i: int| 0 <= i < aggs.len() ==> !is_key(by, (#[trigger] aggs[i]).column@)
    &&& forall|i: int|
        0 <= i < after.len() ==> !is_key(by, (#[trigger] after[i]).name@) && !is_column(
            aggs,
            after[i].name@,
        )
    &&& sets_read_written(by)
    &&& sets_read_written(after)
    &&& forall|i: int| 0 <= i < aggs.len() ==> agg_reads_written(#[trigger] aggs[i])
}

/// The names of the columns of a `top`: its keys, its score, and the place of each.
pub open spec fn names_of_top(of: Top) -> Seq<Text> {
    of.by@.map_values(|x: Set| x.name@).push(of.score.column@).push("rank"@)
}

/// The same of a `top`: a count or a sum, which are estimates, or the least or the greatest.
pub open spec fn top_read(of: Top) -> bool {
    &&& of.names@.map_values(|x: String| x@) == names_of_top(of)
    &&& match of.score.gives {
        Gives::Count | Gives::Sum(_) => of.estimated,
        Gives::Min(_) | Gives::Max(_) => !of.estimated,
        _ => false,
    }
    &&& sets_read_written(of.by@)
    &&& agg_reads_written(of.score)
}

// ---- A whole hunt
/// Whether a query is as the reader makes them, with each query inside.
pub open spec fn read_hunt(of: Hunt) -> bool
    decreases of, 3nat,
{
    &&& read_start(of.start)
    &&& forall|i: int| 0 <= i < of.stages@.len() ==> read_stage(#[trigger] of.stages@[i])
}

/// The same of where its rows come from.
pub open spec fn read_start(of: Start) -> bool
    decreases of, 3nat,
{
    match of {
        Start::Events(_, within) => read_within(within@),
        Start::Join(join) => read_branches(join.queries@),
        Start::Union(_, queries) => read_branches(queries@),
        _ => true,
    }
}

/// The same of a command.
pub open spec fn read_stage(of: Stage) -> bool
    decreases of, 3nat,
{
    &&& windows_read(of.windows@)
    &&& read_within(of.within@)
    &&& match of.does {
        Does::Sort(keys) => forall|i: int|
            0 <= i < keys@.len() ==> reads_written((#[trigger] keys@[i]).0),
        Does::Group(of) => group_read(of),
        Does::Top(of) => top_read(of),
        _ => true,
    }
}

/// The same of subqueries.
pub open spec fn read_within(of: Seq<Within>) -> bool
    decreases of, 2nat,
{
    forall|i: int| 0 <= i < of.len() ==> read_hunt((#[trigger] of[i]).hunt)
}

/// The same of the queries of a `join` or a `union`.
pub open spec fn read_branches(of: Seq<Branch>) -> bool
    decreases of, 2nat,
{
    forall|i: int| 0 <= i < of.len() ==> read_hunt((#[trigger] of[i]).hunt)
}

} // verus!
