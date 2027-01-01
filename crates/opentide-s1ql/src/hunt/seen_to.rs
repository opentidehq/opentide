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
// ---- The same, asked of a hunt that is read
/// Whether a text starts with another.
#[verus_spec(r => ensures r == starts(text@, with@))]
fn begins(text: &str, with: &str) -> bool {
    let (len, n) = (text.unicode_len(), with.unicode_len());
    if n > len {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n <= len,
            len == text@.len(),
            n == with@.len(),
            forall|k: int| 0 <= k < i ==> text@[k] == #[trigger] with@[k],
        decreases n - i,
    ))]
    while i < n {
        if text.get_char(i) != with.get_char(i) {
            proof! { assert(text@.take(n as int)[i as int] != with@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(text@.take(n as int) =~= with@); }
    true
}

#[verus_spec(r => ensures r == name@.contains('.'))]
fn has_dot(name: &str) -> bool {
    let len = name.unicode_len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len,
            len == name@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] name@[k] != '.',
        decreases len - i,
    ))]
    while i < len {
        if name.get_char(i) == '.' {
            proof! { assert(name@[i as int] == '.'); }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_spec(r => ensures r == read_name(name@))]
fn is_read_name(name: &str) -> bool {
    name.unicode_len() == 0
        || name.get_char(0) != '$'
        || name == "$time"
        || (begins(name, "$table") || begins(name, "$agg")) && !has_dot(name)
}

#[verus_spec(r =>
    ensures r == reads_written(*of),
    decreases of, 1nat,
)]
fn is_written(of: &Part) -> bool {
    match &of.says {
        Says::Field(name) => is_read_name(name.as_str()),
        Says::Column(name, _) => is_read_name(name.as_str()),
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(_, _, parts) => {
            each_written(parts.as_slice())
        }
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => is_written(of),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => {
            is_written(a) && is_written(b)
        }
        Says::Choose(when, a, b) => is_written(when) && is_written(a) && is_written(b),
        Says::Compare(of, _, Against::Part(with)) => is_written(of) && is_written(with),
        Says::Compare(of, _, Against::List(_)) => is_written(of),
        _ => true,
    }
}

#[verus_spec(r =>
    ensures r == each_reads_written(of@),
    decreases of@, 0nat,
)]
fn each_written(of: &[Part]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> reads_written(#[trigger] of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !is_written(&of[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r => ensures r == sets_read_written(of@))]
fn sets_written(of: &[Set]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> reads_written((#[trigger] of@[k]).value),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !is_written(&of[i].value) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures r == mentions(*of, name@),
    decreases of, 1nat,
)]
fn does_mention(of: &Part, name: &str) -> bool {
    match &of.says {
        Says::Column(column, _) => column.as_str() == name,
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(_, _, parts) => {
            some_mention(parts.as_slice(), name)
        }
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => does_mention(of, name),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => {
            does_mention(a, name) || does_mention(b, name)
        }
        Says::Choose(when, a, b) => {
            does_mention(when, name) || does_mention(a, name) || does_mention(b, name)
        }
        Says::Compare(of, _, Against::Part(with)) => {
            does_mention(of, name) || does_mention(with, name)
        }
        Says::Compare(of, _, Against::List(_)) => does_mention(of, name),
        _ => false,
    }
}

#[verus_spec(r =>
    ensures r == some_mentions(of@, name@),
    decreases of@, 0nat,
)]
fn some_mention(of: &[Part], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !mentions(#[trigger] of@[k], name@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if does_mention(&of[i], name) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the window at a place is as [`windows_read`] asks, among those up to it.
#[verus_spec(r =>
    requires k < of@.len(),
    ensures
        r == {
            &&& !(of@[k as int].gives is Count) ==> of@[k as int].of is Some
            &&& (of@[k as int].gives is Min || of@[k as int].gives is Max)
                ==> !of@[k as int].so_far
            &&& starts(of@[k as int].column@, "$table"@)
            &&& forall|j: int| 0 <= j < k ==> (#[trigger] of@[j]).column@ != of@[k as int].column@
            &&& forall|j: int|
                0 <= j < of@.len() && #[trigger] reads_window(of@, k as int, j) ==> j < k
        },
)]
fn window_read(of: &[Window], k: usize) -> bool {
    let window = &of[k];
    if !matches!(window.gives, Whole::Count) && window.of.is_none() {
        return false;
    }
    if matches!(window.gives, Whole::Min | Whole::Max) && window.so_far {
        return false;
    }
    if !begins(window.column.as_str(), "$table") {
        return false;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= k < of@.len(),
            *window == of@[k as int],
            forall|i: int| 0 <= i < j ==> (#[trigger] of@[i]).column@ != of@[k as int].column@,
        decreases k - j,
    ))]
    while j < k {
        if of[j].column.as_str() == window.column.as_str() {
            proof! { assert(of@[j as int].column@ == of@[k as int].column@); }
            return false;
        }
        j += 1;
    }
    if let Some(part) = &window.of {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= j <= of@.len(),
                *window == of@[k as int],
                window.of == Some(*part),
                forall|i: int| k <= i < j ==> !#[trigger] reads_window(of@, k as int, i),
            decreases of@.len() - j,
        ))]
        while j < of.len() {
            if does_mention(part, of[j].column.as_str()) {
                proof! { assert(reads_window(of@, k as int, j as int)); }
                return false;
            }
            j += 1;
        }
    }
    true
}

#[verus_spec(r => ensures r == windows_read(of@))]
fn windows_seen(of: &[Window]) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= of@.len(),
            forall|i: int|
                0 <= i < k && !((#[trigger] of@[i]).gives is Count) ==> of@[i].of is Some,
            forall|i: int|
                0 <= i < k && ((#[trigger] of@[i]).gives is Min || of@[i].gives is Max)
                    ==> !of@[i].so_far,
            forall|i: int| 0 <= i < k ==> starts((#[trigger] of@[i]).column@, "$table"@),
            forall|j: int, i: int|
                0 <= j < i < k ==> (#[trigger] of@[j]).column@ != (#[trigger] of@[i]).column@,
            forall|i: int, j: int|
                0 <= i < k && 0 <= j < of@.len() && #[trigger] reads_window(of@, i, j) ==> j < i,
        decreases of@.len() - k,
    ))]
    while k < of.len() {
        if !window_read(of, k) {
            return false;
        }
        k += 1;
    }
    true
}

#[verus_spec(r => ensures r == is_key(by@, name@))]
fn has_key(by: &[Set], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] by@[k]).name@ != name@,
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        if by[i].name.as_str() == name {
            proof! { assert(by@[i as int].name@ == name@); }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_spec(r => ensures r == is_column(aggs@, name@))]
fn has_column(aggs: &[Agg], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] aggs@[k]).column@ != name@,
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        if aggs[i].column.as_str() == name {
            proof! { assert(aggs@[i as int].column@ == name@); }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_spec(r => ensures r == is_set_after(after@, name@))]
fn has_set(after: &[Set], name: &str) -> bool {
    has_key(after, name)
}

#[verus_spec(r => ensures r == is_named(names@, name@))]
fn has_name(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            proof! { assert(names@[i as int]@ == name@); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether each name of a `group` is that of a key, an aggregate or an assignment after.
#[verus_spec(r =>
    ensures
        r == forall|i: int|
            0 <= i < of.names@.len() ==> {
                ||| is_key(of.by@, (#[trigger] of.names@[i])@)
                ||| is_column(of.aggs@, of.names@[i]@)
                ||| is_set_after(of.after@, of.names@[i]@)
            },
)]
fn names_made(of: &Group) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.names@.len(),
            forall|k: int|
                0 <= k < i ==> {
                    ||| is_key(of.by@, (#[trigger] of.names@[k])@)
                    ||| is_column(of.aggs@, of.names@[k]@)
                    ||| is_set_after(of.after@, of.names@[k]@)
                },
        decreases of.names@.len() - i,
    ))]
    while i < of.names.len() {
        let name = of.names[i].as_str();
        if !(has_key(of.by.as_slice(), name)
            || has_column(of.aggs.as_slice(), name)
            || has_set(of.after.as_slice(), name))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < of@.len() ==> is_named(names@, (#[trigger] of@[i]).name@),
)]
fn sets_named(of: &[Set], names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> is_named(names@, (#[trigger] of@[k]).name@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !has_name(names, of[i].name.as_str()) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures
        r == forall|i: int|
            0 <= i < aggs@.len() ==> is_named(names@, (#[trigger] aggs@[i]).column@) || starts(
                aggs@[i].column@,
                "$agg"@,
            ),
)]
fn aggs_named(aggs: &[Agg], names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            forall|k: int|
                0 <= k < i ==> is_named(names@, (#[trigger] aggs@[k]).column@) || starts(
                    aggs@[k].column@,
                    "$agg"@,
                ),
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        let column = aggs[i].column.as_str();
        if !(has_name(names, column) || begins(column, "$agg")) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures
        r == forall|i: int, j: int|
            0 <= i < j < of@.len() ==> (#[trigger] of@[i]).name@ != (#[trigger] of@[j]).name@,
)]
fn sets_apart(of: &[Set]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            forall|a: int, b: int|
                0 <= a < b < j ==> (#[trigger] of@[a]).name@ != (#[trigger] of@[b]).name@,
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let (before, _) = of.split_at(j);
        if has_key(before, of[j].name.as_str()) {
            proof! {
                let a = choose|a: int|
                    0 <= a < before@.len() && (#[trigger] before@[a]).name@ == of@[j as int].name@;
                assert(of@[a].name@ == of@[j as int].name@);
            }
            return false;
        }
        proof! {
            assert forall|a: int| 0 <= a < j implies (#[trigger] of@[a]).name@
                != of@[j as int].name@ by {
                assert(before@[a] == of@[a]);
            }
        }
        j += 1;
    }
    true
}

#[verus_spec(r =>
    ensures
        r == forall|i: int, j: int|
            0 <= i < j < of@.len() ==> (#[trigger] of@[i]).column@ != (#[trigger] of@[j]).column@,
)]
fn aggs_apart(of: &[Agg]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            forall|a: int, b: int|
                0 <= a < b < j ==> (#[trigger] of@[a]).column@ != (#[trigger] of@[b]).column@,
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let (before, _) = of.split_at(j);
        if has_column(before, of[j].column.as_str()) {
            proof! {
                let a = choose|a: int|
                    0 <= a < before@.len()
                        && (#[trigger] before@[a]).column@ == of@[j as int].column@;
                assert(of@[a].column@ == of@[j as int].column@);
            }
            return false;
        }
        proof! {
            assert forall|a: int| 0 <= a < j implies (#[trigger] of@[a]).column@
                != of@[j as int].column@ by {
                assert(before@[a] == of@[a]);
            }
        }
        j += 1;
    }
    true
}

#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < aggs@.len() ==> !is_key(by@, (#[trigger] aggs@[i]).column@),
)]
fn aggs_no_key(aggs: &[Agg], by: &[Set]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            forall|k: int| 0 <= k < i ==> !is_key(by@, (#[trigger] aggs@[k]).column@),
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        if has_key(by, aggs[i].column.as_str()) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures
        r == forall|i: int|
            0 <= i < of.after@.len() ==> !is_key(of.by@, (#[trigger] of.after@[i]).name@)
                && !is_column(of.aggs@, of.after@[i].name@),
)]
fn after_new(of: &Group) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.after@.len(),
            forall|k: int|
                0 <= k < i ==> !is_key(of.by@, (#[trigger] of.after@[k]).name@) && !is_column(
                    of.aggs@,
                    of.after@[k].name@,
                ),
        decreases of.after@.len() - i,
    ))]
    while i < of.after.len() {
        let name = of.after[i].name.as_str();
        if has_key(of.by.as_slice(), name) || has_column(of.aggs.as_slice(), name) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r => ensures r == gives_reads_written(*of))]
fn gives_written(of: &Gives) -> bool {
    match of {
        Gives::Count | Gives::Unread(_) => true,
        Gives::MinBy(x, y) | Gives::MaxBy(x, y) => is_written(x) && is_written(y),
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
        | Gives::Newest(x) => is_written(x),
    }
}

#[verus_spec(r => ensures r == agg_reads_written(*of))]
fn agg_written(of: &Agg) -> bool {
    gives_written(&of.gives) && each_written(of.when.as_slice())
}

#[verus_spec(r =>
    ensures r == forall|i: int| 0 <= i < of@.len() ==> agg_reads_written(#[trigger] of@[i]),
)]
fn aggs_written(of: &[Agg]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> agg_reads_written(#[trigger] of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !agg_written(&of[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r => ensures r == group_read(*of))]
fn group_seen(of: &Group) -> bool {
    let (by, aggs) = (of.by.as_slice(), of.aggs.as_slice());
    let (after, names) = (of.after.as_slice(), of.names.as_slice());
    if !names_made(of) {
        proof! {
            if group_read(*of) {
                assert forall|i: int| 0 <= i < of.names@.len() implies {
                    ||| is_key(of.by@, (#[trigger] of.names@[i])@)
                    ||| is_column(of.aggs@, of.names@[i]@)
                    ||| is_set_after(of.after@, of.names@[i]@)
                } by {
                    let (by, aggs, after, names) = (of.by@, of.aggs@, of.after@, of.names@);
                    assert(names[i] == of.names@[i]);
                }
            }
        }
        return false;
    }
    if !sets_named(by, names) {
        return false;
    }
    if !sets_named(after, names) {
        return false;
    }
    if !aggs_named(aggs, names) {
        return false;
    }
    if !sets_apart(by) {
        return false;
    }
    if !aggs_apart(aggs) {
        return false;
    }
    if !sets_apart(after) {
        return false;
    }
    if !aggs_no_key(aggs, by) {
        return false;
    }
    if !after_new(of) {
        return false;
    }
    if !sets_written(by) {
        return false;
    }
    if !sets_written(after) {
        return false;
    }
    if !aggs_written(aggs) {
        return false;
    }
    true
}

/// Whether the names of a `top` are those of its columns.
#[verus_spec(r => ensures r == (of.names@.map_values(|x: String| x@) == names_of_top(*of)))]
fn top_named(of: &Top) -> bool {
    proof_decl! {
        let ghost written = of.names@.map_values(|x: String| x@);
        let ghost made = names_of_top(*of);
    }
    let (len, n) = (of.names.len(), of.by.len());
    if len < 2 || len - 2 != n {
        proof! { assert(written.len() != made.len()); }
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == of.by@.len(),
            len == of.names@.len(),
            len == n + 2,
            written == of.names@.map_values(|x: String| x@),
            made == names_of_top(*of),
            forall|k: int| 0 <= k < i ==> written[k] == #[trigger] made[k],
        decreases n - i,
    ))]
    while i < n {
        if of.names[i].as_str() != of.by[i].name.as_str() {
            proof! { assert(written[i as int] != made[i as int]); }
            return false;
        }
        i += 1;
    }
    if of.names[n].as_str() != of.score.column.as_str() {
        proof! { assert(written[n as int] != made[n as int]); }
        return false;
    }
    if of.names[n + 1].as_str() != "rank" {
        proof! { assert(written[n + 1] != made[n + 1]); }
        return false;
    }
    proof! { assert(written =~= made); }
    true
}

#[verus_spec(r => ensures r == top_read(*of))]
fn top_seen(of: &Top) -> bool {
    let estimate = match of.score.gives {
        Gives::Count | Gives::Sum(_) => of.estimated,
        Gives::Min(_) | Gives::Max(_) => !of.estimated,
        _ => false,
    };
    top_named(of) && estimate && sets_written(of.by.as_slice()) && agg_written(&of.score)
}

/// Whether a query is as the reader makes them, with each query inside.
#[verus_spec(r =>
    ensures r == read_hunt(*of),
    decreases of, 3nat,
)]
pub(super) fn seen_to(of: &Hunt) -> bool {
    if !start_seen(&of.start) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.stages@.len(),
            forall|k: int| 0 <= k < i ==> read_stage(#[trigger] of.stages@[k]),
        decreases of.stages@.len() - i,
    ))]
    while i < of.stages.len() {
        if !stage_seen(&of.stages[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures r == read_start(*of),
    decreases of, 3nat,
)]
fn start_seen(of: &Start) -> bool {
    match of {
        Start::Events(_, within) => within_seen(within.as_slice()),
        Start::Join(join) => branches_seen(join.queries.as_slice()),
        Start::Union(_, queries) => branches_seen(queries.as_slice()),
        _ => true,
    }
}

#[verus_spec(r =>
    ensures r == read_stage(*of),
    decreases of, 3nat,
)]
fn stage_seen(of: &Stage) -> bool {
    if !(windows_seen(of.windows.as_slice()) && within_seen(of.within.as_slice())) {
        return false;
    }
    match &of.does {
        Does::Sort(keys) => keys_written(keys.as_slice()),
        Does::Group(of) => group_seen(of),
        Does::Top(of) => top_seen(of),
        _ => true,
    }
}

/// Whether the keys of a `sort` read such names.
#[verus_spec(r =>
    ensures r == forall|i: int| 0 <= i < keys@.len() ==> reads_written((#[trigger] keys@[i]).0),
)]
fn keys_written(keys: &[(Part, bool)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            forall|k: int| 0 <= k < i ==> reads_written((#[trigger] keys@[k]).0),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if !is_written(&keys[i].0) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures r == read_within(of@),
    decreases of@, 2nat,
)]
fn within_seen(of: &[Within]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> read_hunt((#[trigger] of@[k]).hunt),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !seen_to(&of[i].hunt) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures r == read_branches(of@),
    decreases of@, 2nat,
)]
fn branches_seen(of: &[Branch]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> read_hunt((#[trigger] of@[k]).hunt),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !seen_to(&of[i].hunt) {
            return false;
        }
        i += 1;
    }
    true
}
