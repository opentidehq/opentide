//! What the forms of a hunt give, and what a name stands for, as the reader of a hunt is proved
//! to say it ([`context`](super::context)).
use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::context::{Cx, Kind, Lists, MOST_ASSIGNED, is_among};
use super::{Whole, Window};
use crate::reading::{Against, Form, Function, Held, Literal, Math, Over, Part, Says, Sign, What};

verus! {

/// What a published field holds, as the catalogue says it.
pub(super) uninterp spec fn catalogued_kind(name: Seq<char>) -> Option<Kind>;

/// Whether a function of this name gives a list.
pub(super) uninterp spec fn listing(name: Seq<char>) -> bool;

/// Whether a text names a length of `timebucket`.
pub(super) uninterp spec fn width_text(unit: Seq<char>) -> bool;

/// What a kind is to a module: a list is nothing.
pub(super) open spec fn kind_what(kind: Kind) -> Option<What> {
    match kind {
        Kind::Number => Some(What::Number),
        Kind::Text => Some(What::Text),
        Kind::Bool => Some(What::Bool),
        Kind::Time => Some(What::Time),
        Kind::List | Kind::Mixed => None,
    }
}

/// The kind of what a module says.
pub(super) open spec fn kind_of_what(what: What) -> Kind {
    match what {
        What::Number => Kind::Number,
        What::Text => Kind::Text,
        What::Bool => Kind::Bool,
        What::Time => Kind::Time,
    }
}

/// A value, as to whether it is a list.
pub(super) enum Value {
    /// It is null.
    Null,
    /// It is a list.
    List,
    /// It is something else.
    Other,
}

/// Whether what is said of lists lets a value be this.
pub(super) open spec fn allows(lists: Lists, value: Value) -> bool {
    match lists {
        Lists::None => !(value is List),
        Lists::All => !(value is Other),
        Lists::Null => value is Null,
        Lists::Some => true,
    }
}

/// What is said of one of two values.
pub(super) open spec fn lists_or(a: Lists, b: Lists) -> Lists {
    match (a, b) {
        (Lists::Null, one) => one,
        (one, Lists::Null) => one,
        (Lists::All, Lists::All) => Lists::All,
        (Lists::None, Lists::None) => Lists::None,
        _ => Lists::Some,
    }
}

/// One of two values is allowed what either is.
pub(super) proof fn lemma_or(a: Lists, b: Lists)
    ensures
        forall|v: Value| #[trigger] allows(lists_or(a, b), v) == (allows(a, v) || allows(b, v)),
{
}

/// Of a list, and of what is none.
pub(super) open spec fn told_of(list: bool) -> Lists {
    if list {
        Lists::All
    } else {
        Lists::None
    }
}

/// Which of the values of an expression are lists:
/// - a column: as the `group` being read says of its aggregate, else as the commands say;
/// - a call: by its name;
/// - `map` and `filter` of a list: each;
/// - `a ? b : c` and two readings: either;
/// - `a or b`: one of them, and null of none;
/// - `null`: null; anything else: no list.
pub(super) open spec fn lists_in(cx: Cx, of: Part) -> Lists
    decreases of,
{
    match of.says {
        Says::Column(name, _) => {
            if cx.group is Some && cx.group->0.lists.at(name@) is Some {
                told_of(cx.group->0.lists.at(name@)->0)
            } else {
                match cx.scope.kinds.at(name@) {
                    Some(Kind::List) => Lists::All,
                    Some(Kind::Mixed) => Lists::Some,
                    _ => Lists::None,
                }
            }
        },
        Says::Call(_, name, _) => told_of(listing(name@)),
        Says::Over(over, _, _, _) => if over is Map || over is Filter {
            Lists::All
        } else {
            Lists::None
        },
        Says::Choose(_, a, b) => lists_or(lists_in(cx, *a), lists_in(cx, *b)),
        Says::Either(_, a, b) => lists_or(lists_in(cx, *a), lists_in(cx, *b)),
        Says::Any(parts) => lists_all(cx, parts@),
        Says::Literal(Literal::Null) => Lists::Null,
        _ => Lists::None,
    }
}

/// The same of one of several values.
pub(super) open spec fn lists_all(cx: Cx, parts: Seq<Part>) -> Lists
    decreases parts,
{
    if parts.len() == 0 {
        Lists::Null
    } else {
        lists_or(lists_all(cx, parts.drop_last()), lists_in(cx, parts.last()))
    }
}

/// What an expression of lists and of what a module says of it holds.
pub(super) open spec fn kind_when(lists: Lists, what: Option<What>) -> Option<Kind> {
    match lists {
        Lists::All => Some(Kind::List),
        Lists::Some => Some(Kind::Mixed),
        Lists::None | Lists::Null => match what {
            Some(what) => Some(kind_of_what(what)),
            None => None,
        },
    }
}

/// A time is a number where it is added or put beside another value.
pub(super) open spec fn plain_what(what: Option<What>) -> Option<What> {
    if what == Some(What::Time) {
        Some(What::Number)
    } else {
        what
    }
}

/// What both of two give, where they give the same.
pub(super) open spec fn same_what(a: Option<What>, b: Option<What>) -> Option<What> {
    if a == b {
        a
    } else {
        None
    }
}

/// What an expression is known to give:
/// - `and`, `not`, a comparison, a `$"…"`, `any` and `all` of the elements: a boolean;
/// - `or`: a boolean where each part is one;
/// - `a + b`: a text where one is, a number of two numbers; other arithmetic: a number;
/// - `a ? b : c` and two readings: what both give;
/// - a call: by the function; a field: as the catalogue says; a column: as the commands say;
/// - a literal: its own kind, and nothing of `null`.
pub(super) open spec fn kind_of_part(of: Part) -> Option<What>
    decreases of, 0nat,
{
    match of.says {
        Says::All(_) | Says::Not(_) | Says::Compare(_, _, _) | Says::Pattern(_) => Some(What::Bool),
        Says::Any(parts) => if forall|k: int|
            0 <= k < parts@.len() ==> kind_of_part(#[trigger] parts@[k]) == Some(What::Bool) {
            Some(What::Bool)
        } else {
            None
        },
        Says::Minus(_) => Some(What::Number),
        Says::Math(a, op, b) => if !(op is Plus) {
            Some(What::Number)
        } else if kind_of_part(*a) == Some(What::Text) || kind_of_part(*b) == Some(What::Text) {
            Some(What::Text)
        } else if plain_what(kind_of_part(*a)) == Some(What::Number) && plain_what(kind_of_part(*b))
            == Some(What::Number) {
            Some(What::Number)
        } else {
            None
        },
        Says::Choose(_, a, b) => same_what(
            plain_what(kind_of_part(*a)),
            plain_what(kind_of_part(*b)),
        ),
        Says::Either(_, a, b) => same_what(
            plain_what(kind_of_part(*a)),
            plain_what(kind_of_part(*b)),
        ),
        Says::Call(f, _, args) => kind_of_function(f, args@),
        Says::Field(name) => match catalogued_kind(name@) {
            Some(kind) => kind_what(kind),
            None => None,
        },
        Says::Column(_, held) => held.what,
        Says::Over(over, _, _, _) => if over is Any || over is All {
            Some(What::Bool)
        } else {
            None
        },
        Says::Literal(Literal::Text(_)) => Some(What::Text),
        Says::Literal(Literal::Number(_)) => Some(What::Number),
        Says::Literal(Literal::Bool(_)) => Some(What::Bool),
        _ => None,
    }
}

/// What a call of a function gives: `min` and `max` of two what both are, `timebucket` a time
/// where its width is read.
pub(super) open spec fn kind_of_function(f: Function, args: Seq<Part>) -> Option<What>
    decreases args, 1nat,
{
    match f {
        Function::Abs | Function::Ceiling | Function::Floor | Function::Sqrt => Some(What::Number),
        Function::Exp | Function::Ln | Function::Log | Function::Pow => Some(What::Number),
        Function::Len | Function::Number | Function::Start | Function::End => Some(What::Number),
        Function::Span | Function::Percent | Function::Size => Some(What::Number),
        Function::ListSum | Function::ListMean => Some(What::Number),
        Function::ListMin | Function::ListMax => Some(What::Number),
        Function::Lower | Function::Upper | Function::Trim => Some(What::Text),
        Function::TrimStart | Function::TrimEnd | Function::Substr => Some(What::Text),
        Function::Replace | Function::Join | Function::ToJson | Function::Text => Some(What::Text),
        Function::Bool | Function::IsEmpty | Function::IsBlank => Some(What::Bool),
        Function::IsIp | Function::IsIpv4 | Function::IsIpv6 => Some(What::Bool),
        Function::InSubnet | Function::IsRfc1918 | Function::IsRfc4193 => Some(What::Bool),
        Function::Has => Some(What::Bool),
        Function::Min | Function::Max => if args.len() == 2 {
            same_what(plain_what(kind_of_part(args[0])), plain_what(kind_of_part(args[1])))
        } else {
            None
        },
        Function::Bucket => if bucket_read(args) {
            Some(What::Time)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a `timebucket` has a width that is read: `timebucket(unit)`, and
/// `timebucket(time, unit)` of a time.
pub(super) open spec fn bucket_read(args: Seq<Part>) -> bool
    decreases args, 0nat,
{
    if args.len() == 1 {
        width_of(args[0].says)
    } else {
        args.len() == 2 && kind_of_part(args[0]) == Some(What::Time) && width_of(args[1].says)
    }
}

/// Whether a value is a text that is a width.
pub(super) open spec fn width_of(unit: Says) -> bool {
    match unit {
        Says::Literal(Literal::Text(unit)) => width_text(unit@),
        _ => false,
    }
}

/// What a name is as a command finds it. A field of the event stays one, but inside an
/// aggregate: there it is a column that nothing is converted for, `timestamp` as `$time`. A
/// column has what the commands say of it.
pub(super) open spec fn column_says(cx: Cx, name: Seq<char>, says: Says) -> bool {
    if is_among(cx.scope.defined@, name) || cx.scope.fresh {
        says matches Says::Column(column, held) && column@ == name && held == (Held {
            what: match cx.scope.kinds.at(name) {
                Some(kind) => kind_what(kind),
                None => None,
            },
            own: !cx.strict && is_among(cx.scope.copied@, name),
        })
    } else if !cx.strict {
        says matches Says::Field(field) && field@ == name
    } else {
        says matches Says::Column(column, held) && column@ == (if name == "timestamp"@ {
            "$time"@
        } else {
            name
        }) && held == (Held {
            what: match catalogued_kind(name) {
                Some(kind) => Some(
                    match kind_what(kind) {
                        Some(what) => what,
                        None => What::Number,
                    },
                ),
                None => None,
            },
            own: false,
        })
    }
}

/// What a name stands for where it is written.
#[verifier::prophetic]
pub(crate) open(super) spec fn name_says(
    cx: Cx,
    name: String,
    at: ByteSpan,
    levels: u32,
    says: Says,
) -> bool {
    if !cx.hunt {
        says == Says::Field(name)
    } else if name@.len() > 0 && name@[0] == '$' {
        says == Says::Refused
    } else if is_among(cx.params@, name@) {
        says == Says::Element(name)
    } else {
        match cx.assigned.at(name@) {
            None => column_says(cx, name@, says),
            Some(assigned) => if parts_in(assigned) > MOST_ASSIGNED || levels < parts_in(assigned)
                + 2 {
                says == Says::Other(Form::Deep)
            } else {
                says matches Says::Either(why, first, second) && why@ == "same-command-name"@
                    && first.at == at && column_says(cx, name@, first.says) && cloned(
                    assigned,
                    *second,
                )
            },
        }
    }
}

/// Whether a name holds times.
pub(super) open spec fn holds_time_of(cx: Cx, name: Seq<char>) -> bool {
    if is_among(cx.scope.defined@, name) || cx.scope.fresh {
        cx.scope.kinds.at(name) == Some(Kind::Time)
    } else {
        catalogued_kind(name) == Some(Kind::Time)
    }
}

/// The last kind that a list of columns gives a name and knows.
pub(super) open spec fn last_known(given: Seq<(String, Option<Kind>)>, name: Seq<char>) -> Option<
    Kind,
>
    decreases given.len(),
{
    if given.len() == 0 {
        None
    } else if given.last().0@ == name && given.last().1 is Some {
        given.last().1
    } else {
        last_known(given.drop_last(), name)
    }
}

/// `!(of != null)`.
#[verifier::prophetic]
pub(super) open spec fn missing_says(at: ByteSpan, of: Part, null: Part, says: Says) -> bool {
    says matches Says::Not(present) && present.at == at && (present.says matches Says::Compare(
        left,
        sign,
        Against::Part(with),
    ) && *left == of && sign == Sign::Ne && cloned(null, *with))
}

/// What is asked of one field of several: a shortcut stays as it is.
#[verifier::prophetic]
pub(super) open spec fn tested(at: ByteSpan, asked: Part, null: Part, test: Part) -> bool {
    if asked.says is Shortcut {
        test == asked
    } else {
        test.at == at && missing_says(at, asked, null, test.says)
    }
}

/// Each of several tests is of the field at its place.
#[verifier::prophetic]
pub(super) open spec fn each_tested(
    at: ByteSpan,
    asked: Seq<Part>,
    null: Part,
    tests: Seq<Part>,
) -> bool {
    tests.len() == asked.len() && forall|i: int|
        0 <= i < tests.len() ==> tested(at, asked[i], null, #[trigger] tests[i])
}

/// `x == null`: `x` is not there; of several fields, every one or one of them.
#[verifier::prophetic]
pub(crate) open(super) spec fn absent_says(
    at: ByteSpan,
    left: Part,
    null: Part,
    says: Says,
) -> bool {
    match left.says {
        Says::Each(all, fields) => if all {
            says matches Says::All(tests) && each_tested(at, fields@, null, tests@)
        } else {
            says matches Says::Any(tests) && each_tested(at, fields@, null, tests@)
        },
        _ => missing_says(at, left, null, says),
    }
}

/// How many parts a part is made of, itself one; a value of a list counts.
pub(super) open spec fn parts_in(of: Part) -> nat
    decreases of,
{
    match of.says {
        Says::All(of) => 1 + parts_of_all(of@),
        Says::Any(of) => 1 + parts_of_all(of@),
        Says::Each(_, of) => 1 + parts_of_all(of@),
        Says::Call(_, _, of) => 1 + parts_of_all(of@),
        Says::Not(of) => 1 + parts_in(*of),
        Says::Minus(of) => 1 + parts_in(*of),
        Says::Path(of, _) => 1 + parts_in(*of),
        Says::Math(a, _, b) => 1 + parts_in(*a) + parts_in(*b),
        Says::Either(_, a, b) => 1 + parts_in(*a) + parts_in(*b),
        Says::Over(_, a, _, b) => 1 + parts_in(*a) + parts_in(*b),
        Says::Choose(a, b, c) => 1 + parts_in(*a) + parts_in(*b) + parts_in(*c),
        Says::Compare(of, _, Against::Part(with)) => 1 + parts_in(*of) + parts_in(*with),
        Says::Compare(of, _, Against::List(values)) => 1 + values@.len() + parts_in(*of),
        _ => 1,
    }
}

/// The parts of several.
pub(super) open spec fn parts_of_all(parts: Seq<Part>) -> nat
    decreases parts,
{
    if parts.len() == 0 {
        0
    } else {
        parts_of_all(parts.drop_last()) + parts_in(parts.last())
    }
}

/// A count as a `u32` holds it.
pub(super) open spec fn capped(n: nat) -> u32 {
    if n < u32::MAX {
        n as u32
    } else {
        u32::MAX
    }
}

/// What an aggregate of a group holds: one that picks a value holds what that value does.
pub(super) open spec fn aggregate_holds(cx: Cx, name: Seq<char>, args: Seq<Part>) -> Option<Kind> {
    if name == "min"@ || name == "max"@ || name == "any"@ || name == "first"@ || name == "last"@
        || name == "newest"@ || name == "oldest"@ || name == "min_by"@ || name == "max_by"@ {
        if args.len() > 0 {
            kind_when(lists_in(cx, args[0]), kind_of_part(args[0]))
        } else {
            None
        }
    } else if name == "any_true"@ || name == "all_true"@ {
        Some(Kind::Bool)
    } else if name == "array_agg"@ || name == "array_agg_distinct"@ {
        Some(Kind::List)
    } else {
        Some(Kind::Number)
    }
}

/// The aggregates over the whole table that one column holds.
pub(super) open spec fn whole_named(name: Seq<char>, count: nat) -> Option<(Whole, bool)> {
    if count == 0 && name == "running_count"@ {
        Some((Whole::Count, true))
    } else if count == 0 && name == "overall_count"@ {
        Some((Whole::Count, false))
    } else if count != 1 {
        None
    } else if name == "running_sum"@ {
        Some((Whole::Sum, true))
    } else if name == "overall_sum"@ {
        Some((Whole::Sum, false))
    } else if name == "overall_min"@ {
        Some((Whole::Min, false))
    } else if name == "overall_max"@ {
        Some((Whole::Max, false))
    } else if name == "overall_avg"@ || name == "overall_mean"@ || name == "overall_average"@ {
        Some((Whole::Mean, false))
    } else {
        None
    }
}

/// The names of the percentages of a sum over the table.
pub(super) open spec fn percent_name(name: Seq<char>) -> bool {
    name == "percent_of_total"@ || name == "running_percent"@
}

/// One window more: of this name, giving this, so far or not, and the column that reads it by
/// its name. Only a count is known to be a number.
pub(super) open spec fn column_put(
    before: Seq<Window>,
    after: Seq<Window>,
    name: Seq<char>,
    gives: Whole,
    so_far: bool,
    says: Says,
) -> bool {
    &&& after.len() == before.len() + 1
    &&& after.drop_last() == before
    &&& after.last().name@ == name
    &&& after.last().gives == gives
    &&& after.last().so_far == so_far
    &&& says matches Says::Column(column, held) && column == after.last().column && held == (Held {
        what: if gives is Count {
            Some(What::Number)
        } else {
            None
        },
        own: false,
    })
}

/// A window is of the first argument, and of nothing where there is none.
#[verifier::prophetic]
pub(super) open spec fn of_first(of: Option<Part>, args: Seq<Part>) -> bool {
    if args.len() == 0 {
        of is None
    } else {
        of matches Some(of) && cloned(args[0], of)
    }
}

/// `percent_of_total(x)` is `x` of the whole sum of `x`; `running_percent(x)` the running sum
/// of it, which is put first.
#[verifier::prophetic]
pub(super) open spec fn percent_says(
    before: Seq<Window>,
    after: Seq<Window>,
    name: Seq<char>,
    at: ByteSpan,
    args: Seq<Part>,
    says: Says,
) -> bool {
    says matches Says::Call(function, called, parts) && function == Function::Percent && called@
        == name && parts@.len() == 2 && parts@[1].at == at && if name == "running_percent"@ {
        &&& parts@[0].at == at
        &&& column_put(before, after.drop_last(), name, Whole::Sum, true, parts@[0].says)
        &&& of_first(after.drop_last().last().of, args)
        &&& column_put(after.drop_last(), after, name, Whole::Sum, false, parts@[1].says)
        &&& of_first(after.last().of, args)
    } else {
        &&& cloned(args[0], parts@[0])
        &&& column_put(before, after, name, Whole::Sum, false, parts@[1].says)
        &&& of_first(after.last().of, args)
    }
}

/// What a call of an aggregate over the table puts with the command, and what stands for it:
/// nothing where the command takes none, where no such function has the name, or where it has
/// other arguments.
#[verifier::prophetic]
pub(super) open spec fn window_put(
    before: Cx,
    after: Cx,
    name: Seq<char>,
    at: ByteSpan,
    args: Seq<Part>,
    says: Option<Says>,
) -> bool {
    if before.windows is None {
        says is None && after == before
    } else if whole_named(name, args.len()) is Some {
        let (gives, so_far) = whole_named(name, args.len())->0;
        &&& after == (Cx { windows: after.windows, ..before })
        &&& after.windows is Some
        &&& says matches Some(says) && column_put(
            before.windows->0@,
            after.windows->0@,
            name,
            gives,
            so_far,
            says,
        )
        &&& of_first(after.windows->0@.last().of, args)
    } else if percent_name(name) && args.len() == 1 {
        &&& after == (Cx { windows: after.windows, ..before })
        &&& after.windows is Some
        &&& says matches Some(says) && percent_says(
            before.windows->0@,
            after.windows->0@,
            name,
            at,
            args,
            says,
        )
    } else {
        says is None && after == before
    }
}

} // verus!
