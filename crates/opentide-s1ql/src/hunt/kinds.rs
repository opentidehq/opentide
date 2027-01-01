//! What the forms of a hunt give, and what a name stands for, as the reader of a hunt is proved
//! to say it ([`context`](super::context)).
use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::context::{Cx, Kind, Lists, MOST_ASSIGNED, Scope, is_among};
use super::seen_to::{mentions, reads_window, some_mentions};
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
        Kind::Number | Kind::Sure => Some(What::Number),
        Kind::Text => Some(What::Text),
        Kind::Bool => Some(What::Bool),
        Kind::Time => Some(What::Time),
        Kind::List | Kind::Mixed => None,
    }
}

/// What is known of a value that is one of two kinds: a number that one side may give as a
/// text is such a number, and two kinds else agree where they are one.
pub(super) open spec fn agreeing(a: Kind, b: Kind) -> Option<Kind> {
    if (a is Number && b is Sure) || (a is Sure && b is Number) {
        Some(Kind::Number)
    } else if a == b {
        Some(a)
    } else {
        None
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

/// What an expression of lists and of what a module says of it holds, where `sure` says that
/// a number of it is never `NaN` or `Infinity`.
pub(super) open spec fn kind_when(lists: Lists, what: Option<What>, sure: bool) -> Option<Kind> {
    match lists {
        Lists::All => Some(Kind::List),
        Lists::Some => Some(Kind::Mixed),
        Lists::None | Lists::Null => match what {
            Some(what) => Some(
                if what is Number && sure {
                    Kind::Sure
                } else {
                    kind_of_what(what)
                },
            ),
            None => None,
        },
    }
}

/// What is known whatever the windows say: a list, a kind that is no number, or nothing.
pub(super) open spec fn kind_shape(lists: Lists, what: Option<What>, r: Option<Kind>) -> bool {
    ||| r == kind_when(lists, what, false)
    ||| r == kind_when(lists, what, true)
}

// ---- Numbers that are never `NaN`
/// The windows of the command being read.
pub(super) open spec fn windows_of(cx: Cx) -> Seq<Window> {
    match cx.windows {
        Some(windows) => windows@,
        None => Seq::empty(),
    }
}

/// Whether each window reads only those before it, which [`seen_to`](super::seen_to) asks of
/// every hunt that is given.
pub(super) open spec fn windows_ordered(of: Seq<Window>) -> bool {
    forall|k: int, j: int|
        0 <= k < of.len() && 0 <= j < of.len() && #[trigger] reads_window(of, k, j) ==> j < k
}

/// The place of the first of the first `n` windows whose column has this name.
pub(super) open spec fn first_window(of: Seq<Window>, n: int, name: Seq<char>) -> Option<int>
    decreases n,
{
    if n <= 0 {
        None
    } else {
        match first_window(of, n - 1, name) {
            Some(k) => Some(k),
            None => if n - 1 < of.len() && of[n - 1].column@ == name {
                Some(n - 1)
            } else {
                None
            },
        }
    }
}

/// A window that is found is one of the first `n`, and of the name; where none is, none of
/// them has the name.
pub(super) proof fn lemma_first_window(of: Seq<Window>, n: int, name: Seq<char>)
    ensures
        first_window(of, n, name) matches Some(k) ==> 0 <= k < n && k < of.len() && of[k].column@
            == name,
        first_window(of, n, name) is None ==> forall|j: int|
            0 <= j < n && j < of.len() ==> (#[trigger] of[j]).column@ != name,
    decreases n,
{
    if n > 0 {
        lemma_first_window(of, n - 1, name);
    }
}

/// A window that is found among the first `m` is the one found among more.
pub(super) proof fn lemma_first_window_kept(of: Seq<Window>, m: int, n: int, name: Seq<char>)
    requires
        m <= n,
        first_window(of, m, name) is Some,
    ensures
        first_window(of, n, name) == first_window(of, m, name),
    decreases n - m,
{
    if n > m {
        lemma_first_window_kept(of, m, n - 1, name);
    }
}

/// Where no window from `k` on has the name, the first of `n` is the first of `k`.
pub(super) proof fn lemma_first_window_before(of: Seq<Window>, k: int, n: int, name: Seq<char>)
    requires
        0 <= k <= n <= of.len(),
        forall|j: int| k <= j < of.len() ==> (#[trigger] of[j]).column@ != name,
    ensures
        first_window(of, n, name) == first_window(of, k, name),
    decreases n - k,
{
    if n > k {
        assert(of[n - 1].column@ != name);
        lemma_first_window_before(of, k, n - 1, name);
    }
}

/// Whether what gives a number never gives `NaN` or `Infinity`, where a column is looked for
/// among the first `n` windows:
/// - `-x`: a number that is written;
/// - arithmetic, and a function that reads a text or an array as numbers: no;
/// - `min` and `max` of two: where both are; another call: yes;
/// - `a ? b : c` and two readings: where both are; a column: as [`sure_column_in`] says.
pub(super) open spec fn sure_in(cx: Cx, of: Part, n: int) -> bool
    decreases n, 0nat, of,
{
    match of.says {
        Says::Minus(of) => of.says matches Says::Literal(Literal::Number(_)),
        Says::Math(_, _, _) => false,
        Says::Call(f, _, args) => match f {
            Function::Number | Function::ListSum | Function::ListMean => false,
            Function::ListMin | Function::ListMax => false,
            Function::Min | Function::Max => forall|i: int|
                0 <= i < args@.len() ==> sure_in(cx, #[trigger] args@[i], n),
            _ => true,
        },
        Says::Choose(_, a, b) => sure_in(cx, *a, n) && sure_in(cx, *b, n),
        Says::Either(_, a, b) => sure_in(cx, *a, n) && sure_in(cx, *b, n),
        Says::Column(name, held) => match first_window(windows_of(cx), n, name@) {
            // One of a window: a count, or a window of numbers, which reads only those
            // before it.
            Some(k) => {
                let window = windows_of(cx)[k];
                window.gives is Count || (window.of is Some && 0 <= k < n && match kind_when(
                    lists_in(cx, window.of->0),
                    kind_of_part(window.of->0),
                    sure_in(cx, window.of->0, k),
                ) {
                    Some(Kind::Sure) => true,
                    Some(Kind::Time) => true,
                    _ => false,
                })
            },
            None => sure_elsewhere(cx, name@, held),
        },
        _ => true,
    }
}

/// The same of a column that is of no window:
/// - one of an aggregate of the `group` being read: as that says;
/// - a field of the event: where it is a number;
/// - a column of a command: where that says so.
pub(super) open spec fn sure_elsewhere(cx: Cx, name: Seq<char>, held: Held) -> bool {
    if cx.group is Some && cx.group->0.lists.at(name) is Some {
        is_among(cx.group->0.sure@, name)
    } else if !cx.scope.fresh && !is_among(cx.scope.defined@, name) {
        held.what == Some(What::Number)
    } else {
        cx.scope.kinds.at(name) == Some(Kind::Sure)
    }
}

/// Whether the values of an expression are surely numbers or null: its kind is that of such a
/// number, or of a time.
pub(super) open spec fn numbers_in(cx: Cx, of: Part, n: int) -> bool {
    match kind_when(lists_in(cx, of), kind_of_part(of), sure_in(cx, of, n)) {
        Some(Kind::Sure) => true,
        Some(Kind::Time) => true,
        _ => false,
    }
}

/// The same of a column: of a window, or else [`sure_elsewhere`].
pub(super) open spec fn sure_column_in(cx: Cx, name: Seq<char>, held: Held, n: int) -> bool {
    match first_window(windows_of(cx), n, name) {
        Some(k) => {
            let window = windows_of(cx)[k];
            window.gives is Count || (window.of is Some && numbers_in(cx, window.of->0, k))
        },
        None => sure_elsewhere(cx, name, held),
    }
}

/// What an expression is known to hold.
pub(super) open spec fn kind_in(cx: Cx, of: Part) -> Option<Kind> {
    kind_when(lists_in(cx, of), kind_of_part(of), sure_in(cx, of, windows_of(cx).len() as int))
}

/// Whether the values of an expression are surely numbers or null, of all the windows.
pub(super) open spec fn numbers_of(cx: Cx, of: Part) -> bool {
    numbers_in(cx, of, windows_of(cx).len() as int)
}

/// An expression that reads no column of the windows from `k` on is as sure among the first
/// `k` as among more.
pub(super) proof fn lemma_sure_before(cx: Cx, of: Part, k: int, n: int)
    requires
        0 <= k <= n <= windows_of(cx).len(),
        forall|j: int|
            k <= j < windows_of(cx).len() ==> !mentions(of, (#[trigger] windows_of(cx)[j]).column@),
    ensures
        sure_in(cx, of, n) == sure_in(cx, of, k),
    decreases of,
{
    let windows = windows_of(cx);
    match of.says {
        Says::Call(_, _, args) => {
            assert forall|i: int| 0 <= i < args@.len() implies sure_in(cx, #[trigger] args@[i], n)
                == sure_in(cx, args@[i], k) by {
                assert forall|j: int| k <= j < windows.len() implies !mentions(
                    args@[i],
                    (#[trigger] windows[j]).column@,
                ) by {
                    if mentions(args@[i], windows[j].column@) {
                        assert(some_mentions(args@, windows[j].column@));
                    }
                    assert(!mentions(of, windows[j].column@));
                }
                lemma_sure_before(cx, args@[i], k, n);
            }
        },
        Says::Choose(_, a, b) => {
            assert forall|j: int| k <= j < windows.len() implies !mentions(
                *a,
                (#[trigger] windows[j]).column@,
            ) && !mentions(*b, windows[j].column@) by {
                assert(!mentions(of, windows[j].column@));
            }
            lemma_sure_before(cx, *a, k, n);
            lemma_sure_before(cx, *b, k, n);
        },
        Says::Either(_, a, b) => {
            assert forall|j: int| k <= j < windows.len() implies !mentions(
                *a,
                (#[trigger] windows[j]).column@,
            ) && !mentions(*b, windows[j].column@) by {
                assert(!mentions(of, windows[j].column@));
            }
            lemma_sure_before(cx, *a, k, n);
            lemma_sure_before(cx, *b, k, n);
        },
        Says::Column(name, _) => {
            assert forall|j: int| k <= j < windows.len() implies (#[trigger] windows[j]).column@
                != name@ by {
                assert(!mentions(of, windows[j].column@));
            }
            lemma_first_window(windows, k, name@);
            lemma_first_window_before(windows, k, n, name@);
        },
        _ => {},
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
        Function::Has | Function::IsText => Some(What::Bool),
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

/// Whether reading a name keeps it with the fields that the events have: it is read of the
/// event, by no parameter of a function and by no name that the same `let` has assigned.
pub(super) open spec fn stores(cx: Cx, name: Seq<char>) -> bool {
    &&& cx.hunt
    &&& !(name.len() > 0 && name[0] == '$')
    &&& !is_among(cx.params@, name)
    &&& cx.assigned.at(name) is None
    &&& !cx.scope.fresh
    &&& !is_among(cx.scope.defined@, name)
}

/// Reading a name changes nothing of what is known, but the names that are kept.
pub(crate) open(super) spec fn name_kept(before: Cx, after: Cx, name: String) -> bool {
    &&& after == (Cx { scope: after.scope, ..before })
    &&& after.scope == (Scope { stored: after.scope.stored, ..before.scope })
    &&& after.scope.stored@ == if stores(before, name@) {
        before.scope.stored@.push(name)
    } else {
        before.scope.stored@
    }
}

/// What reading an assigned value again costs: its parts, or its levels where they are fewer.
pub(super) open spec fn again(of: Part) -> u32 {
    if capped(parts_in(of)) <= levels_in(of) {
        capped(parts_in(of))
    } else {
        levels_in(of)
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
            Some(assigned) => if parts_in(assigned) > MOST_ASSIGNED || levels < again(assigned)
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

/// The greater of two.
pub(super) open spec fn greater(a: u32, b: u32) -> u32 {
    if a >= b {
        a
    } else {
        b
    }
}

/// A count with more, which stops at the largest.
pub(super) open spec fn more(levels: u32, by: u32) -> u32 {
    capped((levels + by) as nat)
}

/// How many levels of the module a function is around its argument.
pub(crate) open spec fn around_of(of: Function) -> u32 {
    match of {
        Function::Min | Function::Max | Function::Number => 9,
        Function::Text => 6,
        Function::Bool => 5,
        _ => 4,
    }
}

/// How many levels of the module a small value is: what reading it costs, but that a choice
/// and its test are counted as they are written.
pub(super) open spec fn levels_in(of: Part) -> u32
    decreases of,
{
    match of.says {
        Says::Choose(when, a, b) => greater(
            more(greater(levels_in(*when), levels_in(*a)), 3),
            more(levels_in(*b), 1),
        ),
        Says::Either(_, a, b) => more(greater(levels_in(*a), levels_in(*b)), 2),
        Says::Compare(of, _, Against::Part(with)) => more(
            greater(levels_in(*of), levels_in(*with)),
            4,
        ),
        Says::Not(of) => more(levels_in(*of), 1),
        Says::Call(f, _, args) => more(levels_most(args@), around_of(f)),
        Says::Column(_, _) | Says::Field(_) | Says::Literal(_) => 1,
        _ => capped(capped(parts_in(of)) as nat * 4),
    }
}

/// The most of several, and 0 of none.
pub(super) open spec fn levels_most(parts: Seq<Part>) -> u32
    decreases parts,
{
    if parts.len() == 0 {
        0
    } else {
        greater(levels_most(parts.drop_last()), levels_in(parts.last()))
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

/// What an aggregate of a group holds: one that picks a value holds what that value does,
/// but that `min` and `max` of no value are `NaN`.
pub(super) open spec fn aggregate_holds(cx: Cx, name: Seq<char>, args: Seq<Part>) -> Option<Kind> {
    if name == "min"@ || name == "max"@ {
        if args.len() > 0 {
            match kind_in(cx, args[0]) {
                Some(Kind::Sure) => Some(Kind::Number),
                kind => kind,
            }
        } else {
            None
        }
    } else if name == "any"@ || name == "first"@ || name == "last"@ || name == "newest"@ || name
        == "oldest"@ || name == "min_by"@ || name == "max_by"@ {
        if args.len() > 0 {
            kind_in(cx, args[0])
        } else {
            None
        }
    } else if name == "any_true"@ || name == "all_true"@ {
        Some(Kind::Bool)
    } else if name == "array_agg"@ || name == "array_agg_distinct"@ {
        Some(Kind::List)
    } else if name == "count"@ || name == "estimate_distinct"@ {
        Some(Kind::Sure)
    } else if name == "sum"@ && (forall|i: int|
        0 <= i < args.len() ==> numbers_of(cx, #[trigger] args[i])) {
        Some(Kind::Sure)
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

// ---- The parts that are written around a window
/// A number as it is written.
pub(super) open spec fn number_part(of: Part, at: ByteSpan, digits: Seq<char>) -> bool {
    of.at == at && (of.says matches Says::Literal(Literal::Number(written)) && written@ == digits)
}

/// `null`.
pub(super) open spec fn null_part(of: Part, at: ByteSpan) -> bool {
    of == (Part { at, says: Says::Literal(Literal::Null) })
}

/// `number("NaN")`.
pub(super) open spec fn nan_part(of: Part, at: ByteSpan) -> bool {
    &&& of.at == at
    &&& of.says matches Says::Call(function, name, args) && function == Function::Number && name@
        == "number"@ && args@.len() == 1 && args@[0].at == at && (
    args@[0].says matches Says::Literal(Literal::Text(text)) && text@ == "NaN"@)
}

/// `abs(null)`.
pub(super) open spec fn no_number_part(of: Part, at: ByteSpan) -> bool {
    &&& of.at == at
    &&& of.says matches Says::Call(function, name, args) && function == Function::Abs && name@
        == "abs"@ && args@.len() == 1 && null_part(args@[0], at)
}

/// `is_text(value)`.
pub(super) open spec fn is_text_part(of: Part, at: ByteSpan, value: Part) -> bool {
    &&& of.at == at
    &&& of.says matches Says::Call(function, name, args) && function == Function::IsText && name@
        == "is_text"@ && args@.len() == 1 && args@[0] == value
}

/// `when ? then : other`, where its condition is.
pub(super) open spec fn choose_part(of: Part, when: Part, then: Part, other: Part) -> bool {
    &&& of.at == when.at
    &&& of.says matches Says::Choose(a, b, c) && *a == when && *b == then && *c == other
}

/// `left == right`, where `left` is.
pub(super) open spec fn equals_part(of: Part, left: Part, right: Part) -> bool {
    &&& of.at == left.at
    &&& of.says matches Says::Compare(a, sign, Against::Part(b)) && *a == left && sign == Sign::Eq
        && *b == right
}

/// Two readings, where the first is.
pub(super) open spec fn either_part(of: Part, name: Seq<char>, first: Part, second: Part) -> bool {
    &&& of.at == first.at
    &&& of.says matches Says::Either(why, a, b) && why@ == name && *a == first && *b == second
}

/// `value` as a part of `whole`: where `whole == 0`, two readings, `abs(null)` or
/// `value / whole`, and else the percentage.
#[verifier::prophetic]
pub(super) open spec fn percent_part(
    of: Part,
    name: Seq<char>,
    at: ByteSpan,
    value: Part,
    whole: Part,
) -> bool {
    &&& of.at == whole.at
    &&& of.says matches Says::Choose(is_zero, of_zero, percent) && (is_zero.at == whole.at && (
    is_zero.says matches Says::Compare(a, sign, Against::Part(b)) && sign == Sign::Eq && cloned(
        whole,
        *a,
    ) && number_part(*b, at, "0"@))) && (of_zero.at == at && (of_zero.says matches Says::Either(
        why,
        nothing,
        quotient,
    ) && why@ == "percent-of-zero"@ && no_number_part(*nothing, at) && quotient.at == at && (
    quotient.says matches Says::Math(top, over, bottom) && over == Math::Over && cloned(value, *top)
        && cloned(whole, *bottom)))) && (percent.at == at && (percent.says matches Says::Call(
        function,
        called,
        args,
    ) && function == Function::Percent && called@ == name && args@.len() == 2 && args@[0] == value
        && args@[1] == whole))
}

/// What a module says of the column of a window: a count, a sum and a mean are numbers, and
/// the least and the greatest of numbers are.
pub(super) open spec fn window_what(cx: Cx, gives: Whole, of: Option<Part>) -> Option<What> {
    if gives is Min || gives is Max {
        if of is Some && numbers_of(cx, of->0) {
            Some(What::Number)
        } else {
            None
        }
    } else {
        Some(What::Number)
    }
}

/// One window more: of this name, giving this of that, so far or not, and the column that
/// reads it by its name.
#[verifier::prophetic]
pub(super) open spec fn column_added(
    before: Cx,
    after: Cx,
    name: Seq<char>,
    gives: Whole,
    of: Option<Part>,
    so_far: bool,
    says: Says,
) -> bool {
    let (was, now) = (windows_of(before), windows_of(after));
    &&& before.windows is Some
    &&& after == (Cx { windows: after.windows, ..before })
    &&& after.windows is Some
    &&& now.len() == was.len() + 1
    &&& now.drop_last() == was
    &&& now.last().name@ == name
    &&& now.last().gives == gives
    &&& now.last().so_far == so_far
    &&& match of {
        Some(of) => now.last().of matches Some(copy) && cloned(of, copy),
        None => now.last().of is None,
    }
    &&& says matches Says::Column(column, held) && column == now.last().column && !held.own && (
    held.what == Some(What::Number) || (held.what is None && (gives is Min || gives is Max))) && (
    windows_ordered(was) ==> held.what == window_what(before, gives, of))
}

/// Whether a value of this kind is no text.
pub(super) open spec fn no_text(kind: Option<Kind>) -> bool {
    match kind {
        Some(Kind::Sure) => true,
        Some(Kind::Time) => true,
        Some(Kind::Bool) => true,
        Some(Kind::List) => true,
        _ => false,
    }
}

/// `is_text(x) ? 1 : 0`, of a copy of the value.
#[verifier::prophetic]
pub(super) open spec fn text_flag(flag: Part, at: ByteSpan, of: Part) -> bool {
    &&& flag.at == at
    &&& flag.says matches Says::Choose(test, one, none) && test.at == at && (
    test.says matches Says::Call(function, name, args) && function == Function::IsText && name@
        == "is_text"@ && args@.len() == 1 && cloned(of, args@[0])) && number_part(*one, at, "1"@)
        && number_part(*none, at, "0"@)
}

/// The column that counts the texts among the values is put with the windows, and what is
/// computed stands only where the count, which one reading takes for 0, is 0: else `NaN`.
#[verifier::prophetic]
pub(super) open spec fn texts_counted(
    before: Cx,
    after: Cx,
    name: Seq<char>,
    of: Part,
    so_far: bool,
    made: Part,
    r: Part,
) -> bool {
    let (was, now) = (windows_of(before), windows_of(after));
    let at = made.at;
    &&& before.windows is Some
    &&& after == (Cx { windows: after.windows, ..before })
    &&& after.windows is Some
    &&& now.len() == was.len() + 1
    &&& now.drop_last() == was
    &&& now.last().name@ == name
    &&& now.last().gives == Whole::Sum
    &&& now.last().so_far == so_far
    &&& now.last().of matches Some(copy) && exists|flag: Part|
        text_flag(flag, at, of) && #[trigger] cloned(flag, copy)
    &&& r.at == at
    &&& r.says matches Says::Choose(none, then, other) && *then == made && nan_part(*other, at)
        && none.at == at && (none.says matches Says::Compare(counted, sign, Against::Part(zero))
        && sign == Sign::Eq && number_part(*zero, at, "0"@) && counted.at == at && (
    counted.says matches Says::Either(why, first, texts) && why@ == "window-of-text"@
        && number_part(*first, at, "0"@) && texts.at == at && (texts.says matches Says::Column(
        column,
        held,
    ) && column == now.last().column && held == (Held { what: Some(What::Number), own: false }))))
}

/// What is computed of the table where a text may be among the values that it reads: where
/// the value is no text, what is made; else [`texts_counted`]. Which of the two it is, is known
/// where the windows read only those before them.
#[verifier::prophetic]
pub(super) open spec fn texts_out(
    before: Cx,
    after: Cx,
    name: Seq<char>,
    of: Part,
    so_far: bool,
    made: Part,
    r: Option<Part>,
) -> bool {
    &&& {
        ||| r == Some(made) && after == before
        ||| r is None && after == before && before.windows is None
        ||| r is Some && texts_counted(before, after, name, of, so_far, made, r->0)
    }
    &&& windows_ordered(windows_of(before)) ==> if no_text(kind_in(before, of)) {
        r == Some(made) && after == before
    } else if before.windows is None {
        r is None && after == before
    } else {
        r is Some && texts_counted(before, after, name, of, so_far, made, r->0)
    }
}

/// `x == null ? nothing : x` of the column of a mean, a least or a greatest, where nothing is
/// two readings, `abs(null)` or `NaN`.
#[verifier::prophetic]
pub(super) open spec fn of_nothing(made: Part, at: ByteSpan, held: Part) -> bool {
    made.says matches Says::Choose(none, open, other) && made.at == none.at && *other == held
        && none.at == at && (exists|left: Part, null: Part| #[trigger]
        cloned(held, left) && null_part(null, at) && #[trigger] absent_says(
            at,
            left,
            null,
            none.says,
        )) && open.at == at && (open.says matches Says::Either(why, nothing, nan) && why@
        == "window-of-nothing"@ && no_number_part(*nothing, at) && nan_part(*nan, at))
}

/// Whether the values of a kind are of one order, which the reference gives: numbers that are never
/// `NaN`, texts, or none of them.
pub(super) open spec fn one_order(kind: Option<Kind>) -> bool {
    kind matches Some(kind) && kind != Kind::Mixed && kind != Kind::Number
}

/// What is open of the order of a value: where `NaN` stands among numbers, or where texts do.
pub(super) open spec fn why_ordered(kind: Option<Kind>) -> Seq<char> {
    if kind == Some(Kind::Number) {
        "order-of-nan"@
    } else {
        "order-of-texts"@
    }
}

/// The key that a sort takes first for a value that may be a number or a text, `NaN` being one: two
/// readings, 0 for all, or 0 for a text, 1 for another value and the null of `abs` for none.
#[verifier::prophetic]
pub(super) open spec fn sorted_first(value: Part, asks: Seq<char>, first: Part) -> bool {
    let at = value.at;
    first.at == at && (first.says matches Says::Either(why, all, texts) && why@ == asks
        && number_part(*all, at, "0"@) && texts.at == at && (texts.says matches Says::Choose(
        text,
        zero,
        other,
    ) && text.at == at && (text.says matches Says::Call(function, name, args) && function
        == Function::IsText && name@ == "is_text"@ && args@.len() == 1 && cloned(value, args@[0]))
        && number_part(*zero, at, "0"@) && other.at == at && (other.says matches Says::Choose(
        absent,
        nothing,
        one,
    ) && absent.at == at && (exists|left: Part, null: Part| #[trigger]
        cloned(value, left) && null_part(null, at) && #[trigger] absent_says(
            at,
            left,
            null,
            absent.says,
        )) && no_number_part(*nothing, at) && number_part(*one, at, "1"@))))
}

/// What is computed of the column of a window, read as `held`.
#[verifier::prophetic]
pub(super) open spec fn made_of(gives: Whole, made: Part, at: ByteSpan, held: Part) -> bool {
    if gives is Mean || gives is Min || gives is Max {
        of_nothing(made, at, held)
    } else {
        made == held
    }
}

/// A window of a count, a sum, a mean, a least or a greatest: one column, and over a value
/// what [`texts_out`] says.
#[verifier::prophetic]
pub(super) open spec fn whole_put(
    before: Cx,
    after: Cx,
    name: Seq<char>,
    at: ByteSpan,
    args: Seq<Part>,
    gives: Whole,
    so_far: bool,
    says: Says,
) -> bool {
    if args.len() == 0 {
        column_added(before, after, name, gives, None, so_far, says)
    } else {
        exists|mid: Cx, held: Says, made: Part, r: Part|
            {
                &&& #[trigger] column_added(before, mid, name, gives, Some(args[0]), so_far, held)
                &&& made_of(gives, made, at, Part { at, says: held })
                &&& #[trigger] texts_out(mid, after, name, args[0], so_far, made, Some(r))
                &&& says == r.says
            }
    }
}

/// `percent_of_total(x)` is `x` of the whole sum of `x`; `running_percent(x)` the running sum
/// of it, which is put first. A value of more than 100 parts is not written twice.
#[verifier::prophetic]
pub(super) open spec fn percent_put(
    before: Cx,
    after: Cx,
    name: Seq<char>,
    at: ByteSpan,
    value: Part,
    says: Says,
) -> bool {
    if name != "running_percent"@ && parts_in(value) > 100 {
        says == Says::Other(Form::Deep) && after == before
    } else {
        exists|mid: Cx, whole_cx: Cx, part_of: Says, whole: Says, made: Part, r: Part|
            {
                &&& if name == "running_percent"@ {
                    column_added(before, mid, name, Whole::Sum, Some(value), true, part_of)
                } else {
                    mid == before && exists|copy: Part| #[trigger]
                        cloned(value, copy) && part_of == copy.says
                }
                &&& #[trigger] column_added(
                    mid,
                    whole_cx,
                    name,
                    Whole::Sum,
                    Some(value),
                    false,
                    whole,
                )
                &&& #[trigger] percent_part(
                    made,
                    name,
                    at,
                    Part { at, says: part_of },
                    Part { at, says: whole },
                )
                &&& #[trigger] texts_out(whole_cx, after, name, value, false, made, Some(r))
                &&& says == r.says
            }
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
        says matches Some(says) && whole_put(before, after, name, at, args, gives, so_far, says)
    } else if percent_name(name) && args.len() == 1 {
        says matches Some(says) && percent_put(before, after, name, at, args[0], says)
    } else {
        says is None && after == before
    }
}

} // verus!
