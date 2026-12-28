//! The functions of the core table (specs/mir.md, "Functions").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::aggregate::total;
#[cfg(verus_keep_ghost)]
use crate::coded::{Coding, decoded};
#[cfg(verus_keep_ghost)]
use crate::dated::{format_time, parse_time};
#[cfg(verus_keep_ghost)]
use crate::digest::hash;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::exact::RealFunction;
#[cfg(verus_keep_ghost)]
use crate::grammar::read_json;
use crate::json::*;
use crate::module::{CaptureGroup, Function};
use crate::number::*;
#[cfg(verus_keep_ghost)]
use crate::perl::number_of;
#[cfg(verus_keep_ghost)]
use crate::test::has_key;
use crate::text::*;
#[cfg(verus_keep_ghost)]
use crate::unicode::{unicode_lower, unicode_space, unicode_upper};
use crate::value::*;
use crate::words::*;

verus! {

/// Items in the order `by` gives, those tied as they stood.
pub open spec fn sorted<T>(items: Seq<T>, by: spec_fn(T, T) -> Order) -> Seq<T>
    decreases items.len(),
{
    if items.len() == 0 {
        items
    } else {
        placed(sorted(items.drop_last(), by), items.last(), by)
    }
}

/// The items, already in order, with one more behind those it is tied with.
pub open spec fn placed<T>(items: Seq<T>, x: T, by: spec_fn(T, T) -> Order) -> Seq<T>
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        placed(items.drop_last(), x, by).push(items.last())
    } else {
        items.push(x)
    }
}

/// The values "without repeats", the first of each kept.
pub open spec fn different(items: Seq<Value>) -> Seq<Value>
    decreases items.len(),
{
    if items.len() == 0 {
        items
    } else {
        let before = different(items.drop_last());
        if has_key(before, items.last()) {
            before
        } else {
            before.push(items.last())
        }
    }
}

/// The least of some values, or the greatest; the first of those tied.
pub open spec fn extreme(items: Seq<Value>, greatest: bool) -> Value
    decreases items.len(),
{
    if items.len() == 0 {
        Value::Missing
    } else if items.len() == 1 {
        items[0]
    } else {
        let best = extreme(items.drop_last(), greatest);
        let stands = keys(key(items.last()), key(best));
        if (greatest && stands is After) || (!greatest && stands is Before) {
            items.last()
        } else {
            best
        }
    }
}

/// Those that are not `missing`.
pub open spec fn present(items: Seq<Value>) -> Seq<Value> {
    items.filter(|v: Value| !(v is Missing))
}

/// Every value as an operand, `None` when one is none.
pub open spec fn operands(items: Seq<Value>) -> Option<Seq<Value>>
    decreases items.len(),
{
    if items.len() == 0 {
        Some(Seq::empty())
    } else {
        match (operands(items.drop_last()), operand(items.last())) {
            (Some(done), Some(v)) => Some(done.push(v)),
            _ => None,
        }
    }
}

/// The sum of a list, added "exactly and rounded once": "`missing` for an empty
/// list and for one with an element that is no number".
pub open spec fn list_sum(items: Seq<Value>) -> Value {
    match operands(items) {
        Some(all) if all.len() > 0 => total(all),
        _ => Value::Missing,
    }
}

/// All values as texts, `None` when one has none.
pub open spec fn all_texts(items: Seq<Value>) -> Option<Seq<Text>>
    decreases items.len(),
{
    if items.len() == 0 {
        Some(Seq::empty())
    } else {
        match (all_texts(items.drop_last()), as_text(items.last())) {
            (Some(done), Some(s)) => Some(done.push(s)),
            _ => None,
        }
    }
}

/// How many units a character takes.
pub open spec fn unit_len(c: char, unit: TextUnit) -> nat {
    let n = c as u32;
    match unit {
        TextUnit::Char => 1,
        TextUnit::Utf16 => if n < 0x1_0000 {
            1
        } else {
            2
        },
        TextUnit::Byte => if n < 0x80 {
            1
        } else if n < 0x800 {
            2
        } else if n < 0x1_0000 {
            3
        } else {
            4
        },
    }
}

/// How many units a text takes.
pub open spec fn length(s: Text, unit: TextUnit) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        length(s.drop_last(), unit) + unit_len(s.last(), unit)
    }
}

/// The characters that lie whole between two places, counted in units.
pub open spec fn between(s: Text, unit: TextUnit, start: int, stop: int) -> Text
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else {
        let before = between(s.drop_last(), unit, start, stop);
        if start <= length(s.drop_last(), unit) && length(s, unit) <= stop {
            before.push(s.last())
        } else {
            before
        }
    }
}

/// Without the characters `of` says at the start.
pub open spec fn trimmed_start(s: Text, of: spec_fn(char) -> bool) -> Text
    decreases s.len(),
{
    if s.len() > 0 && of(s[0]) {
        trimmed_start(s.skip(1), of)
    } else {
        s
    }
}

/// And at the end.
pub open spec fn trimmed_end(s: Text, of: spec_fn(char) -> bool) -> Text
    decreases s.len(),
{
    if s.len() > 0 && of(s.last()) {
        trimmed_end(s.drop_last(), of)
    } else {
        s
    }
}

/// How long the shortest start of a text is that is the value but for letter
/// case, from `n` characters on.
pub open spec fn alike(s: Text, v: Text, case: Case, n: nat) -> Option<nat>
    decreases s.len() + 1 - n,
{
    if n > s.len() {
        None
    } else if fold(case, s.take(n as int)) == fold(case, v) {
        Some(n)
    } else {
        alike(s, v, case, n + 1)
    }
}

/// The text with a value for each occurrence of another, or for the first.
pub open spec fn swapped(s: Text, what: Text, new: Text, case: Case, first: bool) -> Text
    decreases s.len(),
{
    if s.len() == 0 || what.len() == 0 {
        s
    } else {
        match alike(s, what, case, 1) {
            Some(n) if 0 < n <= s.len() => new + if first {
                s.skip(n as int)
            } else {
                swapped(s.skip(n as int), what, new, case, first)
            },
            _ => seq![s[0]] + swapped(s.skip(1), what, new, case, first),
        }
    }
}

/// What a match holds under a group's name.
pub open spec fn named_group(m: Match, name: Text) -> Option<Text> {
    match number_of(m.names, name) {
        Some(n) => numbered_group(m, n),
        None => None,
    }
}

/// Or under its number.
pub open spec fn numbered_group(m: Match, n: nat) -> Option<Text> {
    if n < m.groups.len() {
        m.groups[n as int]
    } else {
        None
    }
}

/// "`$1` and `${name}` in `new` are groups and `$$` is a dollar sign"; one
/// that matched nothing is the empty text.
pub open spec fn filled(new: Text, m: Match) -> Text
    decreases new.len(),
{
    if new.len() == 0 {
        new
    } else if new.len() >= 2 && new[0] == '$' && new[1] == '$' {
        seq!['$'] + filled(new.skip(2), m)
    } else if new.len() >= 2 && new[0] == '$' && '0' <= new[1] && new[1] <= '9' {
        group_text(numbered_group(m, (new[1] as int - 48) as nat)) + filled(new.skip(2), m)
    } else if new.len() >= 2 && new[0] == '$' && new[1] == '{' && find(new, seq!['}'], 2) is Some {
        let end = find(new, seq!['}'], 2)->0;
        if 2 < end < new.len() {
            let name = new.subrange(2, end as int);
            let held = if leading(name) == name.len() {
                numbered_group(m, digits_value(name))
            } else {
                named_group(m, name)
            };
            group_text(held) + filled(new.skip(end as int + 1), m)
        } else {
            seq!['$'] + filled(new.skip(1), m)
        }
    } else {
        seq![new[0]] + filled(new.skip(1), m)
    }
}

/// A group's text, empty when it has none.
pub open spec fn group_text(g: Option<Text>) -> Text {
    match g {
        Some(s) => s,
        None => Seq::empty(),
    }
}

/// The text from `at` on with each match replaced, or the first.
pub open spec fn rewritten(s: Text, found: Seq<Match>, new: Text, at: nat, first: bool) -> Text
    decreases found.len(),
{
    if found.len() == 0 || !(at <= found[0].start <= found[0].end <= s.len()) {
        if at <= s.len() {
            s.skip(at as int)
        } else {
            Seq::empty()
        }
    } else {
        let m = found[0];
        s.subrange(at as int, m.start as int) + filled(new, m) + if first {
            s.skip(m.end as int)
        } else {
            rewritten(s, found.skip(1), new, m.end, first)
        }
    }
}

/// The texts a group holds, match by match, without those that hold none.
pub open spec fn captured(found: Seq<Match>, group: CaptureGroup) -> Seq<Value>
    decreases found.len(),
{
    if found.len() == 0 {
        Seq::empty()
    } else {
        let before = captured(found.drop_last(), group);
        match group_of(found.last(), group) {
            Some(s) => before.push(Value::Str(s)),
            None => before,
        }
    }
}

/// What one match holds.
pub open spec fn group_of(m: Match, group: CaptureGroup) -> Option<Text> {
    match group {
        CaptureGroup::Number(n) => numbered_group(m, n),
        CaptureGroup::Name(name) => named_group(m, name),
        CaptureGroup::Named => None,
    }
}

/// "A map of all named groups. […] A named group that holds nothing is not in
/// its map, or with `empty` is an empty text there."
pub open spec fn all_named(m: Match, names: Seq<(Text, nat)>, empty: bool) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        Seq::empty()
    } else {
        let before = all_named(m, names.drop_last(), empty);
        match numbered_group(m, names.last().1) {
            Some(s) => with(before, names.last().0, Value::Str(s)),
            None => if empty {
                with(before, names.last().0, Value::Str(Seq::empty()))
            } else {
                before
            },
        }
    }
}

/// The map of each match.
pub open spec fn each_named(found: Seq<Match>, empty: bool) -> Seq<Value> {
    found.map_values(|m: Match| Value::Map(all_named(m, m.names, empty)))
}

/// "At most `max`", when there is one.
pub open spec fn at_most(values: Seq<Value>, max: Option<nat>) -> Seq<Value> {
    match max {
        Some(most) if most < values.len() => values.take(most as int),
        _ => values,
    }
}

/// The seconds of a zone's wall clock since its own 1970-01-01.
pub open spec fn wall(c: Civil) -> int {
    day_number(c.year, c.month, c.day) * 86400 + c.second
}

/// "Whole units passed, or unit boundaries crossed." Weeks start on Monday.
pub open spec fn date_diff(a: int, b: int, unit: DateUnit, count: DateCount, zone: Text) -> int {
    let size = match unit {
        DateUnit::Second => 1int,
        DateUnit::Minute => 60,
        DateUnit::Hour => 3600,
        DateUnit::Day => 86400,
        _ => 604800,
    };
    let (x, y) = (civil(zone, a), civil(zone, b));
    match unit {
        DateUnit::Month | DateUnit::Year => {
            let months = (y.year - x.year) * 12 + y.month - x.month;
            let rest = |c: Civil| (c.day * 86400 + c.second) * second() + c.nano;
            let passed = if months > 0 && rest(y) < rest(x) {
                months - 1
            } else if months < 0 && rest(y) > rest(x) {
                months + 1
            } else {
                months
            };
            match (unit, count) {
                (DateUnit::Year, DateCount::Boundaries) => y.year - x.year,
                (DateUnit::Year, DateCount::Elapsed) => towards_zero(passed, 12),
                (_, DateCount::Boundaries) => months,
                (_, DateCount::Elapsed) => passed,
            }
        },
        _ => if count is Elapsed {
            towards_zero(b - a, size * second())
        } else {
            // The epoch was a Thursday.
            let shift = if unit is Week {
                3int * 86400
            } else {
                0
            };
            (wall(y) + shift) / size - (wall(x) + shift) / size
        },
    }
}

/// A part of a date.
pub open spec fn date_part(at: int, part: DatePart, zone: Text) -> int {
    let c = civil(zone, at);
    let day = day_number(c.year, c.month, c.day);
    match part {
        DatePart::Year => c.year,
        DatePart::Month => c.month,
        DatePart::Day => c.day,
        DatePart::Hour => c.second / 3600,
        DatePart::Minute => c.second / 60 % 60,
        DatePart::Second => c.second % 60,
        DatePart::Weekday => (day + 3) % 7 + 1,
        DatePart::Yearday => day - day_number(c.year, 1, 1) + 1,
    }
}

/// A number's digits in a base from 2 to 16.
pub open spec fn in_base(n: nat, base: nat) -> Text
    decreases n,
    via in_base_ends
{
    if base < 2 || n < base {
        seq![hex(n as int)]
    } else {
        in_base(n / base, base).push(hex((n % base) as int))
    }
}

#[via_fn]
proof fn in_base_ends(n: nat, base: nat) {
    if base >= 2 && n >= base {
        vstd::arithmetic::div_mod::lemma_div_decreases(n as int, base as int);
    }
}

/// "Padded with zeros."
pub open spec fn padded(s: Text, width: nat) -> Text {
    if s.len() >= width {
        s
    } else {
        Seq::new((width - s.len()) as nat, |i: int| '0') + s
    }
}

/// Digits with a separator between every three, from the right.
pub open spec fn grouped(s: Text, by: Text) -> Text
    decreases s.len(),
{
    if s.len() <= 3 {
        s
    } else {
        grouped(s.take(s.len() - 3), by) + by + s.skip(s.len() - 3)
    }
}

/// A number as text.
pub open spec fn format_number(
    v: Value,
    base: nat,
    width: Option<nat>,
    decimals: Option<nat>,
    upper: bool,
    separator: Option<Text>,
    negative: Negative,
) -> Value {
    let wide = |s: Text|
        match width {
            Some(w) => padded(s, w),
            None => s,
        };
    match number(v) {
        None => Value::Missing,
        Some(v) => {
            let (n, d) = fraction(v);
            if base != 10 {
                let n = towards_zero(n, d);
                let n = match negative {
                    Negative::Complement32 if n < 0 => n + two_to(32),
                    Negative::Complement64 if n < 0 => n + two_to(64),
                    _ => n,
                };
                let digits = in_base(
                    if n < 0 {
                        -n
                    } else {
                        n
                    } as nat,
                    base,
                );
                let digits = if upper {
                    digits.map_values(|c: char| ascii_upper(c))
                } else {
                    digits
                };
                Value::Str(
                    if n < 0 {
                        "-"@ + wide(digits)
                    } else {
                        wide(digits)
                    },
                )
            } else {
                // The sign, the digits before the point and those after it.
                let (minus, front, rest) = match (v, decimals) {
                    (_, Some(many)) => {
                        let size = rounded(
                            if n < 0 {
                                -n
                            } else {
                                n
                            } * ten_to(many),
                            d,
                            Half::Even,
                        );
                        (
                            n < 0,
                            decimal((size / ten_to(many) as int) as nat),
                            last_digits(size, many),
                        )
                    },
                    (Value::Int(n), None) => (
                        n < 0,
                        decimal(
                            if n < 0 {
                                -n
                            } else {
                                n
                            } as nat,
                        ),
                        Seq::empty(),
                    ),
                    // "A `real` of any size is written in all its digits."
                    (Value::Real(bits), None) => (n < 0, real_halves(bits).0, real_halves(bits).1),
                    _ => (n < 0, Seq::empty(), Seq::empty()),
                };
                let front = match separator {
                    Some(by) if by.len() > 0 => grouped(front, by),
                    _ => wide(front),
                };
                Value::Str(
                    (if minus {
                        "-"@
                    } else {
                        Seq::empty()
                    }) + front + (if rest.len() == 0 {
                        rest
                    } else {
                        "."@ + rest
                    }),
                )
            }
        },
    }
}

/// The number's bits "in 64-bit two's complement", combined.
pub open spec fn bits(a: Value, b: Value, f: spec_fn(i64, i64) -> i64) -> Value {
    match (whole(a), whole(b)) {
        (Some(x), Some(y)) => Value::Int(f(x as i64, y as i64) as int),
        _ => Value::Missing,
    }
}

/// "The name of the value's type." A list that a function made is a `list`, one
/// of a single value too.
pub open spec fn type_name(v: Value) -> Text {
    match v {
        Value::Missing => "missing"@,
        Value::Bool(_) => "bool"@,
        Value::Int(_) => "int"@,
        Value::Real(_) => "real"@,
        Value::Str(_) => "string"@,
        Value::Time(_) => "time"@,
        Value::Duration(_) => "duration"@,
        Value::Ip(..) => "ip"@,
        Value::List(_) => "list"@,
        Value::Map(_) => "map"@,
    }
}

/// Part of a list: "a negative start counts from the end, and `slice` cuts at
/// the ends".
pub open spec fn slice(items: Seq<Value>, start: int, count: Option<int>) -> Seq<Value> {
    let from = if start < 0 {
        start + items.len()
    } else {
        start
    };
    let from = if from < 0 {
        0
    } else if from > items.len() {
        items.len() as int
    } else {
        from
    };
    let to = match count {
        Some(n) if from + n < items.len() => if n < 0 {
            from
        } else {
            from + n
        },
        _ => items.len() as int,
    };
    items.subrange(from, to)
}

/// "A whole number is a place in a list, from 0, negative from the end, also
/// where a map stands for the list of it; `1.0` is one too. A text is a key of
/// a map, and on a list gives that key of each element. A key of another type
/// finds nothing."
pub open spec fn get(v: Value, at: Value) -> Value {
    match (v, one(at)) {
        (Value::Map(r), Value::Str(name)) => value_at(r, name),
        (_, Value::Str(name)) => gathered(
            listed(v).map_values(
                |x: Value|
                    if one(x) is Map {
                        value_at(one(x)->Map_0, name)
                    } else {
                        Value::Missing
                    },
            ),
        ),
        (_, Value::Int(_) | Value::Real(_)) => match whole(at) {
            Some(n) => {
                let items = listed(v);
                let n = if n < 0 {
                    n + items.len()
                } else {
                    n
                };
                if 0 <= n < items.len() {
                    items[n]
                } else {
                    Value::Missing
                }
            },
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// Where a value first stands among some, from `i` on.
pub open spec fn position_of(items: Seq<Value>, v: Value, i: nat) -> Value
    decreases items.len() - i,
{
    if i >= items.len() {
        Value::Missing
    } else if key(items[i as int]) == key(v) {
        int_value(i as int)
    } else {
        position_of(items, v, i + 1)
    }
}

/// How long the shortest of some lists is.
pub open spec fn shortest(lists: Seq<Value>) -> nat
    decreases lists.len(),
{
    if lists.len() == 0 {
        0
    } else if lists.len() == 1 {
        listed(lists[0]).len()
    } else {
        let (a, b) = (shortest(lists.drop_last()), listed(lists.last()).len());
        if a < b {
            a
        } else {
            b
        }
    }
}

/// A conversion that failed: "`error` fails the run".
pub open spec fn failed(on_fail: OnFail) -> Fate<Value> {
    match on_fail {
        OnFail::Missing => Ok(Value::Missing),
        OnFail::Error => Err(Stop::Run),
    }
}

/// "`coalesce`, `least`, `greatest` and the functions of lists and maps […]
/// read a list as it is."
pub open spec fn reads_lists(f: Function) -> bool {
    match f {
        Function::Coalesce { .. }
        | Function::Least
        | Function::Greatest
        | Function::List
        | Function::Size
        | Function::IndexOf
        | Function::Slice
        | Function::TypeOf
        | Function::ListDistinct
        | Function::ListSort
        | Function::ListSum
        | Function::ListConcat
        | Function::ListZip
        | Function::ListMap { .. }
        | Function::ListFilter { .. }
        | Function::Entries
        | Function::Get
        | Function::ToJson
        | Function::Join => true,
        Function::Cast { to, .. } => to is List,
        _ => false,
    }
}

/// What the `origin` of a `bin` gives the whole call, when it has no value to
/// start from: "`origin` is read like an argument, also where the value is
/// `missing`". A failure is the call's, and an origin that is `missing` or a
/// list of several gives `missing`. It is one term for the whole call, so
/// `inner` gives the same for each element.
pub open spec fn origin_given(f: Function, inner: spec_fn(int, Value) -> Fate<Value>) -> Option<
    Fate<Value>,
> {
    match (f, inner(0, Value::Missing)) {
        (Function::Bin { origin: Some(_), .. }, Err(stop)) => Some(Err(stop)),
        (Function::Bin { origin: Some(_), .. }, Ok(at)) if one(at) is Missing || one(
            at,
        ) is List => Some(Ok(Value::Missing)),
        _ => None,
    }
}

/// Whether one of some values is `missing`.
pub open spec fn some_missing(args: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing
}

/// Whether one of them, from this one on, is a list of several.
pub open spec fn some_list(args: Seq<Value>, from: int) -> bool {
    exists|i: int| from <= i < args.len() && (#[trigger] args[i]) is List
}

/// A call. "A function gives `missing` when an argument is `missing`, and a
/// function of one value gives `missing` for a list of several, or with
/// `\"lists\": \"each\"` one flat list of its values for each element, unless
/// the table says otherwise." `inner` is what the function's own term or
/// predicate gives for the element with this number.
#[verifier::opaque_outside_module]
pub open spec fn call(
    e: Env,
    f: Function,
    args: Seq<Value>,
    each_element: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
) -> Fate<Value> {
    let args = if reads_lists(f) {
        args
    } else {
        args.map_values(|v: Value| one(v))
    };
    match f {
        // "The first value that is not `missing`", `\"\"` being skipped too.
        Function::Coalesce { empty } => {
            let left = args.filter(
                |v: Value| !(v is Missing) && !(taken(e, empty) && v == Value::Str(Seq::empty())),
            );
            Ok(
                if left.len() == 0 {
                    Value::Missing
                } else {
                    left[0]
                },
            )
        },
        // "Of the arguments that are not `missing`"; "`missing` for" a list.
        Function::Least | Function::Greatest => {
            let left = present(args.map_values(|v: Value| one(v)));
            Ok(
                if some_list(left, 0) {
                    Value::Missing
                } else {
                    extreme(left, f is Greatest)
                },
            )
        },
        // "`list` keeps `missing` out, and so does `list_concat`."
        Function::List => Ok(Value::List(present(args))),
        Function::ListConcat => Ok(
            Value::List(present(args.map_values(|v: Value| listed(v)).flatten())),
        ),
        _ => {
            // "The text a missing argument prints."
            let args = match f {
                Function::Concat { missing } if taken(e, missing) != "spread"@ => args.map_values(
                    |v: Value|
                        if v is Missing {
                            Value::Str(taken(e, missing))
                        } else {
                            v
                        },
                ),
                _ => args,
            };
            if let Some(given) = origin_given(f, inner) {
                given
            } else if some_missing(args) {
                Ok(Value::Missing)
            } else if reads_lists(f) || !some_list(args, 0) {
                function(e, f, args, inner)
            } else if each_element && args[0] is List && !some_list(args, 1) {
                let items = args[0]->List_0;
                match each(
                    items.len(),
                    |i: int|
                        if one(items[i]) is Missing || one(items[i]) is List {
                            Ok(Value::Missing)
                        } else {
                            function(e, f, args.update(0, one(items[i])), inner)
                        },
                ) {
                    Err(stop) => Err(stop),
                    Ok(found) => Ok(
                        Value::List(present(found.map_values(|v: Value| listed(v)).flatten())),
                    ),
                }
            } else {
                Ok(Value::Missing)
            }
        },
    }
}

/// A function's own value, for arguments none of which is `missing`, nor a
/// list where it reads none.
#[verifier::opaque_outside_module]
pub open spec fn function(
    e: Env,
    f: Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
) -> Fate<Value> {
    let v = args[0];
    let text = group_text(as_text(v));
    let as_number = |r: Option<Value>|
        match r {
            Some(v) => v,
            None => Value::Missing,
        };
    match f {
        Function::Lower { case } => Ok(
            Value::Str(
                match taken(e, case) {
                    Case::Exact => text,
                    Case::Ascii => text.map_values(|c: char| ascii_lower(c)),
                    Case::Simple => unicode_lower(text, false),
                    Case::Full => unicode_lower(text, true),
                },
            ),
        ),
        Function::Upper { case } => Ok(
            Value::Str(
                match taken(e, case) {
                    Case::Exact => text,
                    Case::Ascii => text.map_values(|c: char| ascii_upper(c)),
                    Case::Simple => unicode_upper(text, false),
                    Case::Full => unicode_upper(text, true),
                },
            ),
        ),
        Function::Length { unit } => Ok(int_value(length(text, taken(e, unit)) as int)),
        // "(text, start, count)", "start from 0"; "cuts at the ends".
        Function::Substring { unit } => Ok(
            match whole(args[1]) {
                None => Value::Missing,
                Some(start) => if args.len() < 3 {
                    Value::Str(
                        between(text, taken(e, unit), start, length(text, taken(e, unit)) as int),
                    )
                } else {
                    match whole(args[2]) {
                        None => Value::Missing,
                        Some(count) => Value::Str(
                            between(text, taken(e, unit), start, start + count),
                        ),
                    }
                },
            },
        ),
        Function::Truncate { max, unit, past } => {
            let (max, unit) = (taken(e, max), taken(e, unit));
            Ok(
                if length(text, unit) > max && taken(e, past) is Missing {
                    Value::Missing
                } else {
                    Value::Str(between(text, unit, 0, max as int))
                },
            )
        },
        Function::Concat { .. } => Ok(
            match all_texts(args) {
                Some(parts) => Value::Str(joined(parts, Seq::empty())),
                None => Value::Missing,
            },
        ),
        Function::Trim { chars, side } => {
            let of = |c: char|
                match chars {
                    Some(chars) => chars.contains(c),
                    None => unicode_space(c),
                };
            Ok(
                Value::Str(
                    match taken(e, side) {
                        TextSide::Both => trimmed_end(trimmed_start(text, of), of),
                        TextSide::Start => trimmed_start(text, of),
                        TextSide::End => trimmed_end(text, of),
                    },
                ),
            )
        },
        Function::Replace { dialect, case, first } => {
            let (what, new) = (group_text(as_text(args[1])), group_text(as_text(args[2])));
            let first = taken(e, first);
            Ok(
                match dialect {
                    None => Value::Str(swapped(text, what, new, taken(e, case), first)),
                    Some((dialect, flags)) => match regex_matches(
                        taken(e, dialect),
                        what,
                        flags,
                        taken(e, case),
                        if first {
                            Asks::First
                        } else {
                            Asks::Groups
                        },
                        text,
                    ) {
                        None => Value::Missing,
                        Some(found) => Value::Str(rewritten(text, found, new, 0, first)),
                    },
                },
            )
        },
        // "No match is `missing`, or with `empty` an empty text, for `all` an
        // empty list. With `\"named\"` and `all`, one map for each match. […]
        // With `empty` and without `all`, no match is a map of empty texts."
        Function::Capture { pattern, dialect, case, flags, group, no_match, all, max } => {
            let empty = taken(e, no_match) is Empty;
            let asks = if taken(e, all) && !(group matches Some(CaptureGroup::Named)) {
                Asks::Groups
            } else {
                Asks::First
            };
            let group = match group {
                Some(group) => group,
                None => CaptureGroup::Number(0),
            };
            Ok(
                match regex_matches(taken(e, dialect), pattern, flags, taken(e, case), asks, text) {
                    None => Value::Missing,
                    Some(found) => if taken(e, all) {
                        let values = at_most(
                            if group is Named {
                                each_named(found, empty)
                            } else {
                                captured(found, group)
                            },
                            taken_if(e, max),
                        );
                        if values.len() == 0 && !empty {
                            Value::Missing
                        } else {
                            Value::List(values)
                        }
                    } else if group is Named {
                        if found.len() > 0 {
                            Value::Map(all_named(found[0], found[0].names, empty))
                        } else if empty {
                            let none = no_match_of(
                                taken(e, dialect),
                                pattern,
                                flags,
                                taken(e, case),
                                asks,
                            );
                            Value::Map(all_named(none, none.names, empty))
                        } else {
                            Value::Missing
                        }
                    } else {
                        match if found.len() == 0 {
                            None
                        } else {
                            group_of(found[0], group)
                        } {
                            Some(s) => Value::Str(s),
                            None => if empty {
                                Value::Str(Seq::empty())
                            } else {
                                Value::Missing
                            },
                        }
                    },
                },
            )
        },
        Function::Split => Ok(
            Value::List(
                split(text, group_text(as_text(args[1]))).map_values(|s: Text| Value::Str(s)),
            ),
        ),
        Function::Join => Ok(
            match (all_texts(listed(v)), as_text(args[1])) {
                (Some(parts), Some(by)) => Value::Str(joined(parts, by)),
                _ => Value::Missing,
            },
        ),
        // "Turns the characters round."
        Function::Reverse => Ok(Value::Str(text.reverse())),
        Function::Cast { to, on_fail, unit, fraction } => match cast(
            v,
            to,
            unit,
            taken(e, fraction),
        ) {
            Value::Missing => failed(taken(e, on_fail)),
            made => Ok(made),
        },
        Function::Add => Ok(arithmetic(Operation::Add, v, args[1])),
        Function::Subtract => Ok(arithmetic(Operation::Subtract, v, args[1])),
        Function::Multiply => Ok(arithmetic(Operation::Multiply, v, args[1])),
        Function::Divide { result } => Ok(divide(v, args[1], taken(e, result))),
        Function::Modulo { result } => Ok(modulo(v, args[1], taken(e, result))),
        Function::Abs => Ok(absolute(v)),
        Function::Floor => Ok(
            match number(v) {
                Some(v) => cut_to_int(v, Fraction::Floor),
                None => Value::Missing,
            },
        ),
        Function::Ceil => Ok(
            match number(v) {
                Some(v) => int_value(-down(-fraction(v).0, fraction(v).1)),
                None => Value::Missing,
            },
        ),
        Function::Sqrt => Ok(real_call(RealFunction::Sqrt, v, v)),
        Function::Log { base: None } => Ok(real_call(RealFunction::Ln, v, v)),
        Function::Log { base: Some(base) } => Ok(real_call(RealFunction::Log, v, base)),
        Function::Pow => Ok(power(v, args[1])),
        Function::Exp => Ok(real_call(RealFunction::Exp, v, v)),
        Function::Sin => Ok(real_call(RealFunction::Sin, v, v)),
        Function::Cos => Ok(real_call(RealFunction::Cos, v, v)),
        Function::Tan => Ok(real_call(RealFunction::Tan, v, v)),
        Function::Asin => Ok(real_call(RealFunction::Asin, v, v)),
        Function::Acos => Ok(real_call(RealFunction::Acos, v, v)),
        Function::Atan => Ok(real_call(RealFunction::Atan, v, v)),
        Function::Atan2 => Ok(real_call(RealFunction::Atan2, v, args[1])),
        Function::Round { half, digits } => Ok(round(v, taken(e, half), digits)),
        Function::BitAnd => Ok(bits(v, args[1], |x: i64, y: i64| x & y)),
        Function::BitOr => Ok(bits(v, args[1], |x: i64, y: i64| x | y)),
        Function::BitXor => Ok(bits(v, args[1], |x: i64, y: i64| x ^ y)),
        // "0 or the epoch by default."
        Function::Bin { width, origin } => match if origin is Some {
            inner(0, v)
        } else {
            Ok(
                match one(v) {
                    Value::Time(_) => Value::Time(0),
                    Value::Duration(_) => Value::Duration(0),
                    _ => Value::Int(0),
                },
            )
        } {
            Ok(origin) => Ok(bin(v, taken(e, width), origin)),
            Err(stop) => Err(stop),
        },
        Function::DateDiff { unit, count, zone } => Ok(
            match (v, args[1]) {
                (Value::Time(a), Value::Time(b)) => Value::Int(
                    date_diff(a, b, unit, count, taken(e, zone)),
                ),
                _ => Value::Missing,
            },
        ),
        Function::DatePart { part, zone } => Ok(
            match v {
                Value::Time(at) => Value::Int(date_part(at, part, taken(e, zone))),
                _ => Value::Missing,
            },
        ),
        Function::FormatTime { format, zone } => Ok(
            match v {
                Value::Time(at) => Value::Str(format_time(format, taken(e, zone), at)),
                _ => Value::Missing,
            },
        ),
        Function::ParseTime { format, zone, on_fail } => match parse_time(
            format,
            taken(e, zone),
            text,
        ) {
            Some(at) if fits(at) => Ok(Value::Time(at)),
            _ => failed(taken(e, on_fail)),
        },
        Function::FormatNumber { base, width, decimals, case, separator, negative } => Ok(
            format_number(v, base, width, decimals, case, separator, negative),
        ),
        Function::ParseJson { on_fail } => match read_json(text) {
            Some(j) if parses(j) => Ok(value_of(j)),
            _ => failed(taken(e, on_fail)),
        },
        Function::ToJson => Ok(Value::Str(json_text(shown(v)))),
        Function::Get => Ok(get(v, args[1])),
        Function::Size => Ok(int_value(listed(v).len() as int)),
        Function::ListDistinct => Ok(Value::List(different(listed(v)))),
        // "Ascending, numbers before texts."
        Function::ListSort => Ok(
            Value::List(sorted(listed(v), |a: Value, b: Value| keys(key(a), key(b)))),
        ),
        Function::ListSum => Ok(list_sum(listed(v))),
        // "As long as the shortest."
        Function::ListZip => Ok(
            Value::List(
                Seq::new(
                    shortest(args),
                    |i: int| Value::List(args.map_values(|x: Value| listed(x)[i])),
                ),
            ),
        ),
        // "From 0; `missing` when the value is not there"; "`index_of(list("abc"),
        // "b")` looks for an element".
        Function::IndexOf => Ok(
            match v {
                Value::Str(s) => match as_text(args[1]) {
                    Some(what) => match find(s, what, 0) {
                        Some(at) => int_value(at as int),
                        None => Value::Missing,
                    },
                    None => Value::Missing,
                },
                _ => position_of(listed(v), args[1], 0),
            },
        ),
        Function::Slice => Ok(
            match whole(args[1]) {
                None => Value::Missing,
                Some(start) => if args.len() < 3 {
                    Value::List(slice(listed(v), start, None))
                } else {
                    match whole(args[2]) {
                        None => Value::Missing,
                        Some(count) => Value::List(slice(listed(v), start, Some(count))),
                    }
                },
            },
        ),
        Function::TypeOf => Ok(Value::Str(type_name(v))),
        // "Gives a map's keys as maps of one key."
        Function::Entries => Ok(
            match v {
                Value::Map(r) => Value::List(r.map_values(|x: (Text, Value)| Value::Map(seq![x]))),
                _ => Value::Missing,
            },
        ),
        Function::ListMap { .. } => match each(listed(v).len(), |i: int| inner(i, listed(v)[i])) {
            Ok(made) => Ok(Value::List(present(made))),
            Err(stop) => Err(stop),
        },
        Function::ListFilter { .. } => match each(
            listed(v).len(),
            |i: int| inner(i, listed(v)[i]),
        ) {
            Ok(said) => Ok(Value::List(chosen(listed(v), said))),
            Err(stop) => Err(stop),
        },
        Function::UrlDecode { plus, on_fail, charset } => {
            let read = if taken(e, plus) is Space {
                text.map_values(
                    |c: char|
                        if c == '+' {
                            ' '
                        } else {
                            c
                        },
                )
            } else {
                text
            };
            match (decoded(Coding::Url, charset, read), taken(e, on_fail)) {
                (Some(s), _) => Ok(Value::Str(s)),
                (None, OnUrlFail::Keep) => Ok(Value::Str(text)),
                (None, OnUrlFail::Missing) => Ok(Value::Missing),
                (None, OnUrlFail::Error) => Err(Stop::Run),
            }
        },
        Function::Base64Decode { on_fail, charset } => match decoded(
            Coding::Base64,
            charset,
            text,
        ) {
            Some(s) => Ok(Value::Str(s)),
            None => failed(taken(e, on_fail)),
        },
        Function::HexDecode { on_fail, charset } => match decoded(Coding::Hex, charset, text) {
            Some(s) => Ok(Value::Str(s)),
            None => failed(taken(e, on_fail)),
        },
        Function::Hash { algorithm } => Ok(Value::Str(hash(algorithm, text))),
        _ => Ok(Value::Missing),
    }
}

/// The items for which it was said to be true.
pub open spec fn chosen(items: Seq<Value>, said: Seq<Value>) -> Seq<Value>
    decreases items.len(),
{
    if items.len() == 0 || said.len() != items.len() {
        Seq::empty()
    } else {
        let before = chosen(items.drop_last(), said.drop_last());
        if said.last() == Value::Bool(true) {
            before.push(items.last())
        } else {
            before
        }
    }
}

} // verus!
