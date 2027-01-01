//! The JSON form of a module: which module a JSON value writes (specs/mir.md,
//! "JSON form", and `schemas/mir.1.0.schema.json`), with every default filled
//! in ("Defaults & overrides").
//!
//! Each `…_form` gives what an object writes, and `None` when it is not one
//! of the schema's: a key too many, a key too few, or a value of another kind.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::address::read_network;
#[cfg(verus_keep_ghost)]
use crate::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use crate::formed::is_percent;
use crate::json::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::number::{fraction, nearest};
#[cfg(verus_keep_ghost)]
use crate::text::{fits, read_duration, read_time};
use crate::truth::Truth;
use crate::value::{Record, Text, Value};
use crate::words::*;

verus! {

/// What reads the plans, predicates and terms inside an object.
pub ghost struct Readers {
    /// A plan node.
    pub plan: spec_fn(Json) -> Option<Plan>,
    /// A predicate.
    pub predicate: spec_fn(Json) -> Option<Predicate>,
    /// A term.
    pub term: spec_fn(Json) -> Option<Term>,
}

/// Those for objects that nest at most so deep.
#[verifier::opaque]
pub open spec fn readers(deep: nat) -> Readers
    decreases deep,
{
    if deep == 0 {
        Readers { plan: |j: Json| None, predicate: |j: Json| None, term: |j: Json| None }
    } else {
        let r = readers((deep - 1) as nat);
        Readers {
            plan: |j: Json| plan_form(r, j),
            predicate: |j: Json| predicate_form(r, j),
            term: |j: Json| term_form(r, j),
        }
    }
}

/// How deep a value nests: 1 for one that holds no other.
#[verifier::opaque]
pub open spec fn depth(j: Json) -> nat
    decreases j, width(j) + 1,
{
    1 + deepest(j, width(j))
}

/// How many values a value holds itself.
pub open spec fn width(j: Json) -> nat {
    match j {
        Json::List(of) => of.len(),
        Json::Object(of) => of.len(),
        _ => 0,
    }
}

/// How deep the deepest of the first `n` values nests that a value holds
/// itself; 0 for none.
#[verifier::opaque]
pub open spec fn deepest(j: Json, n: nat) -> nat
    decreases j, n,
{
    if n == 0 || n > width(j) {
        0
    } else {
        let last = match j {
            Json::List(of) => depth(of[n - 1]),
            Json::Object(of) => depth(of[n - 1].1),
            _ => 0,
        };
        let before = deepest(j, (n - 1) as nat);
        if last > before {
            last
        } else {
            before
        }
    }
}

/// Whether no object names a member twice and every whole number fits an
/// `int`, everywhere in a value.
#[verifier::opaque]
pub open spec fn is_plain(j: Json) -> bool
    decreases j,
{
    match j {
        Json::Int(n) => fits(n),
        Json::List(of) => forall|i: int| 0 <= i < of.len() ==> is_plain(#[trigger] of[i]),
        Json::Object(of) => {
            &&& forall|i: int, k: int|
                0 <= i < k < of.len() ==> (#[trigger] of[i]).0 != (#[trigger] of[k]).0
            &&& forall|i: int| 0 <= i < of.len() ==> is_plain((#[trigger] of[i]).1)
        },
        _ => true,
    }
}

/// Whether every `real` in a value is a number: every one that a text writes
/// is.
#[verifier::opaque]
pub open spec fn is_finite(j: Json) -> bool
    decreases j,
{
    match j {
        Json::Real(bits) => crate::number::is_finite(bits),
        Json::List(of) => forall|i: int| 0 <= i < of.len() ==> is_finite(#[trigger] of[i]),
        Json::Object(of) => forall|i: int| 0 <= i < of.len() ==> is_finite((#[trigger] of[i]).1),
        _ => true,
    }
}

/// Whether a value is an object with no key but these.
#[verifier::opaque]
pub open spec fn exactly(j: Json, keys: Seq<Text>) -> bool {
    match j {
        Json::Object(of) => forall|i: int|
            0 <= i < of.len() ==> keys.contains((#[trigger] of[i]).0),
        _ => false,
    }
}

/// Whether a span is one: `[start, end]`, two whole numbers from 0.
pub open spec fn is_span(j: Json) -> bool {
    match j {
        Json::List(of) => of.len() == 2 && natural(of[0]) is Some && natural(of[1]) is Some,
        _ => false,
    }
}

/// "`via` lists the expansions around it, outermost first: `{\"name\", \"at\",
/// \"definition\"}`."
pub open spec fn is_via(j: Json) -> bool {
    match j {
        Json::List(of) => forall|i: int|
            0 <= i < of.len() ==> exactly(#[trigger] of[i], seq!["name"@, "at"@, "definition"@])
                && need(of[i], "name"@, |v: Json| a_name(v)) is Some,
        _ => false,
    }
}

/// The same for a node, predicate or term, on which `at`, `via` and `written`
/// may stand as well.
#[verifier::opaque]
pub open spec fn only(j: Json, keys: Seq<Text>) -> bool {
    &&& exactly(j, keys + seq!["at"@, "via"@, "written"@])
    &&& get(j, "at"@) matches Some(at) ==> is_span(at)
    &&& get(j, "via"@) matches Some(via) ==> is_via(via)
    &&& get(j, "written"@) matches Some(written) ==> written is Str
}

/// The keys of a call: "`{\"call\": f, \"args\": […], …options}`".
pub open spec fn call_keys(options: Seq<Text>) -> Seq<Text> {
    seq!["call"@, "args"@, "lists"@] + options
}

/// A key that must be there.
pub open spec fn need<T>(j: Json, key: Text, read: spec_fn(Json) -> Option<T>) -> Option<T> {
    match get(j, key) {
        Some(v) => read(v),
        None => None,
    }
}

/// A key that may be left out.
pub open spec fn maybe<T>(j: Json, key: Text, read: spec_fn(Json) -> Option<T>) -> Option<
    Option<T>,
> {
    match get(j, key) {
        Some(v) => match read(v) {
            Some(v) => Some(Some(v)),
            None => None,
        },
        None => Some(None),
    }
}

/// "A key left out of a module has the value this table gives."
pub open spec fn unless<T>(
    j: Json,
    key: Text,
    read: spec_fn(Json) -> Option<T>,
    default: T,
) -> Option<T> {
    match get(j, key) {
        Some(v) => read(v),
        None => Some(default),
    }
}

/// A list of things of one kind.
pub open spec fn all_of<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<Seq<T>> {
    match j {
        Json::List(of) => if forall|i: int| 0 <= i < of.len() ==> read(#[trigger] of[i]) is Some {
            Some(of.map_values(|v: Json| read(v)->0))
        } else {
            None
        },
        _ => None,
    }
}

/// A list of two things.
pub open spec fn two<A, B>(
    j: Json,
    first: spec_fn(Json) -> Option<A>,
    second: spec_fn(Json) -> Option<B>,
) -> Option<(A, B)> {
    match j {
        Json::List(of) => if of.len() == 2 {
            match (first(of[0]), second(of[1])) {
                (Some(a), Some(b)) => Some((a, b)),
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// A list of `[name, thing]` pairs.
pub open spec fn pairs<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<Seq<(Text, T)>> {
    all_of(j, |p: Json| two(p, |n: Json| a_name(n), read))
}

/// An object whose keys are names.
pub open spec fn by_names<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<Map<Text, T>> {
    match j {
        Json::Object(of) => if forall|i: int|
            0 <= i < of.len() ==> read((#[trigger] of[i]).1) is Some {
            Some(
                Map::new(
                    of.map_values(|m: (Text, Json)| m.0).to_set(),
                    |name: Text| read(get(j, name)->0)->0,
                ),
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `null`, or something.
pub open spec fn or_null<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<Option<T>> {
    match j {
        Json::Null => Some(None),
        _ => match read(j) {
            Some(v) => Some(Some(v)),
            None => None,
        },
    }
}

/// A part in a box of its own.
pub open spec fn boxed<T>(read: spec_fn(Json) -> Option<T>, j: Json) -> Option<Box<T>> {
    match read(j) {
        Some(v) => Some(Box::new(v)),
        None => None,
    }
}

/// A text.
pub open spec fn a_text(j: Json) -> Option<Text> {
    match j {
        Json::Str(s) => Some(s),
        _ => None,
    }
}

/// A name: a text that is not empty.
pub open spec fn a_name(j: Json) -> Option<Text> {
    match j {
        Json::Str(s) if s.len() > 0 => Some(s),
        _ => None,
    }
}

/// Names.
pub open spec fn names(j: Json) -> Option<Seq<Text>> {
    all_of(j, |v: Json| a_name(v))
}

/// "A name or a list", of two or more.
pub open spec fn one_or_more_names(j: Json) -> Option<Seq<Text>> {
    match a_name(j) {
        Some(name) => Some(seq![name]),
        None => match names(j) {
            Some(all) if all.len() >= 2 => Some(all),
            _ => None,
        },
    }
}

/// A whole number.
pub open spec fn whole_number(j: Json) -> Option<int> {
    match j {
        Json::Int(n) => Some(n),
        _ => None,
    }
}

/// A whole number from 0.
pub open spec fn natural(j: Json) -> Option<nat> {
    match j {
        Json::Int(n) if n >= 0 => Some(n as nat),
        _ => None,
    }
}

/// A number.
pub open spec fn a_number(j: Json) -> Option<Value> {
    match j {
        Json::Int(n) => Some(Value::Int(n)),
        Json::Real(r) => Some(Value::Real(r)),
        _ => None,
    }
}

/// A duration that fits its type.
#[verifier::opaque]
pub open spec fn a_duration(j: Json) -> Option<int> {
    match j {
        Json::Str(s) => match read_duration(s) {
            Some(n) if fits(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// A number or a duration.
#[verifier::opaque]
pub open spec fn number_or_duration(j: Json) -> Option<Value> {
    match a_duration(j) {
        Some(n) => Some(Value::Duration(n)),
        None => a_number(j),
    }
}

/// A duration that is not negative. No sign stands before it, so `-0s` is none,
/// as in the specification's schema.
#[verifier::opaque]
pub open spec fn a_length(j: Json) -> Option<int> {
    match j {
        Json::Str(s) if s.len() > 0 && s[0] == '-' => None,
        _ => a_duration(j),
    }
}

/// A number or a duration, and neither is negative.
#[verifier::opaque]
pub open spec fn number_or_length(j: Json) -> Option<Value> {
    match a_length(j) {
        Some(n) => Some(Value::Duration(n)),
        None => match a_number(j) {
            Some(v) if fraction(v).0 >= 0 => Some(v),
            _ => None,
        },
    }
}

/// The flags of a pattern: `s`, `m` and `x`.
pub open spec fn flags(j: Json) -> Option<Text> {
    match j {
        Json::Str(s) => if forall|i: int|
            0 <= i < s.len() ==> #[trigger] s[i] == 's' || s[i] == 'm' || s[i] == 'x' {
            Some(s)
        } else {
            None
        },
        _ => None,
    }
}

/// The word of an option that a JSON value writes.
pub open spec fn word_of<T: Word>(j: Json) -> Option<T> {
    if !(j is List || j is Object) && exists|w: T| #[trigger] w.word() == value_of(j) {
        Some(choose|w: T| #[trigger] w.word() == value_of(j))
    } else {
        None
    }
}

/// Who set a limit: `rule`, `default` or `engine`.
pub open spec fn set_by(j: Json) -> Option<()> {
    if j == Json::Str("rule"@) || j == Json::Str("default"@) || j == Json::Str("engine"@) {
        Some(())
    } else {
        None
    }
}

/// "`{\"open\": [a, b], \"id\": \"…\", \"reason\": \"…\"}`." That it says why is
/// for [`crate::explained`]: the canonical form does not.
pub open spec fn open_form<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<Open<T>> {
    if !only(j, seq!["open"@, "id"@, "reason"@, "example"@]) {
        None
    } else {
        match (need(j, "id"@, |v: Json| a_name(v)), get(j, "open"@)) {
            (Some(id), Some(of)) => if of == Json::Str("any"@) {
                Some(Open { id, candidates: None })
            } else {
                match all_of(of, read) {
                    Some(all) if all.len() >= 2 => Some(Open { id, candidates: Some(all) }),
                    _ => None,
                }
            },
            _ => None,
        }
    }
}

/// Something set, or open.
pub open spec fn choice<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<Choice<T>> {
    if has_key(j, "open"@) {
        match open_form(j, read) {
            Some(open) => Some(Choice::Open(open)),
            None => None,
        }
    } else {
        match read(j) {
            Some(v) => Some(Choice::Set(v)),
            None => None,
        }
    }
}

/// An option: a word, or open.
pub open spec fn option<T: Word>(j: Json) -> Option<Choice<T>> {
    choice(j, |v: Json| word_of::<T>(v))
}

/// An option that is a name.
pub open spec fn name_option(j: Json) -> Option<Choice<Text>> {
    choice(j, |v: Json| a_name(v))
}

/// An option that is any text.
pub open spec fn text_option(j: Json) -> Option<Choice<Text>> {
    choice(j, |v: Json| a_text(v))
}

/// "A **limit** […] is the bare value when the query's text states it, and
/// otherwise says who set it."
pub open spec fn limit<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<Choice<T>> {
    if has_key(j, "from"@) {
        match (
            exactly(j, seq!["value"@, "from"@]),
            need(j, "value"@, read),
            need(j, "from"@, |v: Json| set_by(v)),
        ) {
            (true, Some(v), Some(_)) => Some(Choice::Set(v)),
            _ => None,
        }
    } else {
        choice(j, read)
    }
}

/// A limit that counts.
#[verifier::opaque]
pub open spec fn count(j: Json) -> Option<Choice<nat>> {
    limit(j, |v: Json| natural(v))
}

/// A limit that is a duration. "A negative count or duration is refused in
/// every key that takes a limit, among the candidates of an open value too."
#[verifier::opaque]
pub open spec fn lasting(j: Json) -> Option<Choice<int>> {
    limit(j, |v: Json| a_length(v))
}

/// A limit that is a number or a duration, and not negative either.
#[verifier::opaque]
pub open spec fn extent(j: Json) -> Option<Choice<Value>> {
    limit(j, |v: Json| number_or_length(v))
}

/// The same for the two keys that say otherwise: "the `width` of a `bin`, which
/// a query computes", and the `step` of a `fill`, which is above 0.
#[verifier::opaque]
pub open spec fn amount(j: Json) -> Option<Choice<Value>> {
    limit(j, |v: Json| number_or_duration(v))
}

/// The key options of an object, and its key's terms.
pub open spec fn keyed(j: Json, terms: Seq<Term>) -> Option<Keyed> {
    match (
        maybe(j, "missing_key"@, |v: Json| option::<MissingKey>(v)),
        unless(j, "list_key"@, |v: Json| option::<ListKey>(v), Choice::Set(ListKey::Whole)),
    ) {
        (Some(missing), Some(list)) => Some(Keyed { terms, missing, list }),
        _ => None,
    }
}

/// The same, with the terms under a key.
#[verifier::opaque]
pub open spec fn keyed_by(r: Readers, j: Json, key: Text) -> Option<Keyed> {
    match need(j, key, |v: Json| all_of(v, r.term)) {
        Some(terms) => keyed(j, terms),
        None => None,
    }
}

/// The days of the week an alert is raised on.
pub open spec fn days(j: Json) -> Option<Seq<nat>> {
    all_of(j, |v: Json| day(v))
}

/// The cases of a `choose`, `[predicate, term]` each.
pub open spec fn cases(r: Readers, j: Json) -> Option<Seq<(Predicate, Term)>> {
    all_of(j, |c: Json| two(c, r.predicate, r.term))
}

/// The arguments of a box.
pub open spec fn arguments(r: Readers, j: Json) -> Option<Seq<Argument>> {
    all_of(j, |a: Json| argument(r, a))
}

/// Aggregates.
pub open spec fn aggregates(r: Readers, j: Json) -> Option<Seq<Aggregate>> {
    all_of(j, |a: Json| aggregate(r, a))
}

/// The steps of a `scan`.
pub open spec fn scan_steps(r: Readers, j: Json) -> Option<Seq<(Predicate, Seq<(Text, Term)>)>> {
    all_of(j, |s: Json| scan_step(r, s))
}

/// The steps of a sequence.
pub open spec fn steps(r: Readers, j: Json) -> Option<Seq<Step>> {
    all_of(j, |s: Json| step(r, s))
}

/// The pairs of terms that a join compares.
pub open spec fn equals(r: Readers, j: Json) -> Option<Seq<(Term, Term)>> {
    all_of(j, |p: Json| two(p, r.term, r.term))
}

/// Rows of terms.
pub open spec fn rows(r: Readers, j: Json) -> Option<Seq<Seq<Term>>> {
    all_of(j, |row: Json| all_of(row, r.term))
}

/// How much later the same window is read again.
pub open spec fn reruns(j: Json) -> Option<Seq<Choice<int>>> {
    all_of(j, |l: Json| lasting(l))
}

/// The calendars a rule runs by.
pub open spec fn calendars(j: Json) -> Option<Seq<Calendar>> {
    all_of(j, |c: Json| calendar(c))
}

/// The days of the month an alert is raised on.
pub open spec fn dates(j: Json) -> Option<Seq<MonthDay>> {
    all_of(j, |v: Json| month_day(v))
}

/// The hours in which runs alert.
pub open spec fn all_hours(j: Json) -> Option<Seq<Hours>> {
    all_of(j, |h: Json| hours(h))
}

/// The most alerts, or rows, in a period.
pub open spec fn guardrails(j: Json) -> Option<Seq<(Choice<nat>, Choice<int>, Option<Text>)>> {
    all_of(j, |g: Json| guardrail(g))
}

/// The bounds of a module.
pub open spec fn bounds(j: Json) -> Option<Seq<(Text, Choice<Value>)>> {
    all_of(j, |b: Json| bound(b))
}

/// Pairs of names.
pub open spec fn two_names(j: Json) -> Option<Seq<(Text, Text)>> {
    pairs(j, |v: Json| a_name(v))
}

/// Names by names.
pub open spec fn names_by_name(j: Json) -> Option<Map<Text, Text>> {
    by_names(j, |v: Json| a_name(v))
}

/// The keys of an order.
pub open spec fn order_keys(r: Readers, j: Json) -> Option<Seq<OrderKey>> {
    all_of(j, |k: Json| order_key(r, k))
}

/// A day of the week, 1 for Monday.
#[verifier::opaque]
pub open spec fn day(j: Json) -> Option<nat> {
    match natural(j) {
        Some(n) if 1 <= n <= 7 => Some(n),
        _ => None,
    }
}

/// A day of the month: "1 to 31 or `\"last\"`".
#[verifier::opaque]
pub open spec fn month_day(j: Json) -> Option<MonthDay> {
    if j == Json::Str("last"@) {
        Some(MonthDay::Last)
    } else {
        match natural(j) {
            Some(n) if 1 <= n <= 31 => Some(MonthDay::Nth(n)),
            _ => None,
        }
    }
}

/// "An **order** is a list of `{\"by\": term, \"dir\", \"missing\"}`", or open.
pub open spec fn order(r: Readers, j: Json) -> Option<Choice<Seq<OrderKey>>> {
    choice(j, |of: Json| order_keys(r, of))
}

/// One of its keys.
#[verifier::opaque]
pub open spec fn order_key(r: Readers, j: Json) -> Option<OrderKey> {
    if !exactly(j, seq!["by"@, "dir"@, "missing"@]) {
        None
    } else {
        match (
            need(j, "by"@, r.term),
            need(j, "dir"@, |v: Json| option::<Dir>(v)),
            need(j, "missing"@, |v: Json| option::<Place>(v)),
        ) {
            (Some(by), Some(dir), Some(missing)) => Some(OrderKey { by, dir, missing }),
            _ => None,
        }
    }
}

/// "`window`: `run` (default), `all`, or `{\"from\": t, \"to\": t}`."
#[verifier::opaque]
pub open spec fn reach(r: Readers, j: Json) -> Option<Reach> {
    if j == Json::Str("run"@) {
        Some(Reach::Run)
    } else if j == Json::Str("all"@) {
        Some(Reach::All)
    } else if exactly(j, seq!["from"@, "to"@]) {
        match (need(j, "from"@, r.term), need(j, "to"@, r.term)) {
            (Some(from), Some(to)) => Some(Reach::Between(from, to)),
            _ => None,
        }
    } else {
        None
    }
}

/// "`reset`: `{\"before\": p, \"after\": p}`", one of them at least.
#[verifier::opaque]
pub open spec fn resets(r: Readers, j: Json) -> Option<(Option<Predicate>, Option<Predicate>)> {
    if !exactly(j, seq!["before"@, "after"@]) {
        None
    } else {
        match (maybe(j, "before"@, r.predicate), maybe(j, "after"@, r.predicate)) {
            (Some(before), Some(after)) => if before is Some || after is Some {
                Some((before, after))
            } else {
                None
            },
            _ => None,
        }
    }
}

/// The two ends of a frame.
pub open spec fn ends<T>(j: Json, read: spec_fn(Json) -> Option<T>) -> Option<
    (Option<T>, Option<T>),
> {
    two(j, |v: Json| or_null(v, read), |v: Json| or_null(v, read))
}

/// "A **frame** says which rows of the partition a `window` aggregate reads."
#[verifier::opaque]
pub open spec fn frame(r: Readers, j: Json) -> Option<Frame> {
    let rows = |v: Json| ends(v, |n: Json| whole_number(n));
    if j == Json::Str("all"@) {
        Some(Frame::All)
    } else if exactly(j, seq!["rows"@]) {
        match need(j, "rows"@, rows) {
            Some((from, to)) => Some(Frame::Rows(from, to)),
            None => None,
        }
    } else if exactly(j, seq!["span"@, "of"@, "edges"@, "rows"@]) {
        match (
            need(j, "span"@, |v: Json| ends(v, |n: Json| number_or_duration(n))),
            need(j, "of"@, r.term),
            need(j, "edges"@, |v: Json| option::<Edges>(v)),
            maybe(j, "rows"@, rows),
        ) {
            (Some((from, to)), Some(of), Some(edges), Some(rows)) => Some(
                Frame::Span { from, to, of, edges, rows },
            ),
            _ => None,
        }
    } else {
        None
    }
}

/// "`steps`: `[{\"when\": p, \"set\": […]}]`."
#[verifier::opaque]
pub open spec fn scan_step(r: Readers, j: Json) -> Option<(Predicate, Seq<(Text, Term)>)> {
    if !exactly(j, seq!["when"@, "set"@]) {
        None
    } else {
        match (need(j, "when"@, r.predicate), need(j, "set"@, |v: Json| pairs(v, r.term))) {
            (Some(when), Some(set)) => Some((when, set)),
            _ => None,
        }
    }
}

/// A step of a sequence.
#[verifier::opaque]
pub open spec fn step(r: Readers, j: Json) -> Option<Step> {
    if !exactly(
        j,
        seq!["name"@, "input"@, "by"@, "where"@, "times"@, "within"@, "edge"@, "forbid"@, "ties"@],
    ) || (has_key(j, "within"@) && !has_key(j, "times"@)) || (has_key(j, "forbid"@) && get(
        j,
        "forbid"@,
    ) != Some(Json::Bool(true))) {
        None
    } else {
        match (
            need(j, "name"@, |v: Json| a_name(v)),
            need(j, "input"@, |v: Json| boxed(r.plan, v)),
            need(j, "by"@, |v: Json| all_of(v, r.term)),
            maybe(j, "where"@, r.predicate),
            unless(j, "times"@, |v: Json| count(v), Choice::Set(1nat)),
            maybe(j, "within"@, |v: Json| lasting(v)),
            maybe(j, "edge"@, |v: Json| option::<Edge>(v)),
            maybe(j, "ties"@, |v: Json| option::<StepTies>(v)),
        ) {
            (
                Some(name),
                Some(input),
                Some(by),
                Some(condition),
                Some(times),
                Some(within),
                Some(edge),
                Some(ties),
            ) => Some(
                Step {
                    name,
                    input,
                    by,
                    condition,
                    times,
                    within,
                    edge,
                    forbid: has_key(j, "forbid"@),
                    ties,
                },
            ),
            _ => None,
        }
    }
}

/// "`until`: `{\"input\", \"by\", \"edges\"}`."
#[verifier::opaque]
pub open spec fn until(r: Readers, j: Json) -> Option<Until> {
    if !exactly(j, seq!["input"@, "by"@, "edges"@]) {
        None
    } else {
        match (
            need(j, "input"@, |v: Json| boxed(r.plan, v)),
            need(j, "by"@, |v: Json| all_of(v, r.term)),
            need(j, "edges"@, |v: Json| option::<Edges>(v)),
        ) {
            (Some(input), Some(by), Some(edges)) => Some(Until { input, by, edges }),
            _ => None,
        }
    }
}

/// Which aggregate, with the options that are its own.
#[verifier::opaque]
pub open spec fn agg(j: Json) -> Option<Agg> {
    let spread = (
        need(j, "over"@, |v: Json| option::<Over>(v)),
        unless(j, "one"@, |v: Json| option::<OfOne>(v), Choice::Set(OfOne::Missing)),
    );
    // "`offset` rows", 1 when it is left out.
    let offset = unless(j, "offset"@, |v: Json| natural(v), 1);
    match get(j, "agg"@) {
        Some(Json::Str(name)) => if name == "count"@ {
            Some(Agg::Count)
        } else if name == "distinct"@ {
            Some(Agg::Distinct)
        } else if name == "sum"@ {
            Some(Agg::Sum)
        } else if name == "avg"@ {
            Some(Agg::Avg)
        } else if name == "min"@ {
            Some(Agg::Min)
        } else if name == "max"@ {
            Some(Agg::Max)
        } else if name == "stdev"@ {
            match spread {
                (Some(over), Some(one)) => Some(Agg::Stdev(over, one)),
                _ => None,
            }
        } else if name == "variance"@ {
            match spread {
                (Some(over), Some(one)) => Some(Agg::Variance(over, one)),
                _ => None,
            }
        } else if name == "percentile"@ {
            match (
                need(j, "p"@, |v: Json| a_number(v)),
                need(j, "method"@, |v: Json| option::<Method>(v)),
            ) {
                (Some(p), Some(method)) => Some(Agg::Percentile(p, method)),
                _ => None,
            }
        } else if name == "first"@ {
            Some(Agg::First)
        } else if name == "last"@ {
            Some(Agg::Last)
        } else if name == "any"@ {
            Some(Agg::Any)
        } else if name == "list"@ {
            Some(Agg::List)
        } else if name == "set"@ {
            Some(Agg::Distincts)
        } else if name == "row_number"@ {
            Some(Agg::RowNumber)
        } else if name == "rank"@ {
            Some(Agg::Rank)
        } else if name == "lag"@ {
            match offset {
                Some(n) => Some(Agg::Lag(n)),
                None => None,
            }
        } else if name == "lead"@ {
            match offset {
                Some(n) => Some(Agg::Lead(n)),
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// Whether the options of an aggregate that others do not read are of their
/// kind all the same: the schema allows them on each.
pub open spec fn agg_options(j: Json) -> bool {
    &&& maybe(j, "over"@, |v: Json| option::<Over>(v)) is Some
    &&& maybe(j, "one"@, |v: Json| option::<OfOne>(v)) is Some
    &&& maybe(j, "p"@, |v: Json| a_number(v)) matches Some(p) && (p matches Some(v) ==> is_percent(
        v,
    ))
    &&& maybe(j, "method"@, |v: Json| option::<Method>(v)) is Some
    &&& maybe(j, "offset"@, |v: Json| natural(v)) matches Some(n) && n != Some(0nat)
}

/// Whether an aggregate may have this `empty`: "a number, a text, a boolean or
/// the word `\"missing\"` on `sum`, `avg`, `min` and `max`, and `\"list\"` or
/// `\"missing\"` on `list` and `set`. No other aggregate has it."
pub open spec fn empty_fits(v: Json, agg: Agg) -> bool {
    match agg {
        Agg::Sum | Agg::Avg | Agg::Min | Agg::Max => v is Str || v is Int || v is Real || v is Bool,
        Agg::List | Agg::Distincts => v == Json::Str("list"@) || v == Json::Str("missing"@),
        _ => false,
    }
}

/// Whether the options that only some aggregates take stand on one of those:
/// `skip_missing`, "which no other aggregate takes" than `first` and `last`,
/// `empty`, and the `rank_within` of an estimate, which stands on a
/// `percentile`.
pub open spec fn options_fit(j: Json, agg: Agg) -> bool {
    &&& has_key(j, "skip_missing"@) ==> agg is First || agg is Last
    &&& get(j, "empty"@) matches Some(v) ==> empty_fits(v, agg)
    &&& get(j, "estimate"@) matches Some(v) ==> has_key(v, "rank_within"@) ==> agg is Percentile
}

/// The value of an aggregate "with no value to read"; `None` for an empty
/// list.
pub open spec fn on_nothing(j: Json, agg: Agg) -> Option<Value> {
    match get(j, "empty"@) {
        None => if agg is List || agg is Distincts {
            None
        } else {
            Some(Value::Missing)
        },
        Some(v) => if v == Json::Str("missing"@) {
            Some(Value::Missing)
        } else if v == Json::Str("list"@) && (agg is List || agg is Distincts) {
            None
        } else {
            Some(value_of(v))
        },
    }
}

/// What a vendor says of an estimate: one guarantee at most.
#[verifier::opaque]
pub open spec fn estimate(j: Json) -> Option<Estimate> {
    if !exactly(j, seq!["exact_up_to"@, "close_up_to"@, "rank_within"@, "side"@, "typical"@]) || !(
    j matches Json::Object(of) && of.len() <= 1) {
        None
    } else {
        match (
            maybe(j, "exact_up_to"@, |v: Json| natural(v)),
            maybe(j, "close_up_to"@, |v: Json| natural(v)),
            maybe(j, "rank_within"@, |v: Json| a_number(v)),
            maybe(j, "typical"@, |v: Json| a_number(v)),
            get(j, "side"@),
        ) {
            (Some(exact_up_to), Some(_), Some(rank_within), Some(_), side) => if side == Some(
                Json::Str("low"@),
            ) {
                Some(Estimate { exact_up_to, rank_within, low: Some(true) })
            } else if side == Some(Json::Str("high"@)) {
                Some(Estimate { exact_up_to, rank_within, low: Some(false) })
            } else if side is None {
                Some(Estimate { exact_up_to, rank_within, low: None })
            } else {
                None
            },
            _ => None,
        }
    }
}

/// "`{\"name\": …, \"agg\": …, \"of\": term, \"where\": predicate, …}`."
#[verifier::opaque]
pub open spec fn aggregate(r: Readers, j: Json) -> Option<Aggregate> {
    if !only(
        j,
        seq![
            "name"@,
            "agg"@,
            "of"@,
            "where"@,
            "elements"@,
            "skip_missing"@,
            "empty"@,
            "over"@,
            "one"@,
            "p"@,
            "method"@,
            "order"@,
            "max"@,
            "offset"@,
            "estimate"@,
        ],
    ) || !agg_options(j) || (has_key(j, "elements"@) && get(j, "elements"@) != Some(
        Json::Str("each"@),
    )) {
        None
    } else {
        match (
            (need(j, "name"@, |v: Json| a_name(v)), agg(j)),
            maybe(j, "of"@, r.term),
            maybe(j, "where"@, r.predicate),
            unless(j, "skip_missing"@, |v: Json| option::<bool>(v), Choice::Set(true)),
            maybe(j, "order"@, |v: Json| order(r, v)),
            maybe(j, "max"@, |v: Json| count(v)),
            maybe(j, "estimate"@, |v: Json| estimate(v)),
        ) {
            (
                (Some(name), Some(agg)),
                Some(of),
                Some(condition),
                Some(skip_missing),
                Some(order),
                Some(max),
                Some(estimate),
            ) if options_fit(j, agg) => Some(
                Aggregate {
                    name,
                    agg,
                    of,
                    condition,
                    each: has_key(j, "elements"@),
                    skip_missing,
                    empty: on_nothing(j, agg),
                    order,
                    max,
                    estimate,
                },
            ),
            _ => None,
        }
    }
}

/// An argument of a box: the whole row, a named term, or a term.
pub open spec fn argument(r: Readers, j: Json) -> Option<Argument> {
    if j == Json::Object(seq![("row"@, Json::Bool(true))]) {
        Some(Argument::Row)
    } else if j is List {
        match two(j, |v: Json| a_name(v), r.term) {
            Some((name, x)) => Some(Argument::Term(Some(name), x)),
            None => None,
        }
    } else {
        match (r.term)(j) {
            Some(x) => Some(Argument::Term(None, x)),
            None => None,
        }
    }
}

/// Why something is a box.
pub open spec fn is_why(j: Json) -> bool {
    j == Json::Str("closed"@) || j == Json::Str("unresolved"@) || j == Json::Str("unsupported"@)
        || j == Json::Str("dynamic"@)
}

/// A box's call and signature. What it leaves out is "the worst case".
#[verifier::opaque]
pub open spec fn opaque(r: Readers, j: Json) -> Option<Opaque> {
    if !(get(j, "why"@) matches Some(why) && is_why(why)) {
        None
    } else {
        match (
            need(j, "box"@, |v: Json| a_name(v)),
            unless(j, "args"@, |v: Json| arguments(r, v), Seq::empty()),
            unless(j, "reads"@, |v: Json| word_of::<Depends>(v), Depends::Outside),
            unless(j, "same_answer"@, |v: Json| word_of::<Repeats>(v), Repeats::Never),
            maybe(j, "on_failure"@, |v: Json| word_of::<OnFailure>(v)),
            maybe(j, "holds"@, |v: Json| boxed(r.predicate, v)),
        ) {
            (
                Some(name),
                Some(args),
                Some(reads),
                Some(repeats),
                Some(on_failure),
                Some(holds),
            ) => Some(Opaque { name, args, reads, repeats, on_failure, holds }),
            _ => None,
        }
    }
}

/// "`group`: a number or name, or `\"named\"` for a map of all named groups."
pub open spec fn capture_group(j: Json) -> Option<CaptureGroup> {
    match j {
        Json::Int(n) if n >= 0 => Some(CaptureGroup::Number(n as nat)),
        Json::Str(s) => Some(
            if s == "named"@ {
                CaptureGroup::Named
            } else {
                CaptureGroup::Name(s)
            },
        ),
        _ => None,
    }
}

/// A function with no options.
pub open spec fn plain(j: Json, f: Function) -> Option<Function> {
    if only(j, call_keys(Seq::empty())) {
        Some(f)
    } else {
        None
    }
}

/// "`{\"const\": v}`, with `\"type\"` for `time`, `duration`, `ip` and `real`."
#[verifier::opaque]
pub open spec fn constant(j: Json) -> Option<Value> {
    match (get(j, "const"@), get(j, "type"@)) {
        (Some(v), None) => Some(value_of(v)),
        (Some(Json::Str(s)), Some(kind)) => if kind == Json::Str("time"@) {
            match read_time(s) {
                Some(n) if fits(n) => Some(Value::Time(n)),
                _ => None,
            }
        } else if kind == Json::Str("duration"@) {
            match read_duration(s) {
                Some(n) if fits(n) => Some(Value::Duration(n)),
                _ => None,
            }
        } else if kind == Json::Str("ip"@) {
            match read_network(s) {
                Some((six, n, None)) => Some(Value::Ip(six, n)),
                _ => None,
            }
        } else {
            None
        },
        (Some(Json::Real(bits)), Some(kind)) if kind == Json::Str("real"@) => Some(
            Value::Real(bits),
        ),
        (Some(Json::Int(n)), Some(kind)) if kind == Json::Str("real"@) => match nearest(n, 1) {
            Some(bits) => Some(Value::Real(bits)),
            None => None,
        },
        _ => None,
    }
}

/// A term's name, under its key.
pub open spec fn named_term(j: Json, key: Text) -> Option<Text> {
    if only(j, seq![key]) {
        need(j, key, |v: Json| a_name(v))
    } else {
        None
    }
}

/// "A term is an object with exactly one of these keys."
#[verifier::opaque]
pub open spec fn term_form(r: Readers, j: Json) -> Option<Term> {
    if has_key(j, "field"@) {
        match (
            only(j, seq!["field"@, "of"@]),
            need(j, "field"@, |v: Json| a_name(v)),
            maybe(j, "of"@, |v: Json| a_name(v)),
        ) {
            (true, Some(name), Some(of)) => Some(Term::Field(name, of)),
            _ => None,
        }
    } else if has_key(j, "const"@) {
        match (
            only(j, seq!["const"@, "type"@, "from"@]),
            constant(j),
            maybe(j, "from"@, |v: Json| set_by(v)),
        ) {
            (true, Some(v), Some(_)) => Some(Term::Const(v)),
            _ => None,
        }
    } else if has_key(j, "call"@) {
        match (
            function_form(r, j),
            need(j, "args"@, |v: Json| all_of(v, r.term)),
            get(j, "lists"@),
        ) {
            (Some(f), Some(args), None) => Some(Term::Call(f, args, false)),
            (Some(f), Some(args), Some(lists)) if lists == Json::Str("each"@) => Some(
                Term::Call(f, args, true),
            ),
            _ => None,
        }
    } else if has_key(j, "choose"@) {
        match (
            only(j, seq!["choose"@, "else"@]),
            need(j, "choose"@, |v: Json| cases(r, v)),
            maybe(j, "else"@, |v: Json| boxed(r.term, v)),
        ) {
            (true, Some(cases), Some(otherwise)) if cases.len() > 0 => Some(
                Term::Choose(cases, otherwise),
            ),
            _ => None,
        }
    } else if has_key(j, "bool"@) {
        match (only(j, seq!["bool"@]), need(j, "bool"@, |v: Json| boxed(r.predicate, v))) {
            (true, Some(p)) => Some(Term::Bool(p)),
            _ => None,
        }
    } else if has_key(j, "scalar"@) {
        match (
            only(j, seq!["scalar"@, "column"@, "params"@]),
            need(j, "scalar"@, |v: Json| boxed(r.plan, v)),
            need(j, "column"@, |v: Json| a_name(v)),
            unless(j, "params"@, |v: Json| pairs(v, r.term), Seq::empty()),
        ) {
            (true, Some(plan), Some(column), Some(params)) => Some(
                Term::Scalar(plan, column, params),
            ),
            _ => None,
        }
    } else if has_key(j, "run"@) {
        if !only(j, seq!["run"@]) {
            None
        } else if get(j, "run"@) == Some(Json::Str("now"@)) {
            Some(Term::Now)
        } else if get(j, "run"@) == Some(Json::Str("start"@)) {
            Some(Term::Start)
        } else if get(j, "run"@) == Some(Json::Str("end"@)) {
            Some(Term::End)
        } else {
            None
        }
    } else if has_key(j, "param"@) {
        match named_term(j, "param"@) {
            Some(name) => Some(Term::Param(name)),
            None => None,
        }
    } else if has_key(j, "element"@) {
        match named_term(j, "element"@) {
            Some(name) => Some(Term::Element(name)),
            None => None,
        }
    } else if has_key(j, "row"@) {
        if only(j, seq!["row"@]) && get(j, "row"@) == Some(Json::Str("values"@)) {
            Some(Term::Row)
        } else if only(j, seq!["row"@]) && get(j, "row"@) == Some(Json::Str("columns"@)) {
            Some(Term::Columns)
        } else {
            None
        }
    } else if has_key(j, "box"@) {
        match (
            only(
                j,
                seq!["box"@, "args"@, "why"@, "reads"@, "same_answer"@, "on_failure"@, "holds"@],
            ),
            opaque(r, j),
        ) {
            (true, Some(call)) => Some(Term::Opaque(call)),
            _ => None,
        }
    } else if has_key(j, "held"@) {
        match (
            only(j, seq!["held"@, "of"@]),
            need(j, "held"@, |v: Json| a_name(v)),
            maybe(j, "of"@, |v: Json| a_name(v)),
        ) {
            (true, Some(name), Some(of)) => Some(Term::Held(name, of)),
            _ => None,
        }
    } else {
        match open_form(j, r.term) {
            Some(open) => Some(Term::Open(open)),
            None => None,
        }
    }
}

/// `true`, `false` or `"unknown"`.
pub open spec fn truth(j: Json) -> Option<Truth> {
    word_of::<Truth>(j)
}

/// `some` and `every`: a list, the name of an element, and a predicate.
pub open spec fn quantified(r: Readers, j: Json, key: Text) -> Option<
    (Term, Text, Box<Predicate>),
> {
    match (
        only(j, seq![key, "where"@, "as"@]),
        need(j, key, r.term),
        need(j, "as"@, |v: Json| a_name(v)),
        need(j, "where"@, |v: Json| boxed(r.predicate, v)),
    ) {
        (true, Some(x), Some(name), Some(p)) => Some((x, name, p)),
        _ => None,
    }
}

/// "A predicate is an object with exactly one of these keys."
#[verifier::opaque]
pub open spec fn predicate_form(r: Readers, j: Json) -> Option<Predicate> {
    if has_key(j, "all"@) {
        match (only(j, seq!["all"@]), need(j, "all"@, |v: Json| all_of(v, r.predicate))) {
            (true, Some(of)) => Some(Predicate::All(of)),
            _ => None,
        }
    } else if has_key(j, "any"@) {
        match (only(j, seq!["any"@]), need(j, "any"@, |v: Json| all_of(v, r.predicate))) {
            (true, Some(of)) => Some(Predicate::Any(of)),
            _ => None,
        }
    } else if has_key(j, "not"@) {
        match (only(j, seq!["not"@]), need(j, "not"@, |v: Json| boxed(r.predicate, v))) {
            (true, Some(p)) => Some(Predicate::Not(p)),
            _ => None,
        }
    } else if has_key(j, "settle"@) {
        match (only(j, seq!["settle"@]), need(j, "settle"@, |v: Json| boxed(r.predicate, v))) {
            (true, Some(p)) => Some(Predicate::Settle(p)),
            _ => None,
        }
    } else if has_key(j, "lit"@) {
        match (only(j, seq!["lit"@]), need(j, "lit"@, |v: Json| truth(v))) {
            (true, Some(t)) => Some(Predicate::Lit(t)),
            _ => None,
        }
    } else if has_key(j, "present"@) {
        match (
            only(j, seq!["present"@, "empty_list"@]),
            need(j, "present"@, r.term),
            unless(j, "empty_list"@, |v: Json| option::<bool>(v), Choice::Set(false)),
        ) {
            (true, Some(x), Some(empty)) => Some(Predicate::Present(x, empty)),
            _ => None,
        }
    } else if has_key(j, "truth"@) {
        match (only(j, seq!["truth"@]), need(j, "truth"@, r.term)) {
            (true, Some(x)) => Some(Predicate::Truth(x)),
            _ => None,
        }
    } else if has_key(j, "some"@) {
        match quantified(r, j, "some"@) {
            Some((x, name, p)) => Some(Predicate::Some(x, name, p)),
            None => None,
        }
    } else if has_key(j, "every"@) {
        match quantified(r, j, "every"@) {
            Some((x, name, p)) => Some(Predicate::Every(x, name, p)),
            None => None,
        }
    } else if has_key(j, "test"@) {
        match test_form(r, j) {
            Some(t) => Some(Predicate::Test(t)),
            None => None,
        }
    } else {
        match open_form(j, r.predicate) {
            Some(open) => Some(Predicate::Open(open)),
            None => None,
        }
    }
}

/// How a test compares: `dialect`, `span` and `flags` stand on a `regex` only,
/// `tokenizer` and `part` on a `word`.
#[verifier::opaque]
pub open spec fn op_form(j: Json) -> Option<Op> {
    let of_regex = has_key(j, "dialect"@) || has_key(j, "span"@) || has_key(j, "flags"@);
    let of_word = has_key(j, "tokenizer"@) || has_key(j, "part"@);
    match get(j, "op"@) {
        Some(Json::Str(op)) => if op == "regex"@ {
            match (
                need(j, "dialect"@, |v: Json| option::<Dialect>(v)),
                unless(j, "flags"@, |v: Json| flags(v), Seq::empty()),
                need(j, "span"@, |v: Json| option::<Span>(v)),
            ) {
                (Some(dialect), Some(flags), Some(span)) if !of_word => Some(
                    Op::Regex(dialect, flags, span),
                ),
                _ => None,
            }
        } else if op == "word"@ {
            match (
                need(j, "tokenizer"@, |v: Json| name_option(v)),
                need(j, "part"@, |v: Json| option::<WordPart>(v)),
            ) {
                (Some(tokenizer), Some(part)) if !of_regex => Some(Op::Word(tokenizer, part)),
                _ => None,
            }
        } else if of_regex || of_word {
            None
        } else if op == "glob"@ {
            match unless(
                j,
                "wildcards"@,
                |v: Json| option::<Wildcards>(v),
                Choice::Set(Wildcards::StarMark),
            ) {
                Some(wildcards) => Some(Op::Glob(wildcards)),
                None => None,
            }
        } else if op == "eq"@ {
            Some(Op::Eq)
        } else if op == "lt"@ {
            Some(Op::Lt)
        } else if op == "le"@ {
            Some(Op::Le)
        } else if op == "gt"@ {
            Some(Op::Gt)
        } else if op == "ge"@ {
            Some(Op::Ge)
        } else if op == "prefix"@ {
            Some(Op::Prefix)
        } else if op == "suffix"@ {
            Some(Op::Suffix)
        } else if op == "contains"@ {
            Some(Op::Contains)
        } else if op == "cidr"@ {
            Some(Op::Cidr)
        } else {
            None
        },
        _ => None,
    }
}

/// A test.
#[verifier::opaque]
pub open spec fn test_form(r: Readers, j: Json) -> Option<Test> {
    if !only(
        j,
        seq![
            "test"@,
            "op"@,
            "values"@,
            "match"@,
            "case"@,
            "elements"@,
            "negated"@,
            "missing"@,
            "both_missing"@,
            "dialect"@,
            "flags"@,
            "span"@,
            "wildcards"@,
            "tokenizer"@,
            "part"@,
            "as"@,
            "from"@,
        ],
    ) || (crate::canonical::needs_case(j) && !has_key(j, "case"@)) || maybe(
        j,
        "wildcards"@,
        |v: Json| option::<Wildcards>(v),
    ) is None || maybe(j, "from"@, |v: Json| set_by(v)) is None {
        None
    } else {
        match (
            (need(j, "test"@, r.term), op_form(j)),
            need(j, "values"@, |v: Json| all_of(v, r.term)),
            unless(j, "match"@, |v: Json| option::<Quantor>(v), Choice::Set(Quantor::Any)),
            unless(j, "case"@, |v: Json| option::<Case>(v), Choice::Set(Case::Exact)),
            maybe(j, "as"@, |v: Json| option::<As>(v)),
            unless(j, "elements"@, |v: Json| option::<Elements>(v), Choice::Set(Elements::Any)),
            unless(j, "negated"@, |v: Json| option::<bool>(v), Choice::Set(false)),
            need(j, "missing"@, |v: Json| option::<Truth>(v)),
            maybe(j, "both_missing"@, |v: Json| option::<Truth>(v)),
        ) {
            (
                (Some(test), Some(op)),
                Some(values),
                Some(matches),
                Some(case),
                Some(convert),
                Some(elements),
                Some(negated),
                Some(missing),
                Some(both),
            ) => Some(
                Test {
                    test,
                    op,
                    values,
                    matches,
                    case,
                    convert,
                    elements,
                    negated,
                    missing,
                    both_missing: match both {
                        Some(both) => both,
                        None => missing,
                    },
                },
            ),
            _ => None,
        }
    }
}

/// A time with nothing but `Z` for its zone: "`2026-01-01T09:00:00Z`".
#[verifier::opaque]
pub open spec fn utc_time(j: Json) -> Option<int> {
    match j {
        Json::Str(s) if s.len() >= 20 && s[10] == 'T' && s[s.len() - 1] == 'Z' => match read_time(
            s,
        ) {
            Some(n) if fits(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// "A time on the clock of `zone` (`2026-01-01T09:00:00`)": the one that UTC's
/// clock shows so.
#[verifier::opaque]
pub open spec fn clock_time(j: Json) -> Option<int> {
    match j {
        Json::Str(s) if s.len() == 19 && s[10] == 'T' => match read_time(s.push('Z')) {
            Some(n) if fits(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// "`{\"in\", \"text\", \"zone\", \"start\"}`: the calendar a scheduled rule runs
/// by."
#[verifier::opaque]
pub open spec fn calendar(j: Json) -> Option<Calendar> {
    if !exactly(j, seq!["in"@, "text"@, "zone"@, "start"@]) {
        None
    } else {
        match (
            need(j, "in"@, |v: Json| word_of::<Grammar>(v)),
            need(j, "text"@, |v: Json| a_name(v)),
            need(j, "zone"@, |v: Json| name_option(v)),
            maybe(j, "start"@, |v: Json| clock_time(v)),
        ) {
            // "A `cron` or a `quartz` MUST NOT have one."
            (Some(grammar), Some(text), Some(zone), Some(start)) if start is Some
                ==> grammar is Rrule => Some(Calendar { grammar, text, zone, start }),
            _ => None,
        }
    }
}

/// "Exactly one of `every`, `times` and `stream`": of the first two.
#[verifier::opaque]
pub open spec fn timing(j: Json) -> Option<Timing> {
    match (maybe(j, "every"@, |v: Json| lasting(v)), maybe(j, "times"@, |v: Json| calendars(v))) {
        (Some(Some(every)), Some(None)) => Some(Timing::Every(every)),
        (Some(None), Some(Some(times))) if times.len() > 0 => Some(Timing::Times(times)),
        _ => None,
    }
}

/// "`schedule`: `{\"every\" L or \"times\", …}`, or `{\"stream\": true, …}`."
#[verifier::opaque]
pub open spec fn schedule(j: Json) -> Option<Schedule> {
    let nothing = Choice::Set(0int);
    if has_key(j, "stream"@) {
        match (
            exactly(j, seq!["stream"@, "lookback"@, "delay"@, "edges"@]) && get(j, "stream"@)
                == Some(Json::Bool(true)),
            maybe(j, "lookback"@, |v: Json| lasting(v)),
            unless(j, "delay"@, |v: Json| lasting(v), nothing),
            unless(j, "edges"@, |v: Json| option::<Edges>(v), Choice::Set(Edges::Closed)),
        ) {
            (true, Some(lookback), Some(delay), Some(edges)) => Some(
                Schedule {
                    timing: Timing::Stream,
                    begins: None,
                    ends: None,
                    lookback,
                    delay,
                    snap: Choice::Set(1),
                    edges,
                    reruns: Seq::empty(),
                },
            ),
            _ => None,
        }
    } else if !exactly(
        j,
        seq![
            "every"@,
            "times"@,
            "begins"@,
            "ends"@,
            "lookback"@,
            "reruns"@,
            "delay"@,
            "snap"@,
            "edges"@,
        ],
    ) {
        None
    } else {
        match (
            timing(j),
            maybe(j, "begins"@, |v: Json| utc_time(v)),
            maybe(j, "ends"@, |v: Json| utc_time(v)),
            need(j, "lookback"@, |v: Json| lasting(v)),
            maybe(j, "reruns"@, |v: Json| reruns(v)),
            unless(j, "delay"@, |v: Json| lasting(v), nothing),
            unless(j, "snap"@, |v: Json| lasting(v), Choice::Set(1int)),
            unless(j, "edges"@, |v: Json| option::<Edges>(v), Choice::Set(Edges::RightOpen)),
        ) {
            (
                Some(timing),
                Some(begins),
                Some(ends),
                Some(lookback),
                Some(reruns),
                Some(delay),
                Some(snap),
                Some(edges),
            ) if reruns matches Some(of) ==> of.len() > 0 => Some(
                Schedule {
                    timing,
                    begins,
                    ends,
                    lookback: Some(lookback),
                    delay,
                    snap,
                    edges,
                    reruns: match reruns {
                        Some(of) => of,
                        None => Seq::empty(),
                    },
                },
            ),
            _ => None,
        }
    }
}

/// "An item MUST have exactly one of the two": `days` and `dates`.
#[verifier::opaque]
pub open spec fn starting_days(j: Json) -> Option<Days> {
    match (maybe(j, "days"@, |v: Json| days(v)), maybe(j, "dates"@, |v: Json| dates(v))) {
        (Some(Some(days)), Some(None)) => Some(Days::OfWeek(days)),
        (Some(None), Some(Some(dates))) if dates.len() > 0 => Some(Days::OfMonth(dates)),
        _ => None,
    }
}

/// "`[{\"days\" or \"dates\", \"from\", \"to\", \"zone\"}]`."
#[verifier::opaque]
pub open spec fn hours(j: Json) -> Option<Hours> {
    if !exactly(j, seq!["days"@, "dates"@, "from"@, "to"@, "zone"@]) {
        None
    } else {
        match (
            starting_days(j),
            need(j, "from"@, |v: Json| a_name(v)),
            need(j, "to"@, |v: Json| a_name(v)),
            need(j, "zone"@, |v: Json| a_name(v)),
        ) {
            (Some(days), Some(from), Some(to), Some(zone)) => Some(Hours { days, from, to, zone }),
            _ => None,
        }
    }
}

/// "`trigger`: `{\"op\", \"count\" L}`."
#[verifier::opaque]
pub open spec fn trigger(j: Json) -> Option<(TriggerOp, Choice<nat>)> {
    match (
        exactly(j, seq!["op"@, "count"@]),
        need(j, "op"@, |v: Json| word_of::<TriggerOp>(v)),
        need(j, "count"@, |v: Json| count(v)),
    ) {
        (true, Some(op), Some(count)) => Some((op, count)),
        _ => None,
    }
}

/// "`cap`: `{\"n\" L, \"order\", \"past\"}`", and `per`.
#[verifier::opaque]
pub open spec fn cap(r: Readers, j: Json) -> Option<Cap> {
    if !exactly(j, seq!["n"@, "per"@, "order"@, "past"@]) {
        None
    } else {
        match (
            need(j, "n"@, |v: Json| count(v)),
            maybe(j, "per"@, |v: Json| lasting(v)),
            maybe(j, "order"@, |v: Json| order(r, v)),
            need(j, "past"@, |v: Json| option::<PastCap>(v)),
        ) {
            (Some(n), Some(per), Some(order), Some(past)) => Some(Cap { n, per, order, past }),
            _ => None,
        }
    }
}

/// "`dedup`: `{\"by\": \"events\" or terms, \"for\": duration or null}` […] or
/// `{\"open_for\", \"at_most\", \"by\"}`."
#[verifier::opaque]
pub open spec fn dedup(r: Readers, j: Json) -> Option<Dedup> {
    if has_key(j, "open_for"@) {
        match (
            exactly(j, seq!["open_for"@, "at_most"@, "by"@]),
            need(j, "open_for"@, |v: Json| lasting(v)),
            maybe(j, "at_most"@, |v: Json| lasting(v)),
            unless(j, "by"@, |v: Json| all_of(v, r.term), Seq::empty()),
        ) {
            (true, Some(open_for), Some(at_most), Some(by)) => Some(
                Dedup::Joins(open_for, at_most, by),
            ),
            _ => None,
        }
    } else {
        match (
            exactly(j, seq!["by"@, "for"@]),
            get(j, "by"@),
            need(j, "for"@, |v: Json| or_null(v, |l: Json| lasting(l))),
        ) {
            (true, Some(by), Some(long)) => if by == Json::Str("events"@) {
                Some(Dedup::SameEvents(long))
            } else {
                match all_of(by, r.term) {
                    Some(of) => Some(Dedup::SameValues(of, long)),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

/// "`consumes`: `{\"per\": terms}`."
#[verifier::opaque]
pub open spec fn consumes(r: Readers, j: Json) -> Option<Seq<Term>> {
    if exactly(j, seq!["per"@]) {
        need(j, "per"@, |v: Json| all_of(v, r.term))
    } else {
        None
    }
}

/// "`suppression`: `{\"for\" L, \"by\": terms, \"missing_key\", \"what\": \"alert\"
/// or \"notification\"}`."
#[verifier::opaque]
pub open spec fn suppression(r: Readers, j: Json) -> Option<(Choice<int>, Keyed, bool)> {
    match (
        exactly(j, seq!["by"@, "missing_key"@, "what"@, "for"@]),
        need(j, "for"@, |v: Json| lasting(v)),
        keyed_by(r, j, "by"@),
        get(j, "what"@),
    ) {
        (true, Some(long), Some(by), Some(what)) => if what == Json::Str("alert"@) {
            Some((long, by, false))
        } else if what == Json::Str("notification"@) {
            Some((long, by, true))
        } else {
            None
        },
        _ => None,
    }
}

/// "`guardrails`: a list of `{\"n\" L, \"per\" L, \"of\"}`."
#[verifier::opaque]
pub open spec fn guardrail(j: Json) -> Option<(Choice<nat>, Choice<int>, Option<Text>)> {
    match (
        exactly(j, seq!["n"@, "per"@, "of"@]),
        need(j, "n"@, |v: Json| count(v)),
        need(j, "per"@, |v: Json| lasting(v)),
        maybe(j, "of"@, |v: Json| a_name(v)),
    ) {
        (true, Some(n), Some(per), Some(of)) => Some((n, per, of)),
        _ => None,
    }
}

/// "`alert` says when the plan `main` runs and what its rows raise."
#[verifier::opaque]
pub open spec fn alert_form(r: Readers, j: Json) -> Option<Alert> {
    let some = |of: Option<Seq<Term>>| of matches Some(of) ==> of.len() > 0;
    if !exactly(
        j,
        seq![
            "schedule"@,
            "active"@,
            "unit"@,
            "group_by"@,
            "trigger"@,
            "cap"@,
            "dedup"@,
            "consumes"@,
            "suppression"@,
            "guardrails"@,
            "payload"@,
        ],
    ) || !(maybe(j, "group_by"@, |v: Json| all_of(v, r.term)) matches Some(of) && some(of)) || get(
        j,
        "guardrails"@,
    ) == Some(Json::List(Seq::empty())) {
        None
    } else {
        match (
            (
                need(j, "schedule"@, |v: Json| schedule(v)),
                need(j, "unit"@, |v: Json| word_of::<Unit>(v)),
            ),
            maybe(j, "active"@, |v: Json| all_hours(v)),
            unless(j, "group_by"@, |v: Json| all_of(v, r.term), Seq::empty()),
            unless(j, "trigger"@, |v: Json| trigger(v), (TriggerOp::Gt, Choice::Set(0nat))),
            maybe(j, "cap"@, |v: Json| cap(r, v)),
            maybe(j, "dedup"@, |v: Json| dedup(r, v)),
            maybe(j, "consumes"@, |v: Json| consumes(r, v)),
            maybe(j, "suppression"@, |v: Json| suppression(r, v)),
            unless(j, "guardrails"@, |v: Json| guardrails(v), Seq::empty()),
            unless(j, "payload"@, |v: Json| pairs(v, r.term), Seq::empty()),
        ) {
            (
                (Some(schedule), Some(unit)),
                Some(active),
                Some(group_by),
                Some(trigger),
                Some(cap),
                Some(dedup),
                Some(consumes),
                Some(suppression),
                Some(guardrails),
                Some(payload),
            ) => Some(
                Alert {
                    schedule,
                    active,
                    unit,
                    group_by,
                    trigger,
                    cap,
                    dedup,
                    consumes,
                    suppression,
                    guardrails,
                    payload,
                },
            ),
            _ => None,
        }
    }
}

/// "A limit no node can state […] is a `bound` of the module: `{\"name\",
/// \"max\" L, \"reason\", \"at\"}`."
#[verifier::opaque]
pub open spec fn bound(j: Json) -> Option<(Text, Choice<Value>)> {
    match (
        exactly(j, seq!["name"@, "max"@, "reason"@, "at"@]) && (get(j, "at"@) matches Some(at)
            ==> is_span(at)),
        need(j, "name"@, |v: Json| a_name(v)),
        need(j, "max"@, |v: Json| extent(v)),
    ) {
        (true, Some(name), Some(max)) => Some((name, max)),
        _ => None,
    }
}

/// The module a JSON value writes; `None` when it is not the form of one.
/// "A module is one JSON object."
#[verifier::opaque]
pub open spec fn module_of(j: Json) -> Option<Module> {
    let r = readers(depth(j));
    if !is_plain(j) || get(j, "mir"@) != Some(Json::Str("1.0"@)) || !exactly(
        j,
        seq![
            "mir"@,
            "language"@,
            "profile"@,
            "plans"@,
            "once"@,
            "tokenizers"@,
            "context"@,
            "bounds"@,
            "alert"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "language"@, |v: Json| a_name(v)),
            need(j, "profile"@, |v: Json| a_name(v)),
            need(j, "plans"@, |v: Json| by_names(v, r.plan)),
            unless(j, "once"@, |v: Json| names(v), Seq::empty()),
            unless(j, "tokenizers"@, |v: Json| names_by_name(v), Map::empty()),
            unless(j, "context"@, |v: Json| names(v), Seq::empty()),
            unless(j, "bounds"@, |v: Json| bounds(v), Seq::empty()),
            need(j, "alert"@, |v: Json| or_null(v, |a: Json| alert_form(r, a))),
        ) {
            (
                Some(language),
                Some(profile),
                Some(plans),
                Some(once),
                Some(tokenizers),
                Some(context),
                Some(bounds),
                Some(alert),
            ) => Some(
                Module {
                    language,
                    profile,
                    plans,
                    once: once.to_set(),
                    tokenizers,
                    context,
                    bounds,
                    alert,
                },
            ),
            _ => None,
        }
    }
}

/// "`name`: a name or a list; `clock`; `window`."
#[verifier::opaque]
pub open spec fn source_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "name"@, "clock"@, "window"@]) {
        None
    } else {
        match (
            need(j, "name"@, |j: Json| one_or_more_names(j)),
            unless(j, "clock"@, |j: Json| option::<Clock>(j), Choice::Set(Clock::Time)),
            unless(j, "window"@, |j: Json| reach(r, j), Reach::Run),
        ) {
            (Some(names), Some(clock), Some(window)) => Some(Plan::Source { names, clock, window }),
            _ => None,
        }
    }
}

/// "`name`, `columns`."
#[verifier::opaque]
pub open spec fn reference_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "name"@, "columns"@]) {
        None
    } else {
        match (need(j, "name"@, |j: Json| a_name(j)), need(j, "columns"@, |j: Json| names(j))) {
            (Some(name), Some(columns)) => Some(Plan::Reference { name, columns }),
            _ => None,
        }
    }
}

/// "`rule`, `clock`, `window`."
#[verifier::opaque]
pub open spec fn alerts_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "rule"@, "clock"@, "window"@]) {
        None
    } else {
        match (
            need(j, "rule"@, |j: Json| a_name(j)),
            unless(j, "clock"@, |j: Json| option::<Clock>(j), Choice::Set(Clock::Time)),
            unless(j, "window"@, |j: Json| reach(r, j), Reach::Run),
        ) {
            (Some(rule), Some(clock), Some(window)) => Some(Plan::Alerts { rule, clock, window }),
            _ => None,
        }
    }
}

/// "`columns`, `rows`."
#[verifier::opaque]
pub open spec fn values_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "columns"@, "rows"@]) {
        None
    } else {
        match (need(j, "columns"@, |j: Json| names(j)), need(j, "rows"@, |j: Json| rows(r, j))) {
            (Some(columns), Some(rows)) => Some(Plan::Values { columns, rows }),
            _ => None,
        }
    }
}

/// "`plan`."
#[verifier::opaque]
pub open spec fn ref_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "plan"@]) {
        None
    } else {
        match need(j, "plan"@, |j: Json| a_name(j)) {
            Some(plan) => Some(Plan::Ref { plan }),
            None => None,
        }
    }
}

/// "`input`, `where`; `from` when the query does not write it."
#[verifier::opaque]
pub open spec fn filter_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "input"@, "where"@, "from"@]) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "where"@, r.predicate),
            maybe(j, "from"@, |j: Json| set_by(j)),
        ) {
            (Some(input), Some(condition), Some(_from)) => Some(Plan::Filter { input, condition }),
            _ => None,
        }
    }
}

/// The columns under two keys: names, and patterns.
pub open spec fn some_columns(j: Json, exact: Text, like: Text) -> Option<Naming> {
    match (
        unless(j, exact, |j: Json| names(j), Seq::empty()),
        unless(j, like, |j: Json| names(j), Seq::empty()),
    ) {
        (Some(names), Some(like)) => Some(Naming { names, like }),
        _ => None,
    }
}

/// "`input`, `set`; `keep`: a list of names, and `keep_like`: a list of
/// patterns, or `drop` and `drop_like`."
#[verifier::opaque]
pub open spec fn map_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "input"@, "set"@, "keep"@, "keep_like"@, "drop"@, "drop_like"@]) {
        None
    } else {
        let keeps = has_key(j, "keep"@) || has_key(j, "keep_like"@);
        let drops = has_key(j, "drop"@) || has_key(j, "drop_like"@);
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "set"@, |j: Json| pairs(j, r.term)),
            some_columns(j, "keep"@, "keep_like"@),
            some_columns(j, "drop"@, "drop_like"@),
        ) {
            (Some(input), Some(set), Some(keep), Some(drop)) => if !(keeps && drops) {
                Some(
                    Plan::Map {
                        input,
                        set,
                        // "A `keep_like` left out is not an empty one."
                        keep: if keeps {
                            Some(keep)
                        } else {
                            None
                        },
                        drop,
                    },
                )
            } else {
                None
            },
            _ => None,
        }
    }
}

/// "`input`; `columns`; `index`; `missing`, `empty`; `maps`."
#[verifier::opaque]
pub open spec fn expand_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "input"@, "columns"@, "missing"@, "empty"@, "index"@, "maps"@]) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "columns"@, |j: Json| two_names(j)),
            maybe(j, "index"@, |j: Json| a_name(j)),
            need(j, "missing"@, |j: Json| option::<DropKeep>(j)),
            need(j, "empty"@, |j: Json| option::<DropKeep>(j)),
            unless(j, "maps"@, |j: Json| option::<Maps>(j), Choice::Set(Maps::One)),
        ) {
            (
                Some(input),
                Some(columns),
                Some(index),
                Some(missing),
                Some(empty),
                Some(maps),
            ) => Some(Plan::Expand { input, columns, index, missing, empty, maps }),
            _ => None,
        }
    }
}

/// "`input`, `time`; `size`, `step`; `origin`; `as`: two names; `partial`."
#[verifier::opaque]
pub open spec fn hop_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "input"@, "time"@, "size"@, "step"@, "as"@, "origin"@, "partial"@]) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "time"@, r.term),
            need(j, "size"@, |j: Json| lasting(j)),
            need(j, "step"@, |j: Json| lasting(j)),
            maybe(j, "origin"@, r.term),
            unless(j, "partial"@, |j: Json| option::<DropKeep>(j), Choice::Set(DropKeep::Keep)),
            need(j, "as"@, |j: Json| names(j)),
        ) {
            (
                Some(input),
                Some(time),
                Some(size),
                Some(step),
                Some(origin),
                Some(partial),
                Some(ends),
            ) => if ends.len() == 2 {
                Some(
                    Plan::Hop {
                        input,
                        time,
                        size,
                        step,
                        origin,
                        partial,
                        start: ends[0],
                        end: ends[1],
                    },
                )
            } else {
                None
            },
            _ => None,
        }
    }
}

/// "`inputs`; `tag`: a name."
#[verifier::opaque]
pub open spec fn union_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "inputs"@, "tag"@]) {
        None
    } else {
        match (
            need(j, "inputs"@, |j: Json| all_of(j, r.plan)),
            maybe(j, "tag"@, |j: Json| a_name(j)),
        ) {
            (Some(inputs), Some(tag)) => Some(Plan::Union { inputs, tag }),
            _ => None,
        }
    }
}

/// "`input`; `keys`; `aggs`; key options; `max_groups`, `past`; `on_empty`."
#[verifier::opaque]
pub open spec fn group_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "input"@,
            "keys"@,
            "aggs"@,
            "max_groups"@,
            "past"@,
            "on_empty"@,
            "missing_key"@,
            "list_key"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "keys"@, |j: Json| pairs(j, r.term)),
            keyed(j, Seq::empty()),
            need(j, "aggs"@, |j: Json| aggregates(r, j)),
            maybe(j, "max_groups"@, |j: Json| count(j)),
            maybe(j, "past"@, |j: Json| option::<PastGroups>(j)),
            maybe(j, "on_empty"@, |j: Json| option::<OnEmpty>(j)),
        ) {
            (
                Some(input),
                Some(of),
                Some(options),
                Some(aggs),
                Some(max_groups),
                Some(past),
                Some(on_empty),
            ) => Some(
                Plan::Group {
                    input,
                    names: of.map_values(|k: (Text, Term)| k.0),
                    keys: Keyed { terms: of.map_values(|k: (Text, Term)| k.1), ..options },
                    aggs,
                    max_groups,
                    past,
                    on_empty,
                },
            ),
            _ => None,
        }
    }
}

/// "`input`; `partition`; key options; `order`; `frame`; `reset`; `aggs`."
#[verifier::opaque]
pub open spec fn window_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "input"@,
            "partition"@,
            "order"@,
            "frame"@,
            "aggs"@,
            "reset"@,
            "missing_key"@,
            "list_key"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            keyed_by(r, j, "partition"@),
            need(j, "order"@, |j: Json| order(r, j)),
            need(j, "frame"@, |j: Json| frame(r, j)),
            unless(j, "reset"@, |j: Json| resets(r, j), (None, None)),
            need(j, "aggs"@, |j: Json| aggregates(r, j)),
        ) {
            (
                Some(input),
                Some(partition),
                Some(order),
                Some(frame),
                Some(reset),
                Some(aggs),
            ) => Some(
                Plan::Window {
                    input,
                    partition,
                    order,
                    frame,
                    before: reset.0,
                    after: reset.1,
                    aggs,
                },
            ),
            _ => None,
        }
    }
}

/// "`input`; `partition`; key options; `order`; `time`; `starts`, `ends`; `max_gap`, `max_span`, `max_rows`; `edge`; `as`; `first`."
#[verifier::opaque]
pub open spec fn session_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "input"@,
            "partition"@,
            "order"@,
            "time"@,
            "as"@,
            "first"@,
            "starts"@,
            "ends"@,
            "max_gap"@,
            "max_span"@,
            "max_rows"@,
            "edge"@,
            "missing_key"@,
            "list_key"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            keyed_by(r, j, "partition"@),
            need(j, "order"@, |j: Json| order(r, j)),
            need(j, "time"@, r.term),
            maybe(j, "first"@, |j: Json| a_name(j)),
            maybe(j, "starts"@, r.predicate),
            maybe(j, "ends"@, r.predicate),
            maybe(j, "max_gap"@, |j: Json| extent(j)),
        ) {
            (
                Some(input),
                Some(partition),
                Some(order),
                Some(time),
                Some(first),
                Some(starts),
                Some(ends),
                Some(max_gap),
            ) => match (
                maybe(j, "max_span"@, |j: Json| extent(j)),
                maybe(j, "max_rows"@, |j: Json| count(j)),
                maybe(j, "edge"@, |j: Json| option::<Edge>(j)),
                need(j, "as"@, |j: Json| a_name(j)),
            ) {
                (Some(max_span), Some(max_rows), Some(edge), Some(name)) => Some(
                    Plan::Session {
                        input,
                        partition,
                        order,
                        time,
                        first,
                        starts,
                        ends,
                        max_gap,
                        max_span,
                        max_rows,
                        edge,
                        name,
                    },
                ),
                _ => None,
            },
            _ => None,
        }
    }
}

/// "`input`; `partition`; key options; `order`; `state`; `steps`; `emit`."
#[verifier::opaque]
pub open spec fn scan_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "input"@,
            "partition"@,
            "order"@,
            "state"@,
            "steps"@,
            "emit"@,
            "missing_key"@,
            "list_key"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            keyed_by(r, j, "partition"@),
            need(j, "order"@, |j: Json| order(r, j)),
            need(j, "state"@, |j: Json| pairs(j, r.term)),
            need(j, "steps"@, |j: Json| scan_steps(r, j)),
            need(j, "emit"@, r.predicate),
        ) {
            (
                Some(input),
                Some(partition),
                Some(order),
                Some(state),
                Some(steps),
                Some(emit),
            ) => Some(Plan::Scan { input, partition, order, state, steps, emit }),
            _ => None,
        }
    }
}

/// "`input`; `keys`; `axis`; `from`, `to`; `step`; `set`; `on_empty`."
#[verifier::opaque]
pub open spec fn fill_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq!["node"@, "input"@, "keys"@, "axis"@, "from"@, "to"@, "step"@, "set"@, "on_empty"@],
    ) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "keys"@, |j: Json| names(j)),
            need(j, "axis"@, |j: Json| a_name(j)),
            need(j, "from"@, r.term),
            need(j, "to"@, r.term),
            need(j, "step"@, |j: Json| amount(j)),
            need(j, "set"@, |j: Json| pairs(j, r.term)),
            maybe(j, "on_empty"@, |j: Json| option::<OnEmpty>(j)),
        ) {
            (
                Some(input),
                Some(keys),
                Some(axis),
                Some(from),
                Some(to),
                Some(step),
                Some(set),
                Some(on_empty),
            ) => Some(Plan::Fill { input, keys, axis, from, to, step, set, on_empty }),
            _ => None,
        }
    }
}

/// "`input`; `n`; `per`; key options; `order`; `ties`; `past`."
#[verifier::opaque]
pub open spec fn keep_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "input"@,
            "n"@,
            "order"@,
            "per"@,
            "ties"@,
            "past"@,
            "missing_key"@,
            "list_key"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "n"@, |j: Json| count(j)),
            unless(j, "per"@, |j: Json| all_of(j, r.term), Seq::empty()),
            keyed(j, Seq::empty()),
            need(j, "order"@, |j: Json| order(r, j)),
            unless(j, "ties"@, |j: Json| option::<KeepTies>(j), Choice::Set(KeepTies::Pick)),
            unless(j, "past"@, |j: Json| option::<PastKeep>(j), Choice::Set(PastKeep::Cut)),
        ) {
            (
                Some(input),
                Some(n),
                Some(terms),
                Some(options),
                Some(order),
                Some(ties),
                Some(past),
            ) => Some(Plan::Keep { input, n, per: Keyed { terms, ..options }, order, ties, past }),
            _ => None,
        }
    }
}

/// "`kind`; `left`, `right`; `on`; key options; `where`; `names`; `clash`."
#[verifier::opaque]
pub open spec fn join_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "kind"@,
            "left"@,
            "right"@,
            "on"@,
            "where"@,
            "names"@,
            "clash"@,
            "missing_key"@,
            "list_key"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "kind"@, |j: Json| word_of::<JoinKind>(j)),
            need(j, "left"@, |j: Json| boxed(r.plan, j)),
            need(j, "right"@, |j: Json| boxed(r.plan, j)),
            need(j, "on"@, |j: Json| equals(r, j)),
            maybe(j, "missing_key"@, |j: Json| option::<MissingKey>(j)),
            unless(j, "list_key"@, |j: Json| option::<ListKey>(j), Choice::Set(ListKey::Whole)),
            maybe(j, "where"@, r.predicate),
            unless(j, "names"@, |v: Json| names_by_name(v), Map::empty()),
        ) {
            (
                Some(kind),
                Some(left),
                Some(right),
                Some(on),
                Some(missing),
                Some(list),
                Some(condition),
                Some(names),
            ) => match unless(j, "clash"@, |j: Json| option::<Clash>(j), Choice::Set(Clash::Left)) {
                Some(clash) => Some(
                    Plan::Join { kind, left, right, on, missing, list, condition, names, clash },
                ),
                None => None,
            },
            _ => None,
        }
    }
}

/// The keys of a sequence ("Sequences").
#[verifier::opaque]
pub open spec fn sequence_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "steps"@,
            "order"@,
            "ties"@,
            "within"@,
            "pick"@,
            "in_order"@,
            "reuse"@,
            "edge"@,
            "until"@,
            "settled"@,
            "missing_key"@,
            "list_key"@,
        ],
    ) {
        None
    } else {
        match (
            need(j, "steps"@, |j: Json| steps(r, j)),
            need(j, "order"@, |j: Json| order(r, j)),
            unless(j, "in_order"@, |j: Json| option::<bool>(j), Choice::Set(true)),
            unless(j, "reuse"@, |j: Json| option::<bool>(j), Choice::Set(false)),
            need(j, "ties"@, |j: Json| option::<StepTies>(j)),
            need(j, "within"@, |j: Json| or_null(j, |j: Json| lasting(j))),
            maybe(j, "edge"@, |j: Json| option::<Edge>(j)),
            maybe(j, "until"@, |j: Json| until(r, j)),
        ) {
            (
                Some(steps),
                Some(order),
                Some(in_order),
                Some(reuse),
                Some(ties),
                Some(within),
                Some(edge),
                Some(until),
            ) => match (
                maybe(j, "settled"@, |j: Json| option::<bool>(j)),
                need(j, "pick"@, |j: Json| option::<PickKind>(j)),
                maybe(j, "missing_key"@, |j: Json| option::<MissingKey>(j)),
                unless(j, "list_key"@, |j: Json| option::<ListKey>(j), Choice::Set(ListKey::Whole)),
            ) {
                (Some(settled), Some(pick), Some(missing), Some(list)) => Some(
                    Plan::Sequence {
                        steps,
                        order,
                        in_order,
                        reuse,
                        ties,
                        within,
                        edge,
                        until,
                        settled,
                        pick,
                        missing,
                        list,
                    },
                ),
                _ => None,
            },
            _ => None,
        }
    }
}

/// "`link`; `from`, `to`; `min`, `max`; `time`; `start`, `end`; `as`."
#[verifier::opaque]
pub open spec fn path_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq!["node"@, "link"@, "from"@, "to"@, "min"@, "max"@, "as"@, "time"@, "start"@, "end"@],
    ) {
        None
    } else {
        match (
            need(j, "link"@, |j: Json| boxed(r.plan, j)),
            need(j, "from"@, r.term),
            need(j, "to"@, r.term),
            need(j, "min"@, |j: Json| count(j)),
            need(j, "max"@, |j: Json| or_null(j, |j: Json| count(j))),
            maybe(j, "time"@, r.term),
            maybe(j, "start"@, r.predicate),
            maybe(j, "end"@, r.predicate),
        ) {
            (
                Some(link),
                Some(from),
                Some(to),
                Some(min),
                Some(max),
                Some(time),
                Some(start),
                Some(end),
            ) => match need(j, "as"@, |j: Json| names(j)) {
                Some(of) => if of.len() == 3 {
                    Some(
                        Plan::Path {
                            link,
                            from,
                            to,
                            min,
                            max,
                            time,
                            start,
                            end,
                            first: of[0],
                            last: of[1],
                            hops: of[2],
                        },
                    )
                } else {
                    None
                },
                None => None,
            },
            _ => None,
        }
    }
}

/// "`input`; `params`; `plan`; `kind`: `inner`, `left`; `max`, `past`."
#[verifier::opaque]
pub open spec fn apply_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "input"@, "params"@, "plan"@, "kind"@, "max"@, "past"@]) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "params"@, |j: Json| pairs(j, r.term)),
            need(j, "plan"@, |j: Json| boxed(r.plan, j)),
            need(j, "kind"@, |j: Json| word_of::<JoinKind>(j)),
            maybe(j, "max"@, |j: Json| count(j)),
            maybe(j, "past"@, |j: Json| option::<PastApply>(j)),
        ) {
            (
                Some(input),
                Some(params),
                Some(plan),
                Some(kind),
                Some(max),
                Some(past),
            ) => if kind is Inner || kind is Left {
                Some(Plan::Apply { input, params, plan, left: kind is Left, max, past })
            } else {
                None
            },
            _ => None,
        }
    }
}

/// "`box`: its name; `inputs`; `args`; signature."
#[verifier::opaque]
pub open spec fn box_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(
        j,
        seq![
            "node"@,
            "box"@,
            "args"@,
            "why"@,
            "reads"@,
            "same_answer"@,
            "on_failure"@,
            "holds"@,
            "inputs"@,
            "rows"@,
            "sets"@,
        ],
    ) {
        None
    } else {
        match (
            opaque(r, j),
            unless(j, "inputs"@, |j: Json| all_of(j, r.plan), Seq::empty()),
            unless(j, "rows"@, |j: Json| word_of::<BoxRows>(j), BoxRows::Any),
            maybe(j, "sets"@, |j: Json| names(j)),
        ) {
            (Some(call), Some(inputs), Some(rows), Some(sets)) => Some(
                Plan::Opaque { call, inputs, rows, sets },
            ),
            _ => None,
        }
    }
}

/// "`input`, `target`."
#[verifier::opaque]
pub open spec fn write_form(r: Readers, j: Json) -> Option<Plan> {
    if !only(j, seq!["node"@, "input"@, "target"@]) {
        None
    } else {
        match (
            need(j, "input"@, |j: Json| boxed(r.plan, j)),
            need(j, "target"@, |j: Json| a_name(j)),
        ) {
            (Some(input), Some(target)) => Some(Plan::Write { input, target }),
            _ => None,
        }
    }
}

/// A plan node: "[the] schema says which keys each node takes and which it requires".
#[verifier::opaque]
pub open spec fn plan_form(r: Readers, j: Json) -> Option<Plan> {
    match get(j, "node"@) {
        Some(Json::Str(kind)) => if kind == "source"@ {
            source_form(r, j)
        } else if kind == "reference"@ {
            reference_form(r, j)
        } else if kind == "alerts"@ {
            alerts_form(r, j)
        } else if kind == "values"@ {
            values_form(r, j)
        } else if kind == "ref"@ {
            ref_form(r, j)
        } else if kind == "filter"@ {
            filter_form(r, j)
        } else if kind == "map"@ {
            map_form(r, j)
        } else if kind == "expand"@ {
            expand_form(r, j)
        } else if kind == "hop"@ {
            hop_form(r, j)
        } else if kind == "union"@ {
            union_form(r, j)
        } else if kind == "group"@ {
            group_form(r, j)
        } else if kind == "window"@ {
            window_form(r, j)
        } else if kind == "session"@ {
            session_form(r, j)
        } else if kind == "scan"@ {
            scan_form(r, j)
        } else if kind == "fill"@ {
            fill_form(r, j)
        } else if kind == "keep"@ {
            keep_form(r, j)
        } else if kind == "join"@ {
            join_form(r, j)
        } else if kind == "sequence"@ {
            sequence_form(r, j)
        } else if kind == "path"@ {
            path_form(r, j)
        } else if kind == "apply"@ {
            apply_form(r, j)
        } else if kind == "box"@ {
            box_form(r, j)
        } else if kind == "write"@ {
            write_form(r, j)
        } else {
            None
        },
        _ => None,
    }
}

/// `lower` and its options.
#[verifier::opaque]
pub open spec fn lower_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["case"@])) {
        None
    } else {
        match need(j, "case"@, |j: Json| option::<Case>(j)) {
            Some(case) => Some(Function::Lower { case }),
            None => None,
        }
    }
}

/// `upper` and its options.
#[verifier::opaque]
pub open spec fn upper_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["case"@])) {
        None
    } else {
        match need(j, "case"@, |j: Json| option::<Case>(j)) {
            Some(case) => Some(Function::Upper { case }),
            None => None,
        }
    }
}

/// `length` and its options.
#[verifier::opaque]
pub open spec fn length_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["unit"@])) {
        None
    } else {
        match need(j, "unit"@, |j: Json| option::<TextUnit>(j)) {
            Some(unit) => Some(Function::Length { unit }),
            None => None,
        }
    }
}

/// `substring` and its options.
#[verifier::opaque]
pub open spec fn substring_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["unit"@])) {
        None
    } else {
        match need(j, "unit"@, |j: Json| option::<TextUnit>(j)) {
            Some(unit) => Some(Function::Substring { unit }),
            None => None,
        }
    }
}

/// `concat` and its options.
#[verifier::opaque]
pub open spec fn concat_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["missing"@])) {
        None
    } else {
        match unless(j, "missing"@, |j: Json| text_option(j), Choice::Set("spread"@)) {
            Some(missing) => Some(Function::Concat { missing }),
            None => None,
        }
    }
}

/// `trim` and its options.
#[verifier::opaque]
pub open spec fn trim_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["chars"@, "side"@])) {
        None
    } else {
        match (
            maybe(j, "chars"@, |j: Json| a_name(j)),
            unless(j, "side"@, |j: Json| option::<TextSide>(j), Choice::Set(TextSide::Both)),
        ) {
            (Some(chars), Some(side)) => Some(Function::Trim { chars, side }),
            _ => None,
        }
    }
}

/// `replace` and its options.
#[verifier::opaque]
pub open spec fn replace_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["dialect"@, "flags"@, "case"@, "first"@])) {
        None
    } else {
        match (
            maybe(j, "dialect"@, |j: Json| option::<Dialect>(j)),
            unless(j, "flags"@, |j: Json| flags(j), Seq::empty()),
            unless(j, "case"@, |j: Json| option::<Case>(j), Choice::Set(Case::Exact)),
            unless(j, "first"@, |j: Json| option::<bool>(j), Choice::Set(false)),
        ) {
            (Some(whose), Some(flags), Some(case), Some(first)) => Some(
                Function::Replace {
                    dialect: match whose {
                        Some(d) => Some((d, flags)),
                        None => None,
                    },
                    case,
                    first,
                },
            ),
            _ => None,
        }
    }
}

/// `capture` and its options.
#[verifier::opaque]
pub open spec fn capture_form(r: Readers, j: Json) -> Option<Function> {
    if !only(
        j,
        call_keys(
            seq!["pattern"@, "dialect"@, "case"@, "flags"@, "group"@, "no_match"@, "all"@, "max"@],
        ),
    ) {
        None
    } else {
        match (
            need(j, "pattern"@, |j: Json| a_name(j)),
            need(j, "dialect"@, |j: Json| option::<Dialect>(j)),
            need(j, "case"@, |j: Json| option::<Case>(j)),
            unless(j, "flags"@, |j: Json| flags(j), Seq::empty()),
            maybe(j, "group"@, |j: Json| capture_group(j)),
            unless(j, "no_match"@, |j: Json| option::<NoMatch>(j), Choice::Set(NoMatch::Missing)),
            unless(j, "all"@, |j: Json| option::<bool>(j), Choice::Set(false)),
            maybe(j, "max"@, |j: Json| count(j)),
        ) {
            (
                Some(pattern),
                Some(dialect),
                Some(case),
                Some(flags),
                Some(group),
                Some(no_match),
                Some(all),
                Some(max),
            ) => Some(
                Function::Capture { pattern, dialect, case, flags, group, no_match, all, max },
            ),
            _ => None,
        }
    }
}

/// `truncate` and its options.
#[verifier::opaque]
pub open spec fn truncate_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["max"@, "unit"@, "past"@])) {
        None
    } else {
        match (
            need(j, "max"@, |j: Json| count(j)),
            need(j, "unit"@, |j: Json| option::<TextUnit>(j)),
            need(j, "past"@, |j: Json| option::<PastLength>(j)),
        ) {
            (Some(max), Some(unit), Some(past)) => Some(Function::Truncate { max, unit, past }),
            _ => None,
        }
    }
}

/// `cast` and its options.
#[verifier::opaque]
pub open spec fn cast_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["to"@, "on_fail"@, "unit"@, "fraction"@])) {
        None
    } else {
        match (
            need(j, "to"@, |j: Json| word_of::<Kind>(j)),
            unless(j, "on_fail"@, |j: Json| option::<OnFail>(j), Choice::Set(OnFail::Missing)),
            maybe(j, "unit"@, |j: Json| a_duration(j)),
            unless(j, "fraction"@, |j: Json| option::<Fraction>(j), Choice::Set(Fraction::Cut)),
        ) {
            (Some(to), Some(on_fail), Some(unit), Some(fraction)) => Some(
                Function::Cast { to, on_fail, unit, fraction },
            ),
            _ => None,
        }
    }
}

/// `divide` and its options.
#[verifier::opaque]
pub open spec fn divide_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["result"@])) {
        None
    } else {
        match need(j, "result"@, |j: Json| option::<Quotient>(j)) {
            Some(result) => Some(Function::Divide { result }),
            None => None,
        }
    }
}

/// `modulo` and its options.
#[verifier::opaque]
pub open spec fn modulo_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["result"@])) {
        None
    } else {
        match need(j, "result"@, |j: Json| option::<Whole>(j)) {
            Some(result) => Some(Function::Modulo { result }),
            None => None,
        }
    }
}

/// `log` and its options.
#[verifier::opaque]
pub open spec fn log_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["base"@])) {
        None
    } else {
        match maybe(j, "base"@, |j: Json| a_number(j)) {
            Some(base) => Some(Function::Log { base }),
            None => None,
        }
    }
}

/// `round` and its options.
#[verifier::opaque]
pub open spec fn round_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["half"@, "digits"@])) {
        None
    } else {
        match (
            need(j, "half"@, |j: Json| option::<Half>(j)),
            unless(j, "digits"@, |j: Json| whole_number(j), 0),
        ) {
            (Some(half), Some(digits)) => Some(Function::Round { half, digits }),
            _ => None,
        }
    }
}

/// `coalesce` and its options.
#[verifier::opaque]
pub open spec fn coalesce_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["empty"@])) {
        None
    } else {
        match unless(j, "empty"@, |j: Json| option::<bool>(j), Choice::Set(false)) {
            Some(empty) => Some(Function::Coalesce { empty }),
            None => None,
        }
    }
}

/// `bin` and its options.
#[verifier::opaque]
pub open spec fn bin_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["width"@, "origin"@])) {
        None
    } else {
        match (
            need(j, "width"@, |j: Json| amount(j)),
            maybe(j, "origin"@, |j: Json| boxed(r.term, j)),
        ) {
            (Some(width), Some(origin)) => Some(Function::Bin { width, origin }),
            _ => None,
        }
    }
}

/// `date_diff` and its options.
#[verifier::opaque]
pub open spec fn date_diff_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["unit"@, "count"@, "zone"@])) {
        None
    } else {
        match (
            need(j, "unit"@, |j: Json| word_of::<DateUnit>(j)),
            need(j, "count"@, |j: Json| word_of::<DateCount>(j)),
            unless(j, "zone"@, |j: Json| name_option(j), Choice::Set("UTC"@)),
        ) {
            (Some(unit), Some(count), Some(zone)) => Some(Function::DateDiff { unit, count, zone }),
            _ => None,
        }
    }
}

/// `date_part` and its options.
#[verifier::opaque]
pub open spec fn date_part_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["part"@, "zone"@])) {
        None
    } else {
        match (
            need(j, "part"@, |j: Json| word_of::<DatePart>(j)),
            unless(j, "zone"@, |j: Json| name_option(j), Choice::Set("UTC"@)),
        ) {
            (Some(part), Some(zone)) => Some(Function::DatePart { part, zone }),
            _ => None,
        }
    }
}

/// A format that `format_time` takes. "A module whose format has another letter
/// after a `%`, or ends in a single `%`, is refused."
pub open spec fn a_format(j: Json) -> Option<Text> {
    match a_name(j) {
        Some(format) if crate::dated::is_format(format) => Some(format),
        _ => None,
    }
}

/// "And so is a `parse_time` with a letter that only `format_time` takes."
pub open spec fn a_read_format(j: Json) -> Option<Text> {
    match a_name(j) {
        Some(format) if crate::dated::is_read_format(format) => Some(format),
        _ => None,
    }
}

/// `format_time` and its options.
#[verifier::opaque]
pub open spec fn format_time_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["format"@, "zone"@])) {
        None
    } else {
        match (
            need(j, "format"@, |j: Json| a_format(j)),
            unless(j, "zone"@, |j: Json| name_option(j), Choice::Set("UTC"@)),
        ) {
            (Some(format), Some(zone)) => Some(Function::FormatTime { format, zone }),
            _ => None,
        }
    }
}

/// `parse_time` and its options.
#[verifier::opaque]
pub open spec fn parse_time_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["format"@, "zone"@, "on_fail"@])) {
        None
    } else {
        match (
            need(j, "format"@, |j: Json| a_read_format(j)),
            unless(j, "zone"@, |j: Json| name_option(j), Choice::Set("UTC"@)),
            unless(j, "on_fail"@, |j: Json| option::<OnFail>(j), Choice::Set(OnFail::Missing)),
        ) {
            (Some(format), Some(zone), Some(on_fail)) => Some(
                Function::ParseTime { format, zone, on_fail },
            ),
            _ => None,
        }
    }
}

/// `format_number` and its options.
#[verifier::opaque]
pub open spec fn format_number_form(r: Readers, j: Json) -> Option<Function> {
    if !only(
        j,
        call_keys(seq!["base"@, "width"@, "decimals"@, "case"@, "separator"@, "negative"@]),
    ) {
        None
    } else {
        match (
            unless(j, "base"@, |j: Json| natural(j), 10),
            maybe(j, "width"@, |j: Json| natural(j)),
            maybe(j, "decimals"@, |j: Json| natural(j)),
            unless(j, "case"@, |j: Json| a_name(j), "lower"@),
            maybe(j, "separator"@, |j: Json| a_text(j)),
            unless(j, "negative"@, |j: Json| word_of::<Negative>(j), Negative::Sign),
        ) {
            (
                Some(base),
                Some(width),
                Some(decimals),
                Some(letters),
                Some(separator),
                Some(negative),
            ) => if (base == 2 || base == 8 || base == 10 || base == 16) && width != Some(0nat) && (
            letters == "lower"@ || letters == "upper"@) {
                Some(
                    Function::FormatNumber {
                        base,
                        width,
                        decimals,
                        case: letters == "upper"@,
                        separator,
                        negative,
                    },
                )
            } else {
                None
            },
            _ => None,
        }
    }
}

/// `parse_json` and its options.
#[verifier::opaque]
pub open spec fn parse_json_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["on_fail"@])) {
        None
    } else {
        match unless(j, "on_fail"@, |j: Json| option::<OnFail>(j), Choice::Set(OnFail::Missing)) {
            Some(on_fail) => Some(Function::ParseJson { on_fail }),
            None => None,
        }
    }
}

/// `list_map` and its options.
#[verifier::opaque]
pub open spec fn list_map_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["as"@, "do"@])) {
        None
    } else {
        match (need(j, "as"@, |j: Json| a_name(j)), need(j, "do"@, |j: Json| boxed(r.term, j))) {
            (Some(name), Some(make)) => Some(Function::ListMap { name, make }),
            _ => None,
        }
    }
}

/// `list_filter` and its options.
#[verifier::opaque]
pub open spec fn list_filter_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["as"@, "where"@])) {
        None
    } else {
        match (
            need(j, "as"@, |j: Json| a_name(j)),
            need(j, "where"@, |j: Json| boxed(r.predicate, j)),
        ) {
            (Some(name), Some(condition)) => Some(Function::ListFilter { name, condition }),
            _ => None,
        }
    }
}

/// A character set: "`UTF-8` (default), `UTF-16LE`, `UTF-16BE`, `ISO-8859-1`".
#[verifier::opaque]
pub open spec fn a_charset(j: Json) -> Option<Charset> {
    if j == Json::Str("UTF-8"@) {
        Some(Charset::Utf8)
    } else if j == Json::Str("UTF-16LE"@) {
        Some(Charset::Utf16Le)
    } else if j == Json::Str("UTF-16BE"@) {
        Some(Charset::Utf16Be)
    } else if j == Json::Str("ISO-8859-1"@) {
        Some(Charset::Latin1)
    } else {
        None
    }
}

/// `url_decode` and its options.
#[verifier::opaque]
pub open spec fn url_decode_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["plus"@, "on_fail"@, "charset"@])) {
        None
    } else {
        match (
            need(j, "plus"@, |j: Json| option::<Plus>(j)),
            unless(
                j,
                "on_fail"@,
                |j: Json| option::<OnUrlFail>(j),
                Choice::Set(OnUrlFail::Missing),
            ),
            maybe(j, "charset"@, |j: Json| a_charset(j)),
        ) {
            (Some(plus), Some(on_fail), Some(charset)) => Some(
                Function::UrlDecode { plus, on_fail, charset },
            ),
            _ => None,
        }
    }
}

/// `base64_decode` and its options.
pub open spec fn base64_decode_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["on_fail"@, "charset"@])) {
        None
    } else {
        match (
            unless(j, "on_fail"@, |j: Json| option::<OnFail>(j), Choice::Set(OnFail::Missing)),
            maybe(j, "charset"@, |j: Json| a_charset(j)),
        ) {
            (Some(on_fail), Some(charset)) => Some(Function::Base64Decode { on_fail, charset }),
            _ => None,
        }
    }
}

/// `hex_decode` and its options.
#[verifier::opaque]
pub open spec fn hex_decode_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["on_fail"@, "charset"@])) {
        None
    } else {
        match (
            unless(j, "on_fail"@, |j: Json| option::<OnFail>(j), Choice::Set(OnFail::Missing)),
            maybe(j, "charset"@, |j: Json| a_charset(j)),
        ) {
            (Some(on_fail), Some(charset)) => Some(Function::HexDecode { on_fail, charset }),
            _ => None,
        }
    }
}

/// `hash` and its options.
#[verifier::opaque]
pub open spec fn hash_form(r: Readers, j: Json) -> Option<Function> {
    if !only(j, call_keys(seq!["algorithm"@])) {
        None
    } else {
        match need(j, "algorithm"@, |j: Json| word_of::<Algorithm>(j)) {
            Some(algorithm) => Some(Function::Hash { algorithm }),
            None => None,
        }
    }
}

/// A function: "a call names a function of this table and gives its options".
#[verifier::opaque]
pub open spec fn function_form(r: Readers, j: Json) -> Option<Function> {
    match get(j, "call"@) {
        Some(Json::Str(name)) => if name == "lower"@ {
            lower_form(r, j)
        } else if name == "upper"@ {
            upper_form(r, j)
        } else if name == "length"@ {
            length_form(r, j)
        } else if name == "substring"@ {
            substring_form(r, j)
        } else if name == "concat"@ {
            concat_form(r, j)
        } else if name == "trim"@ {
            trim_form(r, j)
        } else if name == "replace"@ {
            replace_form(r, j)
        } else if name == "capture"@ {
            capture_form(r, j)
        } else if name == "split"@ {
            plain(j, Function::Split)
        } else if name == "join"@ {
            plain(j, Function::Join)
        } else if name == "truncate"@ {
            truncate_form(r, j)
        } else if name == "cast"@ {
            cast_form(r, j)
        } else if name == "add"@ {
            plain(j, Function::Add)
        } else if name == "subtract"@ {
            plain(j, Function::Subtract)
        } else if name == "multiply"@ {
            plain(j, Function::Multiply)
        } else if name == "divide"@ {
            divide_form(r, j)
        } else if name == "modulo"@ {
            modulo_form(r, j)
        } else if name == "abs"@ {
            plain(j, Function::Abs)
        } else if name == "floor"@ {
            plain(j, Function::Floor)
        } else if name == "ceil"@ {
            plain(j, Function::Ceil)
        } else if name == "sqrt"@ {
            plain(j, Function::Sqrt)
        } else if name == "log"@ {
            log_form(r, j)
        } else if name == "pow"@ {
            plain(j, Function::Pow)
        } else if name == "round"@ {
            round_form(r, j)
        } else if name == "least"@ {
            plain(j, Function::Least)
        } else if name == "greatest"@ {
            plain(j, Function::Greatest)
        } else if name == "coalesce"@ {
            coalesce_form(r, j)
        } else if name == "bin"@ {
            bin_form(r, j)
        } else if name == "date_diff"@ {
            date_diff_form(r, j)
        } else if name == "date_part"@ {
            date_part_form(r, j)
        } else if name == "format_time"@ {
            format_time_form(r, j)
        } else if name == "parse_time"@ {
            parse_time_form(r, j)
        } else if name == "format_number"@ {
            format_number_form(r, j)
        } else if name == "parse_json"@ {
            parse_json_form(r, j)
        } else if name == "to_json"@ {
            plain(j, Function::ToJson)
        } else if name == "get"@ {
            plain(j, Function::Get)
        } else if name == "list"@ {
            plain(j, Function::List)
        } else if name == "size"@ {
            plain(j, Function::Size)
        } else if name == "list_distinct"@ {
            plain(j, Function::ListDistinct)
        } else if name == "list_sort"@ {
            plain(j, Function::ListSort)
        } else if name == "list_sum"@ {
            plain(j, Function::ListSum)
        } else if name == "list_concat"@ {
            plain(j, Function::ListConcat)
        } else if name == "list_zip"@ {
            plain(j, Function::ListZip)
        } else if name == "reverse"@ {
            plain(j, Function::Reverse)
        } else if name == "bit_and"@ {
            plain(j, Function::BitAnd)
        } else if name == "bit_or"@ {
            plain(j, Function::BitOr)
        } else if name == "bit_xor"@ {
            plain(j, Function::BitXor)
        } else if name == "sin"@ {
            plain(j, Function::Sin)
        } else if name == "cos"@ {
            plain(j, Function::Cos)
        } else if name == "tan"@ {
            plain(j, Function::Tan)
        } else if name == "asin"@ {
            plain(j, Function::Asin)
        } else if name == "acos"@ {
            plain(j, Function::Acos)
        } else if name == "atan"@ {
            plain(j, Function::Atan)
        } else if name == "exp"@ {
            plain(j, Function::Exp)
        } else if name == "atan2"@ {
            plain(j, Function::Atan2)
        } else if name == "type_of"@ {
            plain(j, Function::TypeOf)
        } else if name == "index_of"@ {
            plain(j, Function::IndexOf)
        } else if name == "slice"@ {
            plain(j, Function::Slice)
        } else if name == "entries"@ {
            plain(j, Function::Entries)
        } else if name == "list_map"@ {
            list_map_form(r, j)
        } else if name == "list_filter"@ {
            list_filter_form(r, j)
        } else if name == "url_decode"@ {
            url_decode_form(r, j)
        } else if name == "base64_decode"@ {
            base64_decode_form(r, j)
        } else if name == "hex_decode"@ {
            hex_decode_form(r, j)
        } else if name == "hash"@ {
            hash_form(r, j)
        } else {
            None
        },
        _ => None,
    }
}

} // verus!
