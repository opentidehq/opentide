//! The steps of a `sequence` and a `sample`: what makes an event one of a step, and
//! which keys it has.
//!
//! Written from Elastic's pages and from what Elasticsearch 9.5.6 answered to small
//! cases, not from any lowering.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, is_of, matches, selects, value_of};
#[cfg(verus_keep_ghost)]
use crate::told::there;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::same_says;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Expr, How, Key, Says, Sign, Term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key as Joined, Record, Text, Value, listed, one};
use vstd::prelude::*;

verus! {

/// What a sequence or a sample is asked of. The request has a filter beside the query, as
/// that of each rule in Elastic Security has (the times it looks at): without any,
/// Elasticsearch loses more than `is_lost_or` names, such as `[any where s : ("q", "r")]`.
pub ghost struct Log {
    /// What Elasticsearch answers where nobody else can say.
    pub env: Env,
    /// The tokenizers a module declares by itself.
    pub own: Map<Text, Text>,
    /// The time of the run.
    pub now: int,
    /// Whether every index holds documents of ECS.
    pub ecs: bool,
    /// The text of the query.
    pub query: Text,
    /// The events the run sees, of the indices it names. Their order here says nothing.
    pub events: Table,
    /// The field of an event's category (`event_category_field`).
    pub category: Text,
    /// The field of an event's time (`timestamp_field`).
    pub timestamp: Text,
    /// The request's `tiebreaker_field`, where it names one.
    pub tiebreaker: Option<Text>,
}

/// What a condition is asked of, for one event; `renamed` as in `Asked`.
pub open spec fn asked_at(log: Log, renamed: Seq<(Text, Text)>, row: Record) -> Asked {
    Asked { env: log.env, own: log.own, now: log.now, ecs: log.ecs, query: log.query, renamed, row }
}

/// What a field of an event holds, by the name a query or a request gives it.
pub open spec fn field_of(log: Log, name: Text, row: Record) -> Value {
    value_of(asked_at(log, Seq::empty(), row), name)
}

/// An event's time. "By default, EQL uses the `@timestamp` field". An event without
/// one is in no sequence; a sample does not ask. A time that is several values, or no
/// time at all, fails the query in Elasticsearch.
pub open spec fn time_of(log: Log, row: Record) -> Option<int> {
    match field_of(log, log.timestamp, row) {
        Value::Time(at) => Some(at),
        _ => None,
    }
}

// Keys.
/// The value(s) of one key for an event. A key that is no field has none:
/// Elasticsearch refuses it ("Unsupported join key").
pub open spec fn key_value(log: Log, key: Key, row: Record) -> Value {
    match key.field {
        Some(field) => field_of(log, field.name@, row),
        None => Value::Missing,
    }
}

/// The values an event can join by under one key. Measured: each value of a list is a
/// key, once; an empty list and a `null` in a list are no value. "By default, a join
/// key must be a non-`null` field value. To allow `null` join keys, use the `?`
/// operator": then an event without a value has the one key "none".
pub open spec fn key_values(log: Log, key: Key, row: Record) -> Seq<Value> {
    let value = key_value(log, key, row);
    let held = if there(value) {
        listed(one(value)).filter(|v: Value| there(v))
    } else {
        Seq::empty()
    };
    if held.len() == 0 && (key.field matches Some(field) && field.optional) {
        seq![Value::Missing]
    } else {
        held
    }
}

/// Whether an event holds these values, one of each key.
pub open spec fn has_values(log: Log, by: Seq<Key>, row: Record, values: Seq<Value>) -> bool {
    &&& values.len() == by.len()
    &&& forall|i: int|
        0 <= i < by.len() ==> key_values(log, by[i], row).contains(#[trigger] values[i])
}

/// The join keys an event has under the keys `by`: every tuple of one value of each
/// key, as the MIR compares keys. A sample joins by these where its fields allow (a
/// `long` 1 and a `double` 1.0 are one key there; see `samples::holds` for the rest); a
/// sequence does not (see `sequences`).
pub open spec fn has_key(log: Log, by: Seq<Key>, row: Record, key: Seq<Joined>) -> bool {
    exists|values: Seq<Value>| #[trigger] has_values(log, by, row, values) && as_keys(values) == key
}

/// The keys of a step: "`sequence by`" before the step's own.
pub open spec fn keys_at(by: Seq<Key>, term: Term) -> Seq<Key> {
    by + term.by@
}

/// The fields some keys are.
pub open spec fn names_of(keys: Seq<Key>) -> Seq<Text> {
    keys.map_values(
        |key: Key|
            match key.field {
                Some(field) => field.name@,
                None => Seq::empty(),
            },
    )
}

/// Whether an event is what a step's own brackets and keys ask for: its category and
/// condition as they are written, and a value of every key. This is all that `until`
/// and a missing event ask.
pub open spec fn is_event_of(log: Log, by: Seq<Key>, term: Term, row: Record) -> bool {
    &&& term.events matches Some(events) && matches(
        asked_at(log, Seq::empty(), row),
        log.category,
        events,
    )
    &&& forall|i: int|
        0 <= i < keys_at(by, term).len() ==> key_values(
            log,
            #[trigger] keys_at(by, term)[i],
            row,
        ).len() > 0
}

// What one step asks of the others. The profile: "a condition that reads nothing but
// keys is asked of every step but `until` and a missing event: the first key it names
// is then the other step's own, and any other keeps its name". Measured: the event
// category is such a condition where its field is a key, and samples do the same.
/// Whether an expression is something Elasticsearch calls a function: it drops
/// `== true` and the like beside these only, not beside a field or a literal.
pub open spec fn is_function(e: Expr) -> bool {
    !(e.says is Field || e.says is Unnamed || e.says is Bool || e.says is Text || e.says is Number
        || e.says is Null)
}

/// Whether an expression is `true`.
pub open spec fn is_true(e: Expr) -> bool {
    e.says matches Says::Bool(value) && value
}

/// What a condition says, and whether it says the opposite of it: `not x`,
/// `x == false` and `x != true` are the opposite of `x`; `x == true` and `x != false`
/// are `x`; also with the literal first. From the optimizer of 9.5.6
/// (`BooleanFunctionEqualsElimination`) and measured.
pub open spec fn bare(e: Expr) -> (Expr, bool)
    decreases e,
{
    match e.says {
        Says::Not(x) => (bare(*x).0, !bare(*x).1),
        Says::Compare(left, sign, right) => {
            if (sign is Eq || sign is Ne) && right.says is Bool && is_function(*left) {
                (bare(*left).0, bare(*left).1 != ((sign is Ne) == is_true(*right)))
            } else if (sign is Eq || sign is Ne) && left.says is Bool && is_function(*right) {
                (bare(*right).0, bare(*right).1 != ((sign is Ne) == is_true(*left)))
            } else {
                (e, false)
            }
        },
        _ => (e, false),
    }
}

/// The parts a condition is an `and` of, each as `bare` reads it, with whether it is
/// the opposite that is said, and as the query writes it, wrappers included. An `and`
/// under one `not` is one part: Elasticsearch does not turn it into an `or` (measured).
pub open spec fn conjuncts(e: Expr) -> Seq<(Expr, bool, Expr)>
    decreases e, 0nat,
    via conjuncts_ends
{
    let (core, negated) = bare(e);
    match core.says {
        Says::And(of) if !negated => conjuncts_in(of, of@.len()),
        _ => seq![(core, negated, e)],
    }
}

#[via_fn]
proof fn conjuncts_ends(e: Expr) {
    bare_is_part(e);
}

/// What `bare` finds is the expression or inside it.
pub(crate) proof fn bare_is_part(e: Expr)
    ensures
        bare(e).0 == e || is_smaller_than(bare(e).0, e),
    decreases e,
{
    match e.says {
        Says::Not(x) => {
            bare_is_part(*x);
        },
        Says::Compare(left, _, right) => {
            bare_is_part(*left);
            bare_is_part(*right);
        },
        _ => {},
    }
}

/// The conjuncts of the first `n` of some parts.
pub open spec fn conjuncts_in(of: Vec<Expr>, n: nat) -> Seq<(Expr, bool, Expr)>
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        Seq::empty()
    } else {
        conjuncts_in(of, (n - 1) as nat) + conjuncts(of@[n - 1])
    }
}

/// The fields an expression names, in the order of the query.
pub open spec fn fields_of(e: Expr) -> Seq<Text>
    decreases e, 0nat,
{
    match e.says {
        Says::And(of) => fields_in(of, of@.len()),
        Says::Or(of) => fields_in(of, of@.len()),
        Says::Not(of) => fields_of(*of),
        Says::Compare(left, _, right) => fields_of(*left) + fields_of(*right),
        Says::Among { of, values, .. } => fields_of(*of) + fields_in(values, values@.len()),
        Says::Field { name, .. } => seq![name@],
        Says::Signed { of, .. } => fields_of(*of),
        Says::Math(first, rest) => fields_of(*first) + fields_after(rest, rest@.len()),
        Says::Call { args, .. } => fields_in(args, args@.len()),
        _ => Seq::empty(),
    }
}

/// The fields of the first `n` of some parts.
pub open spec fn fields_in(of: Vec<Expr>, n: nat) -> Seq<Text>
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        Seq::empty()
    } else {
        fields_in(of, (n - 1) as nat) + fields_of(of@[n - 1])
    }
}

/// The fields of the first `n` operands after the first of some arithmetic.
pub open spec fn fields_after(of: Vec<(opentide_eql::reading::Calc, Expr)>, n: nat) -> Seq<Text>
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        Seq::empty()
    } else {
        fields_after(of, (n - 1) as nat) + fields_of(of@[n - 1].1)
    }
}

/// Whether a part names a field, and keys alone.
pub open spec fn reads_only(part: Expr, keys: Seq<Text>) -> bool {
    &&& fields_of(part).len() > 0
    &&& forall|i: int|
        0 <= i < fields_of(part).len() ==> keys.contains(#[trigger] fields_of(part)[i])
}

/// A text, a number or a truth value.
pub open spec fn is_literal(e: Expr) -> bool {
    e.says is Text || e.says is Number || e.says is Bool
}

/// Whether an expression is the field `name`.
pub open spec fn is_field(e: Expr, name: Text) -> bool {
    e.says matches Says::Field { name: of, .. } && of@ == name
}

/// A constant of one sort: 0 a text, 1 a number, 2 a truth value. Elasticsearch works
/// out what names no field before anything else (`ConstantFolding`): `-1`, `+1` and
/// `1 + 0` are numbers to it (measured). A function of constants is left out
/// (`is_computed`), since what sort it gives is not said here.
pub open spec fn is_sort(e: Expr, sort: int) -> bool {
    ||| sort == 0 && e.says is Text
    ||| sort == 1 && (e.says is Number || ((e.says is Signed || e.says is Math) && fields_of(
        e,
    ).len() == 0))
    ||| sort == 2 && e.says is Bool
}

/// A `like` or `regex` pattern with nothing in it that stands for other text:
/// Elasticsearch reads it as `==` (`ReplaceRegexMatch`). To `like` a backslash is a
/// character like any other (measured).
pub open spec fn is_exact(e: Expr, how: How) -> bool {
    e.says matches Says::Text(text) && forall|c: char| #[trigger]
        text@.contains(c) ==> if how is Like {
            !seq!['*', '?'].contains(c)
        } else {
            !seq![
                '.',
                '?',
                '+',
                '*',
                '|',
                '(',
                ')',
                '[',
                ']',
                '{',
                '}',
                '"',
                '\\',
                '#',
                '@',
                '&',
                '<',
                '>',
                '~',
            ].contains(c)
        }
}

/// Whether a list says one value, however often: all its values are the one text, and
/// for `regex` and `regex~`, which make one pattern of a list, an exact one
/// (`regex ("x.*", "x.*")` is not `regex "x.*"`, measured).
pub open spec fn is_one_value(how: How, values: Seq<Expr>) -> bool {
    &&& values.len() > 0
    &&& all_same(values)
    &&& (how is Regex || how is RegexFold) && values.len() > 1 ==> is_exact(values[0], how)
}

/// Whether two expressions are alike wherever each is written: the same thing said,
/// also with a literal on the other side of the comparison (`"a" > k` is `k < "a"`;
/// the optimizer writes literals on the right).
pub open spec fn says_same(a: Expr, b: Expr) -> bool
    decreases a, 0nat,
{
    match a.says {
        Says::And(of) => b.says matches Says::And(other) && of@.len() == other@.len() && same_in(
            of,
            other,
            of@.len(),
        ),
        Says::Or(of) => b.says matches Says::Or(other) && of@.len() == other@.len() && same_in(
            of,
            other,
            of@.len(),
        ),
        Says::Not(x) => b.says matches Says::Not(y) && says_same(*x, *y),
        Says::Compare(left, sign, right) => b.says matches Says::Compare(l, s, r) && ((s == sign
            && says_same(*left, *l) && says_same(*right, *r)) || (s == mirrored(sign) && (
        is_literal(*left) || is_literal(*right)) && says_same(*left, *r) && says_same(*right, *l))),
        Says::Among { of, negated, how, values } => {
            b.says matches Says::Among { of: o, negated: n, how: h, values: v } && n == negated
                && says_same(*of, *o) && ((h == how && if is_one_value(how, values@) {
                is_one_value(h, v@) && is_same_text(values@[0], v@[0])
            } else {
                values@.len() == v@.len() && same_in(values, v, values@.len())
            }) || (is_one_value(how, values@) && is_one_value(h, v@) && operator_of(how, values@[0])
                != 0 && operator_of(how, values@[0]) == operator_of(h, v@[0]) && is_same_text(
                values@[0],
                v@[0],
            )))
        },
        Says::Null => b.says is Null,
        Says::Bool(x) => b.says matches Says::Bool(y) && x == y,
        Says::Text(x) => b.says matches Says::Text(y) && x@ == y@,
        Says::Number(x) => b.says matches Says::Number(y) && x@ == y@,
        Says::Field { name, optional } => b.says matches Says::Field { name: n, optional: o } && n@
            == name@ && o == optional,
        Says::Signed { minus, of } => b.says matches Says::Signed { minus: m, of: o } && m == minus
            && says_same(*of, *o),
        Says::Math(first, rest) => b.says matches Says::Math(f, r) && says_same(*first, *f)
            && rest@.len() == r@.len() && same_after(rest, r, rest@.len()),
        Says::Call { name, folded, args } => {
            b.says matches Says::Call { name: n, folded: f, args: other } && n@ == name@ && f
                == folded && args@.len() == other@.len() && same_in(args, other, args@.len())
        },
        _ => false,
    }
}

/// Whether the first `n` of two lists of expressions are alike, place by place.
pub open spec fn same_in(of: Vec<Expr>, other: Vec<Expr>, n: nat) -> bool
    decreases of, n,
{
    if n == 0 || n > of@.len() || n > other@.len() {
        true
    } else {
        same_in(of, other, (n - 1) as nat) && says_same(of@[n - 1], other@[n - 1])
    }
}

/// The same for the operands after the first of some arithmetic.
pub open spec fn same_after(
    of: Vec<(opentide_eql::reading::Calc, Expr)>,
    other: Vec<(opentide_eql::reading::Calc, Expr)>,
    n: nat,
) -> bool
    decreases of, n,
{
    if n == 0 || n > of@.len() || n > other@.len() {
        true
    } else {
        same_after(of, other, (n - 1) as nat) && of@[n - 1].0 == other@[n - 1].0 && says_same(
            of@[n - 1].1,
            other@[n - 1].1,
        )
    }
}

/// `<` for `>` and so on.
pub open spec fn mirrored(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        _ => sign,
    }
}

/// The one operator two ways of writing can be, for one value; 0 for none. `in~`,
/// `like~` and `regex~` of an exact pattern are one (1), `:` and `like~` with a
/// wildcard another (2). `:` of a value without one is its own (measured).
pub open spec fn operator_of(how: How, value: Expr) -> int {
    if how is InFold || ((how is LikeFold) && is_exact(value, How::Like)) || (how is RegexFold
        && is_exact(value, how)) {
        1
    } else if (how is Is || how is LikeFold) && !is_exact(value, How::Like) {
        2
    } else {
        0
    }
}

/// Whether two branches are one condition: alike once `not`, `== true` and the like
/// are read.
pub open spec fn alike(a: Expr, b: Expr) -> bool {
    bare(a).1 == bare(b).1 && says_same(bare(a).0, bare(b).0)
}

/// Whether a branch of an `or` says, once Elasticsearch has simplified it, that `of`
/// is one of some constants: `==` either way round, `in`, `like` and `regex` of exact
/// patterns, an `or` of these, and these under `not`, `== true` and the like. A `null`
/// among the values of an `in` is dropped. Not `:`, `like~`, `regex~`, a pattern with
/// a wildcard, or `regex` of two patterns that differ, which is one pattern to it
/// (measured).
pub open spec fn equates(e: Expr, negated: bool, of: Expr, sort: int) -> bool
    decreases e, 0nat,
{
    match e.says {
        Says::Not(x) => equates(*x, !negated, of, sort),
        Says::Compare(left, sign, right) => {
            if (sign is Eq || sign is Ne) && right.says is Bool && is_function(*left) {
                equates(*left, negated != ((sign is Ne) == is_true(*right)), of, sort)
            } else if (sign is Eq || sign is Ne) && left.says is Bool && is_function(*right) {
                equates(*right, negated != ((sign is Ne) == is_true(*left)), of, sort)
            } else {
                (if negated {
                    sign is Ne
                } else {
                    sign is Eq
                }) && ((says_same(*left, of) && is_sort(*right, sort)) || (is_sort(*left, sort)
                    && says_same(*right, of)))
            }
        },
        Says::Or(branches) => !negated && equate_in(branches, branches@.len(), of, sort),
        Says::Among { of: asked, negated: not_in, how, values } => {
            &&& not_in == negated
            &&& says_same(*asked, of)
            &&& forall|i: int|
                0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null && how is In
                    || is_sort(values@[i], sort)
            &&& how is In || ((how is Like || (how is Regex && (values@.len() == 1 || all_same(
                values@,
            )))) && forall|i: int| 0 <= i < values@.len() ==> is_exact(#[trigger] values@[i], how))
        },
        _ => false,
    }
}

/// Whether each of the first `n` of some branches equates the one expression.
pub open spec fn equate_in(branches: Vec<Expr>, n: nat, of: Expr, sort: int) -> bool
    decreases branches, n,
{
    if n == 0 || n > branches@.len() {
        true
    } else {
        equate_in(branches, (n - 1) as nat, of, sort) && equates(branches@[n - 1], false, of, sort)
    }
}

/// An `or` that says which values one expression that names a field may have, such as
/// `k` or `length(k)`: Elasticsearch makes an `in` of it (`CombineDisjunctionsToIn`),
/// and asks that as one condition. The constants are of one sort: `k == "x" or k == 5`
/// stays an `or` (measured).
pub open spec fn is_one_in(part: Expr) -> bool {
    part.says matches Says::Or(branches) && exists|of: Expr, sort: int| #[trigger]
        equate_in(branches, branches@.len(), of, sort) && fields_of(of).len() > 0
}

/// Whether all the branches of an `or` are one condition, which the `or` then is
/// (`BooleanSimplification`; `k < "a" or k < "a"`, measured).
pub open spec fn all_alike(branches: Seq<Expr>) -> bool {
    forall|i: int| 0 <= i < branches.len() ==> alike(branches[0], #[trigger] branches[i])
}

/// Whether two values are the one text.
pub open spec fn is_same_text(a: Expr, b: Expr) -> bool {
    a.says matches Says::Text(one) && (b.says matches Says::Text(other) && one@ == other@)
}

/// Whether all of some values are the one text.
pub open spec fn all_same(values: Seq<Expr>) -> bool {
    forall|i: int| 0 <= i < values.len() ==> is_same_text(#[trigger] values[i], values[0])
}

/// A list that Elasticsearch writes as an `or`, one branch for each value, and leaves
/// one: `:`, `in~` and `like~` of two values that differ (`("x", "X")` too), and `like`
/// with a wildcard among them. Not one value said again and again, `like` of exact
/// patterns (that is an `in`), `in`, or `regex` and `regex~` (one pattern of all).
/// From the parser of 9.5.6 and measured.
pub open spec fn is_list_or(e: Expr) -> bool {
    e.says matches Says::Among { how, values, .. } && !all_same(values@) && (how is Is
        || how is InFold || how is LikeFold || (how is Like && exists|i: int|
        0 <= i < values@.len() && !is_exact(#[trigger] values@[i], how)))
}

/// Whether there is an `or`, other than such an `in`, where a condition can stand.
pub open spec fn holds_or(e: Expr) -> bool
    decreases e, 0nat,
{
    match e.says {
        Says::Or(of) => !is_one_in(e) && !(of@.len() > 0 && all_alike(of@) && !holds_or(of@[0])),
        Says::And(of) => holds_or_in(of, of@.len()),
        Says::Not(x) => holds_or(*x),
        Says::Compare(left, _, right) => holds_or(*left) || holds_or(*right),
        Says::Among { .. } => is_list_or(e),
        _ => false,
    }
}

/// Whether one of the first `n` of some parts holds such an `or`.
pub open spec fn holds_or_in(of: Vec<Expr>, n: nat) -> bool
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        false
    } else {
        holds_or_in(of, (n - 1) as nat) || holds_or(of@[n - 1])
    }
}

/// Whether a conjunct of a step with these keys is asked of the other steps: it names
/// keys alone and has no `or` that stays one. Elasticsearch carries no part with an
/// `or` anywhere in it (`PropagateJoinKeyConstraints`, and measured).
pub open spec fn is_asked(part: Expr, keys: Seq<Text>) -> bool {
    reads_only(part, keys) && !holds_or(part)
}

/// The first place of a name among some.
pub open spec fn place(names: Seq<Text>, name: Text) -> int
    decreases names.len(),
{
    if names.len() == 0 || names[0] == name {
        0
    } else {
        1 + place(names.drop_first(), name)
    }
}

/// Whether an event meets what a step with the keys `from` asks, where it is read for
/// a step with the keys `to`. Measured: `concat(k2, k) == "qx"` asked by `k, k2` of
/// `s, w` reads `w` and `k`.
pub open spec fn meets_part(
    log: Log,
    part: Expr,
    written: Expr,
    from: Seq<Text>,
    to: Seq<Text>,
    row: Record,
) -> bool {
    let first = fields_of(part)[0];
    selects(asked_at(log, seq![(first, to[place(from, first)])], row), written)
}

/// Whether an event of the step `to` is of the category that the step `from` asks of a
/// key.
pub open spec fn is_of_asked(log: Log, by: Seq<Key>, from: Term, to: Term, row: Record) -> bool {
    let theirs = names_of(keys_at(by, from));
    let mine = names_of(keys_at(by, to));
    from.events matches Some(events) && (events.category matches Some(category) ==> theirs.contains(
        log.category,
    ) ==> is_of(
        asked_at(log, Seq::empty(), row),
        mine[place(theirs, log.category)],
        category.name@,
    ))
}

/// The parts of a step's condition.
pub open spec fn parts_of(term: Term) -> Seq<(Expr, bool, Expr)> {
    match term.events {
        Some(events) => match events.condition {
            Some(condition) => conjuncts(condition),
            None => Seq::empty(),
        },
        None => Seq::empty(),
    }
}

/// Whether part `i` of a step is asked of the other steps.
pub open spec fn is_carried(by: Seq<Key>, term: Term, i: int) -> bool {
    0 <= i < parts_of(term).len() && is_asked(parts_of(term)[i].0, names_of(keys_at(by, term)))
}

/// The place of the key that part `i` of a step names first: it is read in that place of
/// another step.
pub open spec fn place_of(by: Seq<Key>, term: Term, i: int) -> int {
    place(names_of(keys_at(by, term)), fields_of(parts_of(term)[i].0)[0])
}

/// Whether two parts that are carried ask the same of the same key: they are written alike,
/// wherever each stands.
pub open spec fn asks_same(by: Seq<Key>, one: Term, i: int, other: Term, j: int) -> bool {
    &&& is_carried(by, one, i)
    &&& is_carried(by, other, j)
    &&& place_of(by, one, i) == place_of(by, other, j)
    &&& same_says(parts_of(one)[i].2, parts_of(other)[j].2)
}

/// Whether an event of the step `to` meets part `i` of the step `from`.
pub open spec fn meets_carried(
    log: Log,
    by: Seq<Key>,
    from: Term,
    i: int,
    to: Term,
    row: Record,
) -> bool {
    meets_part(
        log,
        parts_of(from)[i].0,
        parts_of(from)[i].2,
        names_of(keys_at(by, from)),
        names_of(keys_at(by, to)),
        row,
    )
}

/// Whether an event of step `n` meets part `i` that step `j` asks of its keys. What the step
/// asks itself, written alike, is met: `is_event_of` asks for it.
pub open spec fn meets_asked(
    log: Log,
    by: Seq<Key>,
    terms: Seq<Term>,
    n: int,
    j: int,
    i: int,
    row: Record,
) -> bool {
    ||| exists|own: int| #[trigger] asks_same(by, terms[n], own, terms[j], i)
    ||| meets_carried(log, by, terms[j], i, terms[n], row)
}

/// Whether the key in this place must have a value: one of the steps with an event
/// names it without `?`.
pub open spec fn is_required(by: Seq<Key>, terms: Seq<Term>, place: int) -> bool {
    exists|j: int|
        0 <= j < terms.len() && !(#[trigger] terms[j]).missing && 0 <= place < keys_at(
            by,
            terms[j],
        ).len() && (keys_at(by, terms[j])[place].field matches Some(field) && !field.optional)
}

/// Measured: a `?` counts only where every step with an event has it in that place.
/// `[a] by ?k [b] by k` does not read an `a` without `k`, as the first step or any.
pub open spec fn has_required(
    log: Log,
    by: Seq<Key>,
    terms: Seq<Term>,
    term: Term,
    row: Record,
) -> bool {
    forall|i: int|
        0 <= i < keys_at(by, term).len() && is_required(by, terms, i) ==> exists|v: Value|
            there(v) && #[trigger] key_values(log, keys_at(by, term)[i], row).contains(v)
}

/// Whether an event is one of step `n` of `terms`, the steps that are no `until`:
/// its own brackets and keys, and, for a step that must be there, the keys no step
/// makes optional and what every other such step asks of its keys. A sequence asks
/// for a time beside this.
pub open spec fn is_of_step(log: Log, by: Seq<Key>, terms: Seq<Term>, n: int, row: Record) -> bool {
    &&& is_event_of(log, by, terms[n], row)
    &&& !terms[n].missing ==> {
        &&& has_required(log, by, terms, terms[n], row)
        &&& forall|j: int|
            0 <= j < terms.len() && !terms[j].missing ==> is_of_asked(
                log,
                by,
                #[trigger] terms[j],
                terms[n],
                row,
            )
        &&& forall|j: int, i: int|
            0 <= j < terms.len() && !terms[j].missing && is_carried(by, terms[j], i)
                ==> #[trigger] meets_asked(log, by, terms, n, j, i, row)
    }
}

// What is left out, by name.
/// A step that names no category and whose whole condition is alternatives, such as
/// `[any where a == 1 or b == 2]`. Elasticsearch may add what it asks beside the `or`
/// and then lose the `or`: with `sequence [any where n == 5 or s == "q"]
/// [b where true]`, an event that meets neither is taken. Measured: only by a request
/// without a filter, so this leaves out more than it has to. Not modelled.
pub open spec fn is_lost_or(term: Term) -> bool {
    term.events matches Some(events) && events.category is None && (events.condition matches Some(
        condition,
    ) && bare(condition).0.says is Or && !bare(condition).1)
}

/// A branch of an `or` that Elasticsearch may simplify away, or out of the `or`: an
/// `and` (a part every branch has is taken out of it) or `not` of an `or`, which is one
/// (`k == "x" or not (k == "y" or true)` is asked as `k == "x"`, measured), a branch that
/// reads no field, or one that reads an optional field that is no key (which may be no
/// field at all).
pub open spec fn is_folded(branch: Expr, keys: Seq<Text>) -> bool {
    ||| bare(branch).0.says is And && !bare(branch).1
    ||| bare(branch).0.says is Or && bare(branch).1
    ||| fields_of(branch).len() == 0
    ||| reads_unmapped(bare(branch).0, keys)
}

/// Whether a branch is a comparison of an optional field that is no key.
pub open spec fn reads_unmapped(branch: Expr, keys: Seq<Text>) -> bool {
    branch.says matches Says::Compare(left, _, right) && (is_other_optional(*left, keys)
        || is_other_optional(*right, keys))
}

/// An optional field that is no key.
pub open spec fn is_other_optional(e: Expr, keys: Seq<Text>) -> bool {
    e.says matches Says::Field { name, optional } && optional && !keys.contains(name@)
}

/// A function, a comparison or another condition that names no field:
/// Elasticsearch works it out first, to a value that is not said here.
pub open spec fn is_computed(e: Expr) -> bool {
    is_function(e) && !(e.says is Signed || e.says is Math) && fields_of(e).len() == 0
}

/// Whether a comparison with such a value stands in a condition: `k == concat("x")`,
/// `x == (1 == 1)`.
pub open spec fn holds_computed(e: Expr) -> bool
    decreases e, 0nat,
{
    match e.says {
        Says::And(of) => holds_computed_in(of, of@.len()),
        Says::Or(of) => holds_computed_in(of, of@.len()),
        Says::Not(x) => holds_computed(*x),
        Says::Compare(left, sign, right) => ((sign is Eq || sign is Ne) && (is_computed(*left)
            || is_computed(*right))) || holds_computed(*left) || holds_computed(*right),
        Says::Call { args, .. } => (exists|i: int|
            0 <= i < args@.len() && is_computed(#[trigger] args@[i])) || holds_computed_in(
            args,
            args@.len(),
        ),
        _ => false,
    }
}

/// Whether one of the first `n` of some parts holds such a comparison.
pub open spec fn holds_computed_in(of: Vec<Expr>, n: nat) -> bool
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        false
    } else {
        holds_computed_in(of, (n - 1) as nat) || holds_computed(of@[n - 1])
    }
}

/// A step with a part that names a key and that Elasticsearch may read otherwise than
/// `is_asked` says: a comparison of a condition with a computed truth value, or an
/// `or`, no `in` and not one condition said again, that has such a comparison, a branch
/// Elasticsearch folds, or arithmetic (`1 + length(k)` is `length(k) + 1` to it). Not
/// modelled.
pub open spec fn is_rewritten(by: Seq<Key>, term: Term) -> bool {
    let keys = names_of(keys_at(by, term));
    term.events matches Some(events) && (events.condition matches Some(condition) && exists|i: int|
        0 <= i < conjuncts(condition).len() && is_rewritten_part(
            (#[trigger] conjuncts(condition)[i]).0,
            keys,
        ))
}

/// Such a part.
pub open spec fn is_rewritten_part(part: Expr, keys: Seq<Text>) -> bool {
    &&& exists|i: int|
        0 <= i < fields_of(part).len() && keys.contains(#[trigger] fields_of(part)[i])
    &&& {
        ||| part.says matches Says::Compare(left, sign, right) && (sign is Eq || sign is Ne) && ((
        is_computed(*left) && is_function(*right)) || (is_computed(*right) && is_function(*left)))
        ||| part.says matches Says::Or(of) && !is_one_in(part) && (holds_computed(part) || exists|
            i: int,
        |
            0 <= i < of@.len() && (is_folded(#[trigger] of@[i], keys) || compares_math(of@[i])))
    }
}

/// Whether a branch compares arithmetic.
pub open spec fn compares_math(branch: Expr) -> bool {
    bare(branch).0.says matches Says::Compare(left, _, right) && (left.says is Math
        || right.says is Math)
}

} // verus!
