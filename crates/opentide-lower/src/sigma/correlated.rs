//! What a Sigma correlation means, apart from its lowering: the sentences of the specification of
//! correlation rules, and the profile's answers (`data/catalogs/sigma/mir/profile.toml`), as
//! definitions.
//!
//! A correlation reads the rows that the rules it names give, here [`Hit`]s: which rule each is of,
//! when it was, and its fields. Nothing here speaks of a module or of the names of its columns.
//! What Sigma leaves to a product is asked of the environment, under the name of the profile's
//! open value.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{mean, percentile, total};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{date_part, different, present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::Who;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::ascii_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{DatePart, Fraction, Kind, Method};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::{Alias, Correlation, Scalar, Threshold, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::book::key_of;

#[cfg(verus_keep_ghost)]
use super::meaning::number_of;

verus! {

/// A row that a rule of a correlation gives: an event, or what another correlation found.
pub ghost struct Hit {
    /// Which of the correlation's `rules` it is of, by its place among them.
    pub rule: int,
    /// Which row it is: one event is the same whatever rules it matches.
    pub who: Who,
    /// The event it is.
    pub id: Value,
    /// When it was: of an event its time, of a correlation that of its first event and that of its
    /// last.
    pub first: Value,
    /// The time of the last.
    pub last: Value,
    /// Its fields.
    pub fields: spec_fn(Text) -> Value,
    /// Which element of a key it is read with, by the key's name: a key can hold several values.
    pub key: spec_fn(Text) -> int,
    /// The same of a field that `value_count` counts.
    pub counted: spec_fn(Text) -> int,
}

/// The rules that a correlation may name: which one a word is of, and whether that is a
/// correlation itself.
pub ghost struct Rules {
    /// The rule that a word names, by its place among all.
    pub find: spec_fn(Text) -> Option<int>,
    /// The correlation that a rule is, where it is one.
    pub correlation: spec_fn(int) -> Option<Correlation>,
}

/// Which of some answers the product has for an open value of the profile: the first where it says
/// nothing.
pub open spec fn choice(e: Env, name: Text, n: nat) -> int {
    let nth = (e.opened)("sigma:"@ + name).nth;
    if nth < n {
        nth as int
    } else {
        0
    }
}

/// How many seconds a unit of a `timespan` is: "`Xs` seconds, `Xm` minutes, `Xh` hours, `Xd`
/// days". pySigma also has a week, and a mean month and year of the Gregorian calendar, which is how
/// long `M` and `y` are where a time frame slides; a grid of them is the calendar's ([`months`]).
pub open spec fn seconds(unit: char) -> Option<int> {
    if unit == 's' {
        Some(1)
    } else if unit == 'm' {
        Some(60)
    } else if unit == 'h' {
        Some(3_600)
    } else if unit == 'd' {
        Some(86_400)
    } else if unit == 'w' {
        Some(604_800)
    } else if unit == 'M' {
        Some(2_629_746)
    } else if unit == 'y' {
        Some(31_556_952)
    } else {
        None
    }
}

/// The `timespan`, "a time period in which the correlation should be applied", in nanoseconds; none
/// where it is not above zero, or too long to be a time here.
pub open spec fn span(of: Correlation) -> Option<int> {
    match of.timespan {
        Some(t) => match seconds(t.unit) {
            Some(s) if t.count > 0 && t.count * s * 1_000_000_000 <= i64::MAX => Some(
                t.count * s * 1_000_000_000,
            ),
            _ => None,
        },
        None => None,
    }
}

/// The months of a `timespan` in a unit of the calendar, `M` or `y`; none in one that has a length.
pub open spec fn months(of: Correlation) -> Option<int> {
    match (of.timespan, span(of)) {
        (Some(t), Some(_)) => if t.unit == 'M' {
            Some(t.count as int)
        } else if t.unit == 'y' {
            Some(12 * t.count)
        } else {
            None
        },
        _ => None,
    }
}

/// Which part of the grid a time lies in: of months, those of the calendar in UTC, counted from
/// January of the year 1 as Elasticsearch counts them; of another unit, `timespan`s from 1970.
pub open spec fn place(of: Correlation, t: int) -> int {
    match months(of) {
        Some(n) => ((date_part(t, DatePart::Year, "UTC"@) - 1) * 12 + date_part(
            t,
            DatePart::Month,
            "UTC"@,
        ) - 1) / n,
        None => t / span(of)->0,
    }
}

/// Whether two words name one rule: the id and the name of it, or, of a rule that nobody supplied,
/// the same word. A UUID is one word however it is written.
pub open spec fn one_rule(rules: Rules, a: Text, b: Text) -> bool {
    match ((rules.find)(a), (rules.find)(b)) {
        (Some(one), Some(other)) => one == other,
        (None, None) => key_of(a) == key_of(b),
        _ => false,
    }
}

/// Whether some words name a rule twice.
pub open spec fn names_one_twice(rules: Rules, words: Seq<Word>) -> bool {
    exists|i: int, j: int|
        0 <= i < j < words.len() && one_rule(
            rules,
            (#[trigger] words[i]).text@,
            (#[trigger] words[j]).text@,
        )
}

/// The first of some aliases, from one on, that has a name.
pub open spec fn alias_from(of: Seq<Alias>, name: Text, from: nat) -> Option<Alias>
    decreases of.len() - from,
{
    if from >= of.len() {
        None
    } else if of[from as int].name.text@ == name {
        Some(of[from as int])
    } else {
        alias_from(of, name, from + 1)
    }
}

/// The field of the first of its entries, from one on, that is for a rule.
pub open spec fn entry_from(
    rules: Rules,
    fields: Seq<(Word, Word)>,
    rule: Text,
    from: nat,
) -> Option<Text>
    decreases fields.len() - from,
{
    if from >= fields.len() {
        None
    } else if one_rule(rules, fields[from as int].0.text@, rule) {
        Some(fields[from as int].1.text@)
    } else {
        entry_from(rules, fields, rule, from + 1)
    }
}

/// Whether one of the entries of an alias is for a rule that nobody supplied.
#[verifier::opaque]
pub open spec fn has_unknown(rules: Rules, fields: Seq<(Word, Word)>) -> bool {
    exists|i: int| 0 <= i < fields.len() && (rules.find)((#[trigger] fields[i]).0.text@) is None
}

/// The field in the events of a rule that a name of the correlation is: "the alias field names […]
/// are resolved to their respective field names"; a name that is no alias is a field's own. For a
/// rule that the alias leaves out it is that too, as in pySigma, which renames a field of the rules
/// that the alias has and groups by the name in every one. Of a rule that nobody supplied nobody
/// knows that it is left out where an entry is for such a rule too, for that can be its other name.
/// No field has the empty name.
pub open spec fn resolved(rules: Rules, of: Correlation, name: Text, rule: int) -> Option<Text> {
    let field = match alias_from(of.aliases@, name, 0) {
        Some(alias) => match entry_from(rules, alias.fields@, of.rules@[rule].text@, 0) {
            Some(field) => field,
            None => if (rules.find)(of.rules@[rule].text@) is Some || !has_unknown(
                rules,
                alias.fields@,
            ) {
                name
            } else {
                Seq::empty()
            },
        },
        None => name,
    };
    if field.len() == 0 {
        None
    } else {
        Some(field)
    }
}

/// The correlation that one of the `rules` is, where it is one.
pub open spec fn inner(rules: Rules, of: Correlation, rule: int) -> Option<Correlation> {
    match (rules.find)(of.rules@[rule].text@) {
        Some(n) => (rules.correlation)(n),
        None => None,
    }
}

/// Whether a type is one of those that look for events near each other.
pub open spec fn near(kind: Text) -> bool {
    kind == "temporal"@ || kind == "temporal_ordered"@
}

/// Whether what a rule finds can have a field: an event has each; what a correlation found has the
/// fields it groups by, and, where it counts, may have those of the event at which it does
/// ([`field_of_hit`]).
pub open spec fn has_field(rules: Rules, of: Correlation, field: Text, rule: int) -> bool {
    inner(rules, of, rule) matches Some(inner) ==> {
        ||| exists|i: int|
            0 <= i < inner.group_by@.len() && (#[trigger] inner.group_by@[i]).text@ == field
        ||| inner.kind matches Some(kind) && !near(kind.text@)
    }
}

/// Whether a name of the correlation is a field in what each of its rules finds.
pub open spec fn is_field(rules: Rules, of: Correlation, name: Word) -> bool {
    forall|rule: int|
        0 <= rule < of.rules@.len() ==> (#[trigger] resolved(
            rules,
            of,
            name.text@,
            rule,
        ) matches Some(field) && has_field(rules, of, field, rule))
}

/// Whether each of some names is.
pub open spec fn are_fields(rules: Rules, of: Correlation, names: Seq<Word>) -> bool {
    forall|i: int| 0 <= i < names.len() ==> is_field(rules, of, #[trigger] names[i])
}

/// What a hit has of a field. What another correlation found has the fields that it groups by.
/// "Sigma does not say what a correlation that counts has for one that names it besides the fields
/// it groups by: those of the event at which the count holds, or nothing" (`nested_fields`).
pub open spec fn field_of_hit(
    e: Env,
    rules: Rules,
    of: Correlation,
    field: Text,
    hit: Hit,
) -> Value {
    if (inner(rules, of, hit.rule) matches Some(inner) && !exists|i: int|
        0 <= i < inner.group_by@.len() && (#[trigger] inner.group_by@[i]).text@ == field) && choice(
        e,
        "nested_fields"@,
        2,
    ) == 1 {
        Value::Missing
    } else {
        (hit.fields)(field)
    }
}

/// What a hit has under a name of the correlation.
pub open spec fn under(e: Env, rules: Rules, of: Correlation, name: Word, hit: Hit) -> Value {
    match resolved(rules, of, name.text@, hit.rule) {
        Some(field) => field_of_hit(e, rules, of, field, hit),
        None => Value::Missing,
    }
}

/// A value as it is compared with another one: as a text, and "Sigma does not say whether two
/// values […] that differ only in letter case are one" (`key_case`). A list of several has no text.
pub open spec fn alike(e: Env, v: Value) -> Value {
    match one(v) {
        Value::List(_) => Value::Missing,
        v => match cast(v, Kind::Str, None, Fraction::Cut) {
            Value::Str(text) if choice(e, "key_case"@, 2) == 1 => Value::Str(
                text.map_values(|c: char| ascii_lower(c)),
            ),
            made => made,
        },
    }
}

/// The values that a key or a counted field has, each once. "Sigma does not say what" it is "where it
/// holds several values: each different one […] or nothing" (`key_lists`).
pub open spec fn elements(e: Env, v: Value) -> Seq<Value> {
    match one(v) {
        Value::List(items) => if choice(e, "key_lists"@, 2) == 0 {
            different(present(items.map_values(|x: Value| alike(e, x))))
        } else {
            Seq::empty()
        },
        _ => present(seq![alike(e, v)]),
    }
}

/// The one of them at a place, or none.
pub open spec fn element(of: Seq<Value>, place: int) -> Value {
    if 0 <= place < of.len() {
        of[place]
    } else {
        Value::Missing
    }
}

/// What a hit has as a key under a name of the correlation.
pub open spec fn as_key(e: Env, rules: Rules, of: Correlation, name: Word, hit: Hit) -> Value {
    element(elements(e, under(e, rules, of, name, hit)), (hit.key)(name.text@))
}

/// What it has as a value that is counted.
pub open spec fn as_counted(e: Env, rules: Rules, of: Correlation, name: Word, hit: Hit) -> Value {
    element(elements(e, under(e, rules, of, name, hit)), (hit.counted)(name.text@))
}

/// Whether a type counts the different values of its fields.
pub open spec fn counts_values(of: Correlation) -> bool {
    of.kind matches Some(kind) && kind.text@ == "value_count"@
}

/// Whether a place is one of some values, or, where there are none, the first.
pub open spec fn is_place(of: Seq<Value>, place: int) -> bool {
    place == 0 || 0 <= place < of.len()
}

/// Whether a hit is another one read with one element of each key and of each counted value.
pub open spec fn is_part(e: Env, rules: Rules, of: Correlation, whole: Hit, part: Hit) -> bool {
    &&& part == Hit { key: part.key, counted: part.counted, ..whole }
    &&& forall|i: int|
        0 <= i < of.group_by@.len() ==> is_place(
            elements(e, under(e, rules, of, #[trigger] of.group_by@[i], whole)),
            (part.key)(of.group_by@[i].text@),
        )
    &&& counts_values(of) ==> forall|i: int|
        0 <= i < fields_of(of).len() ==> is_place(
            elements(e, under(e, rules, of, #[trigger] fields_of(of)[i], whole)),
            (part.counted)(fields_of(of)[i].text@),
        )
}

/// Whether two are read with the same elements.
pub open spec fn same_part(of: Correlation, a: Hit, b: Hit) -> bool {
    &&& forall|i: int|
        0 <= i < of.group_by@.len() ==> (a.key)((#[trigger] of.group_by@[i]).text@) == (b.key)(
            of.group_by@[i].text@,
        )
    &&& counts_values(of) ==> forall|i: int|
        0 <= i < fields_of(of).len() ==> (a.counted)((#[trigger] fields_of(of)[i]).text@) == (
        b.counted)(fields_of(of)[i].text@)
}

/// Whether one of some parts, each of the hit at its place in `from`, is this part of the hit `i`.
pub open spec fn has_part(
    of: Correlation,
    parts: Seq<Hit>,
    from: Seq<int>,
    i: int,
    part: Hit,
) -> bool {
    exists|j: int| 0 <= j < parts.len() && from[j] == i && same_part(of, #[trigger] parts[j], part)
}

/// Whether `parts` are what a correlation reads some hits as, in any order: an event whose keys or
/// counted values hold several is read once with each element, and once with each of their
/// combinations. `from` says which hit each is of.
pub open spec fn are_parts(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    parts: Seq<Hit>,
    from: Seq<int>,
) -> bool {
    &&& from.len() == parts.len()
    &&& forall|j: int|
        0 <= j < parts.len() ==> 0 <= from[j] < hits.len() && is_part(
            e,
            rules,
            of,
            hits[from[j]],
            #[trigger] parts[j],
        )
    &&& forall|i: int, part: Hit|
        0 <= i < hits.len() && #[trigger] is_part(e, rules, of, hits[i], part) ==> has_part(
            of,
            parts,
            from,
            i,
            part,
        )
    &&& forall|j: int, k: int|
        0 <= j < k < parts.len() && from[j] == from[k] ==> !same_part(
            of,
            #[trigger] parts[j],
            #[trigger] parts[k],
        )
}

/// Whether a hit is read with the first element of each counted value. What a correlation finds is
/// an event, and not each value that it gives, so it is found with this one alone.
pub open spec fn is_first_part(of: Correlation, hit: Hit) -> bool {
    counts_values(of) ==> forall|i: int|
        0 <= i < fields_of(of).len() ==> (hit.counted)((#[trigger] fields_of(of)[i]).text@) == 0
}

/// What a hit is grouped by: "one or multiple fields which should be treated as separate event
/// occurrence scope".
pub open spec fn group_of(e: Env, rules: Rules, of: Correlation, hit: Hit) -> Seq<Value> {
    Seq::new(of.group_by@.len(), |i: int| as_key(e, rules, of, of.group_by@[i], hit))
}

/// Whether a hit is in a group: "Sigma does not say whether events without a field of `group-by`
/// are a group of their own, or in none" (`missing_key`).
pub open spec fn is_grouped(e: Env, rules: Rules, of: Correlation, hit: Hit) -> bool {
    choice(e, "missing_key"@, 2) == 1 || forall|i: int|
        0 <= i < of.group_by@.len() ==> !((#[trigger] group_of(e, rules, of, hit)[i]) is Missing)
}

/// Whether two hits are in one group: "when you use multiple fields they are linked by an AND".
pub open spec fn together(e: Env, rules: Rules, of: Correlation, a: Hit, b: Hit) -> bool {
    &&& is_grouped(e, rules, of, a)
    &&& is_grouped(e, rules, of, b)
    &&& group_of(e, rules, of, a) == group_of(e, rules, of, b)
}

/// When a hit was: "Sigma does not say when a correlation that another one names has happened: at
/// its first event or at its last" (`nested_time`).
pub open spec fn when(e: Env, hit: Hit) -> Value {
    if choice(e, "nested_time"@, 2) == 0 {
        one(hit.last)
    } else {
        one(hit.first)
    }
}

/// Whether time frames lie on a grid. "The specification counts events in a time frame and leaves
/// to the backend whether that slides with the events or lies on a fixed grid" (`time_frame`).
pub open spec fn on_a_grid(e: Env) -> bool {
    choice(e, "time_frame"@, 2) == 1
}

/// Whether two events exactly a `timespan` apart are in one time frame, which "Sigma does not say"
/// (`edge`).
pub open spec fn holds_both_ends(e: Env) -> bool {
    choice(e, "edge"@, 2) == 0
}

/// Whether an event at `b` is in the time frame of one at `a`: the one that ends at `a`, a
/// `timespan` long, or the part of a grid that `a` lies in ([`place`]).
pub open spec fn in_frame(e: Env, of: Correlation, a: Value, b: Value) -> bool {
    let span = span(of)->0;
    match (a, b) {
        (Value::Time(a), Value::Time(b)) => if on_a_grid(e) {
            place(of, a) == place(of, b)
        } else {
            a - span < b <= a || (b == a - span && holds_both_ends(e))
        },
        _ => false,
    }
}

/// Whether a hit is one of those counted for another one: in its group and in its time frame.
pub open spec fn counted_for(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    j: int,
) -> bool {
    &&& 0 <= j < hits.len()
    &&& together(e, rules, of, hits[i], hits[j])
    &&& span(of) is Some && in_frame(e, of, when(e, hits[i]), when(e, hits[j]))
}

/// All that are counted for one, in the order that a product reads them, whichever that is.
pub open spec fn read_for(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    order: Seq<int>,
) -> bool {
    &&& order.no_duplicates()
    &&& forall|j: int| #[trigger] order.contains(j) <==> counted_for(e, rules, of, hits, i, j)
}

/// A value read as a number: a whole one where it is that, so that a large one keeps every digit.
pub open spec fn read_as_number(v: Value) -> Value {
    match one(v) {
        Value::List(_) => Value::Missing,
        v => match cast(v, Kind::Int, None, Fraction::Missing) {
            Value::Missing => cast(v, Kind::Real, None, Fraction::Cut),
            whole => whole,
        },
    }
}

/// A value as a number. "Sigma […] does not say what a field does that holds a number as a text"
/// (`conversion`): a product reads it as the number, always or beside another number, or takes
/// numbers alone. To add it up is to read it beside others, so the first two read one number in a
/// text. A yes or no is 1 or 0 where all is read as a number, and a text beside another number.
pub open spec fn as_a_number(e: Env, v: Value) -> Value {
    let how = choice(e, "conversion"@, 3);
    if how == 1 && one(v) is Bool || how == 2 && !(one(v) is Int || one(v) is Real) {
        Value::Missing
    } else {
        read_as_number(v)
    }
}

/// The values of a field that some hits have, those that have none left out.
pub open spec fn values_in(hits: Seq<Hit>, order: Seq<int>, value: spec_fn(Hit) -> Value) -> Seq<
    Value,
> {
    present(order.map_values(|j: int| value(hits[j])))
}

/// How many different ones there are.
pub open spec fn how_many(hits: Seq<Hit>, order: Seq<int>, value: spec_fn(Hit) -> Value) -> Value {
    Value::Int(different(values_in(hits, order, value)).len() as int)
}

/// The values of a hit under all of some names: none where one of them has none, or, where
/// `absent` says so, an absent one is a value too.
pub open spec fn combined(
    e: Env,
    rules: Rules,
    of: Correlation,
    names: Seq<Word>,
    absent: bool,
    hit: Hit,
) -> Value {
    let all = names.map_values(|name: Word| as_counted(e, rules, of, name, hit));
    if absent {
        Value::List(
            all.map_values(
                |v: Value|
                    match v {
                        Value::Str(text) => Value::Str(seq!['='] + text),
                        _ => Value::Str(Seq::empty()),
                    },
            ),
        )
    } else if exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]) is Missing {
        Value::Missing
    } else {
        Value::List(all)
    }
}

/// How a percentile that falls between two values is found, which "Sigma does not say"
/// (`percentile`).
pub open spec fn between(e: Env) -> Method {
    if choice(e, "percentile"@, 2) == 0 {
        Method::Nearest
    } else {
        Method::Linear
    }
}

/// The value below which `p` in a hundred of some lie.
pub open spec fn value_below(e: Env, items: Seq<Value>, p: int) -> Value {
    percentile(sorted(items, |x: Value, y: Value| keys(key(x), key(y))), Value::Int(p), between(e))
}

/// The percentile that a condition gives, which pySigma reads.
pub open spec fn percent(of: Correlation) -> Option<int> {
    match of.condition {
        Some(c) => match c.percentile {
            Some(p) => match p.of {
                Scalar::Int(p) if 0 <= p <= 100 => Some(p as int),
                _ => None,
            },
            None => None,
        },
        None => None,
    }
}

/// The fields that a condition is about. Only a `value_count` and the types that compute something
/// of values have one: `field` says nothing to a type that counts events or rules. pySigma's
/// backends have no place for it there, but for EQL's `temporal_ordered`, which ends its last step
/// with `by` and the field.
pub open spec fn fields_of(of: Correlation) -> Seq<Word> {
    match (of.kind, of.condition) {
        (Some(kind), Some(c)) if kind.text@ != "event_count"@ && !near(kind.text@) => c.fields@,
        _ => Seq::empty(),
    }
}

/// What a condition compares, of the hits that are counted for one: each of these numbers has to
/// meet it. Missing where there is nothing to add up.
pub open spec fn numbers(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    order: Seq<int>,
) -> Seq<Value> {
    let kind = of.kind->0.text@;
    let fields = fields_of(of);
    let values = values_in(
        hits,
        order,
        |hit: Hit| as_a_number(e, under(e, rules, of, fields[0], hit)),
    );
    let of_values = |v: Value|
        if values.len() == 0 {
            Value::Missing
        } else {
            v
        };
    if kind == "event_count"@ {
        // "Counts events occurring in the given time frame specified by the referred Sigma rule or
        // rules."
        seq![how_many(hits, order, |hit: Hit| hit.id)]
    } else if near(kind) {
        // "The count of different event types (Sigma rules matching) in the given time frame."
        seq![how_many(hits, order, |hit: Hit| Value::Int(hit.rule))]
    } else if kind == "value_count"@ {
        // "It defines the count of distinct values contained in the field." "When you use multiple
        // values in `field` they are linked by an AND", which "does not say whether that counts
        // their combinations or each by itself" (`value_fields`).
        let how = choice(e, "value_fields"@, 3);
        if fields.len() == 1 || how == 2 {
            fields.map_values(
                |name: Word| how_many(hits, order, |hit: Hit| as_counted(e, rules, of, name, hit)),
            )
        } else {
            seq![how_many(hits, order, |hit: Hit| combined(e, rules, of, fields, how == 1, hit))]
        }
    } else if kind == "value_sum"@ {
        seq![of_values(total(values))]
    } else if kind == "value_avg"@ {
        seq![of_values(mean(values))]
    } else if kind == "value_median"@ {
        // "Median is a percentile 50."
        seq![of_values(value_below(e, values, 50))]
    } else {
        seq![of_values(value_below(e, values, percent(of)->0))]
    }
}

/// Whether a word is one of the comparisons of a condition.
pub open spec fn compares(op: Text) -> bool {
    op == "gt"@ || op == "gte"@ || op == "lt"@ || op == "lte"@ || op == "eq"@ || op == "neq"@
}

/// Whether a number meets one of them: "the count must be greater than the given value". Where
/// there is nothing to compare, neither a comparison nor its opposite holds.
pub open spec fn meets(count: Value, op: Text, than: Scalar) -> bool {
    let order = keys(key(count), key(number_of(than)));
    !(count is Missing) && if op == "gt"@ {
        order is After
    } else if op == "gte"@ {
        !(order is Before)
    } else if op == "lt"@ {
        order is Before
    } else if op == "lte"@ {
        !(order is After)
    } else if op == "eq"@ {
        order is Tied
    } else {
        !(order is Tied)
    }
}

/// Whether it meets each of them: "to define a range, you can use the conjunction AND".
pub open spec fn meets_all(count: Value, condition: Threshold) -> bool {
    forall|i: int|
        0 <= i < condition.compare@.len() ==> meets(
            count,
            (#[trigger] condition.compare@[i]).0.text@,
            condition.compare@[i].1.of,
        )
}

/// Whether the condition of a correlation that counts holds at a hit, where the product reads the
/// hits counted for it in this order.
pub open spec fn holds_at(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    order: Seq<int>,
) -> bool {
    &&& is_grouped(e, rules, of, hits[i])
    &&& is_first_part(of, hits[i])
    &&& forall|k: int|
        0 <= k < numbers(e, rules, of, hits, order).len() ==> meets_all(
            #[trigger] numbers(e, rules, of, hits, order)[k],
            of.condition->0,
        )
}

/// What a correlation that counts finds: the hits at which its condition holds, each once, in some
/// order. The order in which hits are read can matter to how a sum of real numbers or a percentile
/// of equal ones is written, so a hit is in it if the condition holds in one order, and out of it
/// if it does not in one.
pub open spec fn counts(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    found: Seq<int>,
) -> bool {
    &&& found.no_duplicates()
    &&& forall|i: int| #[trigger]
        found.contains(i) ==> 0 <= i < hits.len() && exists|order: Seq<int>| #[trigger]
            read_for(e, rules, of, hits, i, order) && holds_at(e, rules, of, hits, i, order)
    &&& forall|i: int|
        0 <= i < hits.len() && !(#[trigger] found.contains(i)) ==> exists|order: Seq<int>|
         #[trigger]
            read_for(e, rules, of, hits, i, order) && !holds_at(e, rules, of, hits, i, order)
}

/// Whether a type takes the values of a field together, rather than counts different things.
pub open spec fn adds_up(kind: Text) -> bool {
    kind == "value_sum"@ || kind == "value_avg"@ || kind == "value_median"@ || kind
        == "value_percentile"@
}

/// Whether an event gives a value once, however often the rules of the correlation match it. "Sigma
/// does not say whether an event that two rules match, or two conditions of one rule, gives its
/// value once for each group and value, or each time" (`repeated_event`).
pub open spec fn once(e: Env, of: Correlation) -> bool {
    &&& of.kind matches Some(kind) && adds_up(kind.text@)
    &&& choice(e, "repeated_event"@, 2) == 1
}

/// Whether two values are one.
pub open spec fn one_value(a: Value, b: Value) -> bool {
    key(a) == key(b)
}

/// Whether two hits, by their ids, are of one event. One without an id is of none that is known.
pub open spec fn one_event(a: Value, b: Value) -> bool {
    !(a is Missing) && !(b is Missing) && one_value(a, b)
}

/// Whether two hits give a sum the same: one event, in one group, with one value. An alias can give
/// two rules a field each, and then one event gives two groups its value, or one group two values.
/// Two fields that hold one value give it once: nobody says so, but it is the value that repeats.
pub open spec fn give_the_same(e: Env, rules: Rules, of: Correlation, a: Hit, b: Hit) -> bool {
    &&& one_event(a.id, b.id)
    &&& forall|i: int|
        0 <= i < of.group_by@.len() ==> one_value(
            as_key(e, rules, of, #[trigger] of.group_by@[i], a),
            as_key(e, rules, of, of.group_by@[i], b),
        )
    &&& forall|i: int|
        0 <= i < fields_of(of).len() ==> one_value(
            as_a_number(e, under(e, rules, of, #[trigger] fields_of(of)[i], a)),
            as_a_number(e, under(e, rules, of, fields_of(of)[i], b)),
        )
}

/// Which of some hits do.
pub open spec fn same_hits(e: Env, rules: Rules, of: Correlation, hits: Seq<Hit>) -> spec_fn(
    int,
    int,
) -> bool {
    |i: int, j: int| give_the_same(e, rules, of, hits[i], hits[j])
}

/// Whether `left` are those of `n` hits that a correlation reads, in any order: each of them, or
/// one of those that give the same.
pub open spec fn are_read(
    once: bool,
    n: nat,
    same: spec_fn(int, int) -> bool,
    left: Seq<int>,
) -> bool {
    &&& left.no_duplicates()
    &&& forall|k: int| 0 <= k < left.len() ==> 0 <= #[trigger] left[k] < n
    &&& forall|i: int| 0 <= i < n ==> #[trigger] left.contains(i) || once && has_same(same, left, i)
    &&& once ==> forall|k: int, l: int|
        0 <= k < l < left.len() ==> !same(#[trigger] left[k], #[trigger] left[l])
}

/// Whether one of some hits gives the same as another one.
pub open spec fn has_same(same: spec_fn(int, int) -> bool, left: Seq<int>, i: int) -> bool {
    exists|k: int| 0 <= k < left.len() && same(i, #[trigger] left[k])
}

/// Some of the hits, by their places.
pub open spec fn some_of(hits: Seq<Hit>, left: Seq<int>) -> Seq<Hit> {
    left.map_values(|i: int| hits[i])
}

/// Whether two hits stand in the order of `rules`: "in addition […] the events appear in the order
/// provided". "Sigma does not say whether two events of the same instant are in order"
/// (`same_time`), nor "whether one event that two rules […] match fills both places"
/// (`same_event`).
pub open spec fn in_order(e: Env, a: Hit, b: Hit) -> bool {
    match (when(e, a), when(e, b)) {
        (Value::Time(x), Value::Time(y)) => {
            ||| x < y
            ||| x == y && choice(e, "same_time"@, 2) == 1
            ||| a.who == b.who && choice(e, "same_event"@, 2) == 1
        },
        _ => false,
    }
}

/// Whether two hits are in one time frame, the same one as of a correlation that counts: one of them
/// is in that of the other. "The time frame should not be restricted to boundaries if this is not
/// required by the given backend", so a product whose time frames lie on a grid finds no two on both
/// sides of a boundary.
pub open spec fn within(e: Env, of: Correlation, a: Hit, b: Hit) -> bool {
    in_frame(e, of, when(e, a), when(e, b)) || in_frame(e, of, when(e, b), when(e, a))
}

/// Whether some hits, one for each rule, are what a `temporal` or a `temporal_ordered` looks for:
/// "all events defined by the rules referred by the rule field must occur in the time frame defined
/// by timespan. The values of fields defined in group-by must all have the same value." One event
/// may stand for several rules, but in a `temporal_ordered` only where the product says so.
pub open spec fn occurs(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    one: Seq<int>,
) -> bool {
    let ordered = of.kind->0.text@ == "temporal_ordered"@;
    &&& one.len() == of.rules@.len()
    &&& forall|n: int|
        0 <= n < one.len() ==> 0 <= #[trigger] one[n] < hits.len() && hits[one[n]].rule == n
            && is_grouped(e, rules, of, hits[one[n]])
    &&& forall|m: int, n: int|
        0 <= m < n < one.len() ==> {
            let (a, b) = (hits[#[trigger] one[m]], hits[#[trigger] one[n]]);
            &&& together(e, rules, of, a, b)
            &&& within(e, of, a, b)
            &&& ordered && a.who == b.who ==> choice(e, "same_event"@, 2) == 1
        }
    &&& forall|n: int|
        #![trigger one[n]]
        ordered && 0 <= n && n + 1 < one.len() ==> in_order(e, hits[one[n]], hits[one[n + 1]])
}

/// Whether a time is that of the last of some hits.
pub open spec fn ends_at(e: Env, hits: Seq<Hit>, one: Seq<int>, at: Value) -> bool {
    &&& exists|n: int| 0 <= n < one.len() && when(e, hits[#[trigger] one[n]]) == at
    &&& forall|n: int|
        0 <= n < one.len() ==> (when(e, hits[#[trigger] one[n]]) matches Value::Time(t)
            && at matches Value::Time(last) && t <= last)
}

/// Whether two that occur are of one group and in one time frame: the one of a grid, or, where it
/// slides, the one that ends at the last hit of each.
pub open spec fn one_frame(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    a: Seq<int>,
    b: Seq<int>,
) -> bool {
    &&& together(e, rules, of, hits[a[0]], hits[b[0]])
    &&& exists|x: Value, y: Value| #[trigger]
        ends_at(e, hits, a, x) && #[trigger] ends_at(e, hits, b, y) && if on_a_grid(e) {
            in_frame(e, of, x, y)
        } else {
            x == y
        }
}

/// What it finds: "Sigma does not say whether a `temporal` correlation gives every combination of
/// events, or one for each group and time frame" (`occurrences`).
pub open spec fn finds_near(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    found: Seq<Seq<int>>,
) -> bool {
    &&& found.no_duplicates()
    &&& forall|i: int| 0 <= i < found.len() ==> occurs(e, rules, of, hits, #[trigger] found[i])
    &&& if choice(e, "occurrences"@, 2) == 0 {
        forall|one: Seq<int>| #[trigger] occurs(e, rules, of, hits, one) ==> found.contains(one)
    } else {
        &&& forall|one: Seq<int>| #[trigger]
            occurs(e, rules, of, hits, one) ==> exists|i: int|
                0 <= i < found.len() && one_frame(e, rules, of, hits, one, #[trigger] found[i])
        &&& forall|i: int, j: int|
            0 <= i < j < found.len() ==> !one_frame(
                e,
                rules,
                of,
                hits,
                #[trigger] found[i],
                #[trigger] found[j],
            )
    }
}

/// Whether a condition on how many of `n` rules match holds for all of them and for no smaller
/// number, which says what leaving it out does.
pub open spec fn wants_all(condition: Threshold, n: int) -> bool {
    &&& is_compared(condition)
    &&& meets_all(Value::Int(n), condition)
    &&& forall|k: int| 1 <= k < n ==> !#[trigger] meets_all(Value::Int(k), condition)
}

/// Whether a condition on how many of `n` rules match holds for all of them.
pub open spec fn takes_all(condition: Threshold, n: int) -> bool {
    is_compared(condition) && meets_all(Value::Int(n), condition)
}

/// Whether the condition of a `temporal_ordered` of `n` rules asks for all of them, one after the
/// other: where it holds for all, also where fewer would do. pySigma's matcher and its backends for
/// Splunk and EQL ask for each rule's event before the next one's. Where one rule by itself would
/// do there is no order to ask for: `a or b` says the same, and the matcher finds either.
pub open spec fn asks_in_order(condition: Threshold, n: int) -> bool {
    &&& takes_all(condition, n)
    &&& n > 1 ==> !meets_all(Value::Int(1), condition)
}

/// Whether a correlation looks for events near each other, rather than counts.
pub open spec fn looks_near(of: Correlation) -> bool {
    near(of.kind->0.text@) && (of.condition matches Some(c) ==> if of.kind->0.text@
        == "temporal_ordered"@ {
        asks_in_order(c, of.rules@.len() as int)
    } else {
        wants_all(c, of.rules@.len() as int)
    })
}

/// Whether nobody says what the condition of a `temporal_ordered` counts, for it names a rule twice:
/// its rules, of which the order asks for one again, or the places of the order.
pub open spec fn is_unsure(rules: Rules, of: Correlation) -> bool {
    &&& of.kind matches Some(kind) && kind.text@ == "temporal_ordered"@
    &&& of.condition is Some
    &&& names_one_twice(rules, of.rules@)
}

/// Whether the comparisons of a condition are ones with a number.
pub open spec fn is_compared(condition: Threshold) -> bool {
    &&& condition.compare@.len() > 0
    &&& forall|i: int|
        0 <= i < condition.compare@.len() ==> compares((#[trigger] condition.compare@[i]).0.text@)
            && !(number_of(condition.compare@[i].1.of) is Missing)
}

/// Whether a correlation has a meaning. What nobody says anything of is a question to the product:
/// a type that Sigma does not have, no rules, no `timespan`, a field without a name or that what
/// another correlation finds does not have, how many rows a correlation is (`event_count` of one,
/// and the sum, average, median or percentile of its rows' values), a `temporal_ordered` whose
/// condition does not hold where all rules match, holds where one does, or is there while `rules`
/// names a rule twice, and a condition without what its type needs.
pub open spec fn has_meaning(rules: Rules, of: Correlation) -> bool {
    &&& of.unread is None
    &&& of.rules@.len() > 0
    &&& span(of) is Some
    &&& are_fields(rules, of, of.group_by@)
    &&& are_fields(rules, of, fields_of(of))
    &&& of.kind matches Some(kind) && {
        let kind = kind.text@;
        let fields = fields_of(of).len();
        if near(kind) {
            &&& looks_near(of) || kind == "temporal"@ && is_compared(of.condition->0)
            &&& !is_unsure(rules, of)
        } else {
            &&& of.condition matches Some(c) && is_compared(c)
            &&& if kind == "event_count"@ {
                forall|rule: int|
                    0 <= rule < of.rules@.len() ==> #[trigger] inner(rules, of, rule) is None
            } else if kind == "value_count"@ {
                fields > 0
            } else {
                &&& fields == 1
                &&& kind == "value_sum"@ || kind == "value_avg"@ || kind == "value_median"@ || (kind
                    == "value_percentile"@ && percent(of) is Some)
                &&& forall|rule: int|
                    0 <= rule < of.rules@.len() ==> #[trigger] inner(rules, of, rule) is None
            }
        }
    }
}

} // verus!
