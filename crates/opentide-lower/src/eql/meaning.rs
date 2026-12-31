//! What an EQL query means, apart from its lowering: the profile's answers
//! (`data/catalogs/eql/mir/`) as definitions over `opentide_eql::reading`'s plain
//! tree.
//!
//! Nothing here speaks of a module or names a function of the lowering. What is
//! proved to say the same so far, and what is not yet, is in `docs/internal/proofs.md`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
pub mod pipes;

#[cfg(verus_keep_ghost)]
use crate::esql::value::{Ty, doubled};
#[cfg(verus_keep_ghost)]
use crate::told::{self, one_meets, says_so, second, there};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Events, Expr};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

pub mod conditions;
pub mod constants;
pub mod values;

verus! {

/// What a condition is asked of.
pub ghost struct Asked {
    /// What Elasticsearch answers where nobody else can say.
    pub env: Env,
    /// The tokenizers a module declares by itself; the language uses none of them.
    pub own: Map<Text, Text>,
    /// The time of the run, which `now` is.
    pub now: int,
    /// Whether every index holds documents of ECS.
    pub ecs: bool,
    /// The text of the query.
    pub query: Text,
    /// Where the condition of another step is asked of this one: each key of that
    /// step, and the key of this one that stands in its place.
    pub renamed: Seq<(Text, Text)>,
    /// The event's columns, `$time` for `@timestamp`, as the index holds them: each value
    /// of the type its field has there, lists in lists and nulls in lists taken apart, a
    /// field with parts or another name under each name that a query can read, and nothing
    /// that the mapping leaves out of the index. The mapping is not known here, so what it
    /// changes of an event is changed before the event is asked about.
    pub row: Record,
}

/// What a query's text has at a place.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

/// What is given to a box beside what it names: the event, each column by its name, its
/// time, which is no such column, then what the query writes, and each key that stands in
/// another's place with that one.
pub open spec fn given(q: Asked, written: Seq<Value>) -> Seq<Value> {
    seq![Value::Map(visible(q.row)), one(column(Value::Map(q.row), "$time"@))] + written + pairs(
        q.renamed,
    )
}

/// The keys that stand in another's place, each after that one.
pub open spec fn pairs(renamed: Seq<(Text, Text)>) -> Seq<Value>
    decreases renamed.len(),
{
    if renamed.len() == 0 {
        Seq::empty()
    } else {
        pairs(renamed.drop_last()).push(Value::Str(renamed.last().0)).push(
            Value::Str(renamed.last().1),
        )
    }
}

/// "A box": what Elasticsearch alone can say of a condition whose operator or function
/// is this one, from the event and what the query writes at `at`.
pub open spec fn asked(q: Asked, name: Text, at: ByteSpan) -> bool {
    says_so(q.env, name, given(q, seq![Value::Str(source_at(q.query, at))]))
}

/// The same of a part that nothing here reads, as a value: its name is its text.
pub open spec fn unread(q: Asked, at: ByteSpan) -> Value {
    told::answer(q.env, source_at(q.query, at), given(q, Seq::empty()))
}

/// The name of a value that the profile leaves open.
pub open spec fn open_name(name: Text) -> Text {
    "eql:"@ + name
}

/// The same of one that is another for each field.
pub open spec fn undecided(name: Text, field: Text) -> Text {
    open_name(name) + ":"@ + field
}

/// "No index has this optional field, or one does and the event has no value". One the
/// event has is in an index. A key that stands in another's place is the field asked for.
pub open spec fn is_mapped(q: Asked, name: Text) -> bool {
    there(value_of(q, name)) || !second(q.env, undecided("unmapped"@, read_as(q.renamed, name)))
}

/// The type of a field: "Where every index named holds ECS documents, a field of ECS
/// has the type ECS gives it".
pub uninterp spec fn kind(name: Text, ecs: bool) -> Ty;

/// Whether that type is `float`, which holds a number with 24 bits of it.
pub uninterp spec fn is_float(name: Text, ecs: bool) -> bool;

/// Whether that type is `scaled_float`, which holds a whole number of a scaling factor
/// that is the index's: a number beside it is rounded to that factor, and a script
/// reads the value so rounded.
pub uninterp spec fn is_scaled(name: Text, ecs: bool) -> bool;

/// The name a field is read by: that of this step's key, where it is a key of the
/// step whose condition is asked.
pub open spec fn read_as(renamed: Seq<(Text, Text)>, name: Text) -> Text
    decreases renamed.len(),
{
    if renamed.len() == 0 {
        name
    } else if renamed[0].0 == name {
        renamed[0].1
    } else {
        read_as(renamed.drop_first(), name)
    }
}

/// The column of a field: "`@timestamp` is $time".
pub open spec fn column_of(name: Text) -> Text {
    if name == "@timestamp"@ {
        "$time"@
    } else {
        doubled(name)
    }
}

/// What a field holds: nothing, one value, or some.
pub open spec fn value_of(q: Asked, name: Text) -> Value {
    one(column(Value::Map(q.row), column_of(read_as(q.renamed, name))))
}

/// Whether a condition selects the event: what has no answer selects nothing.
pub open spec fn selects(q: Asked, condition: Expr) -> bool {
    answer(q, condition) == Some(true)
}

/// Whether a condition holds, and `None` where it "has no answer".
pub open spec fn answer(q: Asked, condition: Expr) -> Option<bool> {
    conditions::answer(q, condition, condition)
}

/// Whether the event is of a category, by the field that holds it: "exact". ECS holds it
/// as a `keyword`: a field of another type, or one with a normalizer, reads the category
/// as Elasticsearch reads a literal beside it, which is not said here.
pub open spec fn is_of(q: Asked, field: Text, category: Text) -> bool {
    one_meets(
        q.env,
        q.own,
        Op::Eq,
        Case::Exact,
        one(column(Value::Map(q.row), doubled(field))),
        seq![Value::Str(category)],
    )
}

/// `category where condition`, for an event.
pub open spec fn matches(q: Asked, field: Text, events: Events) -> bool {
    &&& events.category matches Some(category) ==> is_of(q, field, category.name@)
    &&& events.condition matches Some(condition) ==> selects(q, condition)
}

} // verus!
#[cfg(verus_keep_ghost)]
pub mod samples;
#[cfg(verus_keep_ghost)]
pub mod sequences;
#[cfg(verus_keep_ghost)]
pub mod steps;
