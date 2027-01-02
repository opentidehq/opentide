//! What the parts of a YARA-L query are asked of: the event of each variable
//! and the copy of it that is looked at, what is known by name, and what a page
//! or the profile leaves to the environment.
//!
//! These are the types that the meaning of a condition and the meaning of the
//! stages share. They name no part of a module and no function of the lowering.
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

verus! {

/// Where the rows of an event variable come from.
pub ghost enum From {
    /// UDM events.
    Events,
    /// The entity graph.
    Graph,
    /// Detections.
    Detections,
    /// A data table, by its name without the `%`.
    Table(Text),
    /// A named stage before this one.
    Stage(Text),
}

/// One step of a path in an event: a field's name, a key or a place.
pub ghost enum Step {
    /// `.name`.
    Name(Text),
    /// `["key"]`.
    Key(Text),
    /// `[0]`.
    Place(int),
}

/// The event of one variable, and the copy of it that is looked at.
///
/// "A repeated field gives one copy of the event for each element, and every
/// test that does not say `any` or `all` must hold on the same copy" (profile,
/// "lists"). So a copy says of each repeated field, which element it has.
pub ghost struct Seen {
    /// Where it comes from.
    pub from: From,
    /// The event as its source has it.
    pub event: Record,
    /// Whether there is one: a condition may let a detection have no event of
    /// a variable.
    pub there: bool,
    /// The element that this copy has of each repeated field, by the names down
    /// to that field. A field whose list has no element has none here.
    pub copy: Map<Seq<Text>, nat>,
}

/// The type of a value, as the UDM schema or the query says it.
pub ghost enum Typing {
    /// `string` and `bytes`.
    Text,
    /// Every whole number.
    Int,
    /// `double` and `float`.
    Real,
    /// `bool`.
    Bool,
    /// An enum, with the names of its values in the page's order.
    Enum(Seq<Text>),
    /// A message with fields, by its name.
    Message(Text),
    /// What the schema gives no type, by the message and the names that lead to it. What has no
    /// field of its own has no name ([`untyped`]).
    Unknown(Text),
}

/// The type of what no field of the schema says: a literal, or what a query works out.
pub open spec fn untyped() -> Typing {
    Typing::Unknown(Seq::empty())
}

/// The source that a path may begin with: `udm.`, `graph.` or `detection.`.
pub ghost enum Root {
    /// `udm`, and a path that names none.
    Udm,
    /// `graph`.
    Graph,
    /// `detection`.
    Detection,
}

/// The message that a path of a source starts in, in the schema's tables
/// (`data/catalogs/yaral/udm.toml`).
pub uninterp spec fn root_message(of: Root) -> Text;

/// A field of a message in the schema's tables: its type and whether it is
/// repeated. `None` where the message has no such field. One of any type (`google.protobuf.Struct`)
/// is `Unknown`, by the message and its own name.
pub uninterp spec fn schema_field(message: Text, field: Text) -> Option<(Typing, bool)>;

/// What the profile's row of a function (`data/catalogs/yaral/mir/functions.toml`)
/// says that it is. Such a row is the definition of the function: it is held to
/// Google's page by review.
pub ghost enum Defined {
    /// An expression of its arguments, which are its holes.
    Value(formal::Json),
    /// A test of its arguments.
    Test(formal::Json),
    /// Nobody can compute it: the vendor's own answer.
    Vendor,
    /// The meaning says what it is, as one expression cannot.
    Here,
    /// It is not translated.
    Nothing,
}

/// The row of a function, by its name in lower case. `None` where the profile
/// has none.
pub uninterp spec fn defined(function: Text) -> Option<Defined>;

/// What a condition or a value is asked of.
pub ghost struct Asked {
    /// What the vendor does where its pages do not say, and what its reference
    /// lists and data tables hold.
    pub env: Env,
    /// The tokenizers a module declares by itself; the language uses none.
    pub own: Map<Text, Text>,
    /// The text of the query.
    pub query: Text,
    /// The time of the run.
    pub now: int,
    /// Whether it is a search or a stage of one, and not a rule.
    pub search: bool,
    /// The vendor's own answer for a part, by the name of the box and what the
    /// box is told. It is one answer for one event and its copy: the vendor
    /// computes the part once for each.
    pub said: spec_fn(Text, Seq<Value>) -> Value,
    /// The event of each variable, by its name without the `$`; `""` for the
    /// fields a search reads without one, `%table` for a data table's row.
    pub of: Map<Text, Seen>,
    /// What each variable that is no event holds here: a placeholder, a `match`
    /// variable or an outcome variable, by its name without the `$`.
    pub held: Map<Text, Value>,
    /// The type of each of those.
    pub typed: Map<Text, Typing>,
    /// The number that `#name` is, where groups are asked.
    pub counts: Map<Text, Value>,
    /// The value of each aggregate of an outcome, by where the query writes it.
    pub totals: Map<ByteSpan, Value>,
    /// Whether it is asked of a group, as `condition` and what stands beside an
    /// aggregate are, and not of an event.
    pub grouped: bool,
    /// What a group has of the fields that `match` names, by the event's
    /// variable and the path.
    pub fields: Map<(Text, Seq<Step>), Value>,
    /// The value of `window_start` and `window_end` of the group.
    pub bounds: Option<(Value, Value)>,
}

} // verus!
