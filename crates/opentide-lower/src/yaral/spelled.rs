//! The names that the lowering gives what a path reads: the path's steps as the
//! catalogue types them, how they are written, and the column of an input that
//! has the value.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::int_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path;
use vstd::prelude::*;

pub(super) mod unique;

#[cfg(verus_keep_ghost)]
use super::fields::{Raw, Step};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Root, Typing, root_message, schema_field};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{prefix, rootless, step_of};

verus! {

/// A step of a typed path, as its texts say it.
pub(super) ghost enum Said {
    /// `.name`, and whether it is a repeated field of which no element is
    /// picked.
    Field(Text, bool),
    /// `[0]`.
    Index(int),
    /// `["k"]` on a list of labels.
    Label(Text),
    /// `["k"]` on a map.
    Key(Text),
}

/// What a step says.
pub(super) open spec fn said(step: Step) -> Said {
    match step {
        Step::Field { name, repeated } => Said::Field(name@, repeated),
        Step::Index(at) => Said::Index(at as int),
        Step::Label(key) => Said::Label(key@),
        Step::Key(key) => Said::Key(key@),
    }
}

/// What each of some steps says.
pub(super) open spec fn all_said(steps: Seq<Step>) -> Seq<Said> {
    steps.map_values(|step: Step| said(step))
}

/// A key with its `"` and `\` escaped.
pub(super) open spec fn escaped(key: Text) -> Text
    decreases key.len(),
{
    if key.len() == 0 {
        Seq::empty()
    } else {
        let c = key.last();
        escaped(key.drop_last()) + if c == '"' || c == '\\' {
            seq!['\\', c]
        } else {
            seq![c]
        }
    }
}

/// A name with one more step.
pub(super) open spec fn with_step(before: Text, step: Said) -> Text {
    match step {
        Said::Field(name, _) => if before.len() == 0 {
            name
        } else {
            before + seq!['.'] + name
        },
        Said::Index(at) => before + seq!['['] + int_text(at) + seq![']'],
        Said::Label(key) | Said::Key(key) => before + seq!['[', '"'] + escaped(key) + seq![
            '"',
            ']',
        ],
    }
}

/// The steps as a column's name (`fields::written`).
pub(super) open spec fn written_as(steps: Seq<Said>) -> Text
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        with_step(written_as(steps.drop_last()), steps.last())
    }
}

/// Whether the last step is a repeated field of which no element is picked.
pub(super) open spec fn ends_repeated(steps: Seq<Said>) -> bool {
    steps.len() > 0 && (steps.last() matches Said::Field(_, true))
}

/// The column of an input that has what the steps read (`Input::read`): the
/// element of the last step where it is unnested, else the path as written.
/// `whole` keeps the last field's list as one value.
pub(super) open spec fn read_name(steps: Seq<Said>, whole: bool) -> Text {
    if ends_repeated(steps) && !whole {
        "$element."@ + written_as(steps)
    } else {
        written_as(steps)
    }
}

/// What `column.name` of a column that the source names itself says.
pub(super) open spec fn own_name(written: Text) -> Option<(Text, bool)> {
    if written == "metadata.id"@ {
        Some(("$id"@, false))
    } else if written == "metadata.event_timestamp"@ {
        Some(("$time"@, false))
    } else if written == "metadata.event_timestamp.seconds"@ {
        Some(("$time"@, true))
    } else {
        None
    }
}

/// The message that a type is, where it is one.
pub(super) open spec fn message_in(of: Typing) -> Option<Text> {
    match of {
        Typing::Message(name) => Some(name),
        _ => None,
    }
}

/// A field of the message looked in: whether it is repeated, and the message
/// that it is.
pub(super) open spec fn member(at: Option<Text>, name: Text) -> (Option<Text>, bool) {
    match at {
        Some(message) => match schema_field(message, name) {
            Some((of, repeated)) => (message_in(of), repeated),
            None => (None, false),
        },
        None => (None, false),
    }
}

/// Whether the message looked in has a field.
pub(super) open spec fn has_member(at: Option<Text>, name: Text) -> bool {
    at matches Some(message) && schema_field(message, name) is Some
}

/// The steps with no element of the last one unnested.
pub(super) open spec fn consumed(steps: Seq<Said>) -> Seq<Said> {
    if steps.len() == 0 {
        steps
    } else {
        steps.update(steps.len() - 1, not_unnested(steps.last()))
    }
}

/// A step of which no element is unnested.
pub(super) open spec fn not_unnested(step: Said) -> Said {
    match step {
        Said::Field(name, _) => Said::Field(name, false),
        other => other,
    }
}

/// The message that is looked in and the typed steps so far.
pub(super) ghost struct Walked {
    pub at: Option<Text>,
    pub steps: Seq<Said>,
}

/// One more step of a path as the query writes it.
pub(super) open spec fn walk_step(of: Walked, step: Raw) -> Walked {
    match step {
        Raw::Name(name) => {
            let (next, repeated) = member(of.at, name@);
            Walked { at: next, steps: of.steps.push(Said::Field(name@, repeated)) }
        },
        Raw::Key(key) => {
            let label = has_member(of.at, "key"@) && ends_repeated(of.steps) && has_member(
                of.at,
                "value"@,
            );
            let pushed = if label {
                consumed(of.steps).push(Said::Label(key@))
            } else {
                of.steps.push(Said::Key(key@))
            };
            Walked {
                at: if label {
                    member(of.at, "value"@).0
                } else {
                    None
                },
                steps: pushed.map_values(|step: Said| not_unnested(step)),
            }
        },
        Raw::Number(at) => Walked {
            at: of.at,
            steps: consumed(of.steps).push(Said::Index(at as int)),
        },
    }
}

/// A path walked from its source's message.
pub(super) open spec fn walked(root: Root, raw: Seq<Raw>) -> Walked
    decreases raw.len(),
{
    if raw.len() == 0 {
        Walked { at: Some(root_message(root)), steps: Seq::empty() }
    } else {
        walk_step(walked(root, raw.drop_last()), raw.last())
    }
}

/// The source that a path names: `udm` where it names none.
pub(super) open spec fn named_root(raw: Seq<Raw>) -> Root {
    match prefix(raw.map_values(|step: Raw| step_of(step))) {
        Some(root) => root,
        None => Root::Udm,
    }
}

/// The steps behind the source's name, as the query writes them.
pub(super) open spec fn below_root(raw: Seq<Raw>) -> Seq<Raw> {
    if prefix(raw.map_values(|step: Raw| step_of(step))) is Some {
        raw.skip(1)
    } else {
        raw
    }
}

/// The steps of a path of the entity graph, with one more `graph.` left out.
pub(super) open spec fn without_graph(graph: bool, raw: Seq<Raw>) -> Seq<Raw> {
    if graph && raw.len() > 1 && (raw[0] matches Raw::Name(name) && name@ == "graph"@) {
        raw.skip(1)
    } else {
        raw
    }
}

/// A path of the query as `match` knows it: typed, with no `graph.` left out.
pub(super) open spec fn written_of_path(path: Path) -> Text {
    written_as(walked(named_root(path.steps@), below_root(path.steps@)).steps)
}

} // verus!
