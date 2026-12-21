//! The UUIDs an object's body names, with where it names them (#198).
//!
//! An object is indexed once per text ([`crate::tide::index_object`]): its
//! references are found then and kept in the index, so `find_refs`, the
//! reference lens and `opentide/catalog` read them instead of walking every
//! body again.

use crate::tide::yaml_path::{key_span, key_span_in};
use opentide_core::tree::{Node, Value};
use opentide_core::{ByteSpan, LineIndex, Range};
use std::collections::BTreeSet;

/// One UUID an object's body names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectRef {
    /// The value, as written: a UUID, or whatever a malformed field holds
    /// (a ref no object carries, as `invalid_ref` reports it).
    pub uuid: String,
    /// Where it sits in the object: mapping keys and list indexes joined
    /// with `.` (`detection_model`, `objective.signals.0.parent`), the way a
    /// schema error's `loc` is joined.
    pub field_path: String,
    /// The UUID's range in the indexed text (UTF-16 columns), or the start
    /// of the file when the text does not spell it out.
    pub range: Range,
}

enum Step {
    Key(String),
    Index(usize),
}

/// Whether a field names an object or a signal by its UUID: the reference
/// fields of the Tide schemas, and a signal's own `uuid`, which defines what
/// a `detection_model` or a `parent` names. Other UUID-valued fields are
/// identifiers of something else (`metadata.organisation.uuid`, a Sentinel
/// alert rule template's `configurations.sentinel.template.uuid`) and are not
/// refs.
fn is_reference(path: &[Step]) -> bool {
    let key = |step: &Step, name: &str| matches!(step, Step::Key(k) if k == name);
    match path {
        // rule::1.x: the objective or signal the rule implements.
        [field] => key(field, "detection_model"),
        // objective::1.x: the threat vectors the objective covers.
        [body, field, Step::Index(_)] => key(body, "objective") && key(field, "threats"),
        [body, list, Step::Index(_), field] => {
            // A signal, and the signal it refines.
            (key(body, "objective") && key(list, "signals") && (key(field, "uuid") || key(field, "parent") || key(field, "reuse")))
                // threat::1.0: the vector a threat chains to.
                || (key(body, "threat") && key(list, "chaining") && key(field, "vector"))
        }
        _ => false,
    }
}

/// Every reference field of `body` (`is_reference`) whose string value is
/// not empty and does not name the object itself (`own`), in document order,
/// each placed in `source`, the text `body` was parsed from. A value that is
/// not a UUID (a typo, `TODO`) is kept: `invalid_ref` reports it, and it is
/// a ref no object carries.
pub fn object_refs(source: &str, body: Node<'_>, own: &str) -> Vec<ObjectRef> {
    let found = located_refs(source, body, own);
    if found.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(source);
    found
        .into_iter()
        .map(|(field_path, uuid, span)| ObjectRef {
            field_path,
            uuid,
            range: span.map_or_else(|| Range::point(0, 0), |span| lines.range(span)),
        })
        .collect()
}

/// [`object_refs`] with each value's byte span in `source` (`None` when the
/// text does not spell it out) in place of its range. The span only places
/// where the UUID is for a range: whether a UUID is a whole reference is
/// [`ReferenceFields`]'s, decided on what the buffer parses to.
fn located_refs(
    source: &str,
    body: Node<'_>,
    own: &str,
) -> Vec<(String, String, Option<ByteSpan>)> {
    let mut found: Vec<Found> = Vec::new();
    let mut path = Vec::new();
    collect(body, &mut path, own, &mut found);
    let mut used = BTreeSet::new();
    found
        .into_iter()
        .map(|found| {
            let span = locate(source, &found.steps, &found.text, &mut used);
            (field_path(&found.steps), found.text, span)
        })
        .collect()
}

/// The reference fields a buffer parses to, each with the extent of its own node in the text and
/// its value as parsed (never trimmed: a value with blanks around it is not the UUID inside it,
/// RFC 0011). The decision whether a UUID of the text is a whole reference is made on what the
/// buffer parses to, so an escaped value (`"\tA"`, `"A\u0020"`) is judged as `validate` reads it.
///
/// One parse and one walk over the text up to its last reference, whatever the number of UUIDs
/// asked about: a caller that tests every UUID of a document builds it once.
#[derive(Debug, Default)]
pub struct ReferenceFields {
    /// In document order, which is the order of their spans: the nodes of a parse never overlap.
    placed: Vec<Placed>,
}

#[derive(Debug)]
struct Placed {
    field_path: String,
    /// The parsed value.
    text: String,
    /// The whole node in the text, quotes included.
    span: ByteSpan,
}

impl ReferenceFields {
    /// The reference fields of `source`; none when it does not parse (no object, no reference).
    #[must_use]
    pub fn of(source: &str) -> Self {
        let Some(body) = crate::tide::yaml::parse(source) else {
            return Self::default();
        };
        let mut found = Vec::new();
        collect(body.node(), &mut Vec::new(), "", &mut found);
        if found.is_empty() {
            return Self::default();
        }
        // A mark counts code points of the text without its byte-order mark.
        let text = opentide_core::strip_bom(source);
        let shift = source.len() - text.len();
        let mut wanted: Vec<usize> = found
            .iter()
            .flat_map(|found| [found.chars.0, found.chars.1])
            .collect();
        wanted.sort_unstable();
        wanted.dedup();
        let bytes = byte_offsets(text, &wanted);
        let byte = |chars: usize| {
            wanted
                .binary_search(&chars)
                .ok()
                .and_then(|i| bytes.get(i))
                .map_or(source.len(), |at| shift + at)
        };
        let mut placed: Vec<Placed> = found
            .into_iter()
            .map(|found| Placed {
                field_path: field_path(&found.steps),
                text: found.text,
                span: ByteSpan::new(byte(found.chars.0), byte(found.chars.1)),
            })
            .collect();
        placed.sort_by_key(|placed| placed.span.start);
        Self { placed }
    }

    /// The reference whose node holds all of `span`.
    fn holding(&self, span: ByteSpan) -> Option<&Placed> {
        let after = self.placed.partition_point(|p| p.span.start <= span.start);
        let placed = self.placed.get(after.checked_sub(1)?)?;
        (span.end <= placed.span.end).then_some(placed)
    }

    /// The field path and the parsed text of the reference field that covers the byte offset
    /// `at`, `None` where there is none.
    pub(crate) fn at(&self, at: usize) -> Option<(&str, &str)> {
        self.holding(ByteSpan::new(at, at))
            .map(|placed| (placed.field_path.as_str(), placed.text.as_str()))
    }

    /// Whether the UUID `uuid`, written at `span`, is the whole value of the reference field it
    /// sits in, without regard to ASCII case. True where it sits in no reference field (it is
    /// then no reference's), false where it sits in one whose value is more than the UUID
    /// (blanks around it, an escape that spells a blank): `validate` finds no object in it, and
    /// the editor finds none either.
    #[must_use]
    pub fn is_whole(&self, span: ByteSpan, uuid: &str) -> bool {
        self.holding(span)
            .is_none_or(|placed| opentide_core::ids::same_case(&placed.text, uuid))
    }

    /// The span of the first reference field of `source` (the text these fields were read from)
    /// whose whole value is `uuid` in any ASCII case, the UUID inside its quotes.
    #[must_use]
    pub fn first_named(&self, source: &str, uuid: &str) -> Option<ByteSpan> {
        let placed = self
            .placed
            .iter()
            .find(|placed| opentide_core::ids::same_case(&placed.text, uuid))?;
        // The node with its quotes; the UUID is the first spelling of it inside.
        let node = source.get(placed.span.start..placed.span.end)?;
        let inside = opentide_core::ids::fold_case(node)
            .find(opentide_core::ids::fold_case(uuid).as_ref())?;
        Some(ByteSpan::new(
            placed.span.start + inside,
            placed.span.start + inside + uuid.len(),
        ))
    }
}

/// The byte offset of each code point index of `chars` (ascending, without repeats) in `text`;
/// the length of `text` for the index just past its last character. One walk, stopping at the
/// last index asked for.
fn byte_offsets(text: &str, chars: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(chars.len());
    let mut wanted = chars.iter().copied().peekable();
    for (n, (at, _)) in text.char_indices().enumerate() {
        if wanted.next_if_eq(&n).is_some() {
            out.push(at);
        }
        if wanted.peek().is_none() {
            return out;
        }
    }
    out.extend(wanted.map(|_| text.len()));
    out
}

/// The reference field the buffer parses to whose node covers the byte offset `at`: its field
/// path and its parsed text. `None` when the buffer does not parse or no reference is there.
pub(crate) fn reference_at(source: &str, at: usize) -> Option<(String, String)> {
    ReferenceFields::of(source)
        .at(at)
        .map(|(field_path, text)| (field_path.to_owned(), text.to_owned()))
}

/// Whether the UUID `uuid` under the byte offset `at` is the whole value of the reference field
/// there, without regard to ASCII case. True where no reference is under the offset (the UUID is
/// then no reference's), false where one is and its parsed value is more than the UUID (blanks
/// around it, an escape that spells one): `validate` finds no object in it, and neither does the
/// editor. Tell several UUIDs of one text apart with one [`ReferenceFields`].
#[must_use]
pub fn is_whole_reference(source: &str, at: usize, uuid: &str) -> bool {
    ReferenceFields::of(source).is_whole(ByteSpan::new(at, at), uuid)
}

/// A reference field a body holds: where, its parsed text and where its node starts and ends
/// (in code points, as the tree's marks count).
struct Found {
    steps: Vec<Step>,
    text: String,
    chars: (usize, usize),
}

fn collect(value: Node<'_>, path: &mut Vec<Step>, own: &str, out: &mut Vec<Found>) {
    match value.value() {
        // A string, or a number as `validate` reads it: a name
        // (`uuid: 5` defines a signal there), written as YAML prints it.
        Value::Str(_) | Value::Int(_) | Value::Float(_) => {
            let text = crate::tide::signals::scalar_text(value);
            if text != own && !text.trim().is_empty() && is_reference(path) {
                let steps = path
                    .iter()
                    .map(|step| match step {
                        Step::Key(k) => Step::Key(k.clone()),
                        Step::Index(i) => Step::Index(*i),
                    })
                    .collect();
                out.push(Found {
                    steps,
                    text: text.into_owned(),
                    chars: (value.start().index(), value.end().index()),
                });
            }
        }
        Value::Seq(items) => {
            for (i, item) in items.iter().enumerate() {
                path.push(Step::Index(i));
                collect(item, path, own, out);
                path.pop();
            }
        }
        Value::Map(entries) => {
            for entry in entries {
                let key = match entry.key.value() {
                    Value::Str(k) => k.to_owned(),
                    number @ (Value::Int(_) | Value::Float(_)) => {
                        crate::tide::yaml::number_text(number).unwrap_or_default()
                    }
                    Value::Bool(b) => b.to_string(),
                    _ => continue,
                };
                path.push(Step::Key(key));
                collect(entry.value, path, own, out);
                path.pop();
            }
        }
        _ => {}
    }
}

fn field_path(steps: &[Step]) -> String {
    steps
        .iter()
        .map(|step| match step {
            Step::Key(k) => k.clone(),
            Step::Index(i) => i.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// The UUID's span: its first occurrence not already taken after the key
/// that holds it ([`key_span_in`], the list item each index names) or, in a
/// flow mapping, after its nearest block ancestor, else anywhere in the text.
/// An occurrence that stands as a scalar of its own ([`stands_alone`]) wins
/// over one in a comment or in another scalar's prose: a UUID quoted in
/// prose before its field, or in a comment between list items, is not the
/// field's.
fn locate(
    source: &str,
    steps: &[Step],
    uuid: &str,
    used: &mut BTreeSet<usize>,
) -> Option<ByteSpan> {
    let mut keys: Vec<(&str, Option<usize>)> = Vec::new();
    for step in steps {
        match step {
            Step::Key(k) => keys.push((k.as_str(), None)),
            Step::Index(i) => {
                if let Some(last) = keys.last_mut() {
                    last.1 = Some(*i);
                }
            }
        }
    }
    // The key that holds the UUID, else its deepest ancestor that has a span:
    // a key inside a flow mapping (`objective: { threats: [..] }`) has none,
    // and the search starts after the block key above it.
    let names: Vec<&str> = keys.iter().map(|(k, _)| *k).collect();
    let anchor = (1..=keys.len())
        .rev()
        .find_map(|n| key_span_in(source, &keys[..n]).or_else(|| key_span(source, &names[..n])))
        .map_or(0, |span| span.end);
    let free = |from: usize, alone: bool, used: &BTreeSet<usize>| {
        // `from` is 0 or the end of a key's span: a char boundary.
        debug_assert!(source.is_char_boundary(from), "{from}");
        source
            .get(from..)?
            .match_indices(uuid)
            .map(|(i, _)| from + i)
            .find(|start| {
                !used.contains(start) && (!alone || stands_alone(source, *start, uuid.len()))
            })
    };
    let start = free(anchor, true, used)
        .or_else(|| free(0, true, used))
        .or_else(|| free(anchor, false, used))
        .or_else(|| free(0, false, used))?;
    used.insert(start);
    Some(ByteSpan::new(start, start + uuid.len()))
}

/// Whether `source[start..start + len]` is a whole scalar, read on its line
/// alone: not in a comment, and either the whole of a quoted scalar or a
/// plain one that starts after a line's indent, `:`, `-`, `[`, `{` or `,`
/// and ends at the line's end, `,`, `]`, `}` or a comment. A block scalar's
/// line is read like any other, so a line that is nothing but the UUID
/// passes.
fn stands_alone(source: &str, start: usize, len: usize) -> bool {
    // `start` is where a match of the value starts: a char boundary.
    debug_assert!(source.is_char_boundary(start), "{start}");
    let Some((head, tail)) = source.split_at_checked(start) else {
        return false;
    };
    // A line ends at `\n`, `\r\n` or a lone `\r` (LSP 3.17).
    let before = head
        .rsplit_once(['\n', '\r'])
        .map_or(head, |(_, line)| line);
    let rest = tail.split_once(['\n', '\r']).map_or(tail, |(line, _)| line);
    // A value that runs past the end of its line (a string value with a
    // line feed, found where the text spells it out) is not alone on it.
    let Some(after) = rest.get(len..) else {
        return false;
    };
    // Where a quoted scalar opened, if one is open at `start`.
    let mut quote: Option<(char, usize)> = None;
    let mut chars = before.char_indices().peekable();
    let mut previous = ' ';
    while let Some((i, c)) = chars.next() {
        match quote {
            Some(('\'', _)) if c == '\'' => {
                if chars.peek().is_some_and(|(_, n)| *n == '\'') {
                    chars.next();
                } else {
                    quote = None;
                }
            }
            Some(('"', _)) if c == '\\' => {
                chars.next();
            }
            Some(('"', _)) if c == '"' => quote = None,
            Some(_) => {}
            None if c == '#' && previous.is_whitespace() => return false,
            None if c == '\'' || c == '"' => quote = Some((c, i)),
            None => {}
        }
        previous = c;
    }
    if let Some((mark, opened)) = quote {
        return opened + mark.len_utf8() == before.len() && after.starts_with(mark);
    }
    let lead = before.trim_end();
    let tail = after.trim_start();
    (lead.is_empty() || lead.ends_with([':', '-', '[', '{', ',']))
        && (tail.is_empty()
            || tail.starts_with([',', ']', '}'])
            || (tail.starts_with('#') && tail.len() < after.len()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const OWN: &str = "00000000-0000-4000-8003-000000000001";
    const MODEL: &str = "00000000-0000-4000-8002-000000000001";

    fn refs(source: &str) -> Vec<ObjectRef> {
        let body = crate::tide::yaml::parse(source).unwrap();
        object_refs(source, body.node(), OWN)
    }

    fn text_at(source: &str, range: Range) -> &str {
        let line = source.lines().nth(range.start.line as usize).unwrap();
        line.get(range.start.character as usize..range.end.character as usize)
            .unwrap()
    }

    #[test]
    fn a_detection_model_is_a_ref_with_its_range_and_the_own_uuid_is_not() {
        let source = format!(
            "name: R\nmetadata:\n  uuid: {OWN}\n  schema: rule::1.0\ndescription: see {MODEL}\ndetection_model: {MODEL}\n"
        );
        let found = refs(&source);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].uuid, MODEL);
        assert_eq!(found[0].field_path, "detection_model");
        // The field's value, not the UUID quoted in the description.
        assert_eq!(found[0].range.start.line, 5);
        assert_eq!(text_at(&source, found[0].range), MODEL);
    }

    #[test]
    fn list_items_get_their_index_and_each_its_own_occurrence() {
        let a = "00000000-0000-4000-8001-00000000000a";
        let b = "00000000-0000-4000-8001-00000000000b";
        let source = format!(
            "objective:\n  threats: [{a}, {b}]\n  signals:\n    - name: one\n      parent: {a}\n    - name: two\n      parent: {a}\n"
        );
        let found = refs(&source);
        let paths: Vec<&str> = found.iter().map(|r| r.field_path.as_str()).collect();
        assert_eq!(
            paths,
            [
                "objective.threats.0",
                "objective.threats.1",
                "objective.signals.0.parent",
                "objective.signals.1.parent"
            ]
        );
        let lines: Vec<u32> = found.iter().map(|r| r.range.start.line).collect();
        assert_eq!(lines, [1, 1, 4, 6]);
        assert!(found.iter().all(|r| text_at(&source, r.range) == r.uuid));
    }

    #[test]
    fn a_ref_in_a_flow_mapping_is_not_the_uuid_quoted_in_prose_above_it() {
        let source = format!(
            "description: replaces {MODEL} in prose\nobjective: {{ threats: [{MODEL}] }}\n"
        );
        let found = refs(&source);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].field_path, "objective.threats.0");
        assert_eq!(found[0].range.start.line, 1, "{found:?}");
        assert_eq!(text_at(&source, found[0].range), MODEL);
    }

    /// Each ref's line and the text its range covers.
    fn placed(source: &str) -> Vec<(String, u32, String)> {
        refs(source)
            .into_iter()
            .map(|r| {
                let text = text_at(source, r.range).to_string();
                (r.field_path, r.range.start.line, text)
            })
            .collect()
    }

    #[test]
    fn a_uuid_in_a_comment_or_in_another_scalar_is_not_the_refs_range() {
        let a = "00000000-0000-4000-8001-00000000000a";
        let b = "00000000-0000-4000-8001-00000000000b";
        let owned = |v: &[(&str, u32, &str)]| -> Vec<(String, u32, String)> {
            v.iter()
                .map(|(p, l, t)| (p.to_string(), *l, t.to_string()))
                .collect()
        };
        // A comment after an earlier item names the next one.
        let source =
            format!("objective:\n  threats:\n    - {a}  # chained before {b}\n    - {b}\n");
        assert_eq!(
            placed(&source),
            owned(&[("objective.threats.0", 2, a), ("objective.threats.1", 3, b)])
        );
        // A comment line above the item.
        let source = format!("objective:\n  threats:\n    # supersedes {a}\n    - {a}\n");
        assert_eq!(placed(&source), owned(&[("objective.threats.0", 3, a)]));
        // A comment after the key, the value on the next line.
        let source = format!(
            "objective:\n  signals:\n    - name: s\n      parent: # refined from {a}\n        {a}\n"
        );
        assert_eq!(
            placed(&source),
            owned(&[("objective.signals.0.parent", 4, a)])
        );
        // Prose in a flow mapping, quoted or plain, before the field.
        for prose in [format!("\"replaces {a}\""), format!("replaces {a}")] {
            let source = format!("objective: {{ description: {prose}, threats: [{a}] }}\n");
            let found = refs(&source);
            assert_eq!(found.len(), 1, "{found:?}");
            let line = source.lines().next().unwrap();
            assert_eq!(
                found[0].range.start.character as usize,
                line.rfind(a).unwrap(),
                "{source}"
            );
        }
        // A quoted value is its own.
        let source = format!(
            "description: '{a}'\ndetection_model: \"{a}\"\nobjective:\n  threats: ['{b}']\n"
        );
        assert_eq!(
            placed(&source),
            owned(&[("detection_model", 1, a), ("objective.threats.0", 3, b)])
        );
    }

    #[test]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions in a test document of a few lines"
    )]
    fn columns_count_utf16_units() {
        let source =
            format!("name: \"é😀\"\nobjective: {{ description: \"😀\", threats: [{MODEL}] }}\n");
        let found = refs(&source);
        assert_eq!(found.len(), 1);
        let line = source.lines().nth(1).unwrap();
        let byte = line.find(MODEL).unwrap();
        let utf16 = line.get(..byte).unwrap().encode_utf16().count() as u32;
        assert_eq!(found[0].range.start.character, utf16);
    }

    #[test]
    fn uuids_that_name_no_object_are_not_refs() {
        let org = "5f3c2a10-7b6e-4c1d-9a8f-2e4b6d0c1a73";
        let template = "f0c3a1b2-9d8e-4f7a-8b6c-5d4e3f2a1b0c";
        let source = format!(
            "name: R\nmetadata:\n  uuid: {OWN}\n  schema: rule::1.0\n  organisation:\n    uuid: {org}\n    name: ACME\ndetection_model: {MODEL}\nconfigurations:\n  sentinel:\n    template:\n      uuid: {template}\n"
        );
        let found = refs(&source);
        let paths: Vec<&str> = found.iter().map(|r| r.field_path.as_str()).collect();
        assert_eq!(paths, ["detection_model"], "{found:?}");
    }

    #[test]
    fn signals_and_chained_vectors_are_refs() {
        let a = "00000000-0000-4000-8001-00000000000a";
        let b = "00000000-0000-4000-8001-00000000000b";
        let signals = format!(
            "objective:\n  signals:\n    - name: one\n      uuid: {a}\n    - name: two\n      uuid: {b}\n      parent: {a}\n"
        );
        let paths: Vec<String> = refs(&signals).into_iter().map(|r| r.field_path).collect();
        assert_eq!(
            paths,
            [
                "objective.signals.0.uuid",
                "objective.signals.1.uuid",
                "objective.signals.1.parent"
            ]
        );
        let threat = format!(
            "threat:\n  chaining:\n    - relation: preceded_by\n      vector: {a}\n      note: {b}\n"
        );
        let paths: Vec<String> = refs(&threat).into_iter().map(|r| r.field_path).collect();
        assert_eq!(paths, ["threat.chaining.0.vector"]);
    }

    #[test]
    fn a_binding_is_a_ref_with_its_own_range() {
        let a = "00000000-0000-4000-8001-00000000000a";
        let source =
            format!("objective:\n  signals:\n    - reuse: {a}\n    - name: n\n      reuse: {a}\n");
        let found = placed(&source);
        assert_eq!(
            found,
            [
                ("objective.signals.0.reuse".to_owned(), 2, a.to_owned()),
                ("objective.signals.1.reuse".to_owned(), 4, a.to_owned())
            ]
        );
        // `reuse` outside a signal names nothing.
        assert!(refs(&format!("reuse: {a}\nobjective:\n  reuse: {a}\n")).is_empty());
    }

    /// `invalid_ref` reports a reference field whatever its value, and
    /// opentide's catalog has a missing edge for it: a value that is not a
    /// UUID is a ref no object carries, not silently dropped.
    #[test]
    fn a_reference_field_whose_value_is_not_a_uuid_is_still_a_ref() {
        let typo = "00000000-0000-4000-8002-00000000001";
        let source = format!(
            "name: R\nmetadata:\n  uuid: {OWN}\n  schema: rule::1.0\ndetection_model: {typo}\n"
        );
        let found = refs(&source);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].uuid, typo);
        assert_eq!(found[0].field_path, "detection_model");
        assert_eq!(found[0].range.start.line, 4);
        assert_eq!(text_at(&source, found[0].range), typo);

        let found = refs(
            "objective:\n  threats:\n    - TODO\n  signals:\n    - name: s\n      parent: tbd\n      uuid: ''\n",
        );
        let found: Vec<(&str, &str)> = found
            .iter()
            .map(|r| (r.field_path.as_str(), r.uuid.as_str()))
            .collect();
        // An empty value names nothing.
        assert_eq!(
            found,
            [
                ("objective.threats.0", "TODO"),
                ("objective.signals.0.parent", "tbd")
            ]
        );
    }

    #[test]
    fn prose_and_non_uuids_are_not_refs() {
        let found = refs(
            "description: names 00000000-0000-4000-8002-000000000001 in prose\nstatus: STAGING\nx: 1234\n",
        );
        assert!(found.is_empty(), "{found:?}");
    }

    #[test]
    fn the_index_keeps_schema_name_range_and_refs() {
        let source = format!(
            "\u{feff}name: 'Dump LSASS'\nmetadata:\n  uuid: {OWN}\n  schema: rule::1.1\ndetection_model: {MODEL}\n"
        );
        let object = crate::tide::index_object("/w/objects/rules/r.yaml", &source).unwrap();
        assert_eq!(object.schema, "rule::1.1");
        assert_eq!(object.object_type, "rule");
        // After the byte-order mark, which an editor gives no column.
        assert_eq!(
            object.name_range,
            Range {
                start: opentide_core::Position::new(0, 7),
                end: opentide_core::Position::new(0, 17),
            }
        );
        assert_eq!(object.refs.len(), 1);
        assert_eq!(
            object.refs[0].range.start,
            opentide_core::Position::new(4, 17)
        );
        assert!(object.names(MODEL));
        assert!(!object.names(OWN));
        let nameless = crate::tide::index_object(
            "x.yaml",
            &format!("name:\nmetadata:\n  uuid: {OWN}\n  schema: rule::1.0\n"),
        )
        .unwrap();
        assert_eq!(
            nameless.name_range.start,
            opentide_core::Position::new(0, 0)
        );
    }

    /// #1946: a value with a line feed, spelled out across a comment and the
    /// line under it, ran past that comment's line and panicked.
    #[test]
    fn a_value_found_across_a_line_break_does_not_panic() {
        for (source, value) in [
            (
                "# a\ndetection_model: \"a\\ndetection_model\"\n",
                "a\ndetection_model",
            ),
            ("# é\n😀: x\ndetection_model: \"é\\n😀\"\n", "é\n😀"),
        ] {
            let found = refs(source);
            assert_eq!(found.len(), 1, "{source:?} {found:?}");
            assert_eq!(found[0].field_path, "detection_model");
            assert_eq!(found[0].uuid, value);
        }
    }

    /// #3378: the lines of a lone-`\r` file are read as the `\n` file's are:
    /// a UUID is a reference where its value stands alone on its line.
    #[test]
    fn refs_are_found_on_lines_ending_in_cr() {
        let lf = format!(
            "name: R\nmetadata:\n  uuid: {OWN}\ndescription: see {MODEL}\ndetection_model: {MODEL}\ntags:\n  - {MODEL}\n"
        );
        let want = refs(&lf);
        assert!(!want.is_empty());
        for break_ in ["\r\n", "\r"] {
            let got = refs(&lf.replace('\n', break_));
            assert_eq!(got.len(), want.len(), "{break_:?}");
            for (g, w) in got.iter().zip(&want) {
                assert_eq!(g.uuid, w.uuid, "{break_:?}");
                assert_eq!(g.field_path, w.field_path, "{break_:?}");
                assert_eq!(g.range, w.range, "{break_:?}");
            }
        }
    }
    #[test]
    fn a_node_is_placed_in_bytes_behind_wide_characters_and_a_byte_order_mark() {
        let text = format!(
            "# \u{1f600} \u{e9}\nname: \"\u{e9}\"\ndetection_model: ' {MODEL} '\nobjective: {{threats: [{MODEL}]}}\n"
        );
        for source in [text.clone(), format!("\u{feff}{text}")] {
            let fields = ReferenceFields::of(&source);
            let padded = source.find(MODEL).unwrap();
            let flow = source.rfind(MODEL).unwrap();
            let on = |at: usize, len: usize| ByteSpan::new(at, at + len);
            // The padded value is more than the UUID; the flow entry is the UUID.
            assert!(!fields.is_whole(on(padded, MODEL.len()), MODEL));
            assert!(fields.is_whole(on(flow, MODEL.len()), MODEL));
            // A UUID outside every reference field is nobody's, and a point past one is out.
            assert!(fields.is_whole(on(0, 0), MODEL));
            assert_eq!(
                fields.at(padded).map(|(path, _)| path),
                Some("detection_model")
            );
            assert_eq!(fields.at(flow), Some(("objective.threats.0", MODEL)));
            assert_eq!(fields.at(flow + MODEL.len() + 1), None);
            // The UUID inside the quotes of the whole value is the first reference named.
            let named = fields.first_named(&source, MODEL).unwrap();
            assert_eq!(named, on(flow, MODEL.len()));
        }
    }

    /// In a quoted whole value the UUID starts after the quote: the span is the UUID's, not the
    /// node's, in whatever case it is spelled.
    #[test]
    fn the_first_reference_named_is_the_uuid_inside_its_quotes() {
        let upper = MODEL.to_ascii_uppercase();
        for (value, quote) in [
            (format!("'{MODEL}'"), 1),
            (format!("\"{upper}\""), 1),
            (MODEL.to_owned(), 0),
        ] {
            let source = format!("name: x\ndetection_model: {value}\n");
            let node = source.find(&value).unwrap();
            let fields = ReferenceFields::of(&source);
            assert_eq!(
                fields.first_named(&source, MODEL),
                Some(ByteSpan::new(node + quote, node + quote + MODEL.len())),
                "{value}"
            );
        }
    }

    #[test]
    fn a_text_that_does_not_parse_has_no_reference_fields() {
        let fields = ReferenceFields::of("name: [\ndetection_model: ' x '\n");
        assert!(fields.at(30).is_none());
        assert!(fields.is_whole(ByteSpan::new(0, 3), "x"));
    }
}
