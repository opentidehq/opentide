//! The Sigma rule HarfangLab's deploy builds from a `sigma` block (harfanglab-1.0, "Sigma
//! language and dialect").
//!
//! `configurations.harfanglab.sigma` is Sigma, but not written as Sigma: its selections are a
//! list of `name`, `field`, `modifiers` and `value` entries, which deploy assembles with the
//! rule's `name`, `metadata.uuid`, `description`, `references.public`, `metadata.author`,
//! `metadata.created`, `metadata.modified`, `response.alert_severity` and the block's `tags`
//! into one Sigma document, written as YAML ([`super::yaml_write`]).
//!
//! Two entries with the same `name` are one selection map; entries with the same `name` and a
//! `group` become a list of maps, one per group in the order each first appears, and the group
//! names are not written (1.14, #4204; [`super::groups`]). The same field with the same
//! modifiers twice in one map is written twice: deploy refuses such a block before it builds
//! the document, and the Sigma engine reports `sigma_duplicate_key` on the second.
//!
//! Verus: out of scope (rule 1): an exact spec of the document would restate the writer; held byte for byte by tests

use super::groups::{self, Entry};
use super::yaml_write::{Style, escape_of, key_style_of, sigma_number, style_of};
use super::{
    At, FieldText, Form, Origin, Sink, as_text, child, is_null, level, path, public_references,
    severity, str_at, uuid, value_at,
};
use crate::objects::checks::calendar_day;
use crate::tree::{Items, Node, Value};
use opentide_core::json::Json;
use std::rc::Rc;

/// The block, from the rule's root.
const BLOCK: [&str; 3] = ["configurations", "harfanglab", "sigma"];

/// The indentation of one level of the document.
const INDENT: &str = "    ";

/// What deploy writes for a field: `text[..len]` is the scalar.
#[derive(Clone)]
struct Scalar {
    field: Vec<String>,
    /// Shared, as the anchors that point into it are copies of it.
    text: Rc<str>,
    len: usize,
    form: Form,
}

impl Scalar {
    fn new(field: Vec<String>, (text, form): (String, Form)) -> Self {
        Self {
            field,
            len: text.len(),
            text: text.into(),
            form,
        }
    }

    fn own(field: Vec<String>, text: &str) -> Self {
        Self::new(field, (text.to_owned(), Form::Own))
    }

    fn value(&self) -> FieldText<'_> {
        FieldText {
            field: &self.field,
            text: &self.text,
            form: self.form,
        }
    }

    fn written(&self) -> &str {
        self.text.get(..self.len).unwrap_or(&self.text)
    }
}

/// Where text deploy writes itself points.
#[derive(Clone)]
enum Anchor {
    Field(Vec<String>),
    Byte(Scalar, usize),
}

/// The field such text is about, and where it points.
#[derive(Clone)]
struct Ctx {
    field: Vec<String>,
    at: Anchor,
}

impl Ctx {
    /// The text that introduces `scalar`: its first byte.
    fn before(scalar: &Scalar) -> Self {
        Self {
            field: scalar.field.clone(),
            at: Anchor::Byte(scalar.clone(), 0),
        }
    }
}

/// A piece of a scalar: a field's, or text deploy writes.
enum Piece {
    Field(Scalar),
    Lit(&'static str, Ctx),
}

impl Piece {
    fn text(&self) -> &str {
        match self {
            Self::Field(scalar) => scalar.written(),
            Self::Lit(text, _) => text,
        }
    }

    fn ctx(&self) -> Ctx {
        match self {
            Self::Field(scalar) => Ctx::before(scalar),
            Self::Lit(_, ctx) => ctx.clone(),
        }
    }
}

/// How a selection's `value` is written.
enum Val {
    /// A string, in the style its text needs.
    Text(Scalar),
    /// A number, a boolean or `null`, written as it is.
    Raw(Piece),
    /// A list of strings, numbers and `null`s.
    List(Vec<Val>),
}

/// One entry of `selections`.
struct Selection {
    name: Scalar,
    group: Option<String>,
    field: Scalar,
    modifiers: Vec<Scalar>,
    value: Val,
}

/// The non-`null` value at `p` as text.
fn scalar_at(root: Node<'_>, p: &[&str]) -> Option<Scalar> {
    scalar(value_at(root, p)?, path(p))
}

/// A scalar node as text; `None` for a collection.
fn scalar(node: Node<'_>, field: Vec<String>) -> Option<Scalar> {
    match node.value() {
        Value::Null | Value::Seq(_) | Value::Map(_) => None,
        _ => Some(Scalar::new(field, as_text(node))),
    }
}

/// The non-`null` items of the list at `p`, each as text; empty when it is no list.
fn list_at(root: Node<'_>, p: &[&str]) -> Vec<Scalar> {
    let Some(Value::Seq(items)) = value_at(root, p).map(Node::value) else {
        return Vec::new();
    };
    list(items, &path(p))
}

fn list(items: Items<'_>, field: &[String]) -> Vec<Scalar> {
    items
        .iter()
        .enumerate()
        .filter_map(|(index, item)| scalar(item, child(field, index.to_string())))
        .collect()
}

/// A number, boolean or `null` as the document writes it: `text` for `node` at `field`, or,
/// when the file writes nothing there, deploy's `null` on `anchor`'s key.
fn raw(node: Node<'_>, field: Vec<String>, text: String, anchor: Vec<String>) -> Val {
    let written = node.text().is_some_and(|written| !written.is_empty());
    Val::Raw(if is_null(node) && !written {
        Piece::Lit(
            "null",
            Ctx {
                field,
                at: Anchor::Field(anchor),
            },
        )
    } else {
        Piece::Field(Scalar::new(field, super::spelled(node, text)))
    })
}

/// A selection's `value`; `None` when it is one the model refuses.
fn value(node: Node<'_>, field: Vec<String>) -> Option<Val> {
    Some(match node.value() {
        Value::Str(_) | Value::Datetime(_) => Val::Text(scalar(node, field)?),
        number @ (Value::Int(_) | Value::Float(_)) => {
            let text = sigma_number(number)?;
            raw(node, field.clone(), text, field)
        }
        Value::Bool(flag) => raw(node, field.clone(), flag.to_string(), field),
        // Deploy writes `null` however the file spells it (`~`, `Null`, nothing).
        Value::Null => raw(node, field.clone(), "null".to_owned(), field),
        Value::Seq(items) => {
            let mut out = Vec::new();
            for (index, item) in items.iter().enumerate() {
                let at = child(&field, index.to_string());
                out.push(match item.value() {
                    Value::Str(_) | Value::Datetime(_) => Val::Text(scalar(item, at)?),
                    number @ (Value::Int(_) | Value::Float(_)) => {
                        let text = sigma_number(number)?;
                        raw(item, at.clone(), text, at)
                    }
                    // A list item has no key of its own: an unwritten `null` stands on the
                    // list's.
                    Value::Null => raw(item, at, "null".to_owned(), field.clone()),
                    Value::Bool(_) | Value::Seq(_) | Value::Map(_) => return None,
                });
            }
            Val::List(out)
        }
        Value::Map(_) => return None,
    })
}

/// The entries of `selections`; `None` when the block is not one deploy reads.
fn selections(root: Node<'_>) -> Option<Vec<Selection>> {
    let base = [BLOCK[0], BLOCK[1], BLOCK[2], "selections"];
    let Value::Seq(entries) = value_at(root, &base)?.value() else {
        return None;
    };
    let mut out = Vec::new();
    for (index, node) in entries.iter().enumerate() {
        let Value::Map(_) = node.value() else {
            return None;
        };
        let at = child(&path(&base), index.to_string());
        let required = |key: &str| scalar(node.get(key)?, child(&at, key));
        let modifiers = match node.get("modifiers").map(Node::value) {
            None | Some(Value::Null) => Vec::new(),
            Some(Value::Seq(items)) => list(items, &child(&at, "modifiers")),
            Some(_) => return None,
        };
        let group = match node.get("group").map(Node::value) {
            None | Some(Value::Null) => None,
            Some(Value::Str(text)) => Some(text.to_owned()),
            Some(_) => return None,
        };
        out.push(Selection {
            name: required("name")?,
            group,
            field: required("field")?,
            modifiers,
            value: value(node.get("value")?, child(&at, "value"))?,
        });
    }
    Some(out)
}

/// Writes the rule's Sigma document into `sink`, with `status` when one is given. `None`, with
/// nothing written, when the block has no `selections`, `condition` and `logsource.product` that
/// deploy could read.
pub fn write(root: Node<'_>, status: Option<&str>, sink: &mut dyn Sink) -> Option<()> {
    let entries = selections(root)?;
    let in_block = |p: &[&str]| scalar_at(root, &[&BLOCK[..], p].concat());
    let condition = in_block(&["condition"])?;
    // category, product, service, each when set (1.13, #4205).
    let logsource = [
        ("category", in_block(&["logsource", "category"])),
        ("product", Some(in_block(&["logsource", "product"])?)),
        ("service", in_block(&["logsource", "service"])),
    ];
    let mut document = Writer { root, sink };
    let block = Ctx {
        field: path(&BLOCK),
        at: Anchor::Field(path(&BLOCK)),
    };
    let title = Scalar::own(path(&["name"]), str_at(root, &["name"]));
    document.entry(0, "title", title);
    let id = Scalar::new(path(&["metadata", "uuid"]), uuid(root));
    document.entry(0, "id", id);
    document.about(&block);
    if let Some(status) = status {
        document.generated(&format!("status: {status}\n"), &block);
    }
    let tags = list_at(root, &["configurations", "harfanglab", "tags"]);
    if !tags.is_empty() {
        document.sequence("tags", tags, &block);
    }
    document.generated("logsource:\n", &block);
    for (key, scalar) in logsource {
        if let Some(scalar) = scalar {
            document.entry(1, key, scalar);
        }
    }
    document.generated("detection:\n", &block);
    document.selections(&entries);
    document.entry(1, "condition", condition);
    let positives = list_at(root, &[BLOCK[0], BLOCK[1], BLOCK[2], "false_positives"]);
    if !positives.is_empty() {
        document.sequence("falsepositives", positives, &block);
    }
    // The document's level follows the severity, its default when unset (#4210): the rule's own
    // text, not an override.
    let severity = severity(root);
    let word = level(severity);
    let level = Scalar::new(
        path(&["response", "alert_severity"]),
        (word.to_owned(), Form::Translated),
    );
    document.entry(0, "level", level);
    Some(())
}

struct Writer<'a, 's> {
    root: Node<'a>,
    sink: &'s mut dyn Sink,
}

impl Writer<'_, '_> {
    /// Text deploy writes, for `ctx`.
    fn generated(&mut self, text: &str, ctx: &Ctx) {
        if text.is_empty() {
            return;
        }
        let at = match &ctx.at {
            Anchor::Field(field) => At::Field(field),
            Anchor::Byte(scalar, byte) => At::Byte(scalar.value(), *byte),
        };
        self.sink.run(
            text,
            Origin::Generated {
                field: &ctx.field,
                at,
            },
        );
    }

    /// `scalar.text[from..to]`, as it is.
    fn copied(&mut self, scalar: &Scalar, from: usize, to: usize) {
        if let Some(run) = scalar.text.get(from..to).filter(|run| !run.is_empty()) {
            self.sink.run(
                run,
                Origin::Copied {
                    value: scalar.value(),
                    from,
                },
            );
        }
    }

    /// `piece` as it is.
    fn plain(&mut self, piece: &Piece) {
        match piece {
            Piece::Field(scalar) => self.copied(scalar, 0, scalar.len),
            Piece::Lit(text, ctx) => self.generated(text, ctx),
        }
    }

    /// `piece` with the escapes a double-quoted scalar needs, each on the character it stands
    /// for.
    fn quoted(&mut self, piece: &Piece) {
        // Text deploy writes into a scalar (`|`, `null`) needs none.
        let Piece::Field(scalar) = piece else {
            self.plain(piece);
            return;
        };
        let mut from = 0;
        for (at, c) in scalar.written().char_indices() {
            let Some(escape) = escape_of(c) else {
                continue;
            };
            self.copied(scalar, from, at);
            self.sink.run(
                &escape,
                Origin::Escape {
                    value: scalar.value(),
                    at,
                },
            );
            from = at + c.len_utf8();
        }
        self.copied(scalar, from, scalar.len);
    }

    /// `pieces` as one mapping value or key, in the style deploy's writer picks for the text
    /// they make ([`style_of`], [`key_style_of`]): plain, single- or double-quoted, or a literal
    /// block whose lines start at column `body`. Returns whether a block scalar ended the line.
    fn styled(&mut self, pieces: &[Piece], key: bool, body: usize) -> bool {
        let full: String = pieces.iter().map(Piece::text).collect();
        let style = if key {
            key_style_of(&full)
        } else {
            style_of(&full)
        };
        let ctx = pieces
            .iter()
            .find(|piece| !piece.text().is_empty())
            .or_else(|| pieces.first())
            .map(Piece::ctx);
        let Some(ctx) = ctx else {
            return false;
        };
        let last = pieces.iter().rev().find_map(|piece| match piece {
            Piece::Field(scalar) if scalar.len > 0 => {
                Some(Anchor::Byte(scalar.clone(), scalar.len - 1))
            }
            Piece::Field(_) => None,
            Piece::Lit(_, ctx) => Some(ctx.at.clone()),
        });
        let close = Ctx {
            field: ctx.field.clone(),
            at: last.unwrap_or_else(|| ctx.at.clone()),
        };
        match (style, pieces) {
            (Style::Plain, _) => {
                for piece in pieces {
                    self.plain(piece);
                }
                return false;
            }
            (Style::Block { .. }, [Piece::Field(scalar)]) => {
                if let Some(header) = style.header() {
                    self.block(scalar, &header, body, &ctx);
                }
                return true;
            }
            (Style::Single, _) => {
                self.generated("'", &ctx);
                for piece in pieces {
                    self.plain(piece);
                }
                self.generated("'", &close);
                return false;
            }
            // A block that more than one piece make is not one deploy writes.
            (Style::Double | Style::Block { .. }, _) => {}
        }
        self.generated("\"", &ctx);
        for piece in pieces {
            self.quoted(piece);
        }
        self.generated("\"", &close);
        false
    }

    /// A literal block scalar: its `header` (`|`, then the indentation and chomping
    /// indicators), then its lines, at column `body`; a line of nothing is empty, not indented.
    fn block(&mut self, scalar: &Scalar, header: &str, body: usize, ctx: &Ctx) {
        self.generated(&format!("{header}\n"), ctx);
        let indent = " ".repeat(body);
        let mut at = 0;
        for line in scalar.written().split_inclusive('\n') {
            let here = Ctx {
                field: scalar.field.clone(),
                at: Anchor::Byte(scalar.clone(), at),
            };
            if !line.trim_end_matches('\n').is_empty() {
                self.generated(&indent, &here);
            }
            self.copied(scalar, at, at + line.len());
            if !line.ends_with('\n') {
                self.generated("\n", &here);
            }
            at += line.len();
        }
    }

    /// One scalar in its style, and the end of its line.
    fn value_line(&mut self, piece: Piece, body: usize, ctx: &Ctx) {
        if !self.styled(&[piece], false, body) {
            self.generated("\n", ctx);
        }
    }

    /// `key: value` at `depth`.
    fn entry(&mut self, depth: usize, key: &str, value: Scalar) {
        let ctx = Ctx::before(&value);
        self.generated(&format!("{}{key}: ", INDENT.repeat(depth)), &ctx);
        self.value_line(Piece::Field(value), (depth + 1) * INDENT.len(), &ctx);
    }

    /// `key:` and a block list of strings one level in.
    fn sequence(&mut self, key: &str, items: Vec<Scalar>, ctx: &Ctx) {
        self.generated(&format!("{key}:\n"), ctx);
        for item in items {
            let here = Ctx::before(&item);
            self.generated(&format!("{INDENT}- "), &here);
            self.value_line(Piece::Field(item), 2 * INDENT.len(), &here);
        }
    }

    /// The items of a selection's list at `depth`, one `- item` line each.
    fn dashes(&mut self, depth: usize, items: &[Val]) {
        for item in items {
            let (here, block) = match item {
                Val::Text(scalar) => (Ctx::before(scalar), None),
                Val::Raw(piece) => (piece.ctx(), Some(piece)),
                Val::List(_) => continue,
            };
            self.generated(&format!("{}- ", INDENT.repeat(depth)), &here);
            match (item, block) {
                (Val::Text(scalar), _) => self.value_line(
                    Piece::Field(scalar.clone()),
                    (depth + 1) * INDENT.len(),
                    &here,
                ),
                (_, Some(piece)) => {
                    self.plain(piece);
                    self.generated("\n", &here);
                }
                _ => {}
            }
        }
    }

    /// The key `field|modifier|modifier` and its value, after `prefix` (the indentation, and the
    /// dash of a list's map), the key at column `column` and a list value's items at level
    /// `items`.
    fn field(&mut self, prefix: &str, column: usize, items: usize, entry: &Selection) {
        let mut key = vec![Piece::Field(entry.field.clone())];
        for modifier in &entry.modifiers {
            key.push(Piece::Lit("|", Ctx::before(modifier)));
            key.push(Piece::Field(modifier.clone()));
        }
        let ctx = key
            .iter()
            .find(|piece| !piece.text().is_empty())
            .map_or_else(|| Ctx::before(&entry.field), Piece::ctx);
        self.generated(prefix, &ctx);
        let body = column + INDENT.len();
        self.styled(&key, true, body);
        match &entry.value {
            Val::List(list) => {
                self.generated(":", &ctx);
                if list.is_empty() {
                    self.generated(" []\n", &ctx);
                } else {
                    self.generated("\n", &ctx);
                    self.dashes(items, list);
                }
            }
            Val::Text(scalar) => {
                self.generated(": ", &ctx);
                self.value_line(Piece::Field(scalar.clone()), body, &ctx);
            }
            Val::Raw(piece) => {
                self.generated(": ", &ctx);
                self.plain(piece);
                self.generated("\n", &ctx);
            }
        }
    }

    /// The selections of the `detection` map, each name once at its first entry: its entries as
    /// one map, or, when they carry a `group`, a list of maps.
    ///
    /// [`groups::group_selections`] is proved to put every entry in exactly one class (one
    /// map), in order of first appearance; writing the maps from the classes, here, is trusted
    /// and held by tests (`docs/internal/proofs.md`).
    fn selections(&mut self, entries: &[Selection]) {
        let keys: Vec<Entry> = entries
            .iter()
            .map(|entry| {
                let mut key = vec![entry.field.written()];
                key.extend(entry.modifiers.iter().map(Scalar::written));
                Entry {
                    name: entry.name.written().to_owned(),
                    grouped: entry.group.is_some(),
                    group: entry.group.clone().unwrap_or_default(),
                    key: key.join("|"),
                }
            })
            .collect();
        let classes = groups::group_selections(&keys);
        let mut seen: Vec<&str> = Vec::new();
        for (class, first) in classes.first.iter().enumerate() {
            let (Some(entry), Some(key)) = (entries.get(*first), keys.get(*first)) else {
                continue;
            };
            if seen.contains(&key.name.as_str()) {
                continue;
            }
            seen.push(&key.name);
            let ctx = Ctx::before(&entry.name);
            self.generated(INDENT, &ctx);
            self.styled(&[Piece::Field(entry.name.clone())], true, 2 * INDENT.len());
            self.generated(":\n", &ctx);
            // Its maps, one per group (or none) in the order each first appears.
            let maps: Vec<usize> = (class..classes.first.len())
                .filter(|c| {
                    classes
                        .first
                        .get(*c)
                        .and_then(|k| keys.get(*k))
                        .is_some_and(|k| k.name == key.name)
                })
                .collect();
            let members = |map: usize| {
                entries
                    .iter()
                    .zip(&classes.of)
                    .filter(move |(_, of)| **of == map)
                    .map(|(entry, _)| entry)
            };
            if maps.len() == 1 && !key.grouped {
                for member in members(class) {
                    self.field(&INDENT.repeat(2), 2 * INDENT.len(), 3, member);
                }
                continue;
            }
            let dash = format!("{}- ", INDENT.repeat(2));
            let column = dash.len();
            let rest = " ".repeat(column);
            for map in maps {
                let mut prefix = dash.as_str();
                for member in members(map) {
                    self.field(prefix, column, 4, member);
                    prefix = rest.as_str();
                }
            }
        }
    }

    /// The lines between `id` and `status`: `description`, `references`, `author`, `date` and
    /// `modified`, each when the rule has it.
    fn about(&mut self, block: &Ctx) {
        let description = str_at(self.root, &["description"]);
        if !description.is_empty() {
            let description = Scalar::own(path(&["description"]), description);
            self.entry(0, "description", description);
        }
        let references: Vec<Scalar> = public_references(self.root)
            .into_iter()
            .map(|(field, text, form)| Scalar::new(field, (text, form)))
            .collect();
        if !references.is_empty() {
            self.sequence("references", references, block);
        }
        let author = str_at(self.root, &["metadata", "author"]);
        if !author.is_empty() {
            let author = Scalar::own(path(&["metadata", "author"]), author);
            self.entry(0, "author", author);
        }
        for (key, field) in [("date", "created"), ("modified", "modified")] {
            let p = ["metadata", field];
            let Some(node) = value_at(self.root, &p) else {
                continue;
            };
            if !Json::from_node(node).is_filled() {
                continue;
            }
            // A datetime as its day, the form a Sigma `date` holds.
            let mut value = Scalar::new(path(&p), as_text(node));
            value.len = calendar_day(&value.text).len();
            self.entry(0, key, value);
        }
    }
}
