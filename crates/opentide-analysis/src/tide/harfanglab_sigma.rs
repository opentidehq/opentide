//! HarfangLab's Sigma block in Tide objects (harfanglab-1.0, "Sigma language and dialect").
//!
//! `configurations.harfanglab.sigma` is Sigma, but not written as Sigma: its selections are a
//! list of `name`, `field`, `modifiers` and `value` entries, and deploy assembles them (with
//! the rule's `name`, `metadata.uuid`, `description`, `references.public`, `metadata.author`,
//! `metadata.created`, `metadata.modified`, `response.alert_severity` and the block's `tags`) into the one Sigma document it sends: `opentide-compile`'s
//! `harfanglab::sigma`. This module assembles the same document from the block's YAML as it is
//! written, with a map from each byte of it back to the byte of the file it comes from, so the
//! Sigma engine checks the document and each finding lands on the block field it is about:
//!
//! | The document's text | Its source | Part |
//! |---------------------|------------|------|
//! | the search identifier | `selections[i].name`, of the first entry with that name | written |
//! | the field name | `selections[i].field` | written |
//! | each modifier | `selections[i].modifiers[j]` | written |
//! | each value, or item of a list | `selections[i].value`, `value[k]` | written |
//! | the condition | `condition` | written |
//! | `category`, `product`, `service`, each when set | `logsource.category`, `logsource.product`, `logsource.service` | written |
//! | the `falsepositives` items | `false_positives[k]` | written |
//! | `title`, `id`, `description`, `author`, `tags` | the rule's `name`, `metadata.uuid`, `description`, `metadata.author`, the block's `tags` | synthetic, mapped byte for byte |
//! | the `references` items, `date`, `modified` | the values of `references.public`, `metadata.created`, `metadata.modified` | synthetic, mapped byte for byte |
//! | `level` | `response.alert_severity`, as deploy maps it | synthetic, on the field's value |
//! | every key, quote, indent and line break | no field | synthetic, on the field it introduces |
//!
//! A *written* part is the block's own text: the engine's tokens colour it and the editor
//! reads it as the Sigma document's. A *synthetic* part is text deploy writes or takes from
//! another field: it has no token and no cursor, so the Tide highlighting of the rule's own
//! fields stays, but a finding in it lands on the exact bytes the text comes from (a map entry
//! per byte, not one byte for the whole text), and on the `sigma` key when nothing applies.
//!
//! Two entries with the same `name` merge into one selection map in deploy; entries with the
//! same `name` and a `group` become a list of maps, one per group in the order each first
//! appears, and the group names are not written (harfanglab-1.0 1.14, #4204). The same field
//! with the same modifiers twice in one map is refused by deploy. The document assembled here
//! keeps both keys: the engine reports `sigma_duplicate_key` on the second entry's `field`.
//!
//! One departure from the document deploy sends: its `status` (HarfangLab's own word for the
//! rule's `maturity`: `stable`, `testing`, `experimental`) is left out, because `testing` is
//! not a Sigma `status`, and the check of a word that is not the language's would only report
//! deploy's own spelling. `cargo test -p opentide-cli --test harfanglab_sigma` holds the rest
//! equal to the compiler's text.
//!
//! A block the model refuses (a missing `field`, YAML deploy cannot load) is not assembled: the schema check reports it.

use crate::tide::parts;
use crate::tide::yaml::sigma_number;
use crate::tide::yaml_keys::YamlKey;
use crate::tide::yaml_write::{Style, escape_of, key_style_of, style_of};
use crate::tide::yara::{Builder, Item, escapes_of, find, items, path, value_at};
use crate::tide::{InjectedQuery, ScalarStyle};
use opentide_core::tree::{Node, Value};
use opentide_core::{ByteSpan, Diagnostic, LanguageId};
use opentide_highlight::HighlightToken;
use opentide_schema::objects::checks::calendar_day;

/// The block, from the rule's root.
const BLOCK: [&str; 3] = ["configurations", "harfanglab", "sigma"];

/// The indentation of one level of the document deploy writes.
const INDENT: &str = "    ";

/// A run of the document's text and the field it comes from.
#[derive(Clone)]
struct Piece {
    text: String,
    /// The source byte of each byte of `text`.
    map: Vec<usize>,
    path: Vec<String>,
    /// The block's own text (a token, a cursor), not text taken from another field or written by
    /// deploy.
    written: bool,
}

impl Piece {
    /// The first byte of the source the piece comes from, if it has text.
    fn host(&self) -> Option<usize> {
        self.map.first().copied()
    }
}

/// How a selection's `value` is written.
enum Val {
    /// A string: plain or quoted as deploy writes one.
    Text(Piece),
    /// A number, a boolean or `null`, written as it is.
    Raw(Piece),
    /// A list of strings, numbers and `null`s.
    List(Vec<ListItem>),
}

/// An item of a selection's list.
enum ListItem {
    /// A string: plain or quoted as deploy writes one.
    Text(Piece),
    /// A number or `null`, written as it is.
    Raw(Piece),
}

impl ListItem {
    fn piece(&self) -> &Piece {
        match self {
            Self::Text(piece) | Self::Raw(piece) => piece,
        }
    }
}

/// One entry of `selections`.
struct Entry {
    name: Piece,
    /// The `group`'s text, when it has one: deploy does not write it.
    group: Option<String>,
    field: Piece,
    modifiers: Vec<Piece>,
    value: Val,
}

/// `deploy::level`: the word of an alert severity.
fn level(severity: &str) -> &'static str {
    match severity {
        "Informational" => "informational",
        "Low" => "low",
        "High" => "high",
        "Critical" => "critical",
        _ => "medium",
    }
}

/// Where the text deploy writes itself points: a source byte and the field it is for.
#[derive(Clone)]
struct Ctx {
    host: usize,
    path: Vec<String>,
}

/// What the document is read from and written into.
struct Assembly<'a> {
    source: &'a str,
    keys: &'a [YamlKey],
    doc: Node<'a>,
    /// The `sigma` key's byte: where text no field holds points.
    host: usize,
    b: Builder,
    /// The source tokens a re-spelled scalar (`1.50`, written `1.5`; `True`, written `true`) stands
    /// for as a whole: a range inside the text is the whole token in the file.
    tokens: std::cell::RefCell<Vec<ByteSpan>>,
}

impl Assembly<'_> {
    fn node(&self) -> Node<'_> {
        self.doc
    }

    /// Text deploy writes, for `ctx`.
    fn generated(&mut self, text: &str, ctx: &Ctx) {
        self.b.synthetic(text, ctx.host, &ctx.path);
    }

    fn push(&mut self, piece: &Piece) {
        self.b
            .push(&piece.text, &piece.map, &piece.path, !piece.written);
    }

    /// The context of text that introduces `pieces`: their first byte and field, else the
    /// block's.
    fn ctx_of(&self, pieces: &[Piece]) -> Ctx {
        pieces
            .iter()
            .find_map(|p| p.host().map(|h| (h, p.path.clone())))
            .or_else(|| pieces.first().map(|p| (self.host, p.path.clone())))
            .map_or_else(
                || Ctx {
                    host: self.host,
                    path: path(&BLOCK),
                },
                |(host, path)| Ctx { host, path },
            )
    }

    /// The scalar at `p` as deploy's YAML loader gives it, with its map.
    fn scalar(&self, p: &[&str], written: bool) -> Option<Piece> {
        let key = find(self.keys, p)?;
        let (text, map) = key.deployed(self.source)?;
        Some(Piece {
            text,
            map,
            path: path(p),
            written,
        })
    }

    /// The string the loaded document holds at `p`, which deploy reads, as a piece: the file's
    /// scalar when it spells that string, else the string with every byte at the nearest key the
    /// file writes on the path, so the document is what deploy sends whatever form the YAML
    /// takes (#4346). `None` when the value is no string.
    fn loaded(&self, p: &[&str]) -> Option<Piece> {
        let text = match value_at(self.node(), p)?.value() {
            Value::Str(text) | Value::Datetime(text) => text.to_owned(),
            _ => return None,
        };
        self.loaded_as(p, text)
    }

    /// [`Assembly::loaded`] for `text`, the string deploy reads at `p`.
    fn loaded_as(&self, p: &[&str], text: String) -> Option<Piece> {
        if let Some(piece) = self.scalar(p, false).filter(|piece| piece.text == text) {
            return Some(piece);
        }
        let anchor = (1..=p.len())
            .rev()
            .find_map(|n| p.get(..n).and_then(|keys| find(self.keys, keys)))
            .map_or(self.host, |key| key.key_start);
        Some(Piece {
            map: vec![anchor; text.len()],
            text,
            path: path(p),
            written: false,
        })
    }

    /// A piece of `text`, which the source writes as `at`'s scalar: byte for byte when it is
    /// what is written, else every byte at the scalar's start, and the scalar's whole source
    /// token the one thing any range of it stands for.
    fn spelled(&self, p: &[&str], text: String, written: bool) -> Option<Piece> {
        let key = find(self.keys, p)?;
        let at = key.scalar?;
        let source = key.read(self.source)?;
        let map = if source.text() == text {
            source.map().to_vec()
        } else {
            self.tokens
                .borrow_mut()
                .push(ByteSpan::new(at, source.end()));
            vec![at; text.len()]
        };
        Some(Piece {
            text,
            map,
            path: path(p),
            written,
        })
    }

    /// The sequence at `p`, each item a piece.
    fn list(&self, p: &[&str], written: bool) -> Vec<Piece> {
        items(self.keys, self.source, Some(self.node()), p)
            .into_iter()
            .map(
                |Item {
                     text, map, path, ..
                 }| Piece {
                    text,
                    map,
                    path,
                    written,
                },
            )
            .collect()
    }

    /// `null` as deploy writes it, for the value at `p`: on its scalar when the file writes one,
    /// else on its key.
    fn null_piece(&self, p: &[&str]) -> Piece {
        self.spelled(p, "null".to_owned(), true).unwrap_or_else(|| {
            let host = find(self.keys, p).map_or(self.host, |key| key.key_start);
            Piece {
                text: "null".to_owned(),
                map: vec![host; 4],
                path: path(p),
                written: false,
            }
        })
    }

    /// The items of a selection's list `seq`, at `p`: a string as text, a number or `null` as
    /// deploy writes it. `None` when an item is a list, a mapping or a boolean, which the model
    /// refuses.
    fn list_items(&self, p: &[&str], seq: opentide_core::tree::Items<'_>) -> Option<Vec<ListItem>> {
        let pieces = self.list(p, true);
        let mut out = Vec::new();
        for (index, item) in seq.iter().enumerate() {
            let index_text = index.to_string();
            let read = || {
                pieces
                    .iter()
                    .find(|piece| piece.path.last() == Some(&index_text))
                    .cloned()
            };
            out.push(match item.value() {
                Value::Str(_) | Value::Datetime(_) => ListItem::Text(read()?),
                value @ (Value::Int(_) | Value::Float(_)) => {
                    // The text deploy's writer gives the number (#4365); a spelling other than the
                    // file's stands on the item's first byte, as the list reads a re-spelled item.
                    let mut piece = read()?;
                    let text = sigma_number(value)?;
                    if piece.text != text {
                        let start = piece.map.first().copied().unwrap_or(self.host);
                        piece.map = vec![start; text.len()];
                        piece.text = text;
                    }
                    ListItem::Raw(piece)
                }
                Value::Null => {
                    // A list item has no key of its own: its `null` stands on the list's key.
                    let host = find(self.keys, p).map_or(self.host, |key| key.key_start);
                    let mut item_path = path(p);
                    item_path.push(index_text);
                    ListItem::Raw(Piece {
                        text: "null".to_owned(),
                        map: vec![host; 4],
                        path: item_path,
                        written: false,
                    })
                }
                Value::Bool(_) | Value::Seq(_) | Value::Map(_) => return None,
            });
        }
        Some(out)
    }

    /// The entries of `selections`; `None` when the block is not one deploy reads.
    fn entries(&self) -> Option<Vec<Entry>> {
        let base = [BLOCK[0], BLOCK[1], BLOCK[2], "selections"];
        let Value::Seq(seq) = value_at(self.node(), &base)?.value() else {
            return None;
        };
        let mut at = 0;
        let mut entries = Vec::new();
        while at < seq.len() {
            let index = at.to_string();
            let entry = [base[0], base[1], base[2], base[3], index.as_str()];
            let at_key = |name: &'static str| {
                let mut p = entry.to_vec();
                p.push(name);
                p
            };
            let node = value_at(self.node(), &entry)?;
            let field_path = at_key("field");
            let value_path = at_key("value");
            let modifiers_path = at_key("modifiers");
            let name = self.scalar(&at_key("name"), true)?;
            let field = self.scalar(&field_path, true)?;
            let value = match value_at(self.node(), &value_path)?.value() {
                Value::Str(_) | Value::Datetime(_) => Val::Text(self.scalar(&value_path, true)?),
                Value::Seq(seq) => Val::List(self.list_items(&value_path, seq)?),
                value @ (Value::Int(_) | Value::Float(_)) => {
                    let text = sigma_number(value)?;
                    Val::Raw(self.spelled(&value_path, text, true)?)
                }
                Value::Bool(flag) => Val::Raw(self.spelled(&value_path, flag.to_string(), true)?),
                // Deploy writes `null` however the file spells it (`~`, `Null`, nothing).
                Value::Null => Val::Raw(self.null_piece(&value_path)),
                Value::Map(_) => return None,
            };
            let modifiers = match node.get("modifiers").map(Node::value) {
                None | Some(Value::Null) => Vec::new(),
                Some(Value::Seq(_)) => self.list(&modifiers_path, true),
                Some(_) => return None,
            };
            let group = match node.get("group").map(Node::value) {
                None | Some(Value::Null) => None,
                Some(Value::Str(text)) => Some(text.to_string()),
                Some(_) => return None,
            };
            entries.push(Entry {
                name,
                group,
                field,
                modifiers,
                value,
            });
            at += 1;
        }
        Some(entries)
    }

    /// `pieces`, as a mapping value or key, written in the style deploy's serialiser picks for
    /// the text they make ([`style_of`], [`key_style_of`]): plain, single- or double-quoted, or
    /// a literal block. Returns whether a block scalar ended the line. `depth` is the level of
    /// the key (or of the dash) that holds the scalar.
    fn scalar_text(&mut self, pieces: &[Piece], key: bool, depth: usize) -> bool {
        self.scalar_at(pieces, key, (depth + 1) * INDENT.len())
    }

    /// [`Self::scalar_text`], with a block scalar's lines `body` columns in: one level past the
    /// column of the key (or of the dash) that holds it.
    fn scalar_at(&mut self, pieces: &[Piece], key: bool, body: usize) -> bool {
        let ctx = self.ctx_of(pieces);
        let full: String = pieces.iter().map(|p| p.text.as_str()).collect();
        let style = if key {
            key_style_of(&full)
        } else {
            style_of(&full)
        };
        let close = Ctx {
            host: pieces
                .iter()
                .rev()
                .find_map(|p| p.map.last().copied())
                .unwrap_or(ctx.host),
            path: ctx.path.clone(),
        };
        match (style, pieces) {
            (Style::Plain, _) => {
                for p in pieces {
                    self.push(p);
                }
                return false;
            }
            (Style::Block { .. }, [piece]) => {
                if let Some(header) = style.header() {
                    self.block(piece, &header, body, &ctx);
                }
                return true;
            }
            (Style::Single, _) => {
                self.generated("'", &ctx);
                for p in pieces {
                    self.push(p);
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

    /// The text of `piece` with the escapes a double-quoted scalar needs, each escape on the
    /// byte of the character it stands for.
    fn quoted(&mut self, piece: &Piece) {
        let mut run_start = 0;
        for (at, c) in piece.text.char_indices() {
            let Some(escape) = escape_of(c) else {
                continue;
            };
            self.run(piece, run_start, at);
            let host = piece.map.get(at).copied().unwrap_or_default();
            self.b.push(
                &escape,
                &vec![host; escape.len()],
                &piece.path,
                !piece.written,
            );
            run_start = at + c.len_utf8();
        }
        self.run(piece, run_start, piece.text.len());
    }

    /// `piece.text[from..to]`, as it is.
    fn run(&mut self, piece: &Piece, from: usize, to: usize) {
        if from >= to {
            return;
        }
        let (Some(text), Some(map)) = (piece.text.get(from..to), piece.map.get(from..to)) else {
            return;
        };
        self.b.push(text, map, &piece.path, !piece.written);
    }

    /// A literal block scalar: its `header` (`|`, then the indentation and chomping
    /// indicators), then its lines, one level in; a line of nothing is empty, not indented.
    /// `body` is the column its lines start at.
    fn block(&mut self, piece: &Piece, header: &str, body: usize, ctx: &Ctx) {
        self.generated(&format!("{header}\n"), ctx);
        let indent = " ".repeat(body);
        let mut at = 0;
        for line in piece.text.split_inclusive('\n') {
            let body = line.trim_end_matches('\n');
            let host = piece.map.get(at).copied().unwrap_or(ctx.host);
            let here = Ctx {
                host,
                path: piece.path.clone(),
            };
            if !body.is_empty() {
                self.generated(&indent, &here);
            }
            self.run(piece, at, at + line.len());
            if !line.ends_with('\n') {
                self.generated("\n", &here);
            }
            at += line.len();
        }
    }

    /// `key: value`, a scalar entry of the document at `depth`.
    fn entry(&mut self, depth: usize, key: &str, value: &[Piece], ctx: &Ctx) {
        let ctx = if value.is_empty() {
            ctx.clone()
        } else {
            self.ctx_of(value)
        };
        self.generated(&format!("{}{key}: ", INDENT.repeat(depth)), &ctx);
        if !self.scalar_text(value, false, depth) {
            self.generated("\n", &ctx);
        }
    }

    /// `key:` and a block list of strings one level in; `key: []` when there is none.
    fn sequence(&mut self, depth: usize, key: &str, items: &[Piece], ctx: &Ctx) {
        let indent = INDENT.repeat(depth);
        if items.is_empty() {
            self.generated(&format!("{indent}{key}: []\n"), ctx);
            return;
        }
        self.generated(&format!("{indent}{key}:\n"), ctx);
        self.dashes(depth + 1, items);
    }

    /// The items of a block list at `depth`, one `- item` line each.
    fn dashes(&mut self, depth: usize, items: &[Piece]) {
        for item in items {
            let here = self.ctx_of(std::slice::from_ref(item));
            self.generated(&format!("{}- ", INDENT.repeat(depth)), &here);
            if !self.scalar_text(std::slice::from_ref(item), false, depth) {
                self.generated("\n", &here);
            }
        }
    }

    /// The items of a selection's list at `depth`, one `- item` line each: a string in deploy's
    /// style, a number or `null` as it is.
    fn value_dashes(&mut self, depth: usize, items: &[ListItem]) {
        for item in items {
            let piece = item.piece();
            let here = self.ctx_of(std::slice::from_ref(piece));
            self.generated(&format!("{}- ", INDENT.repeat(depth)), &here);
            let block = match item {
                ListItem::Text(piece) => {
                    self.scalar_text(std::slice::from_ref(piece), false, depth)
                }
                ListItem::Raw(piece) => {
                    self.push(piece);
                    false
                }
            };
            if !block {
                self.generated("\n", &here);
            }
        }
    }

    /// The field key `field|modifier|modifier`, as the key of a selection map at `depth`, and
    /// its value.
    fn field(&mut self, depth: usize, entry: &Entry) {
        self.field_at(
            &INDENT.repeat(depth),
            depth * INDENT.len(),
            depth + 1,
            entry,
        );
    }

    /// [`Self::field`] after `prefix` (its indentation, and the dash of a list's map), its key at
    /// column `column` and a list value's items at level `items`.
    fn field_at(&mut self, prefix: &str, column: usize, items: usize, entry: &Entry) {
        let mut key_pieces = vec![entry.field.clone()];
        for modifier in &entry.modifiers {
            key_pieces.push(Piece {
                text: "|".to_owned(),
                map: vec![modifier.host().unwrap_or(self.host)],
                path: modifier.path.clone(),
                written: false,
            });
            key_pieces.push(modifier.clone());
        }
        let ctx = self.ctx_of(&key_pieces);
        self.generated(prefix, &ctx);
        let body = column + INDENT.len();
        self.scalar_at(&key_pieces, true, body);
        match &entry.value {
            Val::List(list) => {
                self.generated(":", &ctx);
                if list.is_empty() {
                    self.generated(" []\n", &ctx);
                } else {
                    self.generated("\n", &ctx);
                    self.value_dashes(items, list);
                }
            }
            Val::Text(piece) => {
                self.generated(": ", &ctx);
                if !self.scalar_at(std::slice::from_ref(piece), false, body) {
                    self.generated("\n", &ctx);
                }
            }
            Val::Raw(piece) => {
                self.generated(": ", &ctx);
                self.push(piece);
                self.generated("\n", &ctx);
            }
        }
    }

    /// The lines between `id` and `tags`: `description`, `references`, `author`, `date` and
    /// `modified`, each when the rule has it, in deploy's order.
    fn about(&mut self, block: &Ctx) {
        if let Some(description) = self.loaded(&["description"]).filter(|p| !p.text.is_empty()) {
            self.entry(0, "description", &[description], block);
        }
        // `references.public`'s values, in the loaded document's order, as deploy lists them
        // (#4218), whatever form the mapping takes (#4346).
        let references: Vec<Piece> =
            match value_at(self.node(), &["references", "public"]).map(Node::value) {
                Some(Value::Map(public)) => public
                    .into_iter()
                    .filter_map(|entry| {
                        // A key is a number (`1:`) or a string, as the file's key path spells it.
                        let key = match entry.key.value() {
                            Value::Str(key) => key.to_owned(),
                            Value::Int(key) => key.to_string(),
                            _ => return None,
                        };
                        let Value::Str(text) = entry.value.value() else {
                            return None;
                        };
                        self.loaded_as(&["references", "public", &key], text.to_owned())
                    })
                    .collect(),
                _ => Vec::new(),
            };
        if !references.is_empty() {
            self.sequence(0, "references", &references, block);
        }
        if let Some(author) = self
            .loaded(&["metadata", "author"])
            .filter(|p| !p.text.is_empty())
        {
            self.entry(0, "author", &[author], block);
        }
        // A datetime as its day, as deploy sends it: the source map keeps its first ten bytes.
        for (key, field) in [("date", "created"), ("modified", "modified")] {
            if let Some(mut value) = self
                .loaded(&["metadata", field])
                .filter(|p| !p.text.is_empty())
            {
                let day = calendar_day(&value.text).len();
                value.text.truncate(day);
                value.map.truncate(day);
                self.entry(0, key, &[value], block);
            }
        }
    }

    /// The selections of the `detection` map, each name once at its first entry: its entries as
    /// one map, or, when they carry a `group`, a list of maps, one per group in the order each
    /// first appears (as `opentide_compile::harfanglab::detection` writes them).
    fn selections(&mut self, entries: &[Entry]) {
        let mut seen: Vec<&str> = Vec::new();
        for entry in entries {
            if seen.contains(&entry.name.text.as_str()) {
                continue;
            }
            seen.push(&entry.name.text);
            let ctx = self.ctx_of(std::slice::from_ref(&entry.name));
            self.generated(INDENT, &ctx);
            self.scalar_text(std::slice::from_ref(&entry.name), true, 1);
            self.generated(":\n", &ctx);
            let same: Vec<&Entry> = entries
                .iter()
                .filter(|e| e.name.text == entry.name.text)
                .collect();
            // Its maps, one per group (or none) in the order each first appears.
            let mut classes: Vec<Option<&str>> = Vec::new();
            for e in &same {
                if !classes.contains(&e.group.as_deref()) {
                    classes.push(e.group.as_deref());
                }
            }
            if classes.len() == 1 && classes[0].is_none() {
                for e in same {
                    self.field(2, e);
                }
                continue;
            }
            let dash = format!("{}- ", INDENT.repeat(2));
            let column = dash.len();
            let rest = " ".repeat(column);
            for class in classes {
                let mut prefix = dash.as_str();
                for e in same.iter().filter(|e| e.group.as_deref() == class) {
                    self.field_at(prefix, column, 4, e);
                    prefix = rest.as_str();
                }
            }
        }
    }

    /// The whole document.
    fn document(&mut self, entries: &[Entry], condition: &Piece, logsource: [Option<&Piece>; 3]) {
        let block = Ctx {
            host: self.host,
            path: path(&BLOCK),
        };
        let name = self.loaded(&["name"]).unwrap_or(Piece {
            text: String::new(),
            map: Vec::new(),
            path: path(&["name"]),
            written: false,
        });
        self.entry(0, "title", std::slice::from_ref(&name), &block);
        let uuid = self.loaded(&["metadata", "uuid"]).map(|mut p| {
            if let Some(canonical) = opentide_core::ids::canonical(&p.text)
                && canonical != p.text
            {
                p.map = vec![p.map.first().copied().unwrap_or(self.host); canonical.len()];
                p.text = canonical;
            }
            p
        });
        if let Some(uuid) = uuid {
            self.entry(0, "id", &[uuid], &block);
        }
        self.about(&block);
        let tags = self.list(&["configurations", "harfanglab", "tags"], false);
        if !tags.is_empty() {
            self.sequence(0, "tags", &tags, &block);
        }
        self.generated("logsource:\n", &block);
        for (key, piece) in ["category", "product", "service"]
            .into_iter()
            .zip(logsource)
        {
            if let Some(piece) = piece {
                self.entry(1, key, std::slice::from_ref(piece), &block);
            }
        }
        self.generated("detection:\n", &block);
        self.selections(entries);
        self.entry(1, "condition", std::slice::from_ref(condition), &block);
        let positives = self.list(&[BLOCK[0], BLOCK[1], BLOCK[2], "false_positives"], true);
        if !positives.is_empty() {
            self.sequence(0, "falsepositives", &positives, &block);
        }
        let severity = ["response", "alert_severity"];
        let severity_text = self.loaded(&severity).map_or_else(
            || opentide_schema::objects::response::DEFAULT_ALERT_SEVERITY.to_owned(),
            |p| p.text,
        );
        let host =
            find(self.keys, &severity).map_or(self.host, |k| k.scalar.unwrap_or(k.key_start));
        // The word is deploy's, not the file's: each of its bytes on the byte of the value it
        // stands at, the last one for the rest.
        let value_map = self.loaded(&severity).map(|p| p.map).unwrap_or_default();
        let word = level(&severity_text);
        let level_piece = Piece {
            text: word.to_owned(),
            map: (0..word.len())
                .map(|i| {
                    value_map
                        .get(i)
                        .or(value_map.last())
                        .copied()
                        .unwrap_or(host)
                })
                .collect(),
            path: path(&severity),
            written: false,
        };
        self.entry(0, "level", &[level_piece], &block);
    }
}

/// HarfangLab's `sigma` block as the Sigma document deploy sends, when `source` has one that
/// deploy reads: one scalar form of each of its fields, as the model requires them.
/// `source` loads as `root`.
pub(crate) fn assembled_injection(
    source: &str,
    keys: &[YamlKey],
    root: Option<Node<'_>>,
) -> Option<InjectedQuery> {
    let sigma_key = find(keys, &BLOCK)?;
    let doc = root?;
    let mut assembly = Assembly {
        source,
        keys,
        doc,
        host: sigma_key.key_start,
        b: Builder {
            core: parts::Builder::new(),
            items: Vec::new(),
        },
        tokens: std::cell::RefCell::new(Vec::new()),
    };
    let entries = assembly.entries()?;
    let condition = assembly.scalar(&[BLOCK[0], BLOCK[1], BLOCK[2], "condition"], true)?;
    // `category` and `service` are each optional, but one is set, and a `service` is not
    // empty (harfanglab-1.0 1.14): a log source the model refuses is not assembled. A key left
    // out and a key set to `null` (empty, `~`, `null`) are both unset, as the model reads them
    // and as deploy writes them: the key is not written.
    let optional = |key: &str| -> Option<Option<Piece>> {
        let at = [BLOCK[0], BLOCK[1], BLOCK[2], "logsource", key];
        match value_at(assembly.node(), &at).map(Node::value) {
            None | Some(Value::Null) => Some(None),
            Some(_) => assembly.scalar(&at, true).map(Some),
        }
    };
    let category = optional("category")?;
    let service = optional("service")?;
    if (category.is_none() && service.is_none())
        || service.as_ref().is_some_and(|piece| piece.text.is_empty())
    {
        return None;
    }
    let product = assembly.scalar(
        &[BLOCK[0], BLOCK[1], BLOCK[2], "logsource", "product"],
        true,
    )?;
    assembly.document(
        &entries,
        &condition,
        [category.as_ref(), Some(&product), service.as_ref()],
    );
    let tokens = assembly.tokens.into_inner();
    let Builder { core, items } = assembly.b;
    let (text, map, parts) = core.into_parts();
    let block_path = path(&BLOCK);
    // The written parts: every one is a field of the block (`selections`, `condition`,
    // `logsource`, `false_positives`), so the span is the block's own text.
    let mut real: Vec<usize> = parts
        .iter()
        .filter(|p| !p.synthetic)
        .flat_map(|p| map[p.start..p.end].iter().copied())
        .collect();
    if real.is_empty() {
        real.clone_from(&map);
    }
    let start = real.iter().copied().min()?;
    let end = real.iter().copied().max()? + 1;
    // A re-spelled scalar is plain (a number, a boolean), so no escape of its own overlaps the
    // token that stands for it whole.
    let mut decoded = escapes_of(
        source,
        keys.iter()
            .filter_map(|k| k.scalar)
            .chain(items.iter().copied()),
    );
    decoded.extend(tokens);
    decoded.sort_by_key(|e| (e.start, e.end));
    decoded.dedup();
    Some(InjectedQuery {
        language: LanguageId::Sigma,
        platform: "harfanglab".into(),
        field_path: block_path,
        inner: text.into(),
        host_map: map.into(),
        escapes: decoded.into(),
        host_span: ByteSpan::new(start, end),
        parts,
        style: ScalarStyle::Assembled,
        place: None,
    })
}

/// The engine's findings and tokens on an assembled block: the findings as they come (the
/// engine's ranges are in the assembled text, the caller maps them), the tokens trimmed to the
/// block's own text.
pub(crate) fn on_assembled(
    inj: &InjectedQuery,
    result: opentide_highlight::AnalyzeResult,
) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
    let tokens = tokens_on_assembled(inj, result.tokens);
    (result.diagnostics, tokens)
}

/// The tokens of the Sigma engine on an assembled block, on the bytes the author wrote: a
/// token that starts in text deploy writes (the quote before a value) starts where the block's
/// own text does, and none runs past the part it starts in. A token with no text of the block
/// is dropped.
pub(crate) fn tokens_on_assembled(
    inj: &InjectedQuery,
    tokens: Vec<HighlightToken>,
) -> Vec<HighlightToken> {
    tokens
        .into_iter()
        .filter_map(|mut token| {
            let end = token.span.end.min(inj.inner.len());
            let start = (token.span.start..end).find(|&i| !inj.is_synthetic(i))?;
            let part_end = inj.part_at(start).map_or(end, |p| p.end);
            token.span = ByteSpan::new(start, end.min(part_end));
            Some(token)
        })
        .collect()
}

#[cfg(test)]
#[expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
mod tests {
    use super::*;
    use crate::tide::remap_span;
    use crate::tide::yaml_keys::mapping_keys;

    fn rule(block: &str) -> String {
        format!(
            "name: Whoami\nmetadata:\n  uuid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\n  author: Me\ndescription: Desc\nresponse:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    status: STAGING\n    sigma:\n{block}"
        )
    }

    const BASIC: &str = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: selection\n          field: Image\n          modifiers: [endswith]\n          value: '\\whoami.exe'\n        - name: selection\n          field: ParentImage\n          value: cmd.exe\n        - name: filter\n          field: User\n          value: SYSTEM\n      condition: selection and not filter\n      false_positives:\n        - admins\n";

    fn assemble(source: &str) -> Option<InjectedQuery> {
        let root = crate::tide::yaml::parse(source)?;
        assembled_injection(source, &mapping_keys(source), Some(root.node()))
    }

    /// The source text an inner range maps to.
    fn source_of<'a>(source: &'a str, inj: &InjectedQuery, needle: &str, nth: usize) -> &'a str {
        let at = inj
            .inner
            .match_indices(needle)
            .nth(nth)
            .unwrap_or_else(|| panic!("{needle:?} not in {}", inj.inner))
            .0;
        let span = remap_span(inj, ByteSpan::new(at, at + needle.len()));
        &source[span.start..span.end]
    }

    #[test]
    fn the_block_is_assembled_as_deploy_writes_it() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        assert_eq!(
            &*inj.inner,
            "title: Whoami\nid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\ndescription: Desc\n\
             author: Me\nlogsource:\n    category: process_creation\n    product: windows\n\
             detection:\n    selection:\n        Image|endswith: \\whoami.exe\n\
             \x20       ParentImage: cmd.exe\n    filter:\n        User: SYSTEM\n\
             \x20   condition: selection and not filter\nfalsepositives:\n    - admins\nlevel: high\n"
        );
        assert_eq!(inj.language, LanguageId::Sigma);
        assert_eq!(inj.platform, "harfanglab");
        assert_eq!(inj.field_path, BLOCK);
        assert_eq!(inj.style, ScalarStyle::Assembled);
    }

    /// Every byte of the document maps onto a byte of the file, the written parts onto the
    /// same byte, and the parts cover the text.
    #[test]
    fn written_bytes_are_the_files_bytes() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        assert_eq!(inj.host_map.len(), inj.inner.len());
        for part in &inj.parts {
            if part.synthetic {
                continue;
            }
            for at in part.start..part.end {
                let host = inj.host_map[at];
                assert_eq!(inj.inner.as_bytes()[at], source.as_bytes()[host], "{at}");
            }
        }
        let covered: usize = inj.parts.iter().map(|p| p.end - p.start).sum();
        assert_eq!(covered, inj.inner.len());
    }

    #[test]
    fn each_piece_maps_onto_its_block_field() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        assert_eq!(
            source_of(&source, &inj, "selection and not filter", 0),
            "selection and not filter"
        );
        // The identifier of two entries is the first's name; `filter` the condition names is the
        // one in the condition, and the key of the third entry.
        let first = source.find("name: selection").unwrap() + "name: ".len();
        let key = inj.inner.find("    selection:").unwrap() + 4;
        let span = remap_span(&inj, ByteSpan::new(key, key + 9));
        assert_eq!((span.start, span.end), (first, first + 9));
        assert_eq!(source_of(&source, &inj, "Image", 0), "Image");
        assert_eq!(source_of(&source, &inj, "endswith", 0), "endswith");
        assert_eq!(source_of(&source, &inj, "ParentImage", 0), "ParentImage");
        assert_eq!(source_of(&source, &inj, "windows", 0), "windows");
        assert_eq!(
            source_of(&source, &inj, "process_creation", 0),
            "process_creation"
        );
        assert_eq!(source_of(&source, &inj, "cmd.exe", 0), "cmd.exe");
        assert_eq!(source_of(&source, &inj, "admins", 0), "admins");
        // The quoted value's text, an escaped backslash being the one backslash.
        assert_eq!(source_of(&source, &inj, "whoami.exe", 0), "whoami.exe");
        // The rule's own fields, byte for byte.
        assert_eq!(source_of(&source, &inj, "Whoami", 0), "Whoami");
        assert_eq!(
            source_of(&source, &inj, "0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e", 0),
            "0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e"
        );
        // The level is deploy's word for `alert_severity`: on its value.
        assert_eq!(source_of(&source, &inj, "high", 0), "High");
    }

    /// The text deploy writes before a piece points at the piece's first byte.
    #[test]
    fn the_text_before_a_piece_points_at_the_pieces_first_byte() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        let title = inj.inner.find("title: ").unwrap();
        assert_eq!(inj.host_map[title], source.find("Whoami").unwrap());
        let pipe = inj.inner.find("|endswith").unwrap();
        assert_eq!(inj.host_map[pipe], source.find("endswith").unwrap());
    }

    /// #4720: the same block with its mappings in flow form is the same document, each value on
    /// the bytes that write it.
    #[test]
    fn a_block_in_flow_form_is_assembled_as_the_block_form() {
        let block = "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: a\n          field: F\n          value: x1\n      condition: a\n";
        let flow = "      logsource: {category: c, product: p}\n      selections: [{name: a, field: F, value: x1}]\n      condition: a\n";
        let source = rule(flow);
        let inj = assemble(&source).unwrap();
        assert_eq!(inj.inner, assemble(&rule(block)).unwrap().inner);
        assert_eq!(source_of(&source, &inj, "x1", 0), "x1");
    }

    /// A value under a comment that a tab indents is on its own byte.
    #[test]
    fn a_number_under_a_comment_a_tab_indents_is_on_its_byte() {
        let source = rule(&BASIC.replace(
            "          value: SYSTEM\n",
            "          value:\n            \t# five\n            5\n",
        ));
        let inj = assemble(&source).unwrap();
        let at = inj.inner.find("User: 5").unwrap() + "User: ".len();
        let five = source.find(" 5\n").unwrap() + 1;
        let span = remap_span(&inj, ByteSpan::new(at, at + 1));
        assert_eq!((span.start, span.end), (five, five + 1));
    }

    /// The block's span runs from its first written byte to its last: deploy's text and the
    /// rule's other fields around it are not the block's.
    #[test]
    fn the_host_span_is_the_written_text_of_the_block() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        let start = source.find("process_creation").unwrap();
        let end = source.find("admins").unwrap() + "admins".len();
        assert_eq!((inj.host_span.start, inj.host_span.end), (start, end));
    }

    fn path_at(inj: &InjectedQuery, needle: &str, nth: usize) -> Vec<String> {
        let at = inj.inner.match_indices(needle).nth(nth).unwrap().0;
        inj.part_at(at).unwrap().field_path.clone()
    }

    #[test]
    fn each_piece_is_attributed_to_its_field() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        let sigma = |tail: &[&str]| -> Vec<String> {
            BLOCK.iter().chain(tail).map(|s| (*s).to_owned()).collect()
        };
        assert_eq!(
            path_at(&inj, "Image", 0),
            sigma(&["selections", "0", "field"])
        );
        assert_eq!(
            path_at(&inj, "endswith", 0),
            sigma(&["selections", "0", "modifiers", "0"])
        );
        assert_eq!(
            path_at(&inj, "ParentImage", 0),
            sigma(&["selections", "1", "field"])
        );
        assert_eq!(
            path_at(&inj, "SYSTEM", 0),
            sigma(&["selections", "2", "value"])
        );
        assert_eq!(path_at(&inj, "selection and", 0), sigma(&["condition"]));
        assert_eq!(
            path_at(&inj, "windows", 0),
            sigma(&["logsource", "product"])
        );
        assert_eq!(path_at(&inj, "admins", 0), sigma(&["false_positives", "0"]));
        assert_eq!(path_at(&inj, "Whoami", 0), vec!["name".to_owned()]);
        // Text deploy writes belongs to the field it introduces.
        assert_eq!(path_at(&inj, "detection:", 0), sigma(&[]));
        assert_eq!(
            path_at(&inj, "level: high", 0),
            ["response", "alert_severity"]
        );
        // The rule's own text is not written: no token, no cursor.
        assert!(inj.is_synthetic(inj.inner.find("Whoami").unwrap()));
        assert!(!inj.is_synthetic(inj.inner.find("Image").unwrap()));
    }

    #[test]
    fn two_entries_of_one_name_merge_but_a_repeated_key_is_kept() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: s\n          field: Image\n          value: a\n        - name: s\n          field: Image\n          value: b\n        - name: s\n          field: Image\n          modifiers:\n            - endswith\n          value: c\n      condition: s\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "    s:\n        Image: a\n        Image: b\n        Image|endswith: c\n    condition: s\n"
            ),
            "{}",
            inj.inner
        );
        // The second `Image` is the second entry's field.
        let second = inj.inner.match_indices("Image").nth(1).unwrap().0;
        assert_eq!(
            inj.part_at(second).unwrap().field_path,
            [BLOCK.as_slice(), &["selections", "1", "field"]].concat()
        );
        let span = remap_span(&inj, ByteSpan::new(second, second + 5));
        let expect = source.match_indices("field: Image").nth(1).unwrap().0 + "field: ".len();
        assert_eq!((span.start, span.end), (expect, expect + 5));
    }

    #[test]
    fn values_are_written_by_their_type() {
        let block = "      logsource:\n        category: network_connection\n        product: windows\n      selections:\n        - name: a\n          field: DestinationPort\n          value: 4444\n        - name: a\n          field: Initiated\n          value: true\n        - name: a\n          field: Image\n          modifiers: [contains, all]\n          value:\n            - ' -enc'\n            - 'yes'\n            - '5'\n        - name: a\n          field: CommandLine\n          value: \"a\\tb\"\n      condition: a\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "    a:\n        DestinationPort: 4444\n        Initiated: true\n        Image|contains|all:\n            - \" -enc\"\n            - \"yes\"\n            - \"5\"\n        CommandLine: \"a\\tb\"\n    condition: a\n"
            ),
            "{}",
            inj.inner
        );
        // `\t` decoded from the file's escape is written as an escape: the one tab.
        assert_eq!(source_of(&source, &inj, "yes", 0), "yes");
        assert_eq!(
            path_at(&inj, "all", 0),
            [BLOCK.as_slice(), &["selections", "2", "modifiers", "1"]].concat()
        );
    }

    /// A number or a boolean the file spells differently from deploy's text (`1.50`, `0x10`,
    /// `True`) is the one token in the file: a range of any part of it, not just its first
    /// byte.
    #[test]
    fn a_respelled_scalar_maps_to_its_whole_token() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: a\n          field: Ratio\n          value: 1.50\n        - name: a\n          field: Mask\n          value: 0x10\n        - name: a\n          field: Flag\n          value: True\n        - name: a\n          field: Plain\n          value: 42\n      condition: a\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "        Ratio: 1.5\n        Mask: 16\n        Flag: true\n        Plain: 42\n"
            ),
            "{}",
            inj.inner
        );
        let span_of = |at: usize, len: usize| {
            let span = remap_span(&inj, ByteSpan::new(at, at + len));
            &source[span.start..span.end]
        };
        let at = inj.inner.find("1.5").unwrap();
        for (from, len) in [(0, 3), (0, 1), (1, 1), (2, 1), (1, 2), (0, 2)] {
            assert_eq!(span_of(at + from, len), "1.50", "{from}+{len}");
        }
        let at = inj.inner.find("16").unwrap();
        assert_eq!(span_of(at + 1, 1), "0x10");
        assert_eq!(span_of(at, 2), "0x10");
        let at = inj.inner.find("true").unwrap();
        assert_eq!(span_of(at + 3, 1), "True");
        assert_eq!(span_of(at, 4), "True");
        // A number written as the text is: byte for byte, not the whole token.
        let at = inj.inner.find("42").unwrap();
        assert_eq!(span_of(at + 1, 1), "2");
    }

    #[test]
    fn a_multi_line_condition_is_a_block_scalar() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: a\n          field: Image\n          value: x\n      condition: |\n        a\n        and not b\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner
                .contains("    condition: |\n        a\n        and not b\nlevel"),
            "{}",
            inj.inner
        );
        assert_eq!(source_of(&source, &inj, "and not b", 0), "and not b");
    }

    /// A list item with a line break is a literal block under its dash, as deploy writes it (an
    /// indentation indicator when it starts with a blank), and each of its bytes maps to the
    /// byte of the file it is.
    #[test]
    fn a_list_item_with_line_breaks_is_a_block_scalar_on_its_own_bytes() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: a\n          field: CommandLine\n          modifiers: [contains, all]\n          value:\n            - |-\n              line one\n              line two\n            - \" lead\\nnext\"\n            - \"last\\n\"\n      condition: a\n      false_positives:\n        - |\n          fp one\n          fp two\n        - \"\\nfp three\"\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "        CommandLine|contains|all:\n            - |-\n                line one\n                line two\n            - |4-\n                 lead\n                next\n            - |\n                last\n    condition: a\nfalsepositives:\n    - |\n        fp one\n        fp two\n    - |-\n\n        fp three\nlevel: high\n"
            ),
            "{}",
            inj.inner
        );
        for (needle, nth) in [
            ("line one", 0),
            ("line two", 0),
            ("lead", 0),
            ("next", 0),
            ("last", 0),
            ("fp one", 0),
            ("fp two", 0),
            ("fp three", 0),
        ] {
            assert_eq!(source_of(&source, &inj, needle, nth), needle, "{needle}");
        }
        // A range inside a block item, off its start, is the bytes of the file it stands on.
        let at = inj.inner.find("two\n            - |4-").unwrap();
        let span = remap_span(&inj, ByteSpan::new(at, at + 3));
        assert_eq!(&source[span.start..span.end], "two");
        // The bytes the items write themselves are the file's (but a line break an escape stands
        // for, which is a byte of the escape).
        for part in inj.parts.iter().filter(|p| !p.synthetic) {
            for at in part.start..part.end {
                if inj.inner.as_bytes()[at] == b'\n' && source.as_bytes()[inj.host_map[at]] != b'\n'
                {
                    continue;
                }
                assert_eq!(
                    inj.inner.as_bytes()[at],
                    source.as_bytes()[inj.host_map[at]],
                    "{at}"
                );
            }
        }
    }

    #[test]
    fn a_block_deploy_cannot_read_is_not_assembled() {
        let missing_field = "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: a\n          value: x\n      condition: a\n";
        assert!(assemble(&rule(missing_field)).is_none());
        let missing_name = "      logsource:\n        category: c\n        product: p\n      selections:\n        - field: F\n          value: x\n      condition: a\n";
        assert!(assemble(&rule(missing_name)).is_none());
        let no_logsource = "      selections:\n        - name: a\n          field: F\n          value: x\n      condition: a\n";
        assert!(assemble(&rule(no_logsource)).is_none());
        let map_value = "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: a\n          field: F\n          value:\n            k: v\n      condition: a\n";
        assert!(assemble(&rule(map_value)).is_none());
        // A log source with neither a category nor a service, or an empty service, is refused
        // by the model (harfanglab-1.0 1.14); a service alone is assembled after the product.
        // A `null` category or service (empty, `~`, `null`) is unset, as a key left out is.
        let tail = "      selections:\n        - name: a\n          field: F\n          value: x\n      condition: a\n";
        for logsource in [
            "      logsource:\n        product: p\n",
            "      logsource:\n        category:\n        product: p\n        service: ~\n",
            "      logsource:\n        category: null\n        product: p\n",
            "      logsource:\n        product: p\n        service: ''\n",
            "      logsource:\n        category: c\n        product: p\n        service: \"\"\n",
        ] {
            assert!(
                assemble(&rule(&format!("{logsource}{tail}"))).is_none(),
                "{logsource}"
            );
        }
        let service = assemble(&rule(&format!(
            "      logsource:\n        service: security\n        product: p\n{tail}"
        )))
        .unwrap();
        assert!(
            service
                .inner
                .contains("logsource:\n    product: p\n    service: security\ndetection:\n"),
            "{}",
            service.inner
        );
        for (logsource, written) in [
            (
                "      logsource:\n        category:\n        product: p\n        service: security\n",
                "logsource:\n    product: p\n    service: security\ndetection:\n",
            ),
            (
                "      logsource:\n        category: ~\n        product: p\n        service: security\n",
                "logsource:\n    product: p\n    service: security\ndetection:\n",
            ),
            (
                "      logsource:\n        category: c\n        product: p\n        service: null\n",
                "logsource:\n    category: c\n    product: p\ndetection:\n",
            ),
            (
                "      logsource:\n        category: c\n        product: p\n        service:\n",
                "logsource:\n    category: c\n    product: p\ndetection:\n",
            ),
        ] {
            let assembled = assemble(&rule(&format!("{logsource}{tail}"))).unwrap();
            assert!(
                assembled.inner.contains(written),
                "{logsource}: {}",
                assembled.inner
            );
        }
        assert!(
            assemble("name: x\nconfigurations:\n  harfanglab:\n    yara:\n      signature: a\n")
                .is_none()
        );
        assert!(assemble("a: [\n").is_none());
    }

    #[test]
    fn the_level_is_the_default_without_a_severity() {
        let source = rule(BASIC).replace("response:\n  alert_severity: High\n", "");
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.ends_with("level: informational\n"),
            "{}",
            inj.inner
        );
        let source = rule(BASIC).replace("High", "Weird");
        let inj = assemble(&source).unwrap();
        assert!(inj.inner.ends_with("level: medium\n"), "{}", inj.inner);
    }

    #[test]
    fn each_alert_severity_is_its_sigma_level() {
        for (severity, level) in [
            ("Informational", "informational"),
            ("Low", "low"),
            ("Medium", "medium"),
            ("High", "high"),
            ("Critical", "critical"),
        ] {
            let source = rule(BASIC).replace("High", severity);
            let inj = assemble(&source).unwrap();
            assert!(
                inj.inner.ends_with(&format!(
                    "\nfalsepositives:\n    - admins\nlevel: {level}\n"
                )),
                "{severity}: {}",
                inj.inner
            );
        }
    }

    /// A name's entries are one map only when none has a `group`: with one group they are a list
    /// of one map, and with an entry outside every group, a list of that entry's map and the
    /// group's.
    #[test]
    fn a_grouped_name_is_a_list_of_one_map_per_group() {
        let detection = |first: &str| {
            let source = rule(&format!(
                "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: s\n{first}          field: F\n          value: v\n        - name: s\n          group: g\n          field: G\n          value: w\n      condition: s\n"
            ));
            let inner = assemble(&source).unwrap().inner;
            let from = inner.find("detection:\n").unwrap();
            let to = inner.find("level:").unwrap();
            inner[from..to].to_owned()
        };
        assert_eq!(
            detection("          group: g\n"),
            "detection:\n    s:\n        - F: v\n          G: w\n    condition: s\n"
        );
        assert_eq!(
            detection(""),
            "detection:\n    s:\n        - F: v\n        - G: w\n    condition: s\n"
        );
    }

    /// #4286's review: a datetime `created` or `modified` is sent as its day, which maps onto the
    /// first ten bytes of the file's value; an empty or missing date is no key.
    #[test]
    fn a_date_is_its_day_and_an_empty_or_missing_date_is_none() {
        let with =
            |dates: &str| rule(BASIC).replace("  author: Me\n", &format!("  author: Me\n{dates}"));
        let source = with("  created: 2026-01-01T10:00:00Z\n  modified: 2026-02-03 04:05:06\n");
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner
                .contains("\ndate: \"2026-01-01\"\nmodified: \"2026-02-03\"\n"),
            "{}",
            inj.inner
        );
        assert_eq!(source_of(&source, &inj, "2026-01-01", 0), "2026-01-01");
        assert_eq!(source_of(&source, &inj, "2026-02-03", 0), "2026-02-03");
        assert!(!inj.inner.contains("10:00"), "{}", inj.inner);
        // A date is kept whole.
        let source = with("  created: 2026-01-01\n");
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains("\ndate: \"2026-01-01\"\n"),
            "{}",
            inj.inner
        );
        assert!(!inj.inner.contains("modified:"), "{}", inj.inner);
        // Empty, or missing: neither key.
        for dates in ["  created: ''\n  modified: \"\"\n", ""] {
            let inj = assemble(&with(dates)).unwrap();
            for key in ["\ndate:", "\nmodified:"] {
                assert!(!inj.inner.contains(key), "{dates:?}: {}", inj.inner);
            }
        }
    }

    /// #4346, #4720: a reference the file writes in a flow mapping or through an alias is
    /// deploy's text, on the bytes that write it, as one in block form is.
    #[test]
    fn a_reference_in_any_yaml_form_is_deploys_text_where_it_is_written() {
        let with = |references: &str| {
            rule(BASIC).replace("response:\n", &format!("{references}response:\n"))
        };
        let flow = with("references:\n  public: {1: https://a.example/x}\n");
        let inj = assemble(&flow).unwrap();
        assert!(
            inj.inner
                .contains("\nreferences:\n    - https://a.example/x\n"),
            "{}",
            inj.inner
        );
        assert_eq!(
            source_of(&flow, &inj, "https://a.example/x", 0),
            "https://a.example/x"
        );
        // Through an alias: the anchor's value.
        let alias = with("x: &u https://a.example/y\nreferences:\n  public:\n    1: *u\n");
        let inj = assemble(&alias).unwrap();
        assert!(
            inj.inner
                .contains("\nreferences:\n    - https://a.example/y\n"),
            "{}",
            inj.inner
        );
        assert_eq!(
            source_of(&alias, &inj, "https://a.example/y", 0),
            "https://a.example/y"
        );
        // A block scalar: byte for byte.
        let block = with("references:\n  public:\n    1: https://a.example/z\n");
        let inj = assemble(&block).unwrap();
        assert_eq!(
            source_of(&block, &inj, "https://a.example/z", 0),
            "https://a.example/z"
        );
        // A value that is no string is not sent; nor is a `public` that is no mapping. Deploy's
        // `public_references` would write `7` as text, but the schema refuses a reference that is
        // no string (`string_type`, opentide-schema's
        // `a_public_reference_that_is_no_string_is_refused`), so such a rule never deploys.
        for references in [
            "references:\n  public:\n    1: 7\n",
            "references:\n  public: [https://a.example/x]\n",
        ] {
            let inj = assemble(&with(references)).unwrap();
            assert!(!inj.inner.contains("references:"), "{}", inj.inner);
        }
        // A metadata date in a flow mapping is its day, on the bytes that write it.
        let source = rule(BASIC).replace(
            "metadata:\n  uuid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\n  author: Me\n",
            "metadata: {uuid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e, author: Me, created: 2026-01-01T10:00:00Z}\n",
        );
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner
                .starts_with("title: Whoami\nid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\n"),
            "{}",
            inj.inner
        );
        assert!(
            inj.inner.contains("\nauthor: Me\ndate: \"2026-01-01\"\n"),
            "{}",
            inj.inner
        );
        assert_eq!(source_of(&source, &inj, "2026-01-01", 0), "2026-01-01");
    }

    #[test]
    fn tokens_stay_on_the_blocks_text() {
        let source = rule(&BASIC.replace("'\\whoami.exe'", "'*\\cmd.exe'"));
        let inj = assemble(&source).unwrap();
        // A star starts no plain scalar: the value is quoted, its backslash escaped.
        let quoted = "\"*\\\\cmd.exe\"";
        let at = inj.inner.find(quoted).unwrap();
        let token = |start: usize, end: usize| HighlightToken {
            span: ByteSpan::new(start, end),
            range: opentide_core::Range::point(0, 0),
            capture: "string".into(),
            token_type: 0,
        };
        let detection = inj.inner.find("detection").unwrap();
        let kept = tokens_on_assembled(
            &inj,
            vec![
                // The quoted string: from its first written byte, to its last.
                token(at, at + quoted.len()),
                // Deploy's own text, and the rule's own fields: dropped.
                token(0, 5),
                token(detection, detection + 9),
            ],
        );
        assert_eq!(kept.len(), 1);
        assert_eq!(
            &inj.inner[kept[0].span.start..kept[0].span.end],
            "*\\\\cmd.exe"
        );
        let span = remap_span(&inj, kept[0].span);
        assert_eq!(&source[span.start..span.end], "*\\cmd.exe");
    }

    /// The analysis of the block's query keeps the token of a value deploy quotes, on the
    /// value's own text: its first byte is the quote deploy writes, so the token as the engine
    /// gives it starts in no text of the block and would be dropped.
    #[test]
    fn the_analysis_keeps_a_quoted_values_token_on_the_blocks_text() {
        let source = rule(&BASIC.replace("'\\whoami.exe'", "'a: b'"));
        let queries = crate::tide::analyze_queries(&source, &[]);
        let texts: Vec<&str> = queries
            .iter()
            .flat_map(|query| &query.tokens)
            .map(|t| &source[t.span.start..t.span.end])
            .collect();
        assert_eq!(
            texts,
            [
                "process_creation",
                "windows",
                "selection",
                "Image",
                "endswith",
                "a: b",
                "ParentImage",
                "cmd.exe",
                "filter",
                "User",
                "SYSTEM",
                "selection",
                "and",
                "not",
                "filter",
                "admins"
            ]
        );
    }

    /// A fix on an assembled rule goes only over the very text it corrects: not over a value
    /// written with an escape, and not over the key a value without a place stands on (#4720).
    #[test]
    fn a_fix_is_offered_only_over_the_text_it_corrects() {
        use crate::tide::written_as_read;
        let source = rule(BASIC);
        let mut inj = crate::tide::extract_injections(&source).remove(0);
        let from = inj.inner.find("endswith").unwrap();
        let at = source.find("endswith").unwrap();
        let end = "endswith".len();
        let host = ByteSpan::new(at, at + end);
        assert!(written_as_read(&source, &inj, (from, from + end), host));
        // An insertion: before the first character, and after the last.
        assert!(written_as_read(
            &source,
            &inj,
            (from, from),
            ByteSpan::new(at, at)
        ));
        let last = (from + end, from + end);
        assert!(written_as_read(
            &source,
            &inj,
            last,
            ByteSpan::new(at + end, at + end)
        ));
        // Every byte on the block's key.
        let key = source.find("harfanglab").unwrap();
        inj.host_map = vec![key; inj.host_map.len()].into();
        let edit = remap_span(&inj, ByteSpan::new(from, from + end));
        assert!(!written_as_read(&source, &inj, (from, from + end), edit));
        assert!(!written_as_read(
            &source,
            &inj,
            (from, from),
            ByteSpan::new(key, key)
        ));
    }
}
