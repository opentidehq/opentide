//! The one YARA rule HarfangLab's decomposed form deploys (harfanglab-1.0 1.14): the `import`
//! lines, `rule <name> {`, the meta deploy generates from the rule, and each body, trimmed once
//! at its start and end, with every one of its lines indented by eight spaces (an inner line
//! keeps its own leading blanks).
//!
//! Every text of the meta is escaped as a YARA string (#4721): a line break or a quote in one is
//! a rule that does not parse.
//!
//! Verus: out of scope (rule 1): an exact spec of the rule's text would restate the writer; held byte for byte by tests

use super::{
    At, FieldText, Form, Origin, Sink, as_text, child, confidence, is_null, node_at, path,
    public_references, score, severity, str_at, uuid, value_at,
};
use crate::objects::platform::harfanglab::yara::{file_context, os_names, yara_name};
use crate::tree::{Node, Value};
use opentide_core::yara::escape_string;

/// The block, from the rule's root.
const BLOCK: [&str; 3] = ["configurations", "harfanglab", "yara"];

/// The indentation of a meta line and of a body's line.
const INDENT: &str = "        ";

/// One value written into a meta line.
struct Part {
    field: Vec<String>,
    text: String,
    form: Form,
}

/// Writes the rule's decomposed YARA rule, without a final line break, into `sink`. `root` is
/// the rule; its block's `signature` is not read.
pub fn write(root: Node<'_>, sink: &mut dyn Sink) {
    let mut rule = Writer { root, sink };
    rule.imports();
    rule.header();
    rule.identity();
    rule.lists();
    rule.scoring();
    rule.bodies();
}

/// The node of `meta.<name>`.
fn meta_path(name: &str) -> Vec<String> {
    child(
        &path(&["configurations", "harfanglab", "yara", "meta"]),
        name,
    )
}

struct Writer<'a, 's> {
    root: Node<'a>,
    sink: &'s mut dyn Sink,
}

impl Writer<'_, '_> {
    /// Text deploy writes, about `field`.
    fn generated(&mut self, text: &str, field: &[String]) {
        self.about(text, field, field);
    }

    /// Text deploy writes, about `field`, which points at `at`.
    fn about(&mut self, text: &str, field: &[String], at: &[String]) {
        if !text.is_empty() {
            self.sink.run(
                text,
                Origin::Generated {
                    field,
                    at: At::Field(at),
                },
            );
        }
    }

    /// `value.text[from..to]`, as it is.
    fn copied(&mut self, value: FieldText<'_>, from: usize, to: usize) {
        if let Some(run) = value.text.get(from..to).filter(|run| !run.is_empty()) {
            self.sink.run(run, Origin::Copied { value, from });
        }
    }

    /// `part`, escaped: each character the escape changes is a run of its own.
    fn escaped(&mut self, part: &Part) {
        let value = FieldText {
            field: &part.field,
            text: &part.text,
            form: part.form,
        };
        let mut from = 0;
        for (at, c) in part.text.char_indices() {
            let mut buffer = [0; 4];
            let character: &str = c.encode_utf8(&mut buffer);
            let escape = escape_string(character);
            if escape == character {
                continue;
            }
            self.copied(value, from, at);
            // A dropped `\r` is no text at all.
            if !escape.is_empty() {
                self.sink.run(&escape, Origin::Escape { value, at });
            }
            from = at + c.len_utf8();
        }
        self.copied(value, from, part.text.len());
    }

    /// `key = "a<separator>b"`, about `field`.
    fn line(&mut self, key: &str, field: &[String], parts: &[Part], separator: &str) {
        self.generated(&format!("{INDENT}{key} = \""), field);
        for (index, part) in parts.iter().enumerate() {
            if index > 0 {
                self.generated(separator, field);
            }
            self.escaped(part);
        }
        self.generated("\"\n", field);
    }

    /// `key = "text"`, where `text` is what deploy writes for `field`.
    fn text_line(&mut self, key: &str, field: Vec<String>, (text, form): (String, Form)) {
        let part = Part { field, text, form };
        self.line(key, &part.field, std::slice::from_ref(&part), "");
    }

    /// The string at `p` as a meta line, empty when it is no string.
    fn string_line(&mut self, key: &str, p: &[&str]) {
        let text = str_at(self.root, p).to_owned();
        self.text_line(key, path(p), (text, Form::Own));
    }

    /// The items of the list at `p`, each as deploy writes its text; `null` items left out.
    fn items(&self, p: &[String]) -> Vec<Part> {
        let steps: Vec<&str> = p.iter().map(String::as_str).collect();
        let Some(Value::Seq(items)) = value_at(self.root, &steps).map(Node::value) else {
            return Vec::new();
        };
        items
            .iter()
            .enumerate()
            .filter(|(_, item)| !is_null(*item))
            .map(|(index, item)| {
                let (text, form) = as_text(item);
                Part {
                    field: child(p, index.to_string()),
                    text,
                    form,
                }
            })
            .collect()
    }

    /// The list at `p` as one line, or the one value written in its place; nothing when both
    /// are empty.
    fn list_line(&mut self, key: &str, p: &[String], separator: &str) {
        let mut parts = self.items(p);
        if parts.is_empty() {
            let steps: Vec<&str> = p.iter().map(String::as_str).collect();
            parts.extend(
                value_at(self.root, &steps)
                    .filter(|node| !matches!(node.value(), Value::Seq(_) | Value::Map(_)))
                    .map(as_text)
                    .filter(|(text, _)| !text.is_empty())
                    .map(|(text, form)| Part {
                        field: p.to_vec(),
                        text,
                        form,
                    }),
            );
        }
        if !parts.is_empty() {
            self.line(key, p, &parts, separator);
        }
    }

    /// The `import` lines.
    fn imports(&mut self) {
        let block = path(&BLOCK);
        let imports = self.items(&child(&block, "imports"));
        if imports.is_empty() {
            return;
        }
        // The generated `import "…"` is the item's: a finding the engine reports in it (an
        // empty module name) lands on the item.
        for part in &imports {
            self.generated("import \"", &part.field);
            self.escaped(part);
            self.generated("\"\n", &part.field);
        }
        self.generated("\n", &block);
    }

    /// `rule <name> {` and the `meta:` line.
    fn header(&mut self) {
        let name = yara_name(str_at(self.root, &["name"]), &uuid(self.root).0);
        self.generated(&format!("rule {name} {{\n"), &path(&["name"]));
        let meta = path(&["configurations", "harfanglab", "yara", "meta"]);
        self.generated("    meta:\n", &meta);
    }

    /// `id`, `title`, `description`, `author` and the dates.
    fn identity(&mut self) {
        let id = uuid(self.root);
        self.text_line("id", path(&["metadata", "uuid"]), id);
        self.string_line("title", &["name"]);
        self.string_line("description", &["description"]);
        let organisation: &[&str] = &["metadata", "organisation", "name"];
        let author: &[&str] = &["metadata", "author"];
        let by = [author, organisation]
            .into_iter()
            .find(|p| !str_at(self.root, p).is_empty())
            .unwrap_or(author);
        self.string_line("author", by);
        for (key, field) in [("date", "created"), ("modified", "modified")] {
            let p = ["metadata", field];
            if let Some(node) = value_at(self.root, &p) {
                let (text, form) = as_text(node);
                if is_filled(node) {
                    self.text_line(key, path(&p), (text, form));
                }
            }
        }
    }

    /// `references`, `tags`, `context`, `os`, `arch` and `classification`.
    fn lists(&mut self) {
        // One reference a line of the value: each break is written `\n`.
        let references: Vec<Part> = public_references(self.root)
            .into_iter()
            .map(|(field, text, form)| Part { field, text, form })
            .collect();
        if !references.is_empty() {
            self.line(
                "references",
                &path(&["references", "public"]),
                &references,
                "\\n",
            );
        }
        let tags = path(&["configurations", "harfanglab", "tags"]);
        let items = self.items(&tags);
        if !items.is_empty() {
            self.line("tags", &tags, &items, ";");
        }
        let os = node_at(
            self.root,
            &["configurations", "harfanglab", "yara", "meta", "os"],
        );
        let os_names = os_names(os);
        let context = meta_path("context");
        let mut contexts = self.items(&context);
        if !contexts.is_empty() {
            // `file` is each system's file context, in order: joined, the text is
            // `decomposed_context`'s, which the model's check reads.
            let file = file_context(&os_names);
            for part in &mut contexts {
                if part.text == "file" && file != "file" {
                    part.text.clone_from(&file);
                    part.form = Form::Respelled;
                }
            }
            self.line("context", &context, &contexts, ",");
        }
        // `os` is always written: one system, or a list of them (#4222), each value naming the
        // systems it joins with commas (#4600).
        let os_field = meta_path("os");
        let mut systems = self.items(&os_field);
        if systems.is_empty() {
            let one = os.and_then(Node::as_str).unwrap_or_default();
            systems.push(Part {
                field: os_field.clone(),
                text: one.to_owned(),
                form: Form::Own,
            });
        }
        self.line("os", &os_field, &systems, ",");
        self.list_line("arch", &meta_path("arch"), ",");
        let classification = meta_path("classification");
        let text = str_at(
            self.root,
            &[
                "configurations",
                "harfanglab",
                "yara",
                "meta",
                "classification",
            ],
        );
        if !text.is_empty() {
            self.text_line(
                "classification",
                classification,
                (text.to_owned(), Form::Own),
            );
        }
    }

    /// `score` and `confidence`.
    fn scoring(&mut self) {
        // A number is written as it is (#4222), a severity word by the table, and without
        // either the rule's severity decides.
        let given = value_at(
            self.root,
            &["configurations", "harfanglab", "yara", "meta", "score"],
        )
        .and_then(|node| match node.value() {
            Value::Int(number) => Some(number),
            _ => node.as_str().and_then(score),
        });
        let value = given.or_else(|| score(severity(self.root))).unwrap_or(50);
        self.generated(&format!("{INDENT}score = {value}\n"), &meta_path("score"));
        // The model reads an unset `confidence` as `Moderate`.
        let given = str_at(self.root, &["configurations", "harfanglab", "confidence"]);
        let field = path(&["configurations", "harfanglab", "confidence"]);
        self.generated(
            &format!("{INDENT}confidence = \"{}\"\n", confidence(given)),
            &field,
        );
    }

    /// The text of a body: what the block writes at `field`, or nothing.
    fn body(&self, name: &str) -> Option<Part> {
        let p = ["configurations", "harfanglab", "yara", name];
        let node = value_at(self.root, &p)?;
        let (text, form) = as_text(node);
        Some(Part {
            field: path(&p),
            text,
            form,
        })
    }

    /// The lines of `body` stripped, each indented.
    fn indented(&mut self, body: &Part) {
        let value = FieldText {
            field: &body.field,
            text: &body.text,
            form: body.form,
        };
        let stripped = body.text.trim();
        let mut from = body.text.len() - body.text.trim_start().len();
        // Split at `\n` alone: a CRLF line keeps its `\r`.
        for line in stripped.split('\n') {
            self.generated(INDENT, &body.field);
            self.copied(value, from, from + line.len());
            self.generated("\n", &body.field);
            from += line.len() + 1;
        }
    }

    /// The `strings:` section when the block has `strings`, the `condition:` section, then the
    /// closing brace.
    fn bodies(&mut self) {
        let condition = self.body("condition").unwrap_or_else(|| Part {
            field: path(&["configurations", "harfanglab", "yara", "condition"]),
            text: String::new(),
            form: Form::Own,
        });
        // Without `strings` the rule has no `strings:` section (#4222).
        if let Some(strings) = self.body("strings") {
            self.generated("    strings:\n", &strings.field);
            self.indented(&strings);
            // `condition:` closes the strings: an unclosed hex string is found there.
            self.generated("    condition:\n", &strings.field);
        } else {
            self.generated("    condition:\n", &condition.field);
        }
        self.indented(&condition);
        // The closing brace ends the condition: a condition cut short is found here.
        self.generated("}", &condition.field);
    }
}

/// Whether a date is one deploy writes: not an empty string, list or mapping.
fn is_filled(node: Node<'_>) -> bool {
    opentide_core::json::Json::from_node(node).is_filled()
}
