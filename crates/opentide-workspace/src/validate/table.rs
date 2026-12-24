//! An object revision's JSON Schema as the vocabulary walk reads it: each
//! model's checked fields in one flat table, built once per process.
//!
//! The walk looks at every object of a workspace, and the schema says the same
//! thing for each: which fields name a vocabulary (`tide.vocab`), which take
//! values the configuration declares (`tide.config.*`), and which fields lead
//! to one. Read as JSON, every object asked for each keyword of each field by
//! name and followed each `$ref` again (#4806). [`Table::of`] asks once and
//! keeps the answers; a field that leads to no check is not in the table.
//!
//! Verus: out of scope (rule 3): a finite set of bundled schemas, each held to its JSON field by
//! field by `tests`.

use std::collections::HashMap;

use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::{Selector, VocabRef};
use serde_json::Value as Json;

/// A field whose values a vocabulary holds (`tide.vocab`).
#[derive(Debug, Clone)]
pub(super) struct VocabField {
    /// The vocabulary, as the schema names it.
    pub(super) vocab: String,
    /// What the field asks of it.
    pub(super) selector: Selector,
}

impl VocabField {
    /// What `schema`, of the field `name`, says of its vocabulary: `true` is
    /// the vocabulary of the field's own name, a list names it first. `None`
    /// for a schema that names none.
    pub(super) fn of(schema: &Json, name: &str) -> Option<Self> {
        let vocab = match schema.get("tide.vocab")? {
            Json::Bool(true) => name,
            Json::String(vocab) => vocab,
            Json::Array(list) => list.first()?.as_str()?,
            _ => return None,
        };
        let reference = vocab.parse::<VocabRef>().ok()?;
        let stages: Vec<&str> = match schema.get("tide.vocab.stages") {
            Some(Json::String(stage)) => vec![stage],
            Some(Json::Array(list)) => list.iter().filter_map(Json::as_str).collect(),
            _ => Vec::new(),
        };
        let scoped = schema
            .get("tide.vocab.scoped")
            .is_some_and(|scoped| scoped.as_bool().unwrap_or(!scoped.is_null()));
        Some(Self {
            vocab: vocab.to_owned(),
            selector: Selector::new(reference).scoped(scoped).stages(stages),
        })
    }
}

/// The names a workspace's configuration declares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Setting {
    /// `[[responders]]` (`tide.config.responders`).
    Responders,
    /// `[[statuses]]` (`tide.config.statuses`).
    Statuses,
}

impl Setting {
    /// The setting's block in the deployment configuration.
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Responders => "responders",
            Self::Statuses => "statuses",
        }
    }

    /// The setting `schema` names: a keyword set to neither `false` nor null.
    pub(super) fn of(schema: &Json) -> Option<Self> {
        [
            ("tide.config.responders", Self::Responders),
            ("tide.config.statuses", Self::Statuses),
        ]
        .into_iter()
        .find(|(keyword, _)| {
            schema
                .get(*keyword)
                .is_some_and(|flag| flag != &Json::Bool(false) && !flag.is_null())
        })
        .map(|(_, setting)| setting)
    }
}

/// A field that takes the values a configuration declares.
#[derive(Debug, Clone)]
pub(super) struct ConfigField {
    /// Whose names it takes.
    pub(super) setting: Setting,
    /// The values the schema lists itself, over the configuration's.
    pub(super) listed: Option<Vec<String>>,
}

impl ConfigField {
    /// What `schema` says of its configured values; `None` when it takes none.
    pub(super) fn of(schema: &Json) -> Option<Self> {
        let setting = Setting::of(schema)?;
        let listed = [Some(schema), schema.get("items")]
            .into_iter()
            .flatten()
            .find_map(|candidate| {
                let list = candidate.get("enum")?.as_array()?;
                (!list.is_empty()).then(|| {
                    list.iter()
                        .map(|item| {
                            item.as_str()
                                .map_or_else(|| item.to_string(), str::to_owned)
                        })
                        .collect()
                })
            });
        Some(Self { setting, listed })
    }
}

/// Where a model's fields are in its [`Table`].
type ModelId = usize;

/// One form a field's value may take (an `anyOf` or `oneOf` member).
#[derive(Debug, Default)]
struct Form {
    /// The model of a value that is a mapping.
    model: Option<ModelId>,
    /// The models of each item, a mapping, of a value that is a list.
    items: Vec<ModelId>,
    /// The vocabulary of each item of a value that is a list.
    item_vocab: Option<VocabField>,
}

/// A field that is checked, or that leads to one that is.
#[derive(Debug)]
struct Field {
    name: String,
    vocab: Option<VocabField>,
    config: Option<ConfigField>,
    forms: Vec<Form>,
}

/// A revision's checked fields, model by model.
#[derive(Debug)]
pub(super) struct Table {
    models: Vec<Vec<Field>>,
}

/// What [`Table::walk`] hands each value a field's check reads.
pub(super) trait Checks {
    /// `value`, at `path`, of a field whose vocabulary is `field`.
    fn vocab(&mut self, value: Node<'_>, field: &VocabField, path: &[String]);
    /// `value`, at `path`, of a field that takes the configured values `field`.
    fn config(&mut self, value: Node<'_>, field: &ConfigField, path: &[String]);
}

impl Table {
    /// The table of `schema`, the JSON Schema of an object.
    pub(super) fn of(schema: &Json) -> Self {
        let mut builder = Builder {
            root: schema,
            ids: HashMap::new(),
            models: Vec::new(),
        };
        // The object's own schema may be its properties, written bare.
        builder.model(schema.get("properties").unwrap_or(schema));
        let mut table = Self {
            models: builder.models,
        };
        table.drop_unchecked();
        table
    }

    /// Drops every field that is not checked and leads to no field that is.
    fn drop_unchecked(&mut self) {
        // A model may lead to itself: what leads to a check is found from the
        // checks up, until a pass over the models finds no more.
        let mut leads = vec![false; self.models.len()];
        loop {
            let found: Vec<bool> = self
                .models
                .iter()
                .map(|fields| fields.iter().any(|field| field.leads(&leads)))
                .collect();
            if found == leads {
                break;
            }
            leads = found;
        }
        for fields in &mut self.models {
            fields.retain(|field| field.leads(&leads));
            for form in fields.iter_mut().flat_map(|field| &mut field.forms) {
                form.model = form.model.filter(|id| leads[*id]);
                form.items.retain(|id| leads[*id]);
            }
        }
    }

    /// Hands `checks` every checked value `object` writes, in the schema's
    /// order.
    pub(super) fn walk(&self, object: Node<'_>, checks: &mut impl Checks) {
        // The object's own model is the first one made.
        self.walk_model(object, 0, &mut Vec::new(), checks);
    }

    fn walk_model(
        &self,
        object: Node<'_>,
        model: ModelId,
        path: &mut Vec<String>,
        checks: &mut impl Checks,
    ) {
        for field in &self.models[model] {
            // A field the object does not write holds nothing to look up, nor
            // does anything below it.
            let Some(value) = object.get(&field.name) else {
                continue;
            };
            path.push(field.name.clone());
            if let Some(vocab) = &field.vocab {
                checks.vocab(value, vocab, path);
            }
            if let Some(config) = &field.config {
                checks.config(value, config, path);
            }
            for form in &field.forms {
                self.walk_form(value, form, path, checks);
            }
            path.pop();
        }
    }

    fn walk_form(
        &self,
        value: Node<'_>,
        form: &Form,
        path: &mut Vec<String>,
        checks: &mut impl Checks,
    ) {
        match value.value() {
            Value::Map(_) => {
                if let Some(model) = form.model {
                    self.walk_model(value, model, path, checks);
                }
            }
            Value::Seq(list) => {
                // An item is one model, or one of several (`objective::1.1`'s
                // definition or binding): a field its alternative does not
                // have is absent, and finds nothing.
                for model in &form.items {
                    for (index, item) in list.iter().enumerate() {
                        if matches!(item.value(), Value::Map(_)) {
                            path.push(index.to_string());
                            self.walk_model(item, *model, path, checks);
                            path.pop();
                        }
                    }
                }
                if let Some(vocab) = &form.item_vocab {
                    for (index, item) in list.iter().enumerate() {
                        path.push(index.to_string());
                        checks.vocab(item, vocab, path);
                        path.pop();
                    }
                }
            }
            _ => {}
        }
    }
}

impl Field {
    /// Whether the field is checked, or leads to a model that `leads` says
    /// does.
    fn leads(&self, leads: &[bool]) -> bool {
        self.vocab.is_some()
            || self.config.is_some()
            || self.forms.iter().any(|form| {
                form.item_vocab.is_some()
                    || form.model.iter().chain(&form.items).any(|id| leads[*id])
            })
    }
}

/// Reads a schema into a [`Table`].
struct Builder<'s> {
    root: &'s Json,
    /// The model made of each `properties` read so far, by its address in the
    /// schema: a model several fields name is read once, and one that names
    /// itself ends.
    ids: HashMap<*const Json, ModelId>,
    models: Vec<Vec<Field>>,
}

impl<'s> Builder<'s> {
    /// The model whose fields are `properties`.
    fn model(&mut self, properties: &'s Json) -> ModelId {
        if let Some(id) = self.ids.get(&std::ptr::from_ref(properties)) {
            return *id;
        }
        let id = self.models.len();
        self.ids.insert(std::ptr::from_ref(properties), id);
        self.models.push(Vec::new());
        let fields = properties
            .as_object()
            .into_iter()
            .flatten()
            .filter(|(_, field)| field.is_object())
            .map(|(name, field)| self.field(name, field))
            .collect();
        self.models[id] = fields;
        id
    }

    fn field(&mut self, name: &str, field: &'s Json) -> Field {
        let resolved = deref(field, self.root);
        Field {
            name: name.to_owned(),
            vocab: own_vocab(field, resolved, name),
            config: ConfigField::of(field).or_else(|| ConfigField::of(resolved)),
            forms: branches(field, self.root)
                .into_iter()
                .map(|branch| self.form(name, branch))
                .collect(),
        }
    }

    fn form(&mut self, name: &str, branch: &'s Json) -> Form {
        let model = branch
            .get("properties")
            .map(|properties| self.model(properties));
        let Some(items) = branch.get("items").filter(|items| items.is_object()) else {
            return Form {
                model,
                ..Form::default()
            };
        };
        Form {
            model,
            items: branches(items, self.root)
                .into_iter()
                .filter_map(|item| item.get("properties").filter(|p| p.is_object()))
                .map(|properties| self.model(properties))
                .collect(),
            item_vocab: own_vocab(items, deref(items, self.root), name),
        }
    }
}

/// The vocabulary of `schema`, over that of `resolved`, its definition: one
/// that has the keyword answers, whatever it says.
fn own_vocab(schema: &Json, resolved: &Json, name: &str) -> Option<VocabField> {
    let named = if schema.get("tide.vocab").is_some() {
        schema
    } else {
        resolved
    };
    VocabField::of(named, name)
}

/// A schema node with its local `$ref` followed.
fn deref<'s>(node: &'s Json, root: &'s Json) -> &'s Json {
    node.get("$ref")
        .and_then(Json::as_str)
        .and_then(|reference| reference.rsplit('/').next())
        .and_then(|name| root.get("$defs").and_then(|defs| defs.get(name)))
        .filter(|target| target.is_object())
        .unwrap_or(node)
}

/// `$ref`, `anyOf` and `oneOf` expanded.
fn branches<'s>(node: &'s Json, root: &'s Json) -> Vec<&'s Json> {
    let resolved = deref(node, root);
    let alternatives = resolved
        .get("anyOf")
        .or_else(|| resolved.get("oneOf"))
        .and_then(Json::as_array);
    if let Some(alternatives) = alternatives {
        let found: Vec<&Json> = alternatives
            .iter()
            .filter(|alt| alt.is_object())
            .map(|alt| deref(alt, root))
            .collect();
        if !found.is_empty() {
            return found;
        }
    }
    vec![resolved]
}

#[cfg(test)]
mod tests;
