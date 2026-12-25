//! Verus: out of scope (rule 4): reads JSON into the proved check's tree and writes the
//! proved compiler's tree as JSON, one value to one value, and words the findings.

use opentide_core::json::Json;
use opentide_core::suggest::closest;

use crate::catalog::{self, Loaded};
use crate::exclusion::Out;
use crate::filter::{self, Code, Item, Shape, Value};
use crate::scope;

/// The depth a filter is read to. A deeper value is read as `null`, which no shape takes,
/// so it is refused and the check's recursion is bounded.
const MAX_DEPTH: usize = 128;

/// A whole number past `i64::MAX`: a number, not a Go `int`, read as Go's `float64`.
#[expect(
    clippy::cast_precision_loss,
    reason = "the nearest float is the value Go reads"
)]
fn past_i64(n: u64) -> Value {
    Value::Float((n as f64).to_bits())
}

/// A finding with its place in the filter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Problem {
    /// The code.
    pub code: Code,
    /// The path below `filters` (`.actor.MFA`, `.or.1`); empty for `filters` itself.
    pub path: String,
    /// For an unknown key or operator, the nearest name known at that place.
    pub nearest: Option<String>,
}

/// Where a node is: its parent and its name there, and the group a member is looked up in.
struct Place {
    parent: usize,
    name: String,
    group: Option<usize>,
}

struct Reader<'a> {
    loaded: &'a Loaded,
    tree: Vec<Value>,
    places: Vec<Place>,
}

impl Reader<'_> {
    /// Reads `json` as a node and returns its index; a child's index is greater than its
    /// parent's. `group` is the group an object here is looked up in, for the suggestions.
    fn read(&mut self, json: &Json, place: Place, depth: usize) -> usize {
        let at = self.tree.len();
        let group = place.group;
        self.tree.push(Value::Null);
        self.places.push(place);
        let value = match json {
            _ if depth > MAX_DEPTH => Value::Null,
            Json::Null => Value::Null,
            Json::Bool(b) => Value::Bool(*b),
            Json::Int(n) => Value::Int(*n),
            // `UInt` holds what is above `i64::MAX`; anything it holds below is an `Int`.
            Json::UInt(n) => i64::try_from(*n).map_or_else(|_| past_i64(*n), Value::Int),
            Json::Float(f) if f.is_finite() => Value::Float(f.to_bits()),
            Json::Float(_) => Value::Null,
            Json::Str(s) => Value::String(s.clone().into_bytes()),
            Json::Array(items) => Value::List(
                items
                    .iter()
                    .enumerate()
                    .map(|(i, item)| {
                        let place = Place {
                            parent: at,
                            name: i.to_string(),
                            group,
                        };
                        self.read(item, place, depth + 1)
                    })
                    .collect(),
            ),
            Json::Object(members) => Value::Object(
                members
                    .iter()
                    .map(|(name, member)| {
                        let place = Place {
                            parent: at,
                            name: name.clone(),
                            group: group.and_then(|g| self.group_of(g, name)),
                        };
                        (
                            name.clone().into_bytes(),
                            self.read(member, place, depth + 1),
                        )
                    })
                    .collect(),
            ),
        };
        self.tree[at] = value;
        at
    }

    /// The group the member `name` of group `g` is looked up in.
    fn group_of(&self, g: usize, name: &str) -> Option<usize> {
        let fields = &self.loaded.catalogue.groups.get(g)?.fields;
        match fields.iter().find(|f| f.name == name.as_bytes())?.shape {
            Shape::One(Item::Object(g)) | Shape::List(Item::Object(g)) | Shape::Groups(g) => {
                Some(g)
            }
            Shape::One(_) | Shape::List(_) => None,
        }
    }

    fn problem(&self, code: Code, node: usize) -> Problem {
        let mut names = Vec::new();
        let mut at = node;
        while at > 0 {
            names.push(self.places[at].name.as_str());
            at = self.places[at].parent;
        }
        let path = names.iter().rev().flat_map(|name| [".", name]).collect();
        let nearest = matches!(code, Code::FilterKey | Code::FilterOperator)
            .then(|| {
                let place = &self.places[node];
                let group = self.places[place.parent].group?;
                let fields = &self.loaded.catalogue.groups.get(group)?.fields;
                let names = fields
                    .iter()
                    .filter_map(|f| std::str::from_utf8(&f.name).ok());
                closest(&place.name, names).map(str::to_owned)
            })
            .flatten();
        Problem {
            code,
            path,
            nearest,
        }
    }
}

/// Every finding of a block's `filters`, in the order of the text (V4). The filter is
/// valid exactly when every finding is a warning.
#[must_use]
pub fn check_filters(filters: &Json) -> Vec<Problem> {
    let loaded = catalog::cached();
    let mut reader = Reader {
        loaded,
        tree: Vec::new(),
        places: Vec::new(),
    };
    let top = Place {
        parent: 0,
        name: String::new(),
        group: Some(0),
    };
    reader.read(filters, top, 0);
    let mut findings = filter::check(&reader.tree, &loaded.catalogue);
    if findings.iter().all(|f| f.code.is_warning()) {
        findings.extend(scope::warnings(&reader.tree, &loaded.catalogue));
    }
    findings
        .into_iter()
        .map(|finding| reader.problem(finding.code, finding.node))
        .collect()
}

/// The compiled filter of [`crate::exclusion::compile`] as JSON, with the rule's own
/// `filters` where it names them.
#[must_use]
pub fn exclusion_json(out: &Out, filters: &Json) -> Json {
    match out {
        Out::Object(members) => Json::Object(
            members
                .iter()
                .map(|(key, value)| ((*key).to_owned(), exclusion_json(value, filters)))
                .collect(),
        ),
        Out::List(items) => Json::Array(
            items
                .iter()
                .map(|item| exclusion_json(item, filters))
                .collect(),
        ),
        Out::Bool(b) => Json::Bool(*b),
        Out::Text(s) => Json::Str(s.clone()),
        Out::Rule => filters.clone(),
    }
}
