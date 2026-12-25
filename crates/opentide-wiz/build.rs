//! Compiles the filter catalogue (`data/catalogue.json`) into the indexed model of
//! `src/catalog_model.rs`, stored pre-parsed (postcard, then zstd; #1743).
//!
//! Every filter group (a prefix of a dotted key) and every filter kind becomes a group of
//! the model, and every reference an index. An unknown shape or a dangling name fails the
//! build.

#[path = "src/catalog_model.rs"]
mod catalog_model;

use std::collections::{BTreeMap, BTreeSet};

use catalog_model::{GroupModel, ItemModel, Model, ShapeModel};
use serde::Deserialize;
use serde_json::Value;

const CATALOGUE: &str = "data/catalogue.json";
const RECORDS: &str = "data/raw-records.json";

/// `raw-records.json`.
#[derive(Deserialize)]
struct Records {
    records: Vec<Record>,
}

#[derive(Deserialize)]
struct Record {
    origins: Vec<String>,
    fields: Vec<String>,
}

/// `catalogue.json`.
#[derive(Deserialize)]
struct File {
    provider: String,
    enums: BTreeMap<String, Option<Vec<String>>>,
    keys: BTreeMap<String, Value>,
    kinds: BTreeMap<String, BTreeMap<String, Value>>,
}

/// The indexes a shape's names resolve to.
struct Names {
    kinds: BTreeMap<String, u32>,
    enums: BTreeMap<String, u32>,
}

impl Names {
    fn item(&self, shape: &Value) -> Result<ItemModel, String> {
        let unknown = || format!("unknown shape {shape}");
        if let Some(name) = shape.as_str() {
            return match name {
                "bool" => Ok(ItemModel::Bool),
                "string" => Ok(ItemModel::Str),
                "number" => Ok(ItemModel::Number),
                "int" => Ok(ItemModel::Int),
                "datetime" => Ok(ItemModel::DateTime),
                "interface {}" => Ok(ItemModel::Scalar),
                _ => Err(unknown()),
            };
        }
        let pair = shape
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(unknown)?;
        let name = pair[1].as_str().ok_or_else(unknown)?;
        match pair[0].as_str() {
            Some("enum") => self.enums.get(name).map(|&i| ItemModel::Enum(i)),
            Some("object") => self.kinds.get(name).map(|&i| ItemModel::Object(i)),
            _ => None,
        }
        .ok_or_else(unknown)
    }

    fn shape(&self, shape: &Value) -> Result<ShapeModel, String> {
        match shape.as_array() {
            Some(a) if a.len() == 2 && a[0] == "list" => Ok(ShapeModel::List(self.item(&a[1])?)),
            _ => Ok(ShapeModel::One(self.item(shape)?)),
        }
    }
}

fn index(i: usize) -> Result<u32, String> {
    u32::try_from(i).map_err(|_| "too many names".to_owned())
}

fn model(file: File, records: Records) -> Result<Model, String> {
    // The top level is the empty prefix, which sorts first.
    let mut prefixes = BTreeSet::from([String::new()]);
    for key in file.keys.keys() {
        for (at, _) in key.match_indices('.') {
            prefixes.extend(key.get(..at).map(str::to_owned));
        }
    }
    if let Some(both) = prefixes.iter().find(|p| file.keys.contains_key(*p)) {
        return Err(format!("{both} is both a key and a group"));
    }
    let group_index: BTreeMap<&str, u32> = prefixes
        .iter()
        .enumerate()
        .map(|(i, p)| Ok((p.as_str(), index(i)?)))
        .collect::<Result<_, String>>()?;
    let names = Names {
        kinds: file
            .kinds
            .keys()
            .enumerate()
            .map(|(i, k)| Ok((k.clone(), index(prefixes.len() + i)?)))
            .collect::<Result<_, String>>()?,
        enums: file
            .enums
            .keys()
            .enumerate()
            .map(|(i, e)| Ok((e.clone(), index(i)?)))
            .collect::<Result<_, String>>()?,
    };

    let mut fields: BTreeMap<&str, Vec<(String, ShapeModel)>> =
        prefixes.iter().map(|p| (p.as_str(), Vec::new())).collect();
    let split = |path: &str| -> (String, String) {
        let (parent, name) = path.rsplit_once('.').unwrap_or(("", path));
        (parent.to_owned(), name.to_owned())
    };
    for prefix in prefixes.iter().filter(|p| !p.is_empty()) {
        let (parent, name) = split(prefix);
        let shape = ShapeModel::One(ItemModel::Object(group_index[prefix.as_str()]));
        fields
            .get_mut(parent.as_str())
            .ok_or("a group without a parent")?
            .push((name, shape));
    }
    for (key, shape) in &file.keys {
        let (parent, name) = split(key);
        fields
            .get_mut(parent.as_str())
            .ok_or("a key without a group")?
            .push((name, names.shape(shape)?));
    }
    let top = fields.get_mut("").ok_or("no top level")?;
    for name in ["and", "or"] {
        if top.iter().any(|(n, _)| n == name) {
            return Err(format!("{name} is a filter key"));
        }
        top.push((name.to_owned(), ShapeModel::Groups(0)));
    }

    let mut groups: Vec<GroupModel> = fields
        .into_iter()
        .map(|(name, fields)| GroupModel {
            name: name.to_owned(),
            operators: false,
            fields,
        })
        .collect();
    for (kind, operators) in &file.kinds {
        groups.push(GroupModel {
            name: kind.clone(),
            operators: true,
            fields: operators
                .iter()
                .map(|(op, shape)| Ok((op.clone(), names.shape(shape)?)))
                .collect::<Result<_, String>>()?,
        });
    }
    Ok(Model {
        provider: file.provider,
        groups,
        enums: file.enums.into_iter().collect(),
        records: records
            .records
            .into_iter()
            .map(|r| (r.origins, r.fields))
            .collect(),
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let datasets = opentide_dataset::build::Datasets::for_crate("data/catalogs")?;
    let manifest = std::env::var("CARGO_MANIFEST_DIR")?;
    let path = std::path::Path::new(&manifest).join(CATALOGUE);
    println!("cargo:rerun-if-changed={}", path.display());
    let text = std::fs::read_to_string(&path).map_err(|error| format!("{CATALOGUE}: {error}"))?;
    let file: File =
        serde_json::from_str(&text).map_err(|error| format!("{CATALOGUE}: {error}"))?;
    let path = std::path::Path::new(&manifest).join(RECORDS);
    println!("cargo:rerun-if-changed={}", path.display());
    let text = std::fs::read_to_string(&path).map_err(|error| format!("{RECORDS}: {error}"))?;
    let records: Records =
        serde_json::from_str(&text).map_err(|error| format!("{RECORDS}: {error}"))?;
    datasets.value("wiz-catalogue", &[], &model(file, records)?)?;
    Ok(())
}
