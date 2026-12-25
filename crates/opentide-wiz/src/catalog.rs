//! Verus: out of scope (rule 4): decodes the compiled-in catalogue into the types the proved
//! check of `filter.rs` reads, one name to one name, with no decision.
//!
//! `data/catalogue.json` is a copy of the specifications'
//! `fixtures/platforms/wiz/catalogue.json`, generated from Wiz's Terraform provider and
//! never written by hand, and `data/raw-records.json` a copy of
//! `fixtures/platforms/wiz/raw-records.json`. The generator of opentidehq/opentide#5172 replaces the copy.

use std::sync::OnceLock;

use crate::catalog_model::{ItemModel, Model, ShapeModel};
use crate::filter::{Catalogue, Field, Group, Item, Record, Shape};

/// The catalogue, decoded on first use and shared by every thread.
pub struct Loaded {
    /// The provider version it was generated from.
    pub provider: String,
    /// The groups and kinds the check reads, the top level first.
    pub catalogue: Catalogue,
    /// The name of each group of [`Loaded::catalogue`]: its dotted path, or the kind's name.
    pub group_names: Vec<String>,
}

fn item(model: ItemModel) -> Item {
    match model {
        ItemModel::Bool => Item::Bool,
        ItemModel::Str => Item::Str,
        ItemModel::Number => Item::Number,
        ItemModel::Int => Item::Int,
        ItemModel::DateTime => Item::DateTime,
        ItemModel::Scalar => Item::Scalar,
        ItemModel::Enum(i) => Item::Enum(i as usize),
        ItemModel::Object(i) => Item::Object(i as usize),
    }
}

fn shape(model: ShapeModel) -> Shape {
    match model {
        ShapeModel::One(i) => Shape::One(item(i)),
        ShapeModel::List(i) => Shape::List(item(i)),
        ShapeModel::Groups(i) => Shape::Groups(i as usize),
    }
}

fn load(model: Model) -> Loaded {
    let group_names = model.groups.iter().map(|g| g.name.clone()).collect();
    let groups = model
        .groups
        .into_iter()
        .map(|g| Group {
            name: g.name.into_bytes(),
            operators: g.operators,
            fields: g
                .fields
                .into_iter()
                .map(|(name, s)| Field {
                    name: name.into_bytes(),
                    shape: shape(s),
                })
                .collect(),
        })
        .collect();
    let enums = model
        .enums
        .into_iter()
        .map(|(_, values)| values.map(|v| v.into_iter().map(String::into_bytes).collect()))
        .collect();
    let records = model
        .records
        .into_iter()
        .map(|(origins, fields)| Record {
            origins: origins.into_iter().map(String::into_bytes).collect(),
            fields: fields.into_iter().map(String::into_bytes).collect(),
        })
        .collect();
    Loaded {
        provider: model.provider,
        catalogue: Catalogue {
            groups,
            enums,
            records,
        },
        group_names,
    }
}

/// The compiled-in catalogue.
pub fn cached() -> &'static Loaded {
    static LOADED: OnceLock<Loaded> = OnceLock::new();
    LOADED.get_or_init(|| {
        load(opentide_dataset::compiled_value(
            "wiz-catalogue",
            opentide_dataset::blob!("wiz-catalogue"),
        ))
    })
}
