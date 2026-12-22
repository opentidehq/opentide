//! Compiles the datasets this crate carries in (#1743).
//!
//! - Every `opentide_dataset::text!("<path>")` in `src/` names a file of the shared catalogs and
//!   highlight data, which becomes a zstd blob in `OUT_DIR`, decoded once on first use.
//! - The four Sigma catalog files (`data/catalogs/sigma/`) are parsed here, once, into the models
//!   of `src/catalog_model.rs` and stored pre-parsed (postcard, then zstd), in three blobs: what
//!   the specification fixes (`sigma-spec`: rule attributes and modifiers), the standard
//!   taxonomy (`sigma-taxonomy`) and HarfangLab's catalogue (`sigma-harfanglab`), so a run reads
//!   only the dialect it analyses.
//!
//! The files are read from the workspace root in a checkout, or else from the `assets/` copy that
//! `scripts/engine/release.py vendor` puts inside a published crate; the checkout wins, so a copy
//! left behind never shadows the real files. `OPENTIDE_ASSETS` names that root for the crate's
//! tests.

#[path = "src/catalog_model.rs"]
mod catalog_model;

use catalog_model::{
    AllowedValue, Attribute, Category, CategoryField, CorrelationType, DialectFieldSet,
    DialectModifier, FieldSummary, Logsource, Modifier, Product, SetField,
};
use serde::Deserialize;

const RULE: &str = "data/catalogs/sigma/rule.toml";
const MODIFIERS: &str = "data/catalogs/sigma/modifiers.toml";
const TAXONOMY: &str = "data/catalogs/sigma/taxonomy.toml";
const HARFANGLAB: &str = "data/catalogs/sigma/harfanglab.toml";

/// `rule.toml`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RuleFile {
    attributes: Vec<Attribute>,
    values: Vec<AllowedValue>,
    correlation_types: Vec<CorrelationType>,
}

/// `modifiers.toml`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ModifiersFile {
    modifiers: Vec<Modifier>,
}

/// `taxonomy.toml`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TaxonomyFile {
    products: Vec<Product>,
    logsources: Vec<Logsource>,
    fields: Vec<FieldSummary>,
}

/// `harfanglab.toml`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HarfangLabFile {
    products: Vec<Product>,
    categories: Vec<Category>,
    fields: Vec<CategoryField>,
    field_sets: Vec<DialectFieldSet>,
    #[serde(default)]
    set_fields: Vec<SetField>,
    modifiers: Vec<DialectModifier>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let datasets = opentide_dataset::build::Datasets::for_crate("data/catalogs")?;
    datasets.text_from_sources()?;

    let read = |rel: &str| {
        std::fs::read_to_string(datasets.root().join(rel))
            .map_err(|error| format!("{rel}: {error}"))
    };
    let rule: RuleFile =
        toml::from_str(&read(RULE)?).map_err(|error| format!("{RULE}: {error}"))?;
    let modifiers: ModifiersFile =
        toml::from_str(&read(MODIFIERS)?).map_err(|error| format!("{MODIFIERS}: {error}"))?;
    let taxonomy: TaxonomyFile =
        toml::from_str(&read(TAXONOMY)?).map_err(|error| format!("{TAXONOMY}: {error}"))?;
    let harfanglab: HarfangLabFile =
        toml::from_str(&read(HARFANGLAB)?).map_err(|error| format!("{HARFANGLAB}: {error}"))?;

    datasets.value(
        "sigma-spec",
        &[RULE, MODIFIERS],
        &(
            rule.attributes,
            rule.values,
            rule.correlation_types,
            modifiers.modifiers,
        ),
    )?;
    datasets.value(
        "sigma-taxonomy",
        &[TAXONOMY],
        &(taxonomy.products, taxonomy.logsources, taxonomy.fields),
    )?;
    datasets.value(
        "sigma-harfanglab",
        &[HARFANGLAB],
        &(
            harfanglab.products,
            harfanglab.categories,
            harfanglab.fields,
            harfanglab.field_sets,
            harfanglab.set_fields,
            harfanglab.modifiers,
        ),
    )?;
    Ok(())
}
