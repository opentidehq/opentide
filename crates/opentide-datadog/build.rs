//! Compiles the datasets this crate carries in (#1743).
//!
//! - Every `opentide_dataset::text!("<path>")` in `src/` names a file of the shared catalogs and
//!   highlight data, which becomes a zstd blob in `OUT_DIR`, decoded once on first use.
//! - The Datadog attribute catalogue (`data/catalogs/datadog/attributes.toml`) is parsed here,
//!   once, into the model of `src/catalog_model.rs` and stored pre-parsed (postcard, then zstd).
//!
//! The files are read from the workspace root in a checkout, or else from the `assets/` copy that
//! `scripts/engine/release.py vendor` puts inside a published crate; the checkout wins, so a copy
//! left behind never shadows the real files. `OPENTIDE_ASSETS` names that root for the crate's
//! tests.

#[path = "src/catalog_model.rs"]
mod catalog_model;

use catalog_model::{Attribute, Source, TemplateVariable};
use serde::Deserialize;

const ATTRIBUTES: &str = "data/catalogs/datadog/attributes.toml";
const SOURCES: &str = "data/catalogs/datadog/sources.toml";
const VARIABLES: &str = "data/catalogs/datadog/template_variables.toml";

/// `attributes.toml`.
#[derive(Deserialize)]
struct AttributesFile {
    reserved: Vec<Attribute>,
    attributes: Vec<Attribute>,
}

/// `sources.toml`.
#[derive(Deserialize)]
struct SourcesFile {
    sources: Vec<Source>,
}

/// `template_variables.toml`.
#[derive(Deserialize)]
struct VariablesFile {
    variables: Vec<TemplateVariable>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let datasets = opentide_dataset::build::Datasets::for_crate("data/catalogs")?;
    datasets.text_from_sources()?;
    let text = std::fs::read_to_string(datasets.root().join(ATTRIBUTES))
        .map_err(|error| format!("{ATTRIBUTES}: {error}"))?;
    let file: AttributesFile =
        toml::from_str(&text).map_err(|error| format!("{ATTRIBUTES}: {error}"))?;
    datasets.value(
        "datadog-catalog",
        &[ATTRIBUTES],
        &(file.reserved, file.attributes),
    )?;
    let text = std::fs::read_to_string(datasets.root().join(SOURCES))
        .map_err(|error| format!("{SOURCES}: {error}"))?;
    let file: SourcesFile = toml::from_str(&text).map_err(|error| format!("{SOURCES}: {error}"))?;
    datasets.value("datadog-sources", &[SOURCES], &file.sources)?;
    let text = std::fs::read_to_string(datasets.root().join(VARIABLES))
        .map_err(|error| format!("{VARIABLES}: {error}"))?;
    let file: VariablesFile =
        toml::from_str(&text).map_err(|error| format!("{VARIABLES}: {error}"))?;
    datasets.value("datadog-variables", &[VARIABLES], &file.variables)?;
    Ok(())
}
