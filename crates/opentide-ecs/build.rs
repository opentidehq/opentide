//! Compresses the datasets this crate compiles in (#1743): every
//! `opentide_dataset::text!("<path>")` in `src/` names a file of the shared catalogs and highlight data,
//! which becomes a zstd blob in `OUT_DIR`, decoded once on first use.
//!
//! The files are read from the workspace root in a checkout, or else from the
//! `assets/` copy that `scripts/engine/release.py vendor` puts inside a
//! published crate; the checkout wins, so a copy left behind never shadows the
//! real files. `OPENTIDE_ASSETS` names that root for the crate's tests.
//!
//! It also checks that the ECS catalog's names are strictly sorted by byte, the
//! invariant of `Names` that the proved searches rely on (#2638): an unsorted
//! catalog stops the build, never a run.

use std::path::Path;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let datasets = opentide_dataset::build::Datasets::for_crate("data/catalogs")?;
    datasets.text_from_sources()?;
    sorted_by_name(&datasets.root().join("data/catalogs/ecs/fields.json"))?;
    Ok(())
}

/// Whether the catalog at `path` lists its fields strictly sorted by name,
/// byte by byte: an error naming the first two out of order otherwise.
fn sorted_by_name(path: &Path) -> Result<(), String> {
    let at = |what: String| format!("{}: {what}", path.display());
    let text = std::fs::read_to_string(path).map_err(|e| at(e.to_string()))?;
    let catalog: serde_json::Value = serde_json::from_str(&text).map_err(|e| at(e.to_string()))?;
    let fields = catalog["fields"]
        .as_array()
        .ok_or_else(|| at("no `fields` array".to_owned()))?;
    let names = fields
        .iter()
        .map(|field| field["name"].as_str())
        .collect::<Option<Vec<&str>>>()
        .ok_or_else(|| at("a field without a `name`".to_owned()))?;
    if let Some(pair) = names
        .windows(2)
        .find(|pair| pair[0].as_bytes() >= pair[1].as_bytes())
    {
        return Err(at(format!(
            "`{}` comes before `{}`: the fields must be strictly sorted by name",
            pair[0],
            pair.get(1).copied().unwrap_or_default()
        )));
    }
    Ok(())
}
