//! Compiles the datasets this crate carries in (#1743).
//!
//! - Every `opentide_dataset::text!("<path>")` in `src/` names a file of the shared catalogs and
//!   highlight data, which becomes a zstd blob in `OUT_DIR`, decoded once on first use.
//! - The S1QL catalogues (`data/catalogs/s1ql/`) are parsed here, once, into the model of
//!   `src/catalog_model.rs` and stored pre-parsed (postcard, then zstd).
//!
//! The files are read from the workspace root in a checkout, or else from the `assets/` copy that
//! `scripts/engine/release.py vendor` puts inside a published crate; the checkout wins, so a copy
//! left behind never shadows the real files. `OPENTIDE_ASSETS` names that root for the crate's
//! tests.

#[path = "src/catalog_model.rs"]
mod catalog_model;

use catalog_model::{Command, EnumValue, Field, Function, Operator, Shortcut};
use serde::Deserialize;

const FIELDS: &str = "data/catalogs/s1ql/fields.toml";
const VALUES: &str = "data/catalogs/s1ql/values.toml";
const FUNCTIONS: &str = "data/catalogs/s1ql/functions.toml";
const COMMANDS: &str = "data/catalogs/s1ql/commands.toml";
const SHORTCUTS: &str = "data/catalogs/s1ql/shortcuts.toml";
const OPERATORS: &str = "data/catalogs/s1ql/operators.toml";

/// `fields.toml`.
#[derive(Deserialize)]
struct FieldsFile {
    field: Vec<Field>,
}

/// `values.toml`.
#[derive(Deserialize)]
struct ValuesFile {
    value: Vec<EnumValue>,
}

/// `functions.toml`.
#[derive(Deserialize)]
struct FunctionsFile {
    function: Vec<Function>,
}

/// `commands.toml`.
#[derive(Deserialize)]
struct CommandsFile {
    command: Vec<Command>,
}

/// `shortcuts.toml`.
#[derive(Deserialize)]
struct ShortcutsFile {
    shortcut: Vec<Shortcut>,
}

/// `operators.toml`.
#[derive(Deserialize)]
struct OperatorsFile {
    operator: Vec<Operator>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let datasets = opentide_dataset::build::Datasets::for_crate("data/catalogs")?;
    datasets.text_from_sources()?;
    let read = |rel: &str| {
        std::fs::read_to_string(datasets.root().join(rel))
            .map_err(|error| format!("{rel}: {error}"))
    };
    let fields: FieldsFile =
        toml::from_str(&read(FIELDS)?).map_err(|error| format!("{FIELDS}: {error}"))?;
    let values: ValuesFile =
        toml::from_str(&read(VALUES)?).map_err(|error| format!("{VALUES}: {error}"))?;
    let functions: FunctionsFile =
        toml::from_str(&read(FUNCTIONS)?).map_err(|error| format!("{FUNCTIONS}: {error}"))?;
    let commands: CommandsFile =
        toml::from_str(&read(COMMANDS)?).map_err(|error| format!("{COMMANDS}: {error}"))?;
    let shortcuts: ShortcutsFile =
        toml::from_str(&read(SHORTCUTS)?).map_err(|error| format!("{SHORTCUTS}: {error}"))?;
    let operators: OperatorsFile =
        toml::from_str(&read(OPERATORS)?).map_err(|error| format!("{OPERATORS}: {error}"))?;
    datasets.value(
        "s1ql-catalog",
        &[FIELDS, VALUES, FUNCTIONS, SHORTCUTS, OPERATORS, COMMANDS],
        &(
            fields.field,
            values.value,
            functions.function,
            shortcuts.shortcut,
            operators.operator,
            commands.command,
        ),
    )?;
    Ok(())
}
