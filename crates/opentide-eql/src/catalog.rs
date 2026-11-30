//! The function and pipe catalog (`data/catalogs/eql/`), compiled in and
//! read once.

use crate::catalog_model::{FunctionRow, FunctionsFile, PipeRow, PipesFile};
use std::sync::OnceLock;

pub(crate) fn functions_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/eql/functions.toml")
}
pub(crate) fn pipes_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/eql/pipes.toml")
}

#[derive(Debug)]
pub struct Catalog {
    pub functions: Vec<FunctionRow>,
    pub pipes: Vec<PipeRow>,
}

/// Reads the compiled-in files item by item ([`opentide_core::catalog`]).
pub(crate) fn files() -> (FunctionsFile, PipesFile) {
    use opentide_core::catalog::{array_items, compiled_in};
    let functions = FunctionsFile {
        functions: compiled_in(
            "data/catalogs/eql/functions.toml",
            array_items(functions_toml(), "functions"),
        ),
    };
    let pipes = PipesFile {
        pipes: compiled_in(
            "data/catalogs/eql/pipes.toml",
            array_items(pipes_toml(), "pipes"),
        ),
    };
    (functions, pipes)
}

impl Catalog {
    pub fn cached() -> &'static Catalog {
        static CATALOG: OnceLock<Catalog> = OnceLock::new();
        CATALOG.get_or_init(|| {
            let (functions, pipes) = files();
            Catalog {
                functions: functions.functions,
                pipes: pipes.pipes,
            }
        })
    }

    /// The registry resolves function names case-insensitively: Elastic's own
    /// rules write `cidrmatch`. Matching *behaviour* is case-sensitive unless
    /// the call uses `~`.
    pub fn function(&self, name: &str) -> Option<&FunctionRow> {
        self.functions
            .iter()
            .find(|f| f.name.eq_ignore_ascii_case(name))
    }

    pub fn pipe(&self, name: &str) -> Option<&PipeRow> {
        self.pipes.iter().find(|p| p.name == name)
    }
}
