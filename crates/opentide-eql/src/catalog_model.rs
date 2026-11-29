//! The serde model of the catalog files (`data/catalogs/eql/`).

use serde::Deserialize;

#[derive(Debug)]
#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub(crate) struct FunctionsFile {
    pub(crate) functions: Vec<FunctionRow>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct FunctionRow {
    pub name: String,
    pub signature: String,
    #[serde(default)]
    pub docs: String,
    #[serde(default)]
    pub returns: Vec<String>,
    #[serde(default)]
    pub case_insensitive: bool,
    /// Argument counts the function registry accepts; `max_args` absent is unbounded.
    #[serde(default)]
    pub min_args: usize,
    #[serde(default)]
    pub max_args: Option<usize>,
    #[serde(default)]
    pub citation: Option<String>,
    #[serde(default)]
    pub parameters: Vec<ParamRow>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct ParamRow {
    pub name: String,
    #[serde(default)]
    pub docs: String,
    #[serde(default)]
    pub types: Vec<String>,
    #[serde(default)]
    pub required: bool,
}

#[derive(Debug)]
#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub(crate) struct PipesFile {
    pub(crate) pipes: Vec<PipeRow>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct PipeRow {
    pub name: String,
    pub signature: String,
    #[serde(default)]
    pub docs: String,
    #[serde(default)]
    pub citation: Option<String>,
}
