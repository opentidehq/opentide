//! The SPL catalogs (`data/catalogs/spl/`): [`Catalog::cached`] and its lookups, which the
//! bundled catalog answers through its index (`index.rs`).

use crate::{CommandOption, CommandRow, DatamodelRow, FieldRow, FunctionRow, MacroRow, cim, index};
use opentide_core::suggest;
use std::sync::OnceLock;

impl DatamodelRow {
    /// The model name: `model`, or the part of `name` before the first dot.
    pub fn model_name(&self) -> &str {
        self.model
            .as_deref()
            .unwrap_or_else(|| self.name.split('.').next().unwrap_or(&self.name))
    }

    /// Root to dataset, dot-separated.
    pub fn lineage(&self) -> &str {
        self.lineage.as_deref().unwrap_or(&self.prefix)
    }

    /// The tags that select this root dataset (`process`, `report`), none for
    /// a child dataset. Decoded on the first search that names a tag.
    pub fn tags(&self) -> &'static [String] {
        static TAGS: OnceLock<Vec<crate::catalog_model::DatamodelTags>> = OnceLock::new();
        let rows = TAGS.get_or_init(|| {
            opentide_dataset::compiled_value(
                "spl-datamodel-tags",
                opentide_dataset::blob!("spl-datamodel-tags"),
            )
        });
        rows.iter()
            .find(|row| row.name == self.name)
            .map_or(&[], |row| row.tags.as_slice())
    }

    /// The dataset's object name (the last lineage segment).
    pub fn object(&self) -> &str {
        self.lineage().rsplit('.').next().unwrap_or(&self.prefix)
    }
}

#[derive(Debug, Clone)]
pub struct Catalog {
    pub commands: Vec<CommandRow>,
    pub functions: Vec<FunctionRow>,
    pub fields: Vec<FieldRow>,
    pub datamodels: Vec<DatamodelRow>,
    /// Data models known by name only, beyond the ones `datamodels` covers.
    pub extra_models: Vec<String>,
    pub macros: Vec<MacroRow>,
    pub options: Vec<CommandOption>,
}

/// What `build.rs` stores (#1743), parsed once at build time: the commands, the functions, the
/// fields, the datamodels, the models known by name only, the macros and the command options.
type Model = (
    Vec<CommandRow>,
    Vec<FunctionRow>,
    Vec<FieldRow>,
    Vec<DatamodelRow>,
    Vec<String>,
    Vec<MacroRow>,
    Vec<CommandOption>,
);

/// The catalogs, pre-parsed by `build.rs` and decoded on first use.
pub(crate) fn model() -> Model {
    opentide_dataset::compiled_value("spl-catalog", opentide_dataset::blob!("spl-catalog"))
}

impl Catalog {
    pub fn load() -> Self {
        let (commands, functions, fields, datamodels, extra_models, macros, options) = model();
        Self {
            commands,
            functions,
            fields,
            datamodels,
            extra_models,
            macros,
            options,
        }
    }

    pub fn cached() -> &'static Self {
        static CATALOG: OnceLock<Catalog> = OnceLock::new();
        CATALOG.get_or_init(Self::load)
    }

    pub fn command(&self, name: &str) -> Option<&CommandRow> {
        if let Some(index) = index::Index::of(self) {
            return index.command(name).and_then(|i| self.commands.get(i));
        }
        index::scanned(self.commands.len());
        self.commands
            .iter()
            .find(|c| c.name.eq_ignore_ascii_case(name))
    }

    pub fn function(&self, name: &str) -> Option<&FunctionRow> {
        if let Some(index) = index::Index::of(self) {
            return index
                .functions(name)
                .first()
                .and_then(|&i| self.functions.get(i));
        }
        index::scanned(self.functions.len());
        self.functions
            .iter()
            .find(|f| f.name.eq_ignore_ascii_case(name))
    }

    /// Eval and aggregate rows can share a name (`sum`, `avg`, `min`, `max`).
    /// `aggregate` selects the stats/chart form; otherwise the eval form wins.
    pub fn function_in_context(&self, name: &str, aggregate: bool) -> Option<&FunctionRow> {
        // The rows named `name`: through the index, or every row, scanned.
        let (indexed, all): (&[usize], &[FunctionRow]) = match index::Index::of(self) {
            Some(index) => (index.functions(name), &[]),
            None => {
                index::scanned(self.functions.len());
                (&[], &self.functions)
            }
        };
        let named = indexed
            .iter()
            .filter_map(|&i| self.functions.get(i))
            .chain(all);
        let mut fallback = None;
        for f in named {
            if !f.name.eq_ignore_ascii_case(name) {
                continue;
            }
            let is_agg = f.kind.as_deref() == Some("aggregate");
            if fallback.is_none() {
                fallback = Some(f);
            }
            if aggregate == is_agg {
                return Some(f);
            }
        }
        fallback
    }

    pub fn options_for<'a>(&'a self, command: &str) -> Vec<&'a CommandOption> {
        self.options
            .iter()
            .filter(|o| o.command.eq_ignore_ascii_case(command))
            .collect()
    }

    /// The catalogued command `name` most likely means
    /// ([`opentide_core::suggest`]). A name one typo from a command (one
    /// edit, or swapped neighbours, which `spl_unknown_command` reports as an
    /// error) names the best of those commands, so an error that calls the
    /// name a typo always says of what (`tsast`, two swaps, is `stats`).
    pub fn suggest_command(&self, name: &str) -> Option<String> {
        let typos = self.command_typos(name);
        if typos.is_empty() {
            match index::Index::of(self) {
                // The names prepared once: the same ranking as `closest`.
                Some(index) => index
                    .command_names
                    .closest(name)
                    .and_then(|i| self.commands.get(i))
                    .map(|c| c.name.as_str()),
                None => suggest::closest(name, self.commands.iter().map(|c| c.name.as_str())),
            }
        } else {
            suggest::best(name, typos)
        }
        .map(str::to_string)
    }

    /// The catalogued commands `name` is one typo from ([`one_typo`]).
    pub(crate) fn command_typos(&self, name: &str) -> Vec<&str> {
        let lower = name.to_ascii_lowercase();
        let Some(index) = index::Index::of(self) else {
            return self
                .commands
                .iter()
                .filter(|c| one_typo(&c.name.to_ascii_lowercase(), &lower))
                .map(|c| c.name.as_str())
                .collect();
        };
        // One typo is at most two edits, and two only as swaps, which keep
        // the length: a name longer or shorter by more than one character,
        // or with more than two characters the other lacks, is none, and
        // its distance is not measured (ADR 0014, rule 4).
        let length = lower.chars().count();
        index
            .lowered_commands
            .iter()
            .zip(&self.commands)
            .filter(|((other, other_length), _)| {
                other_length.abs_diff(length) <= 1
                    && suggest::bag_distance(other, &lower).is_none_or(|d| d <= 2)
                    && one_typo(other, &lower)
            })
            .map(|(_, c)| c.name.as_str())
            .collect()
    }

    /// Whether `name` is one typo from a catalogued command ([`one_typo`]):
    /// then `spl_unknown_command` is an error, not a warning an app may
    /// explain.
    pub(crate) fn is_command_typo(&self, name: &str) -> bool {
        !self.command_typos(name).is_empty()
    }

    pub fn field(&self, name: &str) -> Option<&FieldRow> {
        let bare = name.rsplit('.').next().unwrap_or(name);
        if let Some(index) = index::Index::of(self) {
            return index.field(name, bare).and_then(|i| self.fields.get(i));
        }
        index::scanned(self.fields.len());
        self.fields
            .iter()
            .find(|f| f.name == name || f.name == bare)
    }

    pub fn datamodel(&self, name: &str) -> Option<&DatamodelRow> {
        if let Some(index) = index::Index::of(self) {
            return index.datamodel(name).and_then(|i| self.datamodels.get(i));
        }
        index::scanned(self.datamodels.len());
        self.datamodels
            .iter()
            .find(|d| d.name.eq_ignore_ascii_case(name) || d.prefix.eq_ignore_ascii_case(name))
    }

    pub fn macro_named(&self, name: &str) -> Option<&MacroRow> {
        let bare = name.trim_matches('`').split('(').next().unwrap_or(name);
        self.macros
            .iter()
            .find(|m| m.name == bare || m.name == name)
    }

    /// The first data model dataset the search reads (`tstats ... from
    /// datamodel=Endpoint.Processes`, `| datamodel Endpoint Processes`,
    /// `| from datamodel:Endpoint.Processes`).
    pub fn active_datamodel(&self, source: &str) -> Option<&'static DatamodelRow> {
        cim::first_dataset(source)
    }
}

/// Whether `a` and `b` are one typo apart: one insertion, deletion or
/// substitution, or swapped neighbours, once or twice (`stast` and `tsast`
/// are `stats`). Equal strings are not.
pub(crate) fn one_typo(a: &str, b: &str) -> bool {
    #[cfg(test)]
    DISTANCES.set(DISTANCES.get() + 1);
    match strsim::osa_distance(a, b) {
        1 => true,
        2 => only_swaps(a, b),
        _ => false,
    }
}

/// Whether `b` is `a` with disjoint pairs of neighbours swapped and nothing
/// else changed.
pub(crate) fn only_swaps(a: &str, b: &str) -> bool {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] == b[i] {
            i += 1;
        } else if i + 1 < a.len() && a[i] == b[i + 1] && a[i + 1] == b[i] {
            i += 2;
        } else {
            return false;
        }
    }
    true
}

#[cfg(test)]
thread_local! {
    /// Typo distances measured on this thread ([`one_typo`]).
    pub(crate) static DISTANCES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
