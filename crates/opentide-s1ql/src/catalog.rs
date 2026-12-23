//! The S1QL catalogues, compiled in and built once per process.
//!
//! `data/catalogs/s1ql/` is generated from SentinelOne's pinned references (facts only, with a
//! summary written for opentide): the fields, the documented
//! `event.type` and `event.category` values, the functions, the text operators, the shortcut
//! fields and the commands of a hunt's pipeline. They serve hover, completion and signature help; four of them make a finding
//! (`s1ql_hyphen_field`, `s1ql_event_type_case`, `s1ql_unknown_function`, and the hint
//! `s1ql_field_near_miss`), and none makes an error or a warning for an unknown field: only a
//! hint, for a near miss of a catalogued one (specs/languages/s1ql-1.0.md, Requirements). The
//! other hints, `s1ql_ocsf_field` (spec 1.2) and `s1ql_ocsf_value` (1.3), read `opentide-ocsf`'s
//! catalogue, not these.
//!
//! Verus: out of scope (rule 5): the vendor's catalogues, held by the generator and its tests

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

pub use crate::catalog_model::{
    Command, EnumValue, Field, Function, FunctionKind, Operator, Shortcut,
};

/// The `event.type` or `event.category` values of one field, by exact text and by lower case.
#[derive(Debug, Default)]
struct FieldValues {
    exact: HashSet<String>,
    /// Lower case to the index of the first value that folds to it.
    folded: HashMap<String, usize>,
}

/// The catalogues, indexed by name.
#[derive(Debug)]
pub struct Catalog {
    /// The fields, in the file's order.
    pub fields: Vec<Field>,
    /// The documented values of `event.type` and `event.category`, in the file's order.
    pub values: Vec<EnumValue>,
    /// The functions, in the file's order.
    pub functions: Vec<Function>,
    /// The shortcut fields, in the file's order.
    pub shortcuts: Vec<Shortcut>,
    /// The text operators, in the file's order.
    pub operators: Vec<Operator>,
    /// The commands of a pipeline, in the file's order.
    pub commands: Vec<Command>,
    field_by_name: HashMap<String, usize>,
    /// The scalar functions, the ones a rule body can call.
    function_by_name: HashMap<String, usize>,
    /// Every function: the rows of a name, one for each kind it has.
    kinds_by_name: HashMap<String, Vec<usize>>,
    command_by_name: HashMap<String, usize>,
    shortcut_by_name: HashMap<String, usize>,
    operator_by_name: HashMap<String, usize>,
    values_by_field: HashMap<String, FieldValues>,
}

/// What `build.rs` stores (#1743), parsed once at build time.
type Model = (
    Vec<Field>,
    Vec<EnumValue>,
    Vec<Function>,
    Vec<Shortcut>,
    Vec<Operator>,
    Vec<Command>,
);

/// The catalogues, pre-parsed by `build.rs` and decoded on first use.
fn model() -> Model {
    opentide_dataset::compiled_value("s1ql-catalog", opentide_dataset::blob!("s1ql-catalog"))
}

fn index<T>(rows: &[T], name: impl Fn(&T) -> &str) -> HashMap<String, usize> {
    let mut by_name = HashMap::with_capacity(rows.len());
    for (i, row) in rows.iter().enumerate() {
        by_name.entry(name(row).to_owned()).or_insert(i);
    }
    by_name
}

impl Catalog {
    /// The catalogues, built on first use and shared by every thread (ADR 0013, §3).
    pub fn cached() -> &'static Catalog {
        static CATALOG: OnceLock<Catalog> = OnceLock::new();
        CATALOG.get_or_init(|| {
            let (fields, values, functions, shortcuts, operators, commands) = model();
            let mut values_by_field: HashMap<String, FieldValues> = HashMap::new();
            for (i, v) in values.iter().enumerate() {
                let entry = values_by_field.entry(v.field.clone()).or_default();
                entry.exact.insert(v.value.clone());
                entry.folded.entry(v.value.to_lowercase()).or_insert(i);
            }
            let mut function_by_name = HashMap::new();
            let mut kinds_by_name: HashMap<String, Vec<usize>> = HashMap::new();
            for (i, f) in functions.iter().enumerate() {
                kinds_by_name.entry(f.name.clone()).or_default().push(i);
                if f.kind == FunctionKind::Scalar {
                    function_by_name.entry(f.name.clone()).or_insert(i);
                }
            }
            Catalog {
                field_by_name: index(&fields, |f| &f.name),
                function_by_name,
                kinds_by_name,
                command_by_name: index(&commands, |c| &c.name),
                shortcut_by_name: index(&shortcuts, |s| &s.name),
                operator_by_name: index(&operators, |o| &o.name),
                values_by_field,
                fields,
                values,
                functions,
                shortcuts,
                operators,
                commands,
            }
        })
    }

    /// The field at `path`, compared case-sensitively as SentinelOne compares names.
    #[must_use]
    pub fn field(&self, path: &str) -> Option<&Field> {
        self.field_by_name.get(path).map(|&i| &self.fields[i])
    }

    /// The function `name` (any case) of a rule body: a scalar one.
    #[must_use]
    pub fn function(&self, name: &str) -> Option<&Function> {
        if name.bytes().any(|b| b.is_ascii_uppercase()) {
            self.function_by_name
                .get(&name.to_ascii_lowercase())
                .map(|&i| &self.functions[i])
        } else {
            self.function_by_name.get(name).map(|&i| &self.functions[i])
        }
    }

    /// The functions called `name` (any case) in a hunt, one for each kind the name has.
    pub fn functions_named(&self, name: &str) -> impl Iterator<Item = &Function> {
        self.kinds_by_name
            .get(&name.to_ascii_lowercase())
            .into_iter()
            .flatten()
            .map(|&i| &self.functions[i])
    }

    /// Whether `name` (any case) is a function a rule body can call or, in a hunt (`search`), one
    /// of any kind.
    #[must_use]
    pub fn has_function(&self, name: &str, search: bool) -> bool {
        if search {
            self.functions_named(name).next().is_some()
        } else {
            self.function(name).is_some()
        }
    }

    /// The command `name` (any case) of a hunt's pipeline.
    #[must_use]
    pub fn command(&self, name: &str) -> Option<&Command> {
        self.command_by_name
            .get(&name.to_ascii_lowercase())
            .map(|&i| &self.commands[i])
    }

    /// The shortcut `name`, without its `#`.
    #[must_use]
    pub fn shortcut(&self, name: &str) -> Option<&Shortcut> {
        self.shortcut_by_name
            .get(&name.to_ascii_lowercase())
            .map(|&i| &self.shortcuts[i])
    }

    /// The text operator `name` (a lower-case keyword).
    #[must_use]
    pub fn operator(&self, name: &str) -> Option<&Operator> {
        self.operator_by_name.get(name).map(|&i| &self.operators[i])
    }

    /// Whether `value` is, spelled exactly so, a documented value of `field` (`event.type` or
    /// `event.category`).
    #[must_use]
    pub fn has_value(&self, field: &str, value: &str) -> bool {
        self.values_by_field
            .get(field)
            .is_some_and(|v| v.exact.contains(value))
    }

    /// The documented value of `field` that `value` equals without regard to case, when it is not
    /// spelled exactly like one.
    #[must_use]
    pub fn folded_value(&self, field: &str, value: &str) -> Option<&EnumValue> {
        let values = self.values_by_field.get(field)?;
        if values.exact.contains(value) {
            return None;
        }
        values
            .folded
            .get(&value.to_lowercase())
            .map(|&i| &self.values[i])
    }

    /// The documented values of `field`, in the file's order.
    pub fn values_of<'c>(&'c self, field: &'c str) -> impl Iterator<Item = &'c EnumValue> {
        self.values.iter().filter(move |v| v.field == field)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `build.rs` stores pre-parsed (#1743) is the TOML files, row for row (ADR 0013: what
    /// the engine reads is what `toml` reads from the whole file). `text!` also names the files
    /// `scripts/engine/release.py vendor` copies into the published crate.
    #[test]
    fn the_stored_catalogs_are_the_whole_files() {
        #[derive(serde::Deserialize)]
        struct Fields {
            field: Vec<Field>,
        }
        #[derive(serde::Deserialize)]
        struct Values {
            value: Vec<EnumValue>,
        }
        #[derive(serde::Deserialize)]
        struct Functions {
            function: Vec<Function>,
        }
        #[derive(serde::Deserialize)]
        struct Shortcuts {
            shortcut: Vec<Shortcut>,
        }
        #[derive(serde::Deserialize)]
        struct Operators {
            operator: Vec<Operator>,
        }
        #[derive(serde::Deserialize)]
        struct Commands {
            command: Vec<Command>,
        }
        let commands: Commands =
            toml::from_str(opentide_dataset::text!("data/catalogs/s1ql/commands.toml"))
                .expect("TOML");
        let fields: Fields =
            toml::from_str(opentide_dataset::text!("data/catalogs/s1ql/fields.toml"))
                .expect("TOML");
        let values: Values =
            toml::from_str(opentide_dataset::text!("data/catalogs/s1ql/values.toml"))
                .expect("TOML");
        let functions: Functions =
            toml::from_str(opentide_dataset::text!("data/catalogs/s1ql/functions.toml"))
                .expect("TOML");
        let shortcuts: Shortcuts =
            toml::from_str(opentide_dataset::text!("data/catalogs/s1ql/shortcuts.toml"))
                .expect("TOML");
        let operators: Operators =
            toml::from_str(opentide_dataset::text!("data/catalogs/s1ql/operators.toml"))
                .expect("TOML");
        let catalog = Catalog::cached();
        assert_eq!(catalog.fields, fields.field);
        assert_eq!(catalog.values, values.value);
        assert_eq!(catalog.functions, functions.function);
        assert_eq!(catalog.shortcuts, shortcuts.shortcut);
        assert_eq!(catalog.operators, operators.operator);
        assert_eq!(catalog.commands, commands.command);
    }

    #[test]
    fn cached_loads_every_catalogue() {
        let catalog = Catalog::cached();
        assert!(!catalog.fields.is_empty());
        assert!(!catalog.values.is_empty());
        assert!(!catalog.functions.is_empty());
        assert_eq!(catalog.shortcuts.len(), 12);
        assert!(!catalog.operators.is_empty());
        assert!(std::ptr::eq(catalog, Catalog::cached()));
    }

    #[test]
    fn lookups_read_the_indexes() {
        let catalog = Catalog::cached();
        assert_eq!(
            catalog.field("src.process.name").map(|f| f.ty.as_str()),
            Some("string")
        );
        assert!(catalog.field("src.Process.name").is_none());
        assert!(catalog.function("net_ipsubnet").is_some());
        assert!(catalog.function("NET_IPSUBNET").is_some());
        assert!(catalog.function("round").is_none());
        assert!(catalog.shortcut("HASH").is_some());
        assert!(catalog.shortcut("nope").is_none());
        assert!(catalog.operator("contains").is_some());
        assert!(catalog.operator("Contains").is_none());
    }

    /// A rule body calls the scalar functions; a hunt every kind, and a name can have several.
    #[test]
    fn a_function_is_looked_up_in_its_profile() {
        let catalog = Catalog::cached();
        assert!(catalog.function("count").is_none());
        assert!(!catalog.has_function("count", false));
        assert!(catalog.has_function("Count", true));
        assert!(catalog.has_function("lower", false) && catalog.has_function("lower", true));
        assert!(!catalog.has_function("nope", true));
        let kinds: Vec<FunctionKind> = catalog.functions_named("MIN").map(|f| f.kind).collect();
        assert_eq!(
            kinds,
            [
                FunctionKind::Scalar,
                FunctionKind::Aggregate,
                FunctionKind::Array
            ]
        );
        assert_eq!(
            catalog.function("min").map(|f| f.kind),
            Some(FunctionKind::Scalar)
        );
    }

    #[test]
    fn a_command_is_looked_up_in_any_case() {
        let catalog = Catalog::cached();
        assert!(catalog.command("Filter").is_some());
        assert!(catalog.command("head").is_none());
    }

    #[test]
    fn values_are_exact_or_folded() {
        let catalog = Catalog::cached();
        assert!(catalog.has_value("event.type", "Process Creation"));
        assert!(!catalog.has_value("event.type", "process creation"));
        assert!(!catalog.has_value("event.category", "Process Creation"));
        assert_eq!(
            catalog
                .folded_value("event.type", "process creation")
                .map(|v| v.value.as_str()),
            Some("Process Creation")
        );
        // An exact value is not a case slip, and an unknown one is not either.
        assert!(
            catalog
                .folded_value("event.type", "Process Creation")
                .is_none()
        );
        assert!(catalog.folded_value("event.type", "no such").is_none());
        assert!(catalog.folded_value("event.type", "PROCESS").is_none());
        assert!(catalog.values_of("event.category").count() > 5);
    }
}
