//! The rows of the KQL catalogs (`data/catalogs/kql/core`, `sentinel`, `defender`): operators,
//! functions, plugins, types, options, and the hand-written tables and columns.
//!
//! Shared by the crate (`lib.rs` builds a [`Catalog`](super::Catalog) from them) and by its build
//! script (`#[path]`), which reads the TOML once and stores the rows pre-parsed (postcard, then
//! zstd, #1743): the first KQL query of a process used to parse them, about a third of its first
//! answer. This file depends on `serde`, `std` and the crate's `catalog_model` and on nothing else.

use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParamRow {
    pub name: String,
    #[serde(default)]
    pub docs: Option<String>,
    #[serde(default)]
    pub required: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OperatorRow {
    pub name: String,
    pub kind: String,
    pub docs: Option<String>,
    pub warning: Option<String>,
    pub citation: Option<String>,
    pub signature: Option<String>,
    #[serde(default)]
    pub parameters: Vec<ParamRow>,
    #[serde(default)]
    pub alias_of: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionRow {
    pub name: String,
    pub signature: Option<String>,
    pub docs: Option<String>,
    pub kind: Option<String>,
    pub citation: Option<String>,
    #[serde(default)]
    pub parameters: Vec<ParamRow>,
    /// The function that replaces this deprecated alias.
    #[serde(default)]
    pub deprecated: Option<String>,
    /// The one dialect that has the function (`defender`: advanced hunting's own,
    /// `data/catalogs/kql/defender/functions.toml`); `None` for Kusto's, which every dialect has.
    #[serde(default)]
    pub profile: Option<String>,
    /// How Kusto names the column of a call left unnamed (`extend
    /// tostring(A)`, `summarize by strlen(A)`): `argument`, its first
    /// argument's name (`A`); `name_and_argument`, the function's name and
    /// it (`strlen_A`); `prefix_and_argument`, [`Self::column_prefix`] and it
    /// (`type_A`); `prefix`, the prefix alone; `only_argument`, the argument's
    /// name when it is the only one; `argument_value`, the first argument's
    /// string value (`column_ifexists("A", 0)`). `None`: `Column1` (#3445).
    #[serde(default)]
    pub column: Option<ColumnName>,
    /// The prefix of `prefix_and_argument` and `prefix` ([`Self::column`]).
    #[serde(default)]
    pub column_prefix: Option<String>,
}

/// How Kusto names the column of a call left unnamed ([`FunctionRow::column`],
/// #3445). A word, not a string, so that the catalog's rows hold no
/// allocation for it and a misspelt one fails the build.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ColumnName {
    /// The first argument's name: `tostring(A)` is `A`.
    Argument,
    /// The function's name and the first argument's: `strlen(A)` is `strlen_A`.
    NameAndArgument,
    /// [`FunctionRow::column_prefix`] and the first argument's name:
    /// `gettype(A)` is `type_A`.
    PrefixAndArgument,
    /// [`FunctionRow::column_prefix`] alone.
    Prefix,
    /// The argument's name when it is the only one; otherwise `ColumnN`.
    OnlyArgument,
    /// The first argument's string value: `column_ifexists("A", 0)` is `A`.
    ArgumentValue,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScalarOperatorRow {
    pub name: String,
    pub docs: Option<String>,
    pub citation: Option<String>,
    /// The operator that replaces this legacy spelling (`containscs` → `contains_cs`).
    #[serde(default)]
    pub deprecated: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PluginRow {
    pub name: String,
    pub docs: Option<String>,
    pub citation: Option<String>,
    pub warning: Option<String>,
    pub signature: Option<String>,
    #[serde(default)]
    pub parameters: Vec<ParamRow>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TypeRow {
    pub name: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TableRow {
    pub name: String,
    pub profile: Option<String>,
    pub category: Option<String>,
    pub docs: Option<String>,
    pub citation: Option<String>,
    /// The catalog lists the table's documented columns (the Azure Monitor
    /// Logs reference has the table). A near miss of one is a typo.
    #[serde(default)]
    pub documented: bool,
    /// The workspace declares the table with its columns in
    /// `visibility.toml` ([`Catalog::for_workspace`](super::Catalog::for_workspace)).
    #[serde(skip)]
    pub declared: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ColumnRow {
    /// The table's name, one allocation shared by its columns (#1071).
    pub table: Arc<str>,
    /// `sentinel` or `defender`, shared by the profile's columns.
    pub profile: Option<Arc<str>>,
    /// The column's name, shared with the reference's column it comes from.
    pub name: Arc<str>,
    /// Its Kusto type, shared by every column of that type
    /// ([`catalog::kusto_type`](super::catalog::kusto_type)).
    #[serde(
        default,
        rename = "type",
        deserialize_with = "super::catalog_model::interned_optional_type"
    )]
    pub type_name: Option<Arc<str>>,
    /// The column's description (Markdown): hand-written, or the first
    /// sentence of the Azure Monitor Logs reference's, shared with the
    /// reference ([`catalog::azure_monitor`](super::catalog::azure_monitor)) and every profile (#1071).
    pub docs: Option<Arc<str>>,
    /// The table's reference page, shared by its columns.
    pub citation: Option<Arc<str>>,
    /// Added from the Azure Monitor Logs reference
    /// (`data/catalogs/kql/azure-monitor/tables.toml`), not the hand-written catalog.
    #[serde(skip)]
    pub from_reference: bool,
    /// Added from the generated advanced hunting schema (`data/catalogs/kql/defender/schema.toml`):
    /// no other source lists the column. The reference pages' names differ in case from the
    /// service's for about 0.85% of them (`LogonID` for `LogonId`), so a name that differs from
    /// one only in case is not reported as unknown (`kql_unknown_column`, #4136). Stored in the
    /// pre-parsed rows, where the build script merges the schema (unlike `from_reference`, which
    /// the crate sets when it reads the reference).
    #[serde(default)]
    pub from_schema: bool,
    /// Listed in `visibility.toml` (`[[logsources.columns]]`): a column the
    /// catalog lacks, or one whose type and description the workspace
    /// replaces ([`Catalog::for_workspace`](super::Catalog::for_workspace)).
    #[serde(skip)]
    pub declared: bool,
}

/// A table of the generated advanced hunting schema
/// (`data/catalogs/kql/defender/schema.toml`): the reference page its columns were read from.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SchemaTableRow {
    pub name: String,
    /// The table's advanced hunting reference page.
    pub page: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OperatorOption {
    pub operator: String,
    pub name: String,
    pub kind: Option<String>,
    #[serde(default)]
    pub values: Vec<String>,
    pub docs: Option<String>,
    pub citation: Option<String>,
    pub signature: Option<String>,
    /// Where the option is typed: `equals` (`name=`), `value` (bare enum),
    /// `token` (bare keyword in the operator prefix), `alongside` (offered with
    /// ordinary completions for the rest of the clause).
    #[serde(default)]
    pub place: Option<String>,
    /// When set, values complete inside `operator(` at this zero-based argument.
    #[serde(default)]
    pub parameter_index: Option<u32>,
    /// An `enum` option's values compare ignoring case (`hint.strategy`), as
    /// Kusto compares them.
    #[serde(default)]
    pub ignore_case: bool,
    /// An `enum` option takes a number too (`hint.concurrency=4`).
    #[serde(default)]
    pub numbers: bool,
}

/// A profile's hand-written tables and columns: [`Catalog::with_profile`](super::Catalog::with_profile)
/// starts from them (`Sentinel` has the Sentinel rows and the Defender rows, `Defender` the
/// Defender ones), and the lazily read reference columns come after.
///
/// Where a hand-written column's type disagrees with the reference's for the same column of the
/// same table, neither is trusted for type checks: its type is dropped. The reference's types are
/// what `reference_type(table, column)` says, `None` for a table the reference lists no columns of
/// or a column it does not have. Settled here, once, because it reads the reference's columns of
/// every table that has a hand-written one, which a catalog no longer reads in full (#1767). A
/// column written twice settles its last row, the one a lookup by `(table, name)` finds.
///
/// `schema` is the generated advanced hunting schema (`schema.toml`: every Defender table's
/// column names and types, no descriptions), merged under the Defender dialect only (`sentinel`
/// false): it supplies the columns neither the hand-written file nor the reference has, so that a
/// table with neither (`EntraIdSignInEvents`, `ExposureGraphNodes`) is documented too. A column
/// the hand-written file has keeps its row and its docs, one the reference has keeps the
/// reference's (its docs and its type, which the reference's generator reads from the service
/// where the pages sometimes name a JSON column `string`): the schema's row is dropped, and so
/// is one that differs from such a column only in case (`LogonID` beside the service's
/// `LogonId`). `reference_has` says whether the reference lists a column of a table, ignoring
/// case. Every table the schema lists is documented. Only the types [`trusted_page_type`] keeps
/// stay on the schema's rows.
#[allow(
    dead_code,
    reason = "the crate's build script calls it and the crate's tests; the crate itself reads the rows it wrote"
)]
pub fn profile_rows(
    sentinel: bool,
    sentinel_rows: (Vec<TableRow>, Vec<ColumnRow>),
    defender_rows: (Vec<TableRow>, Vec<ColumnRow>),
    schema: (Vec<SchemaTableRow>, Vec<ColumnRow>),
    reference_type: impl Fn(&str, &str) -> Option<Arc<str>>,
    reference_has: impl Fn(&str, &str) -> bool,
) -> (Vec<TableRow>, Vec<ColumnRow>) {
    let mut tables = Vec::new();
    let mut columns = Vec::new();
    if sentinel {
        tables.extend(sentinel_rows.0);
        columns.extend(sentinel_rows.1);
    }
    let (defender_tables, defender_columns) = defender_rows;
    for table in defender_tables {
        if !tables.iter().any(|t: &TableRow| t.name == table.name) {
            tables.push(table);
        }
    }
    columns.extend(defender_columns);
    let mut last: std::collections::HashMap<(Arc<str>, Arc<str>), usize> =
        std::collections::HashMap::new();
    for (i, column) in columns.iter().enumerate() {
        last.insert((Arc::clone(&column.table), Arc::clone(&column.name)), i);
    }
    for ((table, name), i) in last {
        if let Some(listed) = reference_type(&table, &name)
            && let Some(column) = columns.get_mut(i)
            && column.type_name.as_deref() != Some(&*listed)
        {
            column.type_name = None;
        }
    }
    if !sentinel {
        merge_schema(&mut tables, &mut columns, schema, &reference_has);
    }
    (tables, columns)
}

/// The type a column of the generated schema keeps: `datetime` and `bool`, the types the pages
/// never gave wrongly where the curated file or the Azure Monitor reference (read from the
/// service) also types the column (64 and 37 columns at #4136). The pages' other types are wrong
/// often enough to make `kql_type_mismatch`, an error, report valid queries: a JSON column
/// typed `string` (`AdditionalFields`, `IPAddresses`), a number typed `string`
/// (`DeviceTvmSoftwareVulnerabilitiesKB.CvssScore`), a string typed `int` or `long` (`Port`,
/// `AccountTenantId`), 29 of the 1,121 both type (no `guid` column was in both). Such a column
/// is known by name, its type unchecked.
#[allow(
    dead_code,
    reason = "the crate's build script calls it and the crate's tests; the crate itself reads the rows it wrote"
)]
pub fn trusted_page_type(type_name: Option<Arc<str>>) -> Option<Arc<str>> {
    type_name.filter(|t| matches!(&**t, "datetime" | "bool"))
}

/// The generated schema's columns that `columns` lacks and the reference does not have (in any
/// case), added with the table's page as citation, no docs and only a [`trusted_page_type`];
/// every table the schema lists is documented.
fn merge_schema(
    tables: &mut [TableRow],
    columns: &mut Vec<ColumnRow>,
    (schema_tables, schema_columns): (Vec<SchemaTableRow>, Vec<ColumnRow>),
    reference_has: &impl Fn(&str, &str) -> bool,
) {
    let profile: Arc<str> = Arc::from("defender");
    let pages: std::collections::HashMap<&str, Arc<str>> = schema_tables
        .iter()
        .map(|table| (table.name.as_str(), Arc::from(table.page.as_str())))
        .collect();
    let mut have: std::collections::HashSet<(Arc<str>, String)> = columns
        .iter()
        .map(|column| (Arc::clone(&column.table), column.name.to_lowercase()))
        .collect();
    for mut column in schema_columns {
        let key = (Arc::clone(&column.table), column.name.to_lowercase());
        if have.contains(&key) || reference_has(&column.table, &column.name) {
            continue;
        }
        have.insert(key);
        column.profile = Some(Arc::clone(&profile));
        column.from_schema = true;
        column.citation = pages.get(&*column.table).cloned();
        column.type_name = trusted_page_type(column.type_name.take());
        columns.push(column);
    }
    for table in tables {
        if pages.contains_key(table.name.as_str()) {
            table.documented = true;
        }
    }
}
