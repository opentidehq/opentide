//! The lists the evasion lints read (`specs/evasion.md`, "The lists"): what a
//! query cannot say about programs, audit events, places, options and fields.
//!
//! The files are `data/catalogs/robustness/*.toml`, whose README says what each
//! key means. `cargo xtask robustness check` holds them to their rules, and
//! `cargo xtask robustness sync` compares them with their sources.

use std::sync::OnceLock;

use opentide_core::catalog::{CatalogError, array_items, compiled_in, preamble};
use serde::{Deserialize, Serialize};

/// A folder of the repository, and in it one file per list.
pub const FOLDER: &str = "data/catalogs/robustness";

/// An operating system.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum System {
    Windows,
    Linux,
    Macos,
    /// A set whose members are found on more than one.
    Any,
}

/// The log an operation is written to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Log {
    AwsCloudtrail,
    AzureActivity,
    AzureKeyVault,
    EntraAudit,
    GcpAudit,
    GithubAudit,
    KubernetesAudit,
    M365Audit,
    OktaSystem,
    WindowsEventLog,
}

/// How the members of a set belong together.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Relation {
    /// One thing under several names.
    Same,
    /// A drop-in replacement.
    Swap,
    /// The first member starts the others.
    Starts,
    /// Names that are links on Linux.
    Link,
    /// Different ways to do one job.
    Job,
}

/// Whether a set may give a finding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Level {
    /// Never: an agent or the editor asks for it.
    Lookup,
}

/// What the members of a set of `places` are.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Address,
    /// A file type, with its dot.
    Extension,
    /// A folder or a file: a whole path, or the part of one that names it.
    Path,
    Port,
    Registry,
}

/// Names that belong together.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Set {
    pub name: String,
    /// The system it applies to: every set but an operation's has one.
    pub system: Option<System>,
    /// The log it applies to: an operation's set has one, and no other.
    pub log: Option<Log>,
    /// What its members are: a place's set has one, and no other.
    pub kind: Option<Kind>,
    pub relation: Relation,
    pub level: Option<Level>,
    /// How many members a rule names before the lint speaks; none for a lookup.
    pub names: Option<usize>,
    /// The finding's code, where it is not `alternative_to_review`.
    pub code: Option<String>,
    /// The members a rule on this subject is expected to name.
    pub core: Vec<String>,
    /// Every other known member.
    #[serde(default)]
    pub also: Vec<String>,
    /// Where it can be read that the members belong together.
    pub sources: Vec<String>,
    pub note: Option<String>,
}

/// The ways to write one option of PowerShell.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Opt {
    pub name: String,
    /// Without the character before it ([`Lists::prefixes`]).
    pub forms: Vec<String>,
}

/// The other names of one PowerShell command.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Alias {
    pub command: String,
    pub forms: Vec<String>,
}

/// The ways to ask one tool for one thing.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tool {
    pub tool: String,
    /// What the forms ask it to do.
    pub job: String,
    pub forms: Vec<String>,
    pub sources: Vec<String>,
    pub note: Option<String>,
}

/// The names a source gives its fields.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Schema {
    Crowdstrike,
    Datadog,
    Ecs,
    Exabeam,
    Falco,
    Microsoft,
    SentinelOne,
    /// Sigma's own names, which are Sysmon's.
    Sigma,
    SplunkCim,
    /// Google's Unified Data Model.
    Udm,
}

/// Who writes a field.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Writer {
    /// The attacker types it.
    Freely,
    /// The attacker picks it by renaming, copying or choosing a folder.
    Renaming,
    /// The attacker has it after taking over that account, host or address.
    Account,
    /// The platform sets it.
    Platform,
}

/// What a field holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Role {
    CommandLine,
    /// The command line, split.
    Arguments,
    ProgramName,
    ProgramPath,
    ParentCommandLine,
    ParentArguments,
    ParentName,
    ParentPath,
    /// The file name its maker gave the program.
    OriginalName,
    /// The process that really started it, whatever parent it names.
    Creator,
    /// What happened: an event's name or number.
    Operation,
    /// A file, folder, registry key or pipe that is acted on.
    Path,
    Extension,
    Host,
    User,
}

/// Who writes a field, and what it holds.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Field {
    pub schema: Schema,
    pub name: String,
    /// The one log source the row is about; it wins over the row without one.
    pub source: Option<String>,
    /// The one event the row is about; it wins over the row without one.
    pub event: Option<String>,
    pub writer: Writer,
    pub role: Option<Role>,
    /// The system it is filled on, where there is only one.
    pub system: Option<System>,
    pub note: Option<String>,
}

/// A log source that one system writes.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    pub schema: Schema,
    /// As a query names it; `*` is any run of characters.
    pub name: String,
    pub system: System,
}

/// The text of each file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Texts<T> {
    pub programs: T,
    pub operations: T,
    pub places: T,
    pub spellings: T,
    pub fields: T,
}

/// The five lists.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lists {
    pub programs: Vec<Set>,
    pub operations: Vec<Set>,
    pub places: Vec<Set>,
    /// The characters PowerShell takes before an option.
    pub prefixes: Vec<String>,
    /// The commit of PowerShell that `options` and `aliases` were read from.
    pub powershell: String,
    pub options: Vec<Opt>,
    pub aliases: Vec<Alias>,
    pub tools: Vec<Tool>,
    pub fields: Vec<Field>,
    pub sources: Vec<Source>,
}

/// What `spellings.toml` says before its first table.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Spellings {
    prefixes: Vec<String>,
    powershell: String,
}

impl Lists {
    /// The lists compiled in, read once per process.
    // unproved(no-decision): it hands the compiled-in files to `read` and keeps the answer
    #[must_use]
    pub fn cached() -> &'static Self {
        static LISTS: OnceLock<Lists> = OnceLock::new();
        LISTS.get_or_init(|| {
            compiled_in(
                FOLDER,
                Self::read(&Texts {
                    programs: opentide_dataset::text!("data/catalogs/robustness/programs.toml"),
                    operations: opentide_dataset::text!("data/catalogs/robustness/operations.toml"),
                    places: opentide_dataset::text!("data/catalogs/robustness/places.toml"),
                    spellings: opentide_dataset::text!("data/catalogs/robustness/spellings.toml"),
                    fields: opentide_dataset::text!("data/catalogs/robustness/fields.toml"),
                }),
            )
        })
    }

    /// The lists that `texts` hold.
    ///
    /// # Errors
    ///
    /// A text is not in the form of a catalog, or an item has a key or a value
    /// that the lists do not know.
    // unproved(no-decision): it only names the file and the table of each list. `array_items`
    // reads them, and leaves out a table with a name it was not asked for
    pub fn read<T: AsRef<str>>(texts: &Texts<T>) -> Result<Self, CatalogError> {
        let spellings = texts.spellings.as_ref();
        let Spellings {
            prefixes,
            powershell,
        } = preamble(spellings)?;
        Ok(Self {
            programs: array_items(texts.programs.as_ref(), "sets")?,
            operations: array_items(texts.operations.as_ref(), "sets")?,
            places: array_items(texts.places.as_ref(), "sets")?,
            prefixes,
            powershell,
            options: array_items(spellings, "options")?,
            aliases: array_items(spellings, "aliases")?,
            tools: array_items(spellings, "tools")?,
            fields: array_items(texts.fields.as_ref(), "fields")?,
            sources: array_items(texts.fields.as_ref(), "sources")?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(name: &str) -> String {
        match name {
            "programs" => include_str!("../../../data/catalogs/robustness/programs.toml"),
            "operations" => include_str!("../../../data/catalogs/robustness/operations.toml"),
            "places" => include_str!("../../../data/catalogs/robustness/places.toml"),
            "spellings" => include_str!("../../../data/catalogs/robustness/spellings.toml"),
            _ => include_str!("../../../data/catalogs/robustness/fields.toml"),
        }
        .to_owned()
    }

    fn texts() -> Texts<String> {
        Texts {
            programs: text("programs"),
            operations: text("operations"),
            places: text("places"),
            spellings: text("spellings"),
            fields: text("fields"),
        }
    }

    /// ADR 0013: what the loader reads item by item is what `toml` reads of
    /// each whole file, and every file has its own list.
    #[test]
    fn the_lists_are_their_files() {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Sets {
            sets: Vec<Set>,
        }
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Whole {
            prefixes: Vec<String>,
            powershell: String,
            options: Vec<Opt>,
            aliases: Vec<Alias>,
            tools: Vec<Tool>,
        }
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Fields {
            fields: Vec<Field>,
            sources: Vec<Source>,
        }
        let sets = |name: &str| toml::from_str::<Sets>(&text(name)).expect("sets").sets;
        let spellings: Whole = toml::from_str(&text("spellings")).expect("spellings");
        let fields: Fields = toml::from_str(&text("fields")).expect("fields");
        let whole = Lists {
            programs: sets("programs"),
            operations: sets("operations"),
            places: sets("places"),
            prefixes: spellings.prefixes,
            powershell: spellings.powershell,
            options: spellings.options,
            aliases: spellings.aliases,
            tools: spellings.tools,
            fields: fields.fields,
            sources: fields.sources,
        };
        assert_eq!(*Lists::cached(), whole);
        assert_eq!(Lists::read(&texts()), Ok(whole));
    }

    #[test]
    fn an_unknown_key_is_refused_in_every_file() {
        let bad = |change: fn(&mut Texts<String>) -> &mut String| {
            let mut of = texts();
            change(&mut of).push_str("nobody = 1\n");
            Lists::read(&of).expect_err("an unknown key").why
        };
        for why in [
            bad(|t| &mut t.programs),
            bad(|t| &mut t.operations),
            bad(|t| &mut t.places),
            bad(|t| &mut t.spellings),
            bad(|t| &mut t.fields),
        ] {
            assert!(why.contains("nobody"), "{why}");
        }
        let mut of = texts();
        of.spellings.insert_str(0, "nobody = 1\n");
        let why = Lists::read(&of).expect_err("an unknown key").why;
        assert!(why.contains("nobody"), "{why}");
    }
}
