//! The lists and Appendix A of RFC 0044, their first content: what differs,
//! and whether `changes.toml` says why.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use anyhow::{Context, Result, bail};
use opentide_analysis::robustness::{Level, Lists, Set};
use regex::Regex;
use serde::Deserialize;

use super::check::where_of;
use super::said;

/// A row's place: its file, its name, and its system, log, schema or job.
pub type Place = (String, String, String);

/// A row that differs from the appendix, and why.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Change {
    /// The file, without `.toml`.
    pub file: String,
    /// The row's name: a set's, an option's, a command's, a tool's or a field's.
    pub name: String,
    /// The set's system or log, the field's schema or the tool's job; empty
    /// for an option and an alias.
    #[serde(default)]
    pub system: String,
    /// The reason.
    pub why: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Changes {
    changes: Vec<Change>,
}

/// The changes that `text` writes down.
///
/// # Errors
///
/// It is not TOML, or has a key that a change does not.
pub fn changes(text: &str) -> Result<Vec<Change>> {
    Ok(toml::from_str::<Changes>(text)?.changes)
}

/// What is wrong between the lists, the appendix and the changes written down.
///
/// # Errors
///
/// A row of the appendix does not read, or its paragraph on Sysinternals is missing.
pub fn unexplained(lists: &Lists, appendix: &str, changes: &[Change]) -> Result<Vec<String>> {
    let (now, then) = (of_lists(lists), of_appendix(appendix)?);
    let mut said: BTreeMap<Place, &str> = BTreeMap::new();
    let mut found = Vec::new();
    for change in changes {
        let place = (
            change.file.clone(),
            change.name.clone(),
            change.system.clone(),
        );
        if change.why.trim().is_empty() {
            found.push(format!("{}: the change has no reason", show(&place)));
        }
        if said.insert(place.clone(), &change.why).is_some() {
            found.push(format!("{}: changed twice", show(&place)));
        }
    }
    let places: std::collections::BTreeSet<&Place> = now.keys().chain(then.keys()).collect();
    for place in places {
        let differs = now.get(place) != then.get(place);
        match (differs, said.remove(place).is_some()) {
            (true, false) => found.push(format!(
                "{} differs from Appendix A, and changes.toml does not say why",
                show(place)
            )),
            (false, true) => found.push(format!(
                "{} is as in Appendix A, and changes.toml says it changed",
                show(place)
            )),
            _ => {}
        }
    }
    for place in said.keys() {
        found.push(format!(
            "{} is in no list, and changes.toml names it",
            show(place)
        ));
    }
    Ok(found)
}

fn show((file, name, system): &Place) -> String {
    if system.is_empty() {
        format!("{file}: {name}")
    } else {
        format!("{file}: {name} ({system})")
    }
}

fn place(file: &str, name: &str, system: &str) -> Place {
    (file.to_owned(), name.to_owned(), system.to_owned())
}

/// What the appendix says of each row of the lists. The relation of a lookup, the `kind` of a
/// place, the `role` and `system` of a field, and the rows on one table or event are in its prose
/// or came later, so they are not in it.
fn of_lists(lists: &Lists) -> BTreeMap<Place, String> {
    let mut rows = BTreeMap::new();
    for (file, sets) in [
        ("programs", &lists.programs),
        ("operations", &lists.operations),
        ("places", &lists.places),
    ] {
        for set in sets {
            rows.insert(place(file, &set.name, &where_of(set)), of_set(set));
        }
    }
    for option in &lists.options {
        rows.insert(
            place("spellings", &option.name, ""),
            format!("{:?}", option.forms),
        );
    }
    for alias in &lists.aliases {
        rows.insert(
            place("spellings", &alias.command, ""),
            format!("{:?}", alias.forms),
        );
    }
    for tool in &lists.tools {
        let note = tool.note.as_deref().unwrap_or_default();
        rows.insert(
            place("spellings", &tool.tool, &tool.job),
            format!("{:?} {:?} {note}", tool.forms, tool.sources),
        );
    }
    for field in &lists.fields {
        if field.source.is_none() && field.event.is_none() {
            let note = field.note.as_deref().unwrap_or_default();
            rows.insert(
                place("fields", &field.name, &said(&field.schema)),
                format!("{} {note}", said(&field.writer)),
            );
        }
    }
    rows
}

fn of_set(set: &Set) -> String {
    let when = if set.level == Some(Level::Lookup) {
        "Look up".to_owned()
    } else {
        let own = if set.code.is_some() {
            ", its own code"
        } else {
            ""
        };
        format!(
            "{}{own}, {}",
            said(&set.relation),
            set.names.unwrap_or_default()
        )
    };
    let note = set.note.as_deref().unwrap_or_default();
    format!(
        "{when} {:?} {:?} {:?} {note}",
        set.core, set.also, set.sources
    )
}

/// The systems and logs of the appendix, by the lists' names.
const SYSTEMS: [(&str, &str); 14] = [
    ("Windows", "windows"),
    ("Linux", "linux"),
    ("macOS", "macos"),
    ("any system", "any"),
    ("AWS CloudTrail", "aws_cloudtrail"),
    ("Azure activity log", "azure_activity"),
    ("Entra audit log", "entra_audit"),
    ("GitHub audit log", "github_audit"),
    ("Google Cloud audit log", "gcp_audit"),
    ("Key Vault log", "azure_key_vault"),
    ("Kubernetes audit log", "kubernetes_audit"),
    ("Microsoft 365 audit log", "m365_audit"),
    ("Okta system log", "okta_system"),
    ("Windows event log", "windows_event_log"),
];

const SCHEMAS: [(&str, &str); 10] = [
    ("CrowdStrike Falcon", "crowdstrike"),
    ("Datadog", "datadog"),
    ("ECS", "ecs"),
    ("Exabeam", "exabeam"),
    ("Falco", "falco"),
    ("Google UDM", "udm"),
    ("Microsoft tables", "microsoft"),
    ("SentinelOne", "sentinel_one"),
    ("Sigma and Sysmon", "sigma"),
    ("Splunk CIM", "splunk_cim"),
];

const WRITERS: [(&str, &str); 4] = [
    ("The attacker types it", "freely"),
    (
        "The attacker picks it by renaming, copying or choosing a folder",
        "renaming",
    ),
    (
        "The attacker has it after taking over that account, host or address",
        "account",
    ),
    ("The platform sets it", "platform"),
];

fn ours(of: &[(&str, &'static str)], theirs: &str) -> Result<&'static str> {
    of.iter()
        .find(|(name, _)| *name == theirs)
        .map(|(_, name)| *name)
        .with_context(|| format!("Appendix A: what is `{theirs}`?"))
}

fn of_appendix(text: &str) -> Result<BTreeMap<Place, String>> {
    let mut rows = BTreeMap::new();
    let mut notes = Vec::new();
    let mut section = "";
    let mut table = String::new();
    for line in text.lines() {
        if let Some(heading) = line.strip_prefix("### ") {
            section = match heading.split(' ').next() {
                Some("A.1") => "programs",
                Some("A.3") => "operations",
                Some("A.4") => "places",
                _ => "",
            };
        }
        let Some(row) = line.strip_prefix("| ").and_then(|l| l.strip_suffix(" |")) else {
            if !line.starts_with('|') {
                table.clear();
            }
            continue;
        };
        let cells: Vec<&str> = row.split(" | ").collect();
        if table.is_empty() {
            cells
                .first()
                .copied()
                .unwrap_or_default()
                .clone_into(&mut table);
            continue;
        }
        match (table.as_str(), cells.as_slice()) {
            ("Set", [set, system, when, core, also]) => {
                let (name, source, note) = linked(set)?;
                rows.insert(
                    place(section, &name, ours(&SYSTEMS, system)?),
                    format!(
                        "{when} {:?} {:?} {:?} {note}",
                        names(core),
                        names(also),
                        [source]
                    ),
                );
            }
            ("Option" | "PowerShell command", [name, forms]) => {
                let name = names(name).concat();
                rows.insert(place("spellings", &name, ""), format!("{:?}", names(forms)));
            }
            ("Tool", [tool, to, forms]) => {
                let (name, source, _) = linked(tool)?;
                let (job, note) = to.split_once(". ").unwrap_or((to, ""));
                rows.insert(
                    place("spellings", &name, job),
                    format!("{:?} {:?} {note}", names(forms), [source]),
                );
            }
            ("Schema", [schema, writer, fields]) => {
                let (schema, writer) = (ours(&SCHEMAS, schema)?, ours(&WRITERS, writer)?);
                for field in names(fields) {
                    rows.insert(place("fields", &field, schema), format!("{writer} "));
                }
            }
            ("Field", [field, note]) => {
                notes.push((names(field).concat(), note.replace('`', "")));
            }
            ("Project", _) => {}
            _ => bail!("Appendix A: a row of `{table}` that does not read: {line}"),
        }
    }
    sysinternals(text, &mut rows)?;
    for (field, note) in notes {
        // A name in two schemas is the first one's, as Appendix A orders them.
        let schema = SCHEMA_ORDER
            .iter()
            .find(|schema| rows.contains_key(&place("fields", &field, schema)))
            .with_context(|| format!("Appendix A: a note on `{field}`, which no schema has"))?;
        if let Some(row) = rows.get_mut(&place("fields", &field, schema)) {
            row.push_str(note.trim_end_matches('.'));
        }
    }
    Ok(rows)
}

const SCHEMA_ORDER: [&str; 4] = ["ecs", "sigma", "microsoft", "splunk_cim"];

/// The paragraph on the tools with a 64-bit build.
fn sysinternals(text: &str, rows: &mut BTreeMap<Place, String>) -> Result<()> {
    let (_, from) = text
        .split_once("**Sysinternals.**")
        .context("Appendix A: no paragraph on Sysinternals")?;
    let paragraph = from.split("\n\n").next().unwrap_or_default();
    for name in names(paragraph) {
        let Some(stem) = name.strip_suffix(".exe").filter(|stem| !stem.is_empty()) else {
            continue;
        };
        let (core, also): (_, [String; 0]) = ([name.clone(), format!("{stem}64.exe")], []);
        rows.insert(
            place("programs", &format!("Sysinternals {stem}"), "windows"),
            format!(
                "same, 1 {core:?} {also:?} {:?} ",
                [super::sync::SYSINTERNALS]
            ),
        );
    }
    Ok(())
}

/// The parts of `[name](source). Note`.
fn linked(cell: &str) -> Result<(String, String, String)> {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern")]
    let pattern = PATTERN.get_or_init(|| {
        Regex::new(r"^\[(.*?)\]\((\S+)\)(?:\. (.*))?$").expect("the pattern compiles")
    });
    let of = pattern
        .captures(cell)
        .with_context(|| format!("Appendix A: no link in `{cell}`"))?;
    let part = |i: usize| of.get(i).map_or("", |m| m.as_str());
    let note = part(3).trim_end_matches('.');
    let note = note.replace("&lt;", "<").replace("&gt;", ">");
    Ok((part(1).to_owned(), part(2).to_owned(), note))
}

/// The names between backticks.
fn names(cell: &str) -> Vec<String> {
    cell.split('`')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect()
}
