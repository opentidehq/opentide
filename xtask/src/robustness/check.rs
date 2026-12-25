//! The rules every row of the lists keeps.

use std::collections::BTreeSet;

use anyhow::{Context, Result};
use opentide_analysis::robustness::{Level, Lists, Set, Texts};

use serde::Deserialize;
use serde::de::IgnoredAny;

use super::said;

/// What no source may be. The first three are GPL-3.0, linked in the documentation and never
/// copied (RFC 0044, "Licences"). The others are somebody else's rules under licences that do not
/// allow this use, and they say what rules list, not what a program does.
const REFUSED: [&str; 6] = [
    "lolbas",
    "gtfobins",
    "loobins",
    "elastic/detection-rules",
    "sigmahq",
    "ultimateapplockerbypasslist",
];

/// The finding a set may give in place of `alternative_to_review`.
const OWN_CODE: &str = "alternative_missing";

/// What is wrong with the lists, in their order; empty when nothing is.
#[must_use]
pub fn problems(lists: &Lists) -> Vec<String> {
    let mut found = Vec::new();
    for (file, sets) in [
        ("programs", &lists.programs),
        ("operations", &lists.operations),
        ("places", &lists.places),
    ] {
        let mut seen = BTreeSet::new();
        for set in sets {
            let place = format!("{file}: {} ({})", set.name, where_of(set));
            if !seen.insert(place.clone()) {
                found.push(format!("{place}: there are two of it"));
            }
            found.extend(
                of_set(file, set)
                    .into_iter()
                    .map(|p| format!("{place}: {p}")),
            );
        }
    }
    let (mut names, mut forms) = (BTreeSet::new(), BTreeSet::new());
    let options = lists.options.iter().map(|o| ("option", &o.name, &o.forms));
    let aliases = lists
        .aliases
        .iter()
        .map(|a| ("alias", &a.command, &a.forms));
    for (what, name, of) in options.chain(aliases) {
        if !names.insert((what, name)) {
            found.push(format!("spellings: {name}: there are two of it"));
        }
        if of.is_empty() {
            found.push(format!("spellings: {name}: no form"));
        }
        for form in of {
            if !forms.insert((what, form)) {
                found.push(format!("spellings: {name}: `{form}` is there twice"));
            }
        }
    }
    let mut tools = BTreeSet::new();
    for tool in &lists.tools {
        let place = format!("spellings: {}, {}", tool.tool, tool.job);
        if !tools.insert(place.clone()) {
            found.push(format!("{place}: there are two of it"));
        }
        // `curl -o` and `curl -O` are two options.
        let mut own = BTreeSet::new();
        if let Some(form) = tool.forms.iter().find(|form| !own.insert(*form)) {
            found.push(format!("{place}: `{form}` is there twice"));
        }
        if tool.forms.is_empty() {
            found.push(format!("{place}: no form"));
        }
        found.extend(
            of_sources(&tool.sources)
                .into_iter()
                .map(|p| format!("{place}: {p}")),
        );
    }
    let mut fields = BTreeSet::new();
    for field in &lists.fields {
        if !fields.insert((field.schema, &field.name, &field.source, &field.event)) {
            found.push(format!(
                "fields: {} ({}) is there twice",
                field.name,
                said(&field.schema)
            ));
        }
    }
    let mut sources = BTreeSet::new();
    for source in &lists.sources {
        if !sources.insert((source.schema, &source.name)) {
            found.push(format!("fields: source {} is there twice", source.name));
        }
    }
    found
}

/// A table or key that no list reads, such as a mistyped `[[set]]`: the reader passes over it, so
/// its rows would be gone without a word.
///
/// # Errors
///
/// A file is not TOML, or holds such a table or key.
pub fn whole<T: AsRef<str>>(texts: &Texts<T>) -> Result<()> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Sets {
        #[serde(rename = "sets")]
        _sets: IgnoredAny,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Spellings {
        #[serde(rename = "prefixes")]
        _prefixes: IgnoredAny,
        #[serde(rename = "powershell")]
        _powershell: IgnoredAny,
        #[serde(rename = "options")]
        _options: IgnoredAny,
        #[serde(rename = "aliases")]
        _aliases: IgnoredAny,
        #[serde(rename = "tools")]
        _tools: IgnoredAny,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Fields {
        #[serde(rename = "fields")]
        _fields: IgnoredAny,
        #[serde(rename = "sources")]
        _sources: IgnoredAny,
    }
    toml::from_str::<Sets>(texts.programs.as_ref()).context("programs.toml")?;
    toml::from_str::<Sets>(texts.operations.as_ref()).context("operations.toml")?;
    toml::from_str::<Sets>(texts.places.as_ref()).context("places.toml")?;
    toml::from_str::<Spellings>(texts.spellings.as_ref()).context("spellings.toml")?;
    toml::from_str::<Fields>(texts.fields.as_ref()).context("fields.toml")?;
    Ok(())
}

/// The system or the log a set applies to, by its key in the file.
pub(super) fn where_of(set: &Set) -> String {
    let system = set.system.as_ref().map(said);
    system
        .or_else(|| set.log.as_ref().map(said))
        .unwrap_or_default()
}

fn of_set(file: &str, set: &Set) -> Vec<String> {
    let mut found = Vec::new();
    let operations = file == "operations";
    if set.log.is_some() != operations || set.system.is_some() == operations {
        found.push("an operation has a `log`, and every other set a `system`".to_owned());
    }
    if set.kind.is_some() != (file == "places") {
        found.push("a place has a `kind`, and no other set".to_owned());
    }
    match (set.level, set.names) {
        (Some(Level::Lookup), None) => {}
        (None, Some(names)) if (1..=set.core.len() + set.also.len()).contains(&names) => {}
        _ => found.push("`names` is a number of its members, and a lookup has none".to_owned()),
    }
    if set.code.as_deref().is_some_and(|code| code != OWN_CODE) {
        found.push(format!("a `code` is `{OWN_CODE}`, or left out"));
    }
    if set.core.is_empty() {
        found.push("no `core` member".to_owned());
    }
    let members: Vec<String> = set.core.iter().chain(&set.also).cloned().collect();
    if members.len() < 2 {
        found.push("a set has two members or more".to_owned());
    }
    if let Some(member) = twice(&members) {
        found.push(format!("`{member}` is there twice"));
    }
    found.extend(of_sources(&set.sources));
    found
}

fn of_sources(sources: &[String]) -> Vec<String> {
    let mut found = Vec::new();
    if sources.is_empty() {
        found.push("no source".to_owned());
    }
    if let Some(source) = twice(sources) {
        found.push(format!("`{source}` is there twice"));
    }
    for source in sources {
        let low = source.to_lowercase();
        // Boa's site has no https://.
        if !low.starts_with("https://") && !low.starts_with("http://") {
            found.push(format!("`{source}` is not an address"));
        }
        if let Some(refused) = REFUSED.iter().find(|name| low.contains(**name)) {
            found.push(format!("{source}: `{refused}` cannot be a source"));
        }
    }
    found
}

/// The first text that is there twice, whatever its letter case.
fn twice(of: &[String]) -> Option<&String> {
    let mut seen = BTreeSet::new();
    of.iter().find(|text| !seen.insert(text.to_lowercase()))
}
