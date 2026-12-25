//! The imported lists and their sources: PowerShell's option parser and alias
//! table, the operations of the AWS SDK, and the Sysinternals downloads.
//!
//! What a source has and a list lacks is written into the list. What a list
//! has and its source lacks is only said, because a name an old version takes
//! still works there: a person decides.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use anyhow::{Result, ensure};
use opentide_analysis::robustness::{Lists, Log, Texts};
use regex::Regex;

use super::appendix::Change;

/// Where the Sysinternals tools are downloaded, one file a line.
pub const SYSINTERNALS: &str = "https://live.sysinternals.com/";

/// Options that PowerShell starts itself with, for remoting and tests: nobody types them.
const INTERNAL: [&str; 10] = [
    "isswait",
    "namedpipeservermode",
    "noprofileloadtime",
    "removeworkingdirectorytrailingcharacter",
    "servermode",
    "socketservermode",
    "sshservermode",
    "token",
    "utctimestamp",
    "v2socketservermode",
];

/// Aliases of Windows PowerShell 5.1 that PowerShell 7 dropped.
const ONLY_IN_5_1: [&str; 2] = ["curl", "wget"];

/// What the sources hold.
#[derive(Debug, Clone, Default)]
pub struct Upstream {
    /// PowerShell's commit.
    pub powershell: String,
    /// `CommandLineParameterParser.cs`.
    pub parser: String,
    /// `InitialSessionState.cs`.
    pub session: String,
    /// The operations of every service of botocore.
    pub operations: BTreeSet<String>,
    /// The page [`SYSINTERNALS`].
    pub sysinternals: String,
}

/// What a comparison found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    /// The files, with what the sources have more.
    pub texts: Texts<String>,
    /// The rows that changed, for `changes.toml`.
    pub changes: Vec<Change>,
    /// What a list has and its source no longer does.
    pub gone: Vec<String>,
}

/// Compares the lists with their sources.
///
/// # Errors
///
/// The files do not read, or a source has so little that its reader must have
/// stopped understanding it.
pub fn compare(texts: &Texts<String>, upstream: &Upstream) -> Result<Outcome> {
    let lists = Lists::read(texts)?;
    let mut out = Outcome {
        texts: texts.clone(),
        changes: Vec::new(),
        gone: Vec::new(),
    };
    powershell(&lists, upstream, &mut out)?;
    ensure!(
        upstream.operations.len() >= 1000,
        "botocore has {} operations: its layout must have changed",
        upstream.operations.len()
    );
    for set in lists
        .operations
        .iter()
        .filter(|s| s.log == Some(Log::AwsCloudtrail))
    {
        for name in set.core.iter().chain(&set.also) {
            if !upstream.operations.contains(name) {
                out.gone
                    .push(format!("botocore has no `{name}` ({})", set.name));
            }
        }
    }
    sysinternals(&lists, upstream, &mut out)?;
    Ok(out)
}

fn powershell(lists: &Lists, upstream: &Upstream, out: &mut Outcome) -> Result<()> {
    let options = options(&upstream.parser);
    let aliases = aliases(&upstream.session);
    ensure!(
        options.len() >= 20 && aliases.len() >= 80,
        "PowerShell has {} options and {} aliases: its layout must have changed",
        options.len(),
        aliases.len()
    );
    let had = |rows: Vec<(&String, &Vec<String>)>| -> BTreeMap<String, Vec<String>> {
        rows.into_iter()
            .map(|(name, forms)| (name.clone(), forms.clone()))
            .collect()
    };
    let changed = out.changes.len();
    for (array, key, ours, theirs) in [
        (
            "options",
            "name",
            had(lists.options.iter().map(|o| (&o.name, &o.forms)).collect()),
            options,
        ),
        (
            "aliases",
            "command",
            had(lists
                .aliases
                .iter()
                .map(|a| (&a.command, &a.forms))
                .collect()),
            aliases,
        ),
    ] {
        for (name, forms) in &theirs {
            let have = ours.get(name).cloned().unwrap_or_default();
            let new: Vec<&String> = forms.iter().filter(|f| !have.contains(f)).collect();
            if new.is_empty() {
                continue;
            }
            let all: Vec<String> = have.iter().chain(new.iter().copied()).cloned().collect();
            let item = format!(
                "[[{array}]]\n{key} = {}\n{}",
                quoted(name),
                listed("forms", &all)
            );
            let of = &mut out.texts.spellings;
            *of = put(of, array, &format!("{key} = {}", quoted(name)), &item);
            out.changes.push(Change {
                file: "spellings".to_owned(),
                name: name.clone(),
                system: String::new(),
                why: format!("PowerShell takes more at {}.", short(&upstream.powershell)),
            });
        }
        for (name, forms) in &ours {
            for form in forms {
                let there = theirs.get(name).is_some_and(|t| t.contains(form));
                if !there && !ONLY_IN_5_1.contains(&form.as_str()) {
                    out.gone
                        .push(format!("PowerShell has no `{form}` for `{name}`"));
                }
            }
        }
    }
    if out.changes.len() > changed {
        let of = &mut out.texts.spellings;
        *of = of.replace(&lists.powershell, &upstream.powershell);
    }
    Ok(())
}

fn short(commit: &str) -> &str {
    commit.get(..7).unwrap_or(commit)
}

/// Each option that `MatchSwitch(key, "whole", "shortest")` reads, with every form it takes: the
/// beginnings of `whole` that are as long as `shortest`.
fn options(source: &str) -> BTreeMap<String, Vec<String>> {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern")]
    let pattern = PATTERN.get_or_init(|| {
        Regex::new(r#"MatchSwitch\(\w+, "([a-z0-9]+)", "([a-z0-9]+)"\)"#)
            .expect("the pattern compiles")
    });
    let mut found = BTreeMap::new();
    // One line is one option, under its name and its abbreviation.
    for line in source.lines() {
        let mut whole = "";
        let mut forms: Vec<String> = Vec::new();
        for (_, [name, shortest]) in pattern.captures_iter(line).map(|c| c.extract()) {
            if name.len() > whole.len() {
                whole = name;
            }
            // The names are ASCII: the pattern takes no other.
            for form in (shortest.len()..=name.len()).filter_map(|end| name.get(..end)) {
                if !forms.iter().any(|known| known == form) {
                    forms.push(form.to_owned());
                }
            }
        }
        if !whole.is_empty() && !INTERNAL.contains(&whole) {
            found.insert(format!("-{whole}"), forms);
        }
    }
    found
}

/// Each command that a `SessionStateAliasEntry("alias", "command", …)` names, with its aliases.
fn aliases(source: &str) -> BTreeMap<String, Vec<String>> {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern")]
    let pattern = PATTERN.get_or_init(|| {
        Regex::new(r#"new\s+SessionStateAliasEntry\(\s*"([^"]+)"\s*,\s*"([^"]+)""#)
            .expect("the pattern compiles")
    });
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (_, [alias, command]) in pattern.captures_iter(source).map(|c| c.extract()) {
        let forms = found.entry(command.to_owned()).or_default();
        if !forms.iter().any(|form| form == alias) {
            forms.push(alias.to_owned());
        }
    }
    found
}

fn sysinternals(lists: &Lists, upstream: &Upstream, out: &mut Outcome) -> Result<()> {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern")]
    let pattern = PATTERN
        .get_or_init(|| Regex::new(r"(?i)>([a-z0-9]+)\.exe<").expect("the pattern compiles"));
    let there: BTreeSet<String> = pattern
        .captures_iter(&upstream.sysinternals)
        .map(|c| c.extract::<1>().1[0].to_lowercase())
        .collect();
    let both: BTreeSet<&str> = there
        .iter()
        .filter_map(|name| name.strip_suffix("64"))
        .filter(|name| there.contains(*name))
        .collect();
    ensure!(
        both.len() >= 40,
        "{SYSINTERNALS} has {} tools with a 64-bit build: its layout must have changed",
        both.len()
    );
    let mut listed_here = BTreeSet::new();
    for set in &lists.programs {
        if let Some(tool) = set.name.strip_prefix("Sysinternals ") {
            listed_here.insert(tool);
            if !both.contains(tool) {
                out.gone.push(format!(
                    "{SYSINTERNALS} has no `{tool}` with a 64-bit build"
                ));
            }
        }
    }
    for tool in both.difference(&listed_here) {
        let name = format!("Sysinternals {tool}");
        let item = format!(
            "[[sets]]\nname = {}\nsystem = \"windows\"\nrelation = \"same\"\nnames = 1\n\
             core = [\"{tool}.exe\", \"{tool}64.exe\"]\nsources = [\"{SYSINTERNALS}\"]\n",
            quoted(&name)
        );
        let of = &mut out.texts.programs;
        *of = put(of, "sets", &format!("name = {}", quoted(&name)), &item);
        out.changes.push(Change {
            file: "programs".to_owned(),
            name,
            system: "windows".to_owned(),
            why: format!("{SYSINTERNALS} has it."),
        });
    }
    Ok(())
}

/// `text` as a TOML string.
pub(super) fn quoted(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

/// `key = [ … ]`, in lines of at most 100 characters.
pub(super) fn listed(key: &str, of: &[String]) -> String {
    let quoted: Vec<String> = of.iter().map(|text| quoted(text)).collect();
    let one = format!("{key} = [{}]\n", quoted.join(", "));
    if one.chars().count() <= 101 {
        return one;
    }
    let mut out = format!("{key} = [\n");
    let mut line = "   ".to_owned();
    for text in quoted {
        if line.chars().count() + text.chars().count() + 2 > 100 {
            out.push_str(&line);
            out.push('\n');
            "   ".clone_into(&mut line);
        }
        line.push(' ');
        line.push_str(&text);
        line.push(',');
    }
    format!("{out}{line}\n]\n")
}

/// `text` with `item` in place of the item of `[[array]]` whose first line is `first`, or after
/// the array's last item when there is none. One blank line stands between two items, and none in
/// one.
fn put(text: &str, array: &str, first: &str, item: &str) -> String {
    let mut items: Vec<&str> = text.trim_end().split("\n\n").collect();
    let of_array = |of: &&str| of.lines().next() == Some(&format!("[[{array}]]"));
    let there = |of: &&str| of_array(of) && of.lines().nth(1) == Some(first);
    if let Some(at) = items.iter().position(there) {
        items[at] = item.trim_end();
    } else {
        let end = items
            .iter()
            .rposition(of_array)
            .map_or(items.len(), |last| last + 1);
        items.insert(end, item.trim_end());
    }
    format!("{}\n", items.join("\n\n"))
}
