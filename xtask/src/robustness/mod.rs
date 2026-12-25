//! `cargo xtask robustness`: the lists of the evasion lints
//! (`data/catalogs/robustness/`, `specs/evasion.md`, "The lists").
//!
//! - `check` holds every row to its rules ([`check`]) and to Appendix A of RFC 0044, the lists'
//!   first content, apart from the changes written down in
//!   `crates/testdata/robustness/changes.toml` ([`appendix`]).
//! - `sync` compares the imported lists with their sources ([`sync`]) and repeats the mining of
//!   public rules ([`mine`]). With `--write` it writes what is new, for one pull request; a
//!   person or an agent decides on each new name.
//!
//! A pair of names that rules list together and no set holds is written to
//! `crates/testdata/robustness/mined.toml`, so each is asked about once.

pub mod appendix;
pub mod check;
pub mod mine;
pub mod sync;
// They clone and fetch over file:// addresses, which Windows writes another way.
#[cfg(test)]
#[cfg(unix)]
mod tests;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use opentide_analysis::robustness::{FOLDER, Lists, Schema, Texts};
use opentide_core::node;
use serde::{Deserialize, Serialize};

use self::appendix::Change;
use self::mine::{Pair, Query};
use self::sync::{SYSINTERNALS, Upstream};

/// The folder of the appendix, the changes and the mined pairs.
const TESTDATA: &str = "crates/testdata/robustness";

/// The commands.
#[derive(Debug, clap::Subcommand)]
pub enum Cmd {
    /// Hold the lists to their rules and to Appendix A of RFC 0044
    ///
    /// Exit status: 0 nothing is wrong, 1 something is, 2 the lists do not read.
    Check,
    /// Compare the lists with their sources, and with what public rules list together
    ///
    /// Fetches PowerShell, botocore, the Sysinternals page and four public rule repositories
    /// with git and curl. Prints a summary in Markdown.
    ///
    /// Exit status: 0 nothing is new, or --write wrote it; 1 something is new; 2 a source could
    /// not be fetched or read.
    Sync {
        /// Write what is new into the lists, changes.toml and mined.toml
        #[arg(long)]
        write: bool,
        /// Fetch into DIR and keep it; what is there already is read as it is
        #[arg(long, value_name = "DIR")]
        cache: Option<PathBuf>,
    },
}

/// Runs a command on the workspace at `root`: whether it passed.
///
/// # Errors
///
/// A file does not read, or a source does not fetch.
pub fn run(root: &Path, command: &Cmd) -> Result<bool> {
    match command {
        Cmd::Check => {
            let found = checked(root)?;
            for problem in &found {
                eprintln!("error: {problem}");
            }
            if found.is_empty() {
                println!("robustness: the lists keep their rules");
            }
            Ok(found.is_empty())
        }
        Cmd::Sync { write, cache } => {
            let scratch = tempfile::tempdir()?;
            let cache = cache.as_deref().unwrap_or_else(|| scratch.path());
            fetch(cache, GITHUB, SYSINTERNALS)?;
            let news = compared(root, cache)?;
            print!("{}", news.summary);
            if *write {
                for (path, text) in &news.files {
                    fs::write(root.join(path), text).with_context(|| format!("write {path}"))?;
                }
            }
            Ok(*write || news.files.is_empty())
        }
    }
}

/// Everything wrong with the lists of the workspace at `root`.
///
/// # Errors
///
/// A file does not read.
pub fn checked(root: &Path) -> Result<Vec<String>> {
    let texts = texts(root)?;
    check::whole(&texts)?;
    let lists = Lists::read(&texts)?;
    let mut found = check::problems(&lists);
    let changes = appendix::changes(&testdata(root, "changes.toml")?)?;
    let appendix = testdata(root, "appendix-a.md")?;
    found.extend(appendix::unexplained(&lists, &appendix, &changes)?);
    Ok(found)
}

fn read(path: &Path) -> Result<String> {
    fs::read_to_string(path).with_context(|| format!("read {}", path.display()))
}

fn testdata(root: &Path, name: &str) -> Result<String> {
    read(&root.join(TESTDATA).join(name))
}

fn texts(root: &Path) -> Result<Texts<String>> {
    let list = |name: &str| read(&root.join(FOLDER).join(format!("{name}.toml")));
    Ok(Texts {
        programs: list("programs")?,
        operations: list("operations")?,
        places: list("places")?,
        spellings: list("spellings")?,
        fields: list("fields")?,
    })
}

/// A value of the lists by its key in the files (`aws_cloudtrail`).
fn said<T: Serialize>(of: &T) -> String {
    serde_json::to_value(of)
        .ok()
        .and_then(|value| value.as_str().map(str::to_owned))
        .unwrap_or_default()
}

/// A repository that `sync` reads: its name on GitHub, and what of it.
struct Repository {
    name: &'static str,
    paths: &'static [&'static str],
}

const POWERSHELL: Repository = Repository {
    name: "PowerShell/PowerShell",
    paths: &[
        "/src/Microsoft.PowerShell.ConsoleHost/",
        "/src/System.Management.Automation/engine/",
    ],
};
const BOTOCORE: Repository = Repository {
    name: "boto/botocore",
    paths: &["/botocore/data/*/*/service-2.json"],
};
const ELASTIC: Repository = Repository {
    name: "elastic/detection-rules",
    paths: &["/rules/", "/rules_building_block/"],
};
const SIGMA: Repository = Repository {
    name: "SigmaHQ/sigma",
    paths: &[
        "/rules/",
        "/rules-emerging-threats/",
        "/rules-threat-hunting/",
    ],
};
const SENTINEL: Repository = Repository {
    name: "Azure/Azure-Sentinel",
    paths: &["/Detections/", "/Hunting Queries/", "/Solutions/**/*.yaml"],
};
const SPLUNK: Repository = Repository {
    name: "splunk/security_content",
    paths: &["/detections/"],
};

impl Repository {
    fn folder(&self, cache: &Path) -> PathBuf {
        cache.join(self.name.replace('/', "_"))
    }
}

const GITHUB: &str = "https://github.com";

/// Fetches each source that `cache` does not hold yet: the repositories of `host`, and the page
/// of the Sysinternals downloads.
fn fetch(cache: &Path, host: &str, sysinternals: &str) -> Result<()> {
    for of in [POWERSHELL, BOTOCORE, ELASTIC, SIGMA, SENTINEL, SPLUNK] {
        let folder = of.folder(cache);
        if folder.is_dir() {
            continue;
        }
        let url = format!("{host}/{}", of.name);
        // Under its own name only once it is whole: a run that stopped half way fetches again.
        let part = folder.with_extension("part");
        if part.is_dir() {
            fs::remove_dir_all(&part)?;
        }
        let to = part.to_string_lossy();
        let clone = [
            "clone",
            "-q",
            "--depth",
            "1",
            "--filter=blob:none",
            "--sparse",
            &url,
            &to,
        ];
        output("git", &clone)?;
        let mut sparse = vec!["-C", &to, "sparse-checkout", "set", "--no-cone"];
        sparse.extend(of.paths);
        output("git", &sparse)?;
        fs::rename(&part, &folder)?;
    }
    let page = cache.join("sysinternals.html");
    if !page.is_file() {
        let to = page.to_string_lossy();
        let retry = ["--retry", "3", "--max-time", "60"];
        let page = ["-fsSL", "-o", &*to, sysinternals];
        output("curl", &[&page[..], &retry[..]].concat())?;
    }
    Ok(())
}

/// What a command prints.
fn output(program: &str, arguments: &[&str]) -> Result<String> {
    let done = Command::new(program)
        .args(arguments)
        .output()
        .with_context(|| format!("run {program}"))?;
    ensure!(
        done.status.success(),
        "{program} {} failed ({}): {}",
        arguments.join(" "),
        done.status,
        String::from_utf8_lossy(&done.stderr).trim()
    );
    Ok(String::from_utf8_lossy(&done.stdout).trim().to_owned())
}

/// What `sync` found: a summary, and each file that is no longer as it was.
struct News {
    summary: String,
    files: Vec<(String, String)>,
}

/// Compares the lists of the workspace at `root` with the sources in `cache`.
fn compared(root: &Path, cache: &Path) -> Result<News> {
    let before = texts(root)?;
    let outcome = sync::compare(&before, &upstream(cache)?)?;
    let queries = queries(cache)?;
    let lists = Lists::read(&outcome.texts)?;
    let mined = mine::unknown(&lists, &mine::pairs(&lists, &queries));

    let old = testdata(root, "mined.toml")?;
    let asked = toml::from_str::<Mined>(&old)?.pairs;
    let asked: BTreeSet<Pair> = asked.into_iter().map(|[a, b]| (a, b)).collect();
    let new: Vec<_> = mined
        .iter()
        .filter(|(pair, _)| !asked.contains(pair))
        .collect();
    // A pair that a set holds by now was answered. One that fewer rules list today stays: it
    // would come back as new.
    let every = asked
        .iter()
        .map(|pair| (pair.clone(), mine::RULES))
        .collect();
    let mut keep: BTreeSet<Pair> = mine::unknown(&lists, &every).into_keys().collect();
    keep.extend(new.iter().map(|(pair, _)| (*pair).clone()));

    let answered: Vec<&Pair> = asked.difference(&keep).collect();

    let title = "## The evasion lists and their sources\n";
    let mut summary = title.to_owned();
    section(
        &mut summary,
        "Written into the lists",
        &outcome.changes,
        |change| format!("`{}` in {}.toml. {}", change.name, change.file, change.why),
    );
    section(
        &mut summary,
        "In a list, and no longer in its source",
        &outcome.gone,
        String::clone,
    );
    section(
        &mut summary,
        &format!(
            "Listed together by {} public rules or more, and in no set",
            mine::RULES
        ),
        &new,
        |((a, b), rules)| format!("`{a}` and `{b}`, in {rules}"),
    );
    section(
        &mut summary,
        "In a set by now, so no longer in mined.toml",
        &answered,
        |(a, b)| format!("`{a}` and `{b}`"),
    );
    if summary == title {
        summary.push_str("\nNothing is new.\n");
    }

    let mut files = Vec::new();
    for (name, was, is) in [
        ("programs", &before.programs, &outcome.texts.programs),
        ("spellings", &before.spellings, &outcome.texts.spellings),
    ] {
        if was != is {
            files.push((format!("{FOLDER}/{name}.toml"), is.clone()));
        }
    }
    if !outcome.changes.is_empty() {
        let text = with_changes(&testdata(root, "changes.toml")?, &outcome.changes)?;
        files.push((format!("{TESTDATA}/changes.toml"), text));
    }
    if keep != asked {
        files.push((format!("{TESTDATA}/mined.toml"), mined_text(&old, &keep)));
    }
    Ok(News { summary, files })
}

fn section<T>(out: &mut String, title: &str, items: &[T], line: impl Fn(&T) -> String) {
    if items.is_empty() {
        return;
    }
    let _ = write!(out, "\n### {title}\n\n");
    for item in items {
        let _ = writeln!(out, "- {}", line(item));
    }
}

/// `text` with each change that it does not hold yet: one reason a row is enough.
fn with_changes(text: &str, changes: &[Change]) -> Result<String> {
    let had = appendix::changes(text)?;
    let mut out = text.trim_end().to_owned();
    for change in changes {
        let place = (&change.file, &change.name, &change.system);
        if had.iter().any(|c| (&c.file, &c.name, &c.system) == place) {
            continue;
        }
        let system = match change.system.as_str() {
            "" => String::new(),
            system => format!("system = {}\n", sync::quoted(system)),
        };
        let _ = write!(
            out,
            "\n\n[[changes]]\nfile = {}\nname = {}\n{system}why = {}",
            sync::quoted(&change.file),
            sync::quoted(&change.name),
            sync::quoted(&change.why)
        );
    }
    out.push('\n');
    Ok(out)
}

/// `mined.toml`: the pairs already asked about.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Mined {
    pairs: Vec<[String; 2]>,
}

/// The file with `pairs`, under the comment that `old` starts with.
fn mined_text(old: &str, pairs: &BTreeSet<Pair>) -> String {
    let comment: Vec<&str> = old
        .lines()
        .take_while(|line| line.starts_with('#'))
        .collect();
    let mut out = format!("{}\npairs = [\n", comment.join("\n"));
    for (a, b) in pairs {
        let _ = writeln!(out, "    [{}, {}],", sync::quoted(a), sync::quoted(b));
    }
    out.push_str("]\n");
    out
}

fn upstream(cache: &Path) -> Result<Upstream> {
    let powershell = POWERSHELL.folder(cache);
    let mut operations = BTreeSet::new();
    for path in files(&BOTOCORE.folder(cache), "json")? {
        #[derive(Deserialize)]
        struct Service {
            operations: serde_json::Map<String, serde_json::Value>,
        }
        let service: Service = serde_json::from_str(&read(&path)?)
            .with_context(|| format!("parse {}", path.display()))?;
        operations.extend(service.operations.into_iter().map(|(name, _)| name));
    }
    let engine = powershell.join("src/System.Management.Automation/engine");
    let console = powershell.join("src/Microsoft.PowerShell.ConsoleHost/host/msh");
    let head = ["-C", &powershell.to_string_lossy(), "rev-parse", "HEAD"];
    Ok(Upstream {
        powershell: output("git", &head)?,
        parser: read(&console.join("CommandLineParameterParser.cs"))?,
        session: read(&engine.join("InitialSessionState.cs"))?,
        operations,
        sysinternals: read(&cache.join("sysinternals.html"))?,
    })
}

/// The queries of the public rules in `cache`. A file that is no rule is left out.
fn queries(cache: &Path) -> Result<Vec<Query>> {
    let mut found = Vec::new();
    for path in files(&ELASTIC.folder(cache), "toml")? {
        #[derive(Deserialize)]
        struct File {
            rule: Rule,
        }
        #[derive(Deserialize)]
        struct Rule {
            language: Option<String>,
            query: Option<String>,
        }
        let Ok(File { rule }) = toml::from_str::<File>(&read(&path)?) else {
            continue;
        };
        if let (Some(language), Some(text)) = (rule.language, rule.query) {
            found.push(Query {
                schema: Schema::Ecs,
                language,
                text,
            });
        }
    }
    for (of, extension, schema, language, key) in [
        (SIGMA, "yml", Schema::Sigma, "sigma", None),
        (SENTINEL, "yaml", Schema::Microsoft, "kql", Some("query")),
        (SPLUNK, "yml", Schema::SplunkCim, "spl", Some("search")),
    ] {
        for path in files(&of.folder(cache), extension)? {
            let whole = read(&path)?;
            // A Sigma rule is the query; the others hold it in a key.
            let text = match key {
                None => Some(whole),
                Some(key) => node::load(&whole).ok().and_then(|document| {
                    let text = document.root_node()?.get(key)?.as_str()?;
                    Some(text.to_owned())
                }),
            };
            found.extend(text.map(|text| Query {
                schema,
                language: language.to_owned(),
                text,
            }));
        }
    }
    for (of, schema) in [
        (ELASTIC, Schema::Ecs),
        (SIGMA, Schema::Sigma),
        (SENTINEL, Schema::Microsoft),
        (SPLUNK, Schema::SplunkCim),
    ] {
        ensure!(
            found.iter().any(|query| query.schema == schema),
            "{} has no query: its layout must have changed",
            of.name
        );
    }
    Ok(found)
}

/// The files below `folder` with this extension, in order.
fn files(folder: &Path, extension: &str) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    let mut folders = vec![folder.to_owned()];
    while let Some(folder) = folders.pop() {
        let entries =
            fs::read_dir(&folder).with_context(|| format!("read {}", folder.display()))?;
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            // A link is not followed: the repositories are somebody else's.
            let kind = entry.file_type()?;
            if kind.is_dir() {
                folders.push(path);
            } else if kind.is_file() && path.extension().is_some_and(|e| e == extension) {
                found.push(path);
            }
        }
    }
    found.sort();
    Ok(found)
}
