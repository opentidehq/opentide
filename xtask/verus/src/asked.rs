//! The proof question, asked of each function (#5275, `.agents/skills/verus/SKILL.md` section 1).
//!
//! A part of `cargo xtask verify-scope`. Every function of a shipped crate that decides something
//! ([`crate::functions`]) is proved, or says above it why not:
//!
//! ```text
//! // unproved(vendor): only Splunk's own tests say which macros it expands
//! // unproved(pending #5277)
//! ```
//!
//! - [`count`] says where each crate is: proved, answered "no" by cause, pending and unanswered.
//! - [`read`] finds what is wrong with the answers: one that does not read, one above a function
//!   that needs none. [`noes`] gives the number of "no" of each crate, which is its
//!   `[functions.no]` budget in `xtask/verus.toml` or fails.
//! - [`changed`] asks the functions a change adds or edits (`--base`): one with no answer is named,
//!   and each new "no" is listed for the review, where a second reader tries to write the promise.
//!
//! `[functions] enforce` says whether any of it fails the run. While it is `false` the command says
//! what it found and passes.

use crate::functions::{self, CAUSES, FORM, Function, State};
use crate::pin::Pin;
use crate::reasons::{self, Cause};
use crate::scope::{Package, Source, exempt};
use anyhow::{Context, Result, bail};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

/// The table of the budgets, for messages and [`reasons::lower`].
const TABLE: &str = "[functions.no]";

/// Each reading thread's stack: the syntax crate is recursive, and a debug build's frames are wide.
const STACK: usize = 64 << 20;

/// The two questions, printed once under the functions that did not answer them.
pub const QUESTIONS: &str = "answer two questions for each:
  1. Should it be proved? Say in one sentence what must always be true of its result. If you can,
     and the sentence does not repeat the code: yes. \"It never panics and always ends\" is a
     promise worth proving of code that reads a user's or a vendor's text.
  2. Can it be proved? Yes, unless one of four causes holds: no exact promise (no-promise), only
     the vendor knows (vendor), a library Verus cannot read (library), nothing to decide
     (no-decision). That it is async or uses the network is no cause.
  Both yes: prove it now (`#[verus_spec(r => ensures ..)]`), or write above it
     `// unproved(pending #N)`, the open issue that will.
  Else write above it `// unproved(<cause>): <reason>`, and raise the crate's budget in
     xtask/verus.toml's [functions.no].
  .agents/skills/verus/SKILL.md section 1 has examples.";

/// Source files, each with its crate's name.
pub type Named = Vec<(String, Source)>;

/// A function that decides something, and where it is.
#[derive(Debug, Clone)]
pub struct Asked {
    /// Its crate.
    pub krate: String,
    /// Its file, from the workspace root.
    pub path: String,
    /// The function.
    pub function: Function,
}

/// What a function answers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Answer {
    /// Proved, with a contract of its own or its trait's.
    Proved,
    /// No, with the place of its cause in [`CAUSES`].
    No(usize),
    /// Not yet: the issue that will.
    Pending(u32),
    /// Nothing.
    Unanswered,
}

impl Asked {
    /// What the function answers.
    #[must_use]
    pub fn answer(&self) -> Answer {
        let function = &self.function;
        match function.reason.as_ref().map(|reason| &reason.cause) {
            _ if proved(function) => Answer::Proved,
            Some(Cause::Pending(issue)) => Answer::Pending(*issue),
            Some(Cause::Named(cause)) => CAUSES
                .iter()
                .position(|known| known == cause)
                .map_or(Answer::Unanswered, Answer::No),
            None => Answer::Unanswered,
        }
    }

    fn place(&self) -> String {
        format!(
            "{}:{}: `{}`",
            self.path, self.function.line, self.function.name
        )
    }
}

/// Whether Verus holds the function to a promise: its own contract, or that of the trait it
/// implements.
fn proved(function: &Function) -> bool {
    function.state == State::Proved || (function.state == State::Checked && function.of_trait)
}

/// Whether every function of a file that decides something is proved or says why not.
pub fn each_answers(text: &str) -> Result<bool> {
    let read = || {
        functions::read(text, false).is_ok_and(|file| {
            file.problems.is_empty()
                && file.functions.iter().all(|function| {
                    !function.decides || proved(function) || function.reason.is_some()
                })
        })
    };
    on_a_wide_stack(read)
}

/// Runs what reads syntax on a thread of its own: a main thread has 1 MB of stack on Windows.
fn on_a_wide_stack<T: Send>(read: impl FnOnce() -> T + Send) -> Result<T> {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, read)
            .context("start a thread")?;
        Ok(thread
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    })
}

/// The functions of the shipped crates that are asked, and what is wrong with the reasons there.
#[derive(Debug, Default)]
pub struct Read {
    /// Every function asked, by file and line.
    pub asked: Vec<Asked>,
    /// The functions with nothing to decide.
    pub left_out: usize,
    /// Reasons that do not read or have no use, files that do not parse.
    pub wrong: Vec<String>,
    /// The files that do not parse.
    pub unreadable: BTreeSet<String>,
}

/// The crate of each file that is asked: every `.rs` file under the `src/` of a workspace package
/// but those `xtask/verus.toml` says are not shipped, tests and generated files left out.
pub fn sources(root: &Path, packages: &[Package], pin: &Pin) -> Result<Named> {
    let shipped = packages.iter().filter(|package| {
        pin.crates
            .unverified
            .iter()
            .all(|entry| entry.krate != package.name || entry.shipped)
    });
    let mut all = Vec::new();
    for package in shipped {
        let sources = crate::scope::sources_of(root, &package.src)?;
        all.extend(
            sources
                .into_iter()
                .map(|source| (package.name.clone(), source)),
        );
    }
    Ok(all)
}

/// Reads the functions of `sources`, on every core: the syntax crate is slow in a debug build.
pub fn read(sources: &[(String, Source)], with_code: bool) -> Result<Read> {
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut files: Vec<(usize, Result<functions::File>)> = std::thread::scope(|scope| {
        let running: Vec<_> = (0..workers)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(scope, || {
                        let mut done = Vec::new();
                        loop {
                            let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some((_, source)) = sources.get(at) else {
                                return done;
                            };
                            done.push((at, functions::read(&source.text, with_code)));
                        }
                    })
            })
            .collect::<std::io::Result<_>>()?;
        Ok::<_, std::io::Error>(
            running
                .into_iter()
                .flat_map(|worker| {
                    worker
                        .join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                })
                .collect(),
        )
    })
    .context("start a thread")?;
    files.sort_by_key(|(at, _)| *at);
    let tests: BTreeSet<String> = files
        .iter()
        .filter_map(|(at, file)| Some((&sources.get(*at)?.1.path, file.as_ref().ok()?)))
        .flat_map(|(path, file)| {
            let dir = module_dir(path);
            file.test_modules
                .iter()
                .map(move |module| format!("{dir}/{module}"))
        })
        .collect();
    let mut read = Read::default();
    for ((krate, source), (_, file)) in sources.iter().zip(files) {
        let path = &source.path;
        if in_test_module(path, &tests) {
            continue;
        }
        let file = match file {
            Ok(file) => file,
            Err(error) => {
                read.wrong
                    .push(format!("{path}: its functions cannot be read: {error:#}"));
                read.unreadable.insert(path.clone());
                continue;
            }
        };
        for (line, problem) in file.problems {
            read.wrong.push(format!("{path}:{line}: {problem}"));
        }
        for function in file.functions {
            if function.reason.is_some() && (proved(&function) || !function.decides) {
                read.wrong.push(format!(
                    "{path}:{}: `{}` {}: remove its `unproved` reason",
                    function.line,
                    function.name,
                    if proved(&function) {
                        "is proved"
                    } else {
                        "has nothing to decide, so nothing asks"
                    }
                ));
            }
            if function.decides {
                read.asked.push(Asked {
                    krate: krate.clone(),
                    path: path.clone(),
                    function,
                });
            } else {
                read.left_out += 1;
            }
        }
    }
    Ok(read)
}

/// The folder of the modules a file declares.
pub(crate) fn module_dir(path: &str) -> &str {
    let stem = path.strip_suffix(".rs").unwrap_or(path);
    match stem.rsplit_once('/') {
        Some((dir, "lib" | "main" | "mod")) => dir,
        _ => stem,
    }
}

/// Whether `path` is the file of one of the modules `tests`, or below it.
fn in_test_module(path: &str, tests: &BTreeSet<String>) -> bool {
    let stem = path.strip_suffix(".rs").unwrap_or(path);
    stem.match_indices('/')
        .map(|(at, _)| at)
        .chain([stem.len()])
        .filter_map(|end| stem.get(..end))
        .any(|module| tests.contains(module))
}

/// Where a crate is.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Count {
    /// Functions proved.
    pub proved: usize,
    /// Functions answered "no", by [`CAUSES`].
    pub no: [usize; CAUSES.len()],
    /// Functions an open issue will prove.
    pub pending: usize,
    /// Functions with no answer.
    pub unanswered: usize,
}

impl Count {
    fn add(&mut self, answer: Answer) {
        match answer {
            Answer::Proved => self.proved += 1,
            Answer::No(cause) => {
                if let Some(count) = self.no.get_mut(cause) {
                    *count += 1;
                }
            }
            Answer::Pending(_) => self.pending += 1,
            Answer::Unanswered => self.unanswered += 1,
        }
    }

    /// The functions answered "no".
    #[must_use]
    pub fn noes(&self) -> usize {
        self.no.iter().sum()
    }

    /// Every function asked.
    #[must_use]
    pub fn all(&self) -> usize {
        self.proved + self.noes() + self.pending + self.unanswered
    }

    /// `12 decide something: 3 proved (25%), 2 answered no (vendor 2), 1 pending, 6 unanswered`.
    fn sentence(&self) -> String {
        let causes: Vec<String> = CAUSES
            .iter()
            .zip(self.no)
            .filter(|(_, count)| *count > 0)
            .map(|(cause, count)| format!("{cause} {count}"))
            .collect();
        let causes = if causes.is_empty() {
            String::new()
        } else {
            format!(" ({})", causes.join(", "))
        };
        format!(
            "{} decide something: {} proved ({}%), {} answered no{causes}, {} pending, {} unanswered",
            self.all(),
            self.proved,
            (100 * self.proved).checked_div(self.all()).unwrap_or(0),
            self.noes(),
            self.pending,
            self.unanswered
        )
    }
}

/// Where each crate is.
#[must_use]
pub fn count(asked: &[Asked]) -> BTreeMap<String, Count> {
    let mut crates: BTreeMap<String, Count> = BTreeMap::new();
    for asked in asked {
        crates
            .entry(asked.krate.clone())
            .or_default()
            .add(asked.answer());
    }
    crates
}

/// How many functions of each crate say `unproved(<cause>)`, read from the text alone: the budgets
/// are held on every run, and the parse of every file is not.
#[must_use]
pub fn noes(sources: &[(String, Source)]) -> BTreeMap<String, usize> {
    let mut noes = BTreeMap::new();
    for (krate, source) in sources {
        let found = functions::reasons_of(&source.text)
            .into_iter()
            .flatten()
            .filter(|reason| matches!(reason.cause, Cause::Named(_)))
            .count();
        if found > 0 {
            *noes.entry(krate.clone()).or_default() += found;
        }
    }
    noes
}

/// The functions a change adds or edits, but the proved ones.
#[derive(Debug, Default)]
pub struct Changed {
    /// Without an answer.
    pub unanswered: Vec<Asked>,
    /// With a "no" or an issue, for the review.
    pub answered: Vec<Asked>,
}

/// The functions of `now` whose name and code are nowhere in `before`: new or edited, and not only
/// moved. A function whose reason alone is new is the review's too.
#[must_use]
pub fn changed(now: Vec<Asked>, before: &[Asked]) -> Changed {
    let key = |asked: &Asked| {
        let name = asked.function.name.rsplit("::").next().unwrap_or_default();
        (name.to_owned(), asked.function.code.clone())
    };
    let cause = |asked: &Asked| {
        asked
            .function
            .reason
            .as_ref()
            .map(|r| (r.cause.clone(), r.text.clone()))
    };
    let mut known: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for asked in before {
        known.entry(key(asked)).or_default().push(cause(asked));
    }
    let mut changed = Changed::default();
    for asked in now {
        let same = known.get(&key(&asked));
        match asked.answer() {
            Answer::Proved => {}
            Answer::Unanswered => {
                // One that was answered before and whose answer went is asked again.
                if same.is_none_or(|before| before.iter().all(Option::is_some)) {
                    changed.unanswered.push(asked);
                }
            }
            Answer::No(_) | Answer::Pending(_) => {
                if same.is_none_or(|before| !before.contains(&cause(&asked))) {
                    changed.answered.push(asked);
                }
            }
        }
    }
    changed
}

/// The `.rs` files of `sources` that differ from the revision `base`, and those files as they were
/// there.
fn since(root: &Path, base: &str, sources: Named) -> Result<(Named, Named)> {
    // Where the branch left the base, when the clone is deep enough to know: what others merged
    // since is not this change's.
    let from = git(root, &["merge-base", base, "HEAD"])
        .map_or_else(|_| base.to_owned(), |commit| commit.trim().to_owned());
    let list = |args: &[&str]| -> Result<BTreeSet<String>> {
        Ok(git(root, args)?.split('\0').map(str::to_owned).collect())
    };
    let here = list(&[
        "diff",
        "-z",
        "--name-only",
        "--no-renames",
        "--diff-filter=d",
        &from,
        "--",
    ])?;
    let there = list(&[
        "diff",
        "-z",
        "--name-only",
        "--no-renames",
        "--diff-filter=a",
        &from,
        "--",
    ])?;
    let new = list(&["ls-files", "-z", "--others", "--exclude-standard"])?;
    let now = sources
        .into_iter()
        .filter(|(_, source)| here.contains(&source.path) || new.contains(&source.path))
        .collect();
    let mut before = Vec::new();
    for path in there {
        if Path::new(&path).extension().is_some_and(|e| e == "rs")
            && path.contains("/src/")
            && !exempt(&path)
        {
            let text = git(root, &["show", &format!("{from}:{path}")])?;
            before.push((String::new(), Source { path, text }));
        }
    }
    Ok((now, before))
}

fn git(root: &Path, args: &[&str]) -> Result<String> {
    let output = Command::new("git")
        .current_dir(root)
        .args(args)
        .output()
        .context("run git")?;
    if !output.status.success() {
        bail!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        );
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// The command that asks GitHub. A test hands in a stand-in, so none reaches the network.
fn github() -> Command {
    Command::new("gh")
}

/// Adds the functions whose issue is not open to the problems, asked of GitHub with `gh`. A GitHub
/// that does not answer is said, and is no fault of the change.
fn hold_to_issues(outcome: &mut Outcome, pending: &[Asked], gh: &dyn Fn() -> Command) {
    match closed(pending, gh) {
        Ok(problems) => outcome.problems.extend(problems),
        Err(error) => outcome.report.push(format!(
            "whether each pending issue is open is not known: {error:#}"
        )),
    }
}

fn closed(pending: &[Asked], gh: &dyn Fn() -> Command) -> Result<Vec<String>> {
    let mut states: BTreeMap<u32, bool> = BTreeMap::new();
    let mut problems = Vec::new();
    for asked in pending {
        let Answer::Pending(issue) = asked.answer() else {
            continue;
        };
        let open = match states.get(&issue) {
            Some(open) => *open,
            None => {
                let open = is_open(gh(), issue)?;
                states.insert(issue, open);
                open
            }
        };
        if !open {
            problems.push(format!(
                "{} is pending #{issue}, which is not an open issue: prove it, or name the one that will",
                asked.place()
            ));
        }
    }
    Ok(problems)
}

/// Whether `issue` is an open issue of opentidehq/opentide, and no pull request.
fn is_open(mut gh: Command, issue: u32) -> Result<bool> {
    let output = gh
        .args([
            "api",
            &format!("repos/opentidehq/opentide/issues/{issue}"),
            "--jq",
            r#"if .pull_request then "pull request" else .state end"#,
        ])
        .output()
        .context("run gh, which `--issues` asks GitHub with")?;
    let said = String::from_utf8_lossy(&output.stderr);
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).trim() == "open")
    } else if said.contains("HTTP 404") || said.contains("HTTP 410") {
        Ok(false)
    } else {
        bail!("ask GitHub for #{issue}: {}", said.trim())
    }
}

/// What the command line asks of this part of `verify-scope`.
#[derive(Debug, Clone, Copy)]
pub struct Options<'a> {
    /// `--base`.
    pub base: Option<&'a str>,
    /// `--issues`.
    pub issues: bool,
    /// `--by-crate`.
    pub by_crate: bool,
    /// `--unanswered`.
    pub unanswered: Option<&'a str>,
}

/// What a run found.
#[derive(Debug, Default)]
pub struct Outcome {
    /// Every problem, to print.
    pub problems: Vec<String>,
    /// The rest, to print after it.
    pub report: Vec<String>,
    /// Each crate's number of "no".
    pub noes: BTreeMap<String, usize>,
}

/// Reads the functions of the workspace, or with `--base` of the files that changed, and says
/// where they are. More than one step here reads syntax.
pub fn run(root: &Path, packages: &[Package], pin: &Pin, options: Options<'_>) -> Result<Outcome> {
    on_a_wide_stack(|| ask(root, packages, pin, options))?
}

/// [`run`], on the thread it starts.
fn ask(root: &Path, packages: &[Package], pin: &Pin, options: Options<'_>) -> Result<Outcome> {
    let sources = sources(root, packages, pin)?;
    let noes = noes(&sources);
    let unread = crate::invariants::check(&sources)?;
    let mut outcome = match options.base {
        Some(base) => of_change(root, base, sources, options.issues)?,
        None => of_workspace(packages, &sources, options)?,
    };
    outcome.problems.extend(unread);
    outcome.problems.extend(reasons::over_budget(
        &pin.functions.no,
        &noes,
        &format!("{TABLE} of xtask/verus.toml"),
    ));
    outcome.noes = noes;
    Ok(outcome)
}

/// The functions new or changed since `base`.
fn of_change(root: &Path, base: &str, sources: Named, issues: bool) -> Result<Outcome> {
    let (now, before) = since(root, base, sources)?;
    let files = now.len();
    let now = read(&now, true)?;
    let mut total = Count::default();
    for asked in &now.asked {
        total.add(asked.answer());
    }
    let before = read(&before, true)?;
    let mut changed = changed(now.asked, &before.asked);
    // With no reading of the file there, every function of it would look new.
    changed
        .unanswered
        .retain(|asked| !before.unreadable.contains(&asked.path));
    let mut outcome = Outcome {
        problems: now.wrong,
        ..Outcome::default()
    };
    outcome.report.extend(
        before.unreadable.iter().map(|path| {
            format!("{path}: cannot be read at {base}, so its functions are not asked")
        }),
    );
    for asked in &changed.unanswered {
        outcome.problems.push(format!(
            "{} is new or changed, and is neither proved nor says why not",
            asked.place()
        ));
    }
    if !changed.unanswered.is_empty() {
        outcome.report.push(QUESTIONS.to_owned());
    }
    if !changed.answered.is_empty() {
        let mut listed = "new answers for the review, where a second reader tries to write each \
                          promise:"
            .to_owned();
        for asked in &changed.answered {
            listed.push_str(&format!("\n  {} {}", asked.place(), reason_of(asked)));
        }
        outcome.report.push(listed);
    }
    if issues {
        hold_to_issues(&mut outcome, &changed.answered, &github);
    }
    outcome.report.push(format!(
        "functions of the {files} source files changed since {base}: {}; {} more have nothing to \
         decide",
        total.sentence(),
        now.left_out
    ));
    Ok(outcome)
}

/// Every function.
fn of_workspace(
    packages: &[Package],
    sources: &[(String, Source)],
    options: Options<'_>,
) -> Result<Outcome> {
    let all = read(sources, false)?;
    let crates = count(&all.asked);
    let mut outcome = Outcome {
        problems: all.wrong,
        ..Outcome::default()
    };
    if options.issues {
        hold_to_issues(&mut outcome, &all.asked, &github);
    }
    if let Some(name) = options.unanswered {
        if !packages.iter().any(|package| package.name == name) {
            bail!("no workspace package is named {name}");
        }
        let mut listed = format!("functions of {name} with no answer:");
        for asked in &all.asked {
            if asked.krate == name && asked.answer() == Answer::Unanswered {
                listed.push_str(&format!("\n  {}", asked.place()));
            }
        }
        outcome.report.push(listed);
    }
    if options.by_crate {
        let mut listed = "functions of each crate:".to_owned();
        for (name, count) in &crates {
            listed.push_str(&format!("\n  {name}: {}", count.sentence()));
        }
        outcome.report.push(listed);
    }
    let mut total = Count::default();
    for asked in &all.asked {
        total.add(asked.answer());
    }
    outcome.report.push(format!(
        "functions of the shipped crates: {}; {} more have nothing to decide",
        total.sentence(),
        all.left_out
    ));
    Ok(outcome)
}

/// `unproved(vendor): only Splunk knows`, as its function has it.
fn reason_of(asked: &Asked) -> String {
    let Some(reason) = &asked.function.reason else {
        return String::new();
    };
    let cause = match &reason.cause {
        Cause::Named(cause) => cause.clone(),
        Cause::Pending(issue) => format!("pending #{issue}"),
    };
    let text = if reason.text.is_empty() {
        String::new()
    } else {
        format!(": {}", reason.text)
    };
    format!("{}({cause}){text}", FORM.tag)
}

/// `text` (`xtask/verus.toml`) with the budgets lowered to `noes`.
#[must_use]
pub fn lower_budgets(text: &str, noes: &BTreeMap<String, usize>) -> String {
    reasons::lower(text, TABLE, noes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    const DECIDES: &str = "fn f(x: u8) -> u8 { if x > 2 { 1 } else { x } }\n";

    fn source(krate: &str, path: &str, text: &str) -> (String, Source) {
        (
            krate.to_owned(),
            Source {
                path: path.to_owned(),
                text: text.to_owned(),
            },
        )
    }

    fn asked(text: &str) -> Vec<Asked> {
        read(&[source("a", "crates/a/src/x.rs", text)], true)
            .unwrap()
            .asked
    }

    fn names(asked: &[Asked]) -> Vec<&str> {
        asked.iter().map(|a| a.function.name.as_str()).collect()
    }

    #[test]
    fn each_kind_of_answer_is_counted_where_it_belongs() {
        let text = format!(
            "#[verus_spec(r => ensures r <= 2)]\n{DECIDES}\
             // unproved(vendor): only the vendor knows\n{DECIDES}\
             // unproved(no-decision): it names each kind\n{DECIDES}\
             // unproved(pending #7)\n{DECIDES}{DECIDES}\
             #[verus_verify]\n{DECIDES}fn getter() -> u8 {{ 1 }}\n"
        );
        let read = read(&[source("a", "crates/a/src/x.rs", &text)], false).unwrap();
        assert_eq!(read.wrong, Vec::<String>::new());
        assert_eq!(read.left_out, 1);
        let count = count(&read.asked)["a"];
        assert_eq!(
            count,
            Count {
                proved: 1,
                no: [0, 1, 0, 1],
                pending: 1,
                // The last one Verus only checks: nothing says what its result is.
                unanswered: 2,
            }
        );
        assert_eq!((count.noes(), count.all()), (2, 6));
        assert_eq!(
            count.sentence(),
            "6 decide something: 1 proved (16%), 2 answered no (vendor 1, no-decision 1), \
             1 pending, 2 unanswered"
        );
        assert_eq!(
            Count::default().sentence(),
            "0 decide something: 0 proved (0%), 0 answered no, 0 pending, 0 unanswered"
        );
    }

    #[test]
    fn a_traits_method_that_verus_checks_answers_with_the_traits_contract() {
        let text = "verus! { impl Order for X { fn less(&self, o: &X) -> bool { self.0 < o.0 } } \
                    impl X { fn less(&self, o: &X) -> bool { self.0 < o.0 } } }";
        let answers: Vec<_> = asked(text).iter().map(Asked::answer).collect();
        assert_eq!(answers, [Answer::Proved, Answer::Unanswered]);
    }

    #[test]
    fn a_reason_nothing_asks_for_is_wrong() {
        let text = format!(
            "// unproved(vendor): only the vendor knows\nfn getter() -> u8 {{ 1 }}\n\
             // unproved(vendor): only the vendor knows\n#[verus_spec(r => ensures r <= 2)]\n{DECIDES}"
        );
        let read = read(&[source("a", "crates/a/src/x.rs", &text)], false).unwrap();
        assert_eq!(
            read.wrong,
            [
                "crates/a/src/x.rs:2: `getter` has nothing to decide, so nothing asks: remove its \
                 `unproved` reason",
                "crates/a/src/x.rs:5: `f` is proved: remove its `unproved` reason",
            ]
        );
    }

    #[test]
    fn a_file_that_does_not_parse_is_named() {
        let read = read(
            &[
                source("a", "crates/a/src/x.rs", "fn f() { let tracked = 1; }"),
                source("a", "crates/a/src/y.rs", DECIDES),
            ],
            false,
        )
        .unwrap();
        assert_eq!(
            read.unreadable,
            BTreeSet::from(["crates/a/src/x.rs".to_owned()])
        );
        assert!(
            read.wrong[0].starts_with("crates/a/src/x.rs: its functions cannot be read: line 1")
        );
        assert_eq!(read.asked.len(), 1);
    }

    #[test]
    fn the_files_of_a_test_module_are_not_asked() {
        let declares = "#[cfg(test)]\nmod support;\nmod real;\n";
        let read = read(
            &[
                source("a", "crates/a/src/lib.rs", declares),
                source("a", "crates/a/src/support.rs", DECIDES),
                source("a", "crates/a/src/support/deep.rs", DECIDES),
                source("a", "crates/a/src/real.rs", declares),
                source("a", "crates/a/src/real/support.rs", DECIDES),
                source("a", "crates/a/src/real/real.rs", DECIDES),
                source("a", "crates/a/src/supporting.rs", DECIDES),
            ],
            false,
        )
        .unwrap();
        let paths: Vec<_> = read.asked.iter().map(|a| a.path.as_str()).collect();
        assert_eq!(
            paths,
            ["crates/a/src/real/real.rs", "crates/a/src/supporting.rs"]
        );
    }

    #[test]
    fn a_file_answers_when_each_of_its_functions_does() {
        let answers = |text: &str| each_answers(text).unwrap();
        assert!(answers(
            "//! Constants.\nconst A: u8 = 1;\nfn a() -> u8 { A }\n"
        ));
        assert!(answers(&format!("// unproved(pending #1)\n{DECIDES}")));
        assert!(!answers(&format!(
            "// unproved(pending #1)\n{DECIDES}{DECIDES}"
        )));
        assert!(!answers(&format!("// unproved(soon)\n{DECIDES}")));
        assert!(!answers("fn f( {"));
    }

    #[test]
    fn a_file_that_nests_deep_is_read_from_a_narrow_stack() {
        let deep = format!(
            "// unproved(pending #1)\nfn f(a: bool) -> bool {{ {}a{} }}\n",
            "if a { ".repeat(60),
            " } else { a }".repeat(60)
        );
        let read = std::thread::Builder::new()
            .stack_size(256 << 10)
            .spawn(move || each_answers(&deep).unwrap());
        assert!(read.unwrap().join().unwrap());
    }

    #[test]
    fn the_budget_counts_each_no_and_no_pending_one() {
        let no = "// unproved(vendor): only the vendor knows\nfn f() {}\n";
        let noes = noes(&[
            source("a", "crates/a/src/x.rs", &no.repeat(2)),
            source("a", "crates/a/src/y.rs", no),
            source(
                "b",
                "crates/b/src/x.rs",
                "// unproved(pending #1)\nfn f() {}\n",
            ),
            source("b", "crates/b/src/y.rs", "// unproved(soon)\nfn f() {}\n"),
        ]);
        assert_eq!(noes, BTreeMap::from([("a".to_owned(), 3)]));
    }

    #[test]
    fn a_change_is_asked_what_it_adds_or_edits_and_nothing_it_moves() {
        let before = "impl A { fn moved(x: u8) -> u8 { x + 1 } fn edited(x: u8) -> u8 { x + 1 } }\n\
                      fn same(x: u8) -> u8 { x * 2 }\n";
        let now = "// Another comment.\nfn moved(x: u8) -> u8 { x + 1 }\n\
                   fn edited(x: u8) -> u8 { x + 2 }\n\
                   fn same(x: u8)\n    -> u8 { x * 2 }\n\
                   fn new(x: u8) -> u8 { x * 2 }\n\
                   #[verus_spec(r => ensures r == x)]\nfn held(x: u8) -> u8 { x * 1 }\n\
                   // unproved(pending #3)\nfn later(x: u8) -> u8 { x * 3 }\n";
        let changed = changed(asked(now), &asked(before));
        assert_eq!(names(&changed.unanswered), ["edited", "new"]);
        assert_eq!(names(&changed.answered), ["later"]);
    }

    #[test]
    fn an_answer_that_changes_alone_is_the_reviews_and_one_that_goes_is_asked_again() {
        let with = |reason: &str| asked(&format!("{reason}\n{DECIDES}"));
        let vendor = "// unproved(vendor): only the vendor knows";
        let same = changed(with(vendor), &with(vendor));
        assert!(same.answered.is_empty() && same.unanswered.is_empty());
        let other = changed(
            with("// unproved(library): regex decides it all"),
            &with(vendor),
        );
        assert_eq!((other.answered.len(), other.unanswered.len()), (1, 0));
        let gone = changed(with(""), &with(vendor));
        assert_eq!((gone.answered.len(), gone.unanswered.len()), (0, 1));
        let first = changed(with(vendor), &with(""));
        assert_eq!((first.answered.len(), first.unanswered.len()), (1, 0));
    }

    /// A repository of one crate `a`, removed when dropped.
    struct Repository(PathBuf);

    impl Repository {
        fn new(name: &str) -> Self {
            let root = std::env::temp_dir().join(format!("asked-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&root);
            std::fs::create_dir_all(root.join("crates/a/src")).unwrap();
            let it = Self(root);
            it.git(&["init", "--quiet", "--initial-branch=main"]);
            it
        }

        fn git(&self, args: &[&str]) {
            let settings = [
                "maintenance.auto=false",
                "gc.auto=0",
                "user.name=t",
                "user.email=t@example.com",
                "commit.gpgsign=false",
            ];
            let mut all: Vec<&str> = settings.iter().flat_map(|s| ["-c", *s]).collect();
            all.extend(args);
            git(&self.0, &all).unwrap();
        }

        fn write(&self, path: &str, text: &str) {
            std::fs::write(self.0.join(path), text).unwrap();
        }

        fn commit(&self) {
            self.git(&["add", "--all"]);
            self.git(&["commit", "--quiet", "--message=x"]);
        }

        fn run(&self, base: Option<&str>, no: &[(&str, usize)]) -> Outcome {
            let mut pin = Pin::parse(include_str!("../../verus.toml")).unwrap();
            pin.functions.no = no.iter().map(|&(name, n)| (name.to_owned(), n)).collect();
            let packages = ["a", "xtask"].map(|name| Package {
                name: name.to_owned(),
                src: format!("crates/{name}/src"),
            });
            let options = Options {
                base,
                issues: false,
                by_crate: base.is_none(),
                unanswered: base.is_none().then_some("a"),
            };
            run(&self.0, &packages, &pin, options).unwrap()
        }
    }

    impl Drop for Repository {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn a_run_against_a_base_asks_the_branchs_own_functions() {
        let repository = Repository::new("base");
        repository.write("crates/a/src/old.rs", DECIDES);
        repository.write("crates/a/src/moved.rs", &DECIDES.replace("fn f", "fn m"));
        repository.write(
            "crates/a/src/words.rs",
            "fn w(tracked: u8) -> bool { tracked > 1 }",
        );
        repository.commit();
        repository.git(&["branch", "base"]);
        // Moved, read for the first time, new in a file git does not know yet.
        repository.git(&["mv", "crates/a/src/moved.rs", "crates/a/src/there.rs"]);
        repository.write(
            "crates/a/src/words.rs",
            "fn w(known: u8) -> bool { known > 1 }",
        );
        repository.commit();
        repository.write("crates/a/src/new.rs", &DECIDES.replace("fn f", "fn n"));
        // What the base gained since is not the branch's.
        repository.git(&["stash", "--quiet", "--include-untracked"]);
        repository.git(&["switch", "--quiet", "base"]);
        repository.write("crates/a/src/old.rs", "fn f(x: u8) -> u8 { x + 9 }\n");
        repository.commit();
        repository.git(&["switch", "--quiet", "main"]);
        repository.git(&["stash", "pop", "--quiet"]);

        let outcome = repository.run(Some("base"), &[]);
        assert_eq!(
            outcome.problems,
            [
                "crates/a/src/new.rs:1: `n` is new or changed, and is neither proved nor says why \
                 not"
            ]
        );
        let report = outcome.report.join("\n");
        assert!(
            report.contains("crates/a/src/words.rs: cannot be read at base"),
            "{report}"
        );
        assert!(report.contains("1. Should it be proved?"), "{report}");
        assert!(
            report.contains("the 3 source files changed since base: 3 decide something"),
            "{report}"
        );

        repository.write(
            "crates/a/src/new.rs",
            &format!(
                "// unproved(vendor): only the vendor knows\n{}",
                DECIDES.replace("fn f", "fn n")
            ),
        );
        let answered = repository.run(Some("base"), &[]);
        assert_eq!(answered.problems.len(), 1, "{answered:?}");
        assert!(answered.problems[0].starts_with("a: 1 reasons"));
        assert!(!answered.report.join("\n").contains("Should it be proved?"));
        assert!(
            answered
                .report
                .join("\n")
                .contains("crates/a/src/new.rs:2: `n` unproved(vendor): only the vendor knows")
        );
        assert_eq!(answered.noes, BTreeMap::from([("a".to_owned(), 1)]));
        assert!(
            repository
                .run(Some("base"), &[("a", 1)])
                .problems
                .is_empty()
        );
    }

    #[test]
    fn a_run_of_the_workspace_lists_what_is_asked_for_and_leaves_out_what_is_not_shipped() {
        let repository = Repository::new("all");
        std::fs::create_dir_all(repository.0.join("crates/xtask/src")).unwrap();
        repository.write("crates/xtask/src/lib.rs", DECIDES);
        repository.write("crates/a/src/lib.rs", DECIDES);
        let outcome = repository.run(None, &[]);
        assert!(outcome.problems.is_empty(), "{outcome:?}");
        assert_eq!(
            outcome.report,
            [
                "functions of a with no answer:\n  crates/a/src/lib.rs:1: `f`",
                "functions of each crate:\n  a: 1 decide something: 0 proved (0%), 0 answered no, \
                 0 pending, 1 unanswered",
                "functions of the shipped crates: 1 decide something: 0 proved (0%), 0 answered no, \
                 0 pending, 1 unanswered; 0 more have nothing to decide",
            ]
        );
    }

    /// `gh`, answering by the issue it is asked of. Nothing here reaches GitHub.
    #[cfg(unix)]
    fn stand_in() -> Command {
        const SAYS: &str = r#"
case "$1 $2" in
    "api repos/opentidehq/opentide/issues/1") echo open ;;
    "api repos/opentidehq/opentide/issues/2") echo closed ;;
    "api repos/opentidehq/opentide/issues/3") echo "pull request" ;;
    "api repos/opentidehq/opentide/issues/4") echo "gh: Not Found (HTTP 404)" >&2; exit 1 ;;
    "api repos/opentidehq/opentide/issues/5") echo "gh: This issue was deleted (HTTP 410)" >&2; exit 1 ;;
    *) echo "gh: Server Error (HTTP 502)" >&2; exit 1 ;;
esac
"#;
        let mut command = Command::new("/bin/sh");
        command.args(["-c", SAYS, "gh"]);
        command
    }

    #[cfg(unix)]
    #[test]
    fn only_an_open_issue_is_open_and_a_github_that_fails_is_an_error() {
        let open = [1, 2, 3, 4, 5].map(|issue| is_open(stand_in(), issue).unwrap());
        assert_eq!(open, [true, false, false, false, false]);
        assert_eq!(
            is_open(stand_in(), 6).unwrap_err().to_string(),
            "ask GitHub for #6: gh: Server Error (HTTP 502)"
        );
    }

    /// Functions `a` and on, pending each of `issues`, and last one with no answer.
    #[cfg(unix)]
    fn pending(issues: &[u32]) -> Vec<Asked> {
        let mut text = String::new();
        for (name, issue) in ('a'..).zip(issues) {
            let function = DECIDES.replace("fn f", &format!("fn {name}"));
            text.push_str(&format!("// unproved(pending #{issue})\n{function}"));
        }
        text.push_str(DECIDES);
        asked(&text)
    }

    #[cfg(unix)]
    #[test]
    fn a_pending_issue_that_is_not_open_is_a_problem_and_each_is_asked_once() {
        let asks = std::cell::Cell::new(0);
        let gh = || {
            asks.set(asks.get() + 1);
            stand_in()
        };
        let mut outcome = Outcome::default();
        hold_to_issues(&mut outcome, &pending(&[1, 2, 2, 4]), &gh);
        let said = |line: u32, name: &str, issue: u32| {
            format!(
                "crates/a/src/x.rs:{line}: `{name}` is pending #{issue}, which is not an open \
                 issue: prove it, or name the one that will"
            )
        };
        assert_eq!(
            outcome.problems,
            [said(4, "b", 2), said(6, "c", 2), said(8, "d", 4)]
        );
        assert_eq!(outcome.report, Vec::<String>::new());
        assert_eq!(asks.get(), 3);
    }

    #[cfg(unix)]
    #[test]
    fn a_github_that_does_not_answer_is_reported_and_fails_nothing() {
        let mut outcome = Outcome::default();
        hold_to_issues(&mut outcome, &pending(&[2, 6]), &stand_in);
        assert_eq!(outcome.problems, Vec::<String>::new());
        assert_eq!(
            outcome.report,
            [
                "whether each pending issue is open is not known: ask GitHub for #6: gh: Server \
              Error (HTTP 502)"
            ]
        );
    }

    #[test]
    fn a_wrong_reason_in_a_changed_file_is_a_problem() {
        let repository = Repository::new("wrong");
        repository.write("crates/a/src/lib.rs", DECIDES);
        repository.commit();
        repository.write(
            "crates/a/src/lib.rs",
            &format!("{DECIDES}// unproved(pending #1)\nfn getter() -> u8 {{ 1 }}\n"),
        );
        assert_eq!(
            repository.run(Some("main"), &[]).problems,
            [
                "crates/a/src/lib.rs:3: `getter` has nothing to decide, so nothing asks: remove \
                 its `unproved` reason"
            ]
        );
    }

    #[test]
    fn only_shipped_source_is_read_as_it_was_at_the_base() {
        let repository = Repository::new("since");
        let files = [
            "crates/a/src/lib.rs",
            // Not Rust, outside `src/`, and a test.
            "crates/a/src/notes.md",
            "crates/a/build.rs",
            "crates/a/src/tests.rs",
        ];
        for path in files {
            repository.write(path, "one\n");
        }
        repository.commit();
        for path in files {
            repository.write(path, "two\n");
        }
        let (now, before) = since(&repository.0, "HEAD", Vec::new()).unwrap();
        assert!(now.is_empty());
        let before: Vec<_> = before
            .iter()
            .map(|(_, source)| (source.path.as_str(), source.text.as_str()))
            .collect();
        assert_eq!(before, [("crates/a/src/lib.rs", "one\n")]);
    }

    #[test]
    fn the_unanswered_of_one_crate_are_listed_and_an_unknown_crate_is_an_error() {
        let repository = Repository::new("unanswered");
        std::fs::create_dir_all(repository.0.join("crates/b/src")).unwrap();
        repository.write(
            "crates/a/src/lib.rs",
            &format!(
                "{DECIDES}// unproved(pending #1)\n{}",
                DECIDES.replace("fn f", "fn g")
            ),
        );
        repository.write("crates/b/src/lib.rs", DECIDES);
        let pin = Pin::parse(include_str!("../../verus.toml")).unwrap();
        let packages = ["a", "b"].map(|name| Package {
            name: name.to_owned(),
            src: format!("crates/{name}/src"),
        });
        let of = |name: &'static str| {
            let options = Options {
                base: None,
                issues: false,
                by_crate: false,
                unanswered: Some(name),
            };
            run(&repository.0, &packages, &pin, options)
        };
        assert_eq!(
            of("a").unwrap().report[0],
            "functions of a with no answer:\n  crates/a/src/lib.rs:1: `f`"
        );
        assert_eq!(
            of("c").unwrap_err().to_string(),
            "no workspace package is named c"
        );
    }

    #[test]
    fn a_base_git_does_not_know_is_a_run_that_could_not_happen() {
        let repository = Repository::new("unknown");
        repository.write("crates/a/src/lib.rs", DECIDES);
        repository.commit();
        assert!(since(&repository.0, "nowhere", Vec::new()).is_err());
    }
}
