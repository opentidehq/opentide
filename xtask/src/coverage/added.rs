//! `cargo xtask coverage new`: every line a change adds is run by a test, or says beside it why it
//! cannot be (#5255). It takes the counts as LCOV, whoever measured them, and a revision.

use super::counted::{Files, Problem, ranges};
use super::{Member, member_of};
use anyhow::{Context, Result, bail};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The lines each Rust file of the working tree at `root` has that `base` has not. A file that
/// moved keeps its lines, and so does a line whose indentation alone changed.
///
/// # Errors
///
/// git cannot run, or knows no `base`.
pub fn added_since(root: &Path, base: &str) -> Result<BTreeMap<PathBuf, BTreeSet<u32>>> {
    let output = git(
        root,
        // Settings of the machine that change what a diff looks like are overridden.
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-color",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            "--find-renames",
            "--ignore-all-space",
            "--unified=0",
            "--inter-hunk-context=0",
            // A file with a NUL byte in it, or one `.gitattributes` gives no diff, is text too.
            "--text",
            "--end-of-options",
            base,
            "--",
            "*.rs",
        ],
    )
    .with_context(|| format!("git diff {base}"))?;
    let mut added: BTreeMap<PathBuf, BTreeSet<u32>> = parse_diff(&output)
        .with_context(|| format!("read git diff {base}"))?
        .into_iter()
        .map(|(path, lines)| (root.join(path), lines))
        .collect();
    // A file not added to git yet is in no diff, and all of it is new.
    let untracked = git(
        root,
        &[
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            "*.rs",
        ],
    )
    .context("list the files git does not track")?;
    for name in untracked.split_terminator('\0') {
        let path = root.join(name);
        let text =
            std::fs::read_to_string(&path).with_context(|| format!("read {}", path.display()))?;
        added.insert(
            path,
            (1..).zip(text.lines()).map(|(line, _)| line).collect(),
        );
    }
    Ok(added)
}

/// What git prints for `arguments` in the working tree at `root`.
fn git(root: &Path, arguments: &[&str]) -> Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        // A setting of the machine that changes how a path looks.
        .args(["-c", "core.quotePath=false"])
        .args(arguments)
        .env_remove("GIT_DIFF_OPTS")
        .output()
        .context("run git")?;
    if !output.status.success() {
        bail!("{}", String::from_utf8_lossy(&output.stderr).trim());
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Refuses counts taken here before a file of `added` was last written: they are of other lines.
///
/// # Errors
///
/// A file is newer than one of the `reports`, or the time of one cannot be read.
pub fn not_edited_since(
    added: &BTreeMap<PathBuf, BTreeSet<u32>>,
    reports: &[PathBuf],
) -> Result<()> {
    let written = |path: &Path| {
        std::fs::metadata(path)
            .and_then(|file| file.modified())
            .with_context(|| format!("read when {} was written", path.display()))
    };
    for report in reports {
        let counted = written(report)?;
        for path in added.keys() {
            if written(path)? > counted {
                bail!(
                    "{} was written after {}: run the tests again",
                    path.display(),
                    report.display()
                );
            }
        }
    }
    Ok(())
}

/// The added lines of a diff without context lines, by path.
///
/// # Errors
///
/// A hunk is not as long as it says.
fn parse_diff(text: &str) -> Result<BTreeMap<String, BTreeSet<u32>>> {
    let mut added: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    let mut path = None;
    // The lines of the current hunk still to come: a removed line may itself read `-- x`, and an
    // added one `++ b/x`.
    let mut left = 0;
    for line in text.lines() {
        if left > 0 {
            match line.chars().next() {
                Some('+' | '-') => left -= 1,
                // `\ No newline at end of file`
                Some('\\') => {}
                _ => bail!("a hunk of {} holds `{line}`", path.unwrap_or_default()),
            }
        } else if let Some(hunk) = line.strip_prefix("@@ -") {
            let mut sides = hunk.split(' ');
            let removed = side(sides.next().unwrap_or_default());
            let new = side(sides.next().unwrap_or_default().trim_start_matches('+'));
            left = removed.1 + new.1;
            if let Some(path) = &path {
                added
                    .entry(String::clone(path))
                    .or_default()
                    .extend(new.0..new.0 + new.1);
            }
        } else if let Some(name) = line.strip_prefix("+++ ") {
            // git ends the name with a tab when it holds a space.
            path = name
                .trim_end_matches('\t')
                .strip_prefix("b/")
                .map(str::to_owned);
        }
    }
    anyhow::ensure!(left == 0, "the diff ends inside a hunk");
    Ok(added)
}

/// `<first>,<count>` of a hunk's header; the count is left out when it is 1.
fn side(text: &str) -> (u32, u32) {
    let (first, count) = text.split_once(',').unwrap_or((text, "1"));
    (first.parse().unwrap_or(0), count.parse().unwrap_or(0))
}

/// Takes the files of `crates` out of what a change adds, and returns those of them that add a line.
/// For counts that leave out the tests of a crate: what they say of its lines is not the answer.
pub fn leave_out(
    added: &mut BTreeMap<PathBuf, BTreeSet<u32>>,
    members: &[Member],
    crates: &[String],
) -> BTreeSet<String> {
    let mut left_out = BTreeSet::new();
    added.retain(|path, lines| match member_of(members, path) {
        Some(member) if crates.contains(&member.name) => {
            if !lines.is_empty() {
                left_out.insert(member.name.clone());
            }
            false
        }
        _ => true,
    });
    left_out
}

/// What a change adds, against the counts.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct NewLines {
    /// Added lines a test ran.
    pub ran: usize,
    /// Added lines with a reason.
    pub excused: usize,
    /// Added lines no test ran, by file.
    pub missed: BTreeMap<PathBuf, BTreeSet<u32>>,
    /// Changed files the counts say nothing of, in a crate they measured: no function in them, or
    /// none this machine compiles.
    pub silent: BTreeSet<PathBuf>,
    /// Changed files with functions that the counts say nothing of, in a crate they measured.
    pub uncounted: BTreeSet<PathBuf>,
    /// Changed crates the counts say nothing of.
    pub unmeasured: BTreeSet<String>,
    /// Reasons that are wrong, in any file measured.
    pub problems: Vec<Problem>,
}

/// Compares the lines a change adds with the counts. `ghosts` are the crates with no code to run.
pub fn judge(
    members: &[Member],
    ghosts: &BTreeSet<&str>,
    added: &BTreeMap<PathBuf, BTreeSet<u32>>,
    files: &Files,
) -> NewLines {
    let measured: BTreeSet<&str> = files
        .counted
        .keys()
        .filter_map(|path| member_of(members, path))
        .map(|member| member.name.as_str())
        .collect();
    let mut found = NewLines {
        problems: files
            .counted
            .values()
            .flat_map(|file| file.problems.iter().cloned())
            .collect(),
        ..NewLines::default()
    };
    // Code that a change only removes needs no test.
    for (path, lines) in added.iter().filter(|(_, lines)| !lines.is_empty()) {
        let Some(member) = member_of(members, path) else {
            continue;
        };
        // A build script runs before the tests are built: it is not measured.
        let script = path.strip_prefix(&member.dir) == Ok(Path::new("build.rs"));
        if script || ghosts.contains(member.name.as_str()) || files.is_test(members, path) {
            continue;
        }
        let Some(file) = files.counted.get(path) else {
            if !measured.contains(member.name.as_str()) {
                found.unmeasured.insert(member.name.clone());
            } else if files.has_counts(path) {
                found.uncounted.insert(path.clone());
            } else {
                found.silent.insert(path.clone());
            }
            continue;
        };
        found.ran += file.ran.intersection(lines).count();
        found.excused += file.excused.intersection(lines).count();
        let missed: BTreeSet<u32> = file.missed.intersection(lines).copied().collect();
        if !missed.is_empty() {
            found.missed.insert(path.clone(), missed);
        }
    }
    found
}

impl NewLines {
    /// Whether the change may go in.
    pub fn passed(&self) -> bool {
        self.missed.is_empty()
            && self.uncounted.is_empty()
            && self.unmeasured.is_empty()
            && self.problems.is_empty()
    }

    /// The verdict in words, with what to do.
    pub fn text(&self, root: &Path) -> String {
        let mut out = String::new();
        let missed: usize = self.missed.values().map(BTreeSet::len).sum();
        let _ = writeln!(
            out,
            "coverage new: {} added lines of code: {} ran in a test, {} have a reason, {missed} \
             have neither",
            self.ran + self.excused + missed,
            self.ran,
            self.excused,
        );
        for path in &self.silent {
            let _ = writeln!(
                out,
                "note: no line of {} was measured: it has no function, or none compiled here",
                super::fuzz::relative(root, path)
            );
        }
        for (path, lines) in &self.missed {
            let _ = writeln!(
                out,
                "error: {}: no test runs line {}",
                super::fuzz::relative(root, path),
                ranges(lines.iter().copied())
            );
        }
        for path in &self.uncounted {
            let _ = writeln!(
                out,
                "error: {} has functions, and the counts hold nothing of it: no `mod` declares \
                 it, or the counts are older than it",
                super::fuzz::relative(root, path)
            );
        }
        for krate in &self.unmeasured {
            let _ = writeln!(
                out,
                "error: `{krate}` changed, and the counts hold nothing of it: its tests did not \
                 run, or their counts were not passed"
            );
        }
        for problem in &self.problems {
            let _ = writeln!(out, "error: {}", problem.shown(root));
        }
        if missed > 0 {
            let _ = writeln!(
                out,
                "Test each line, or delete it. For one that cannot run, write above it \
                 `// uncovered(<cause>): <reason>`, with a cause of: {} \
                 (docs/internal/test-strength.md).",
                super::counted::CAUSES.join(", ")
            );
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &str) -> Vec<(String, Vec<u32>)> {
        parse_diff(text)
            .unwrap()
            .into_iter()
            .map(|(path, lines)| (path, lines.into_iter().collect()))
            .collect()
    }

    #[test]
    fn a_diffs_hunks_give_the_added_lines_of_each_file() {
        let text = "\
diff --git a/a b.rs b/a b.rs
--- a/a b.rs
+++ b/a b.rs\t
@@ -1 +1,2 @@ fn f() {
-old
+one
+two
@@ -9,3 +10,0 @@
--- a/not/a/file.rs
-x
-y
@@ -20,0 +18 @@
+++ b/not/a/file.rs
@@ -30,0 +30 @@
+z
@@ -40 +41 @@
-p
\\ No newline at end of file
+q
diff --git a/gone.rs b/gone.rs
--- a/gone.rs
+++ /dev/null
@@ -1 +0,0 @@
-x
diff --git a/new.rs b/new.rs
--- /dev/null
+++ b/new.rs
@@ -0,0 +1,3 @@
+a
+b
+c
\\ No newline at end of file
";
        assert_eq!(
            lines(text),
            [
                ("a b.rs".to_owned(), vec![1, 2, 18, 30, 41]),
                ("new.rs".to_owned(), vec![1, 2, 3])
            ]
        );
    }

    #[test]
    fn a_hunk_of_another_length_is_an_error() {
        let head = "+++ b/a.rs\n@@ -1 +1 @@\n-x\n";
        for (rest, said) in [
            (" same\n+y\n", "a hunk of a.rs holds ` same`"),
            ("\n", "a hunk of a.rs holds ``"),
            ("", "the diff ends inside a hunk"),
        ] {
            let error = parse_diff(&format!("{head}{rest}")).unwrap_err();
            assert_eq!(error.to_string(), said);
        }
    }
}
