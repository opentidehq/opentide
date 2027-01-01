//! `cargo xtask verify --compare <rev>`: a refactor of verified code proves
//! the same and builds the same (#4116).
//!
//! Moving a crate's code out of `verus!` into `#[verus_spec]` style must
//! change neither what is proved nor what ships. Two gates hold it, each run on the tree at `<rev>` (extracted
//! beside the target directory with `git archive`, the working tree never
//! touched) and on the working tree:
//!
//! 1. **The proof count.** Each crate's `verification results:: N verified, 0
//!    errors` line must read the same at both: the same obligations hold,
//!    none lost, none added.
//! 2. **The erased build** (`--erased`). The crate's macro expansion under a
//!    normal build (`rustc -Zunpretty=expanded`, the toolchain's own
//!    `RUSTC_BOOTSTRAP` allowance, no `cargo-expand`) must hold the same items
//!    at both, up to their order and how an `impl` is split: ghost code is
//!    erased, so what is compiled is what shipped before. Read as the same,
//!    because they change what the compiler says and not what it builds:
//!    doc comments and `expect`/`allow` attributes; the empty blocks a normal
//!    build leaves where a proof block stood (and a `;` after a loop, and a
//!    `;` alone where a `proof! { .. }` statement stood); and the
//!    braces `rustfmt` puts round a closure's or a match arm's body. Anything
//!    else, an attribute included, is a difference.

#![expect(
    clippy::string_slice,
    reason = "the indices are `char_indices` offsets, a matched ASCII token, or the first 12 characters of a hex object name"
)]

use crate::pin::Pin;
use anyhow::{Context, Result, bail};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The two numbers of Verus's `verification results::` line.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Counts {
    /// Obligations that hold.
    pub verified: u64,
    /// Obligations that do not.
    pub errors: u64,
}

/// The `verification results:: N verified, M errors` lines of a run's output,
/// added up: a package with a library and a binary prints one per target. No
/// line is an error: a count is only compared when there is one.
pub fn parse_results(output: &str) -> Result<Counts> {
    let mut found = Vec::new();
    for line in output.lines() {
        let Some(rest) = line.trim().strip_prefix("verification results::") else {
            continue;
        };
        let words: Vec<&str> = rest.split_whitespace().collect();
        let [verified, "verified,", errors, tail, ..] = words[..] else {
            bail!("cannot read the line {line:?}");
        };
        if !tail.starts_with("errors") {
            bail!("cannot read the line {line:?}");
        }
        found.push(Counts {
            verified: verified.parse()?,
            errors: errors.parse()?,
        });
    }
    if found.is_empty() {
        bail!("no `verification results::` line in the output");
    }
    Ok(Counts {
        verified: found.iter().map(|c| c.verified).sum(),
        errors: found.iter().map(|c| c.errors).sum(),
    })
}

/// What disagrees between the proof counts of two trees; empty when none.
pub fn disagreements(
    before: &BTreeMap<String, Counts>,
    after: &BTreeMap<String, Counts>,
) -> Vec<String> {
    let mut problems = Vec::new();
    for (name, old) in before {
        match after.get(name) {
            None => problems.push(format!("{name}: proved before, not after")),
            Some(new) if new != old => problems.push(format!(
                "{name}: {} verified, {} errors before; {} verified, {} errors after",
                old.verified, old.errors, new.verified, new.errors
            )),
            Some(new) if new.errors != 0 => {
                problems.push(format!("{name}: {} errors", new.errors));
            }
            Some(_) => {}
        }
    }
    for name in after.keys().filter(|name| !before.contains_key(*name)) {
        problems.push(format!("{name}: proved after, not before"));
    }
    problems
}

/// A key without the attributes that change what the compiler says and not
/// what it builds: documentation and the lint levels `expect` and `allow`.
///
/// The text of a doc comment reaches the expansion by two routes (rustc's own
/// lowering, and the `verus!` macro's printing, which escapes a quote another
/// way); a lint expectation moves with the code it covers, and one that a move
/// made unfulfilled fails `clippy -D warnings`.
fn without_inert_attributes(key: &str) -> String {
    const OPEN: &str = "# [";
    let mut out = String::with_capacity(key.len());
    let mut rest = key;
    while let Some(at) = rest.find(OPEN) {
        out.push_str(&rest[..at]);
        let attribute = &rest[at..];
        let Some(end) = attribute_end(&attribute[OPEN.len()..]) else {
            // Unbalanced: leave the rest as it is.
            out.push_str(attribute);
            return out;
        };
        let (whole, tail) = attribute.split_at(OPEN.len() + end);
        // Only its start is looked at, so its closing `]` may stay.
        let inner = whole[OPEN.len()..].trim_start();
        if inner.starts_with("doc =")
            || inner.starts_with("expect (")
            || inner.starts_with("allow (")
        {
            rest = tail.trim_start();
        } else {
            out.push_str(whole);
            rest = tail;
        }
    }
    out.push_str(rest);
    out
}

/// The length of the attribute's text up to and including its closing `]`,
/// given the text after `# [`; strings and brackets nest.
fn attribute_end(text: &str) -> Option<usize> {
    let mut depth = 1usize;
    let mut chars = text.char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '"' => {
                while let Some((_, d)) = chars.next() {
                    match d {
                        '\\' => {
                            chars.next();
                        }
                        '"' => break,
                        _ => {}
                    }
                }
            }
            '[' | '(' | '{' => depth += 1,
            ']' | ')' | '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
    }
    None
}

/// What a normal build erases a ghost statement to: an empty block, `{}`, kept
/// where the statement stood, where the attribute form leaves nothing. An empty
/// block has no effect, and a block's type is the same without it, so the
/// expansions are read without them.
struct DropEmptyBlocks;

/// `{ e }` as `e`: the braces of a closure's or a match arm's body, which
/// `rustfmt` adds around a body that spans lines. In those two places the
/// block and its tail expression are the same value, with the same temporaries.
fn unbraced(body: &mut verus_syn::Expr) {
    use verus_syn::{Expr, Stmt};
    loop {
        let Expr::Block(block) = body else { return };
        if block.label.is_some() || !block.attrs.is_empty() || block.block.stmts.len() != 1 {
            return;
        }
        let Some(Stmt::Expr(_, None)) = block.block.stmts.first() else {
            return;
        };
        let Some(Stmt::Expr(inner, None)) = block.block.stmts.pop() else {
            return;
        };
        *body = inner;
    }
}

impl verus_syn::visit_mut::VisitMut for DropEmptyBlocks {
    fn visit_expr_closure_mut(&mut self, closure: &mut verus_syn::ExprClosure) {
        verus_syn::visit_mut::visit_expr_closure_mut(self, closure);
        unbraced(&mut closure.body);
    }

    fn visit_arm_mut(&mut self, arm: &mut verus_syn::Arm) {
        verus_syn::visit_mut::visit_arm_mut(self, arm);
        unbraced(&mut arm.body);
        // `rustfmt` drops the comma after an arm whose body is a block.
        arm.comma = None;
    }

    fn visit_block_mut(&mut self, block: &mut verus_syn::Block) {
        verus_syn::visit_mut::visit_block_mut(self, block);
        block.stmts.retain(|stmt| {
            !matches!(
                stmt,
                verus_syn::Stmt::Expr(verus_syn::Expr::Block(inner), _)
                    if inner.label.is_none()
                        && inner.attrs.is_empty()
                        && inner.block.stmts.is_empty()
            ) && !matches!(
                // A `;` alone: where a `proof! { .. }` statement stood.
                stmt,
                verus_syn::Stmt::Expr(verus_syn::Expr::Verbatim(tokens), Some(_))
                    if tokens.is_empty()
            )
        });
        // A `while` or `for` is `()` with its `;` or without it, and so is an
        // `if` without an `else`; a block-like statement that something
        // follows has its `;` for nothing.
        let last = block.stmts.len().saturating_sub(1);
        for (at, stmt) in block.stmts.iter_mut().enumerate() {
            let verus_syn::Stmt::Expr(expr, semi) = stmt else {
                continue;
            };
            let unit_anyway = match expr {
                verus_syn::Expr::While(_) | verus_syn::Expr::ForLoop(_) => true,
                verus_syn::Expr::If(_) => is_unit_valued(expr),
                _ => false,
            };
            let block_like = matches!(
                expr,
                verus_syn::Expr::If(_)
                    | verus_syn::Expr::Match(_)
                    | verus_syn::Expr::Loop(_)
                    | verus_syn::Expr::While(_)
                    | verus_syn::Expr::ForLoop(_)
            );
            if unit_anyway || (block_like && at != last) {
                *semi = None;
            }
        }
    }
}

/// Whether an `if` chain is `()` whichever branch runs: no final `else`, or
/// every branch a block that ends in a statement.
fn is_unit_valued(expr: &verus_syn::Expr) -> bool {
    let unit_block = |block: &verus_syn::Block| match block.stmts.last() {
        Some(verus_syn::Stmt::Expr(tail, None)) => is_unit_valued(tail),
        _ => true,
    };
    match expr {
        verus_syn::Expr::If(branch) => {
            unit_block(&branch.then_branch)
                && branch
                    .else_branch
                    .as_ref()
                    .is_none_or(|(_, other)| is_unit_valued(other))
        }
        verus_syn::Expr::Block(block) => unit_block(&block.block),
        _ => false,
    }
}

/// The multiset of items of an expanded crate, flat: a module's items under
/// its path, an `impl`'s items one each under the impl's header (so that one
/// `impl` split in two reads as it did).
pub fn items_of(expanded: &str) -> Result<BTreeMap<String, usize>> {
    use quote::ToTokens;
    fn walk(items: &[verus_syn::Item], path: &str, out: &mut BTreeMap<String, usize>) {
        for item in items {
            match item {
                verus_syn::Item::Mod(module) if module.content.is_some() => {
                    let inner = module.content.as_ref().map_or(&[][..], |(_, items)| items);
                    walk(inner, &format!("{path}{}::", module.ident), out);
                }
                verus_syn::Item::Impl(block) => {
                    let mut header = proc_macro2::TokenStream::new();
                    block.generics.to_tokens(&mut header);
                    if let Some((bang, path, _)) = &block.trait_ {
                        bang.to_tokens(&mut header);
                        path.to_tokens(&mut header);
                    }
                    block.self_ty.to_tokens(&mut header);
                    for attr in &block.attrs {
                        attr.to_tokens(&mut header);
                    }
                    let header = without_inert_attributes(&header.to_string())
                        .trim()
                        .to_string();
                    for member in &block.items {
                        let key = format!(
                            "{path}impl {header} => {}",
                            without_inert_attributes(&member.to_token_stream().to_string())
                        );
                        *out.entry(key).or_default() += 1;
                    }
                    // An inherent impl of nothing (the ghost items it held are
                    // erased) defines nothing.
                    if block.items.is_empty() && block.trait_.is_some() {
                        *out.entry(format!("{path}impl {header} => ")).or_default() += 1;
                    }
                }
                other => {
                    *out.entry(format!(
                        "{path}{}",
                        without_inert_attributes(&other.to_token_stream().to_string())
                    ))
                    .or_default() += 1;
                }
            }
        }
    }
    let mut file = verus_syn::parse_file(expanded).context("parse the expanded crate")?;
    verus_syn::visit_mut::visit_file_mut(&mut DropEmptyBlocks, &mut file);
    let mut out = BTreeMap::new();
    walk(&file.items, "", &mut out);
    Ok(out)
}

/// The items one expansion holds and the other does not, each as a short line.
pub fn item_differences(
    before: &BTreeMap<String, usize>,
    after: &BTreeMap<String, usize>,
) -> Vec<String> {
    let only = |from: &BTreeMap<String, usize>, other: &BTreeMap<String, usize>| {
        from.iter()
            .filter(|(key, count)| other.get(*key).copied().unwrap_or(0) < **count)
            .map(|(key, _)| key.clone())
            .collect::<Vec<_>>()
    };
    let (gone, new) = (only(before, after), only(after, before));
    let mut out = Vec::new();
    for key in &gone {
        // The item of the other side that reads most like this one, and where they part.
        let partner = new
            .iter()
            .map(|other| (common_prefix(key, other), other))
            .max_by_key(|(len, _)| *len);
        match partner {
            Some((len, other)) if len >= 40 => out.push(format!(
                "differs: ...{}\n      before: ...{}\n      after:  ...{}",
                context(&key[..len], 80),
                excerpt(&key[len..], 160),
                excerpt(&other[len..], 160),
            )),
            _ => out.push(format!("only before: {}", excerpt(key, 300))),
        }
    }
    for key in &new {
        let paired = gone.iter().any(|other| common_prefix(key, other) >= 40);
        if !paired {
            out.push(format!("only after: {}", excerpt(key, 300)));
        }
    }
    out
}

/// The length of the text two keys share from their start, on a character.
fn common_prefix(a: &str, b: &str) -> usize {
    a.char_indices()
        .zip(b.chars())
        .take_while(|((_, x), y)| x == y)
        .last()
        .map_or(0, |((i, c), _)| i + c.len_utf8())
}

/// The first `max` characters of `text`.
fn excerpt(text: &str, max: usize) -> String {
    text.chars().take(max).collect()
}

/// The last `max` characters of `text`.
fn context(text: &str, max: usize) -> String {
    let mut tail: Vec<char> = text.chars().rev().take(max).collect();
    tail.reverse();
    tail.into_iter().collect()
}

/// What a command printed.
pub(crate) struct Printed {
    /// Its standard output.
    pub(crate) stdout: String,
    /// Both its streams, in the order their lines came.
    pub(crate) all: String,
}

/// Runs `command` and returns what it prints, each line given to `echo` as it comes, with whether
/// it is of its standard output.
pub(crate) fn tee(
    mut command: Command,
    mut echo: impl FnMut(bool, &str),
) -> Result<(std::process::ExitStatus, Printed)> {
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = command.spawn().context("spawn the command")?;
    let stdout = child.stdout.take().context("stdout")?;
    let stderr = child.stderr.take().context("stderr")?;
    let (sender, receiver) = std::sync::mpsc::channel::<(bool, String)>();
    let mut threads = Vec::new();
    for (is_stdout, stream) in [
        (true, Box::new(stdout) as Box<dyn std::io::Read + Send>),
        (false, Box::new(stderr) as Box<dyn std::io::Read + Send>),
    ] {
        let sender = sender.clone();
        threads.push(std::thread::spawn(move || {
            for line in BufReader::new(stream).lines().map_while(Result::ok) {
                if sender.send((is_stdout, line)).is_err() {
                    break;
                }
            }
        }));
    }
    drop(sender);
    let mut printed = Printed {
        stdout: String::new(),
        all: String::new(),
    };
    for (is_stdout, line) in receiver {
        echo(is_stdout, &line);
        if is_stdout {
            printed.stdout.push_str(&line);
            printed.stdout.push('\n');
        }
        printed.all.push_str(&line);
        printed.all.push('\n');
    }
    for thread in threads {
        let _ = thread.join();
    }
    Ok((child.wait()?, printed))
}

/// The proof count of `krate` in the tree at `tree`.
fn prove(tree: &Path, target: &Path, pin: &Pin, krate: &str) -> Result<Counts> {
    let mut command = Command::new("cargo");
    command
        .current_dir(tree)
        .env("RUSTUP_TOOLCHAIN", &pin.verus.rust)
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .args(["verus", "focus", "--locked", "-p", krate])
        .arg("--target-dir")
        .arg(target);
    let (status, output) = tee(command, |_, line| eprintln!("{line}"))?;
    if !status.success() {
        bail!("{krate}: Verus failed in {} ({status})", tree.display());
    }
    parse_results(&output.all).with_context(|| format!("{krate} in {}", tree.display()))
}

/// The expansion of `krate`'s library under a normal build, in the tree at
/// `tree`.
fn expand(tree: &Path, target: &Path, krate: &str) -> Result<String> {
    let output = Command::new("cargo")
        .current_dir(tree)
        // The workspace's own toolchain (rust-toolchain.toml), not Verus's.
        .env_remove("RUSTUP_TOOLCHAIN")
        .env("RUSTC_BOOTSTRAP", "1")
        // No compiler cache: an expansion is printed, not written, and sccache fails on it
        // ("failed to zip up compiler outputs"). Empty overrides a wrapper set in a config file.
        .env("RUSTC_WRAPPER", "")
        .env("RUSTC_WORKSPACE_WRAPPER", "")
        .env("CARGO_TARGET_DIR", target)
        .args([
            "rustc",
            "--locked",
            "--quiet",
            "-p",
            krate,
            "--lib",
            "--profile",
            "check",
            "--",
            "-Zunpretty=expanded",
        ])
        .output()
        .context("run cargo rustc")?;
    if !output.status.success() {
        bail!(
            "{krate}: cargo rustc failed in {}: {}",
            tree.display(),
            String::from_utf8_lossy(&output.stderr)
                .lines()
                .rev()
                .take(15)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    // What `verus_syn` cannot read in rustc's expansion of std and clap
    // macros, the same text in both trees, is rewritten to what it can:
    // `pin!`'s `super let`, clap's `(&&&&&&auto)`.
    Ok(callsite_lines_erased(
        &String::from_utf8(output.stdout).context("the expansion is not UTF-8")?,
    )
    .replace("super let ", "let ")
    // clap's autoref specialisation, `(&&&&&&auto)`: `verus_syn` reads
    // `&&&` as Verus's leading conjunction.
    .replace("(&&&&&&auto)", "(&auto)")
    // A variable named `tracked` or `ghost` (`let tracked = ..`), which
    // `verus_syn` reads as Verus's `let tracked x`.
    .replace("let tracked =", "let tracked_ =")
    .replace("let tracked:", "let tracked_:")
    .replace("let ghost =", "let ghost_ =")
    .replace("let ghost:", "let ghost_:"))
}

/// Extracts `rev` of the repository at `root` into a new directory under
/// `target`.
fn extract(root: &Path, target: &Path, rev: &str) -> Result<(PathBuf, String)> {
    let named = Command::new("git")
        .current_dir(root)
        .args(["rev-parse", "--verify", &format!("{rev}^{{commit}}")])
        .output()
        .context("run git rev-parse")?;
    if !named.status.success() {
        bail!(
            "{rev} is not a commit: {}",
            String::from_utf8_lossy(&named.stderr).trim()
        );
    }
    let sha = String::from_utf8(named.stdout)?.trim().to_string();
    let dir = target.join("compare").join(&sha[..12]);
    if dir.exists() {
        std::fs::remove_dir_all(&dir).with_context(|| format!("clear {}", dir.display()))?;
    }
    std::fs::create_dir_all(&dir).with_context(|| format!("create {}", dir.display()))?;
    let mut archive = Command::new("git")
        .current_dir(root)
        // The commit's bytes: git archive converts line ends as a checkout does.
        .args(["-c", "core.autocrlf=false", "archive", "--format=tar", &sha])
        .stdout(Stdio::piped())
        .spawn()
        .context("run git archive")?;
    let unpack = Command::new("tar")
        .current_dir(&dir)
        .arg("-x")
        .stdin(archive.stdout.take().context("git archive's output")?)
        .status()
        .context("run tar")?;
    if !archive.wait()?.success() || !unpack.success() {
        bail!("cannot extract {sha} into {}", dir.display());
    }
    Ok((dir, sha))
}

/// What `--compare` checks.
pub struct Plan<'a> {
    /// The workspace (the working tree).
    pub root: &'a Path,
    /// Verus's target directory.
    pub target: &'a Path,
    /// The pin.
    pub pin: &'a Pin,
    /// The crates to compare.
    pub crates: &'a [&'a str],
    /// The commit to compare against.
    pub rev: &'a str,
    /// Also compare the erased build.
    pub erased: bool,
}

/// Compares the working tree with `rev`: whether every gate holds.
pub fn run(plan: &Plan<'_>) -> Result<bool> {
    let (tree, sha) = extract(plan.root, plan.target, plan.rev)?;
    let result = compare_trees(plan, &tree, &sha);
    if let Err(error) = std::fs::remove_dir_all(&tree) {
        eprintln!("compare: cannot remove {}: {error}", tree.display());
    }
    result
}

fn compare_trees(plan: &Plan<'_>, tree: &Path, sha: &str) -> Result<bool> {
    let mut before = BTreeMap::new();
    let mut after = BTreeMap::new();
    for krate in plan.crates {
        println!("compare: proving {krate} at {}", &sha[..12]);
        before.insert(
            (*krate).to_string(),
            prove(tree, plan.target, plan.pin, krate)?,
        );
        println!("compare: proving {krate} in the working tree");
        after.insert(
            (*krate).to_string(),
            prove(plan.root, plan.target, plan.pin, krate)?,
        );
    }
    println!("compare: proof counts, {} -> working tree", &sha[..12]);
    for (name, old) in &before {
        let new = after[name];
        println!(
            "  {name}: {} verified, {} errors -> {} verified, {} errors",
            old.verified, old.errors, new.verified, new.errors
        );
    }
    let mut problems = disagreements(&before, &after);

    if plan.erased {
        let target = plan.target.join("compare-erased");
        for krate in plan.crates {
            println!("compare: expanding {krate} under a normal build, both trees");
            let old = items_of(&expand(tree, &target, krate)?)?;
            let new = items_of(&expand(plan.root, &target, krate)?)?;
            let differences = item_differences(&old, &new);
            println!(
                "  {krate}: {} item(s) before, {} after, {} difference(s)",
                old.values().sum::<usize>(),
                new.values().sum::<usize>(),
                differences.len()
            );
            for line in &differences {
                println!("    {line}");
            }
            problems.extend(erased_problem(krate, &differences));
        }
    }
    for problem in &problems {
        println!("compare: {problem}");
    }
    if problems.is_empty() {
        println!(
            "compare: the same proofs{}",
            if plan.erased {
                " and the same erased build"
            } else {
                ""
            }
        );
    }
    Ok(problems.is_empty())
}

/// The problem an erased build of `krate` with these `differences` is: none when it is the same.
fn erased_problem(krate: &str, differences: &[String]) -> Option<String> {
    (!differences.is_empty()).then(|| format!("{krate}: the erased build differs"))
}

/// `text` with the line a `tracing` event is on taken out of its metadata
/// (`"event path.rs:477"` and the `Some(477u32)` after it): a move shifts
/// the line, and nothing else of the event.
pub fn callsite_lines_erased(text: &str) -> String {
    const EVENT: &str = "Metadata::new(\"event ";
    const LINE: &str = "Option::Some(";
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(EVENT) {
        let (head, tail) = rest.split_at(at + EVENT.len());
        out.push_str(head);
        let Some(quote) = tail.find('"') else {
            rest = tail;
            break;
        };
        let name = &tail[..quote];
        let Some(colon) = name.rfind(':').filter(|colon| {
            name[colon + 1..].bytes().all(|b| b.is_ascii_digit()) && colon + 1 < name.len()
        }) else {
            rest = tail;
            continue;
        };
        out.push_str(&name[..=colon]);
        out.push('0');
        let after = &tail[quote..];
        // The `Some(<line>u32)` that follows the file's `Some("path")`.
        let mut cursor = after;
        let mut written = String::new();
        let mut skipped = 0;
        while let Some(found) = cursor.find(LINE) {
            let value = &cursor[found + LINE.len()..];
            let digits = value.bytes().take_while(u8::is_ascii_digit).count();
            written.push_str(&cursor[..found + LINE.len()]);
            if digits > 0 && value[digits..].starts_with("u32)") {
                written.push('0');
                cursor = &value[digits..];
                skipped = 1;
                break;
            }
            cursor = value;
        }
        if skipped == 0 {
            written.clear();
            cursor = after;
        }
        out.push_str(&written);
        rest = cursor;
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_erased_build_with_differences_is_a_problem() {
        assert_eq!(erased_problem("a", &[]), None);
        assert_eq!(
            erased_problem("a", &["- fn f".to_owned()]),
            Some("a: the erased build differs".to_owned())
        );
    }

    /// A new empty directory of the system's temporary one, for this test alone, removed when
    /// dropped (a failed assertion included).
    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn scratch(name: &str) -> Scratch {
        let dir =
            std::env::temp_dir().join(format!("xtask-verus-compare-{name}-{}", std::process::id()));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        std::fs::create_dir_all(&dir).unwrap();
        Scratch(dir)
    }

    /// `git` in `root`, with a fixed identity and none of the machine's configuration, hooks or
    /// enclosing repository (a hook's `GIT_DIR`).
    fn git(root: &Path, args: &[&str]) {
        let status = Command::new("git")
            .current_dir(root)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
            .args([
                "-c",
                "commit.gpgsign=false",
                "-c",
                "core.hooksPath=/dev/null",
            ])
            .args(args)
            .status()
            .unwrap();
        assert!(status.success(), "git {args:?}");
    }

    /// A commit is extracted whole into a directory of its own, named by its hash.
    #[test]
    fn a_commit_is_extracted_into_a_directory_named_by_its_hash() {
        let (root, target) = (scratch("extract-root"), scratch("extract-target"));
        let (root, target) = (&root.0, &target.0);
        git(root, &["init", "-q"]);
        std::fs::write(root.join("a.txt"), "one\n").unwrap();
        git(root, &["add", "a.txt"]);
        git(root, &["commit", "-q", "-m", "one"]);
        // As Git for Windows is installed: it writes CRLF into the working tree.
        git(root, &["config", "core.autocrlf", "true"]);
        // The working tree moves on; the commit's text is what is extracted.
        std::fs::write(root.join("a.txt"), "two\n").unwrap();
        let (dir, sha) = extract(root, target, "HEAD").unwrap();
        assert_eq!(sha.len(), 40, "{sha}");
        assert!(sha.bytes().all(|b| b.is_ascii_hexdigit()), "{sha}");
        assert_eq!(dir, target.join("compare").join(&sha[..12]));
        assert_eq!(std::fs::read_to_string(dir.join("a.txt")).unwrap(), "one\n");
        assert!(extract(root, target, "no-such-rev").is_err());
    }

    /// A `tar` that fails on what `git archive` wrote is an error, not a tree of fewer files.
    #[cfg(unix)]
    #[test]
    fn a_commit_that_cannot_be_unpacked_whole_is_an_error() {
        let (root, target) = (scratch("unpack-root"), scratch("unpack-target"));
        let (root, target) = (&root.0, &target.0);
        git(root, &["init", "-q"]);
        std::fs::write(root.join("a.txt"), "one\n").unwrap();
        git(root, &["add", "a.txt"]);
        // A name no file system takes, which git holds all the same.
        let blob = Command::new("git")
            .current_dir(root)
            .args(["rev-parse", ":a.txt"])
            .output()
            .unwrap();
        let blob = String::from_utf8(blob.stdout).unwrap();
        let entry = format!("100644,{},{}", blob.trim(), "n".repeat(300));
        git(root, &["update-index", "--add", "--cacheinfo", &entry]);
        git(root, &["commit", "-q", "-m", "one"]);
        let error = extract(root, target, "HEAD").unwrap_err().to_string();
        assert!(error.starts_with("cannot extract "), "{error}");
    }

    /// A crate that builds expands; one that does not is an error, not an empty expansion.
    #[test]
    fn a_crate_expands_and_one_that_does_not_build_is_an_error() {
        let (tree, target) = (scratch("expand-tree"), scratch("expand-target"));
        let (tree, target) = (&tree.0, &target.0);
        // The workspace's pinned toolchain, as in an extracted tree: `expand` drops
        // `RUSTUP_TOOLCHAIN`, and a machine may have no default one.
        let pin = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rust-toolchain.toml");
        std::fs::copy(pin, tree.join("rust-toolchain.toml")).unwrap();
        std::fs::write(
            tree.join("Cargo.toml"),
            "[package]\nname = \"tiny\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
             [lib]\npath = \"lib.rs\"\n",
        )
        .unwrap();
        std::fs::write(
            tree.join("Cargo.lock"),
            "version = 4\n\n[[package]]\nname = \"tiny\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(tree.join("lib.rs"), "pub fn answer() -> u8 {\n    42\n}\n").unwrap();
        let expanded = expand(tree, target, "tiny").unwrap();
        assert!(expanded.contains("pub fn answer() -> u8"), "{expanded}");
        std::fs::write(tree.join("lib.rs"), "pub fn answer() -> u8 {\n").unwrap();
        assert!(expand(tree, target, "tiny").is_err());
    }
}
