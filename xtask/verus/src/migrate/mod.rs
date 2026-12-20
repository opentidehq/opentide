//! `cargo xtask verus-migrate`: moves the exec code of a `verus!` block out,
//! into plain Rust with `#[verus_spec]` attributes (#4116, epic #4114).
//!
//! Inside `verus!` a function's contract, loop invariants and proofs are
//! written in Verus syntax, which `rustfmt`, `rust-analyzer` and `clippy`
//! cannot read. Written as attributes (`#[verus_spec(..)]`, `#[verus_verify]`,
//! `proof! { .. }`) the same function is ordinary Rust to every tool, and a
//! normal build erases the attributes. The ghost items (`spec fn`, `proof fn`,
//! type invariants, specifications of other crates' types) stay in one
//! `verus! { }` block, the contract, after the code.
//!
//! The rewrite is by spans of the parsed `verus!` block, never by printing
//! the tree back, so comments, doc comments and layout stay as written and
//! the diff is only what moved. An item the tool cannot write safely stays in
//! the block and is reported: the contract is never weakened to make an item
//! move. What moves is read again as plain Rust ([`validate`]); the proof
//! count of the crate (`cargo xtask verify --compare`) and the build of the
//! erased crate are the gates that it moved nothing else.

#![expect(
    clippy::string_slice,
    reason = "every range is a span of the parsed source or a line start, which are char boundaries"
)]

mod attr;
mod body;
mod convert;
mod source;
mod validate;

use anyhow::{Context, Result, bail};
use clap::Args;
use convert::{Converter, Dest, Finding, first_trivia};
use source::Source;
use std::path::{Path, PathBuf};
use verus_syn::{Item, ItemMacro, MacroDelimiter};

/// The line above the contract block.
pub const CONTRACT_COMMENT: &str = "// The contract: what the code above is proved against. Ghost only, erased from a normal build.";

/// The attribute a crate root needs once a loop carries a contract.
const HYGIENE: &str = "#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]";

/// `cargo xtask verus-migrate`'s arguments.
#[derive(Debug, Args)]
pub struct MigrateArgs {
    /// The Rust files whose `verus!` blocks to migrate
    #[arg(required = true, value_name = "FILE")]
    pub files: Vec<PathBuf>,
    /// Print what would change and why items stay; write nothing
    #[arg(long)]
    pub dry_run: bool,
    /// List every item that stays, the ghost ones too
    #[arg(short, long)]
    pub verbose: bool,
}

/// One file, migrated.
#[derive(Debug)]
pub struct Migrated {
    /// The new text of the file.
    pub text: String,
    /// What stayed in `verus!`, and why.
    pub findings: Vec<Finding>,
    /// The items that moved out.
    pub moved: usize,
    /// Whether a loop now carries a `#[cfg_attr(verus_keep_ghost, ..)]`
    /// contract, which needs [`HYGIENE`] in the crate root.
    pub loops: bool,
}

impl Migrated {
    /// Whether the text differs from the input's.
    pub fn changed(&self, input: &str) -> bool {
        self.text != input
    }
}

/// Migrates the `verus!` blocks of one file's text.
pub fn migrate_source(text: &str) -> Result<Migrated> {
    if text.contains('\r') {
        bail!("the file has CR characters: only LF line ends are read");
    }
    let file = verus_syn::parse_file(text).context("parse the file")?;
    let source = Source::new(text);
    let mut macros = Vec::new();
    collect(&file.items, &mut macros);

    let mut converter = Converter::new(&source);
    let mut plans = Vec::new();
    let mut refused = Vec::new();
    for item in macros {
        match plan_block(&source, &mut converter, item) {
            Ok(Some(plan)) => plans.push(plan),
            Ok(None) => {}
            Err(why) => refused.push((item, why)),
        }
    }
    for (item, why) in refused {
        let line = source.range(item).map_or(1, |r| source.line_of(r.start));
        converter.findings.push(Finding {
            line,
            what: "a `verus!` block".into(),
            why,
            by_design: false,
        });
    }

    // Only a block that moved something is rewritten; the ghost items of all
    // of them go to the last one.
    let moved: usize = plans.iter().map(|p| p.moved).sum();
    let mut out = String::new();
    let mut at = 0;
    let last = plans.len().saturating_sub(1);
    let stays: Vec<&str> = plans
        .iter()
        .map(|p| p.stay.as_str())
        .filter(|s| !s.is_empty())
        .collect();
    for (index, plan) in plans.iter().enumerate() {
        let mut head = &text[at..plan.range.start];
        if index == last && !stays.is_empty() {
            // Run again on a file already migrated: the comment is written anew.
            head = head
                .strip_suffix(&format!("{CONTRACT_COMMENT}\n"))
                .unwrap_or(head);
        }
        out.push_str(head);
        out.push_str(&plan.main);
        if index == last && !stays.is_empty() {
            if !plan.main.is_empty() {
                out.push_str("\n\n");
            }
            out.push_str(CONTRACT_COMMENT);
            out.push_str("\nverus! {\n\n");
            out.push_str(&stays.join("\n\n"));
            out.push_str("\n\n} // verus!");
        }
        at = plan.range.end;
    }
    if plans.is_empty() {
        return Ok(Migrated {
            text: text.to_string(),
            findings: converter.findings,
            moved: 0,
            loops: false,
        });
    }
    out.push_str(&text[at..]);
    Ok(Migrated {
        text: out,
        findings: converter.findings,
        moved,
        loops: converter.loops,
    })
}

/// One block of the file, converted.
struct Plan {
    /// The text it replaces: the macro, and the `// verus!` after it.
    range: std::ops::Range<usize>,
    /// What moved out, in order.
    main: String,
    /// What stays: the contract block's items.
    stay: String,
    /// How many items moved.
    moved: usize,
}

/// Every `verus!` invocation among the items of a module, however deep.
fn collect<'a>(items: &'a [Item], found: &mut Vec<&'a ItemMacro>) {
    for item in items {
        match item {
            Item::Macro(mac) if mac.mac.path.is_ident("verus") => found.push(mac),
            Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    collect(inner, found);
                }
            }
            _ => {}
        }
    }
}

fn plan_block(
    source: &Source<'_>,
    converter: &mut Converter<'_>,
    mac: &ItemMacro,
) -> Result<Option<Plan>, String> {
    let text = source.text;
    if !mac.attrs.is_empty() {
        return Err("a `verus!` block with attributes".into());
    }
    let MacroDelimiter::Brace(brace) = &mac.mac.delimiter else {
        return Err("a `verus!` block that is not in braces".into());
    };
    let (Some(whole), Some(open), Some(close)) = (
        source.range(mac),
        source.span(brace.span.open()),
        source.span(brace.span.close()),
    ) else {
        return Err("a `verus!` block with no position".into());
    };
    if !source.starts_line(whole.start) || !source.indent_of(whole.start).is_empty() {
        return Err("a `verus!` block that is indented".into());
    }
    let parsed = verus_syn::parse2::<verus_syn::File>(mac.mac.tokens.clone())
        .map_err(|error| format!("the block does not parse: {error}"))?;

    let mut main = String::new();
    let mut stay = String::new();
    let mut moved = 0;
    let mut cursor = open.end;
    for item in &parsed.items {
        let Some(range) = source.range(item) else {
            return Err("an item with no position".into());
        };
        let trivia = text[cursor..range.start].to_string();
        cursor = range.end;
        let pieces = converter.item(item, &range);
        for (index, piece) in pieces.into_iter().enumerate() {
            let target = match piece.dest {
                Dest::Main => {
                    moved += usize::from(index == 0 || piece.dest == Dest::Main);
                    &mut main
                }
                Dest::Stay => &mut stay,
            };
            let lead = if index == 0 {
                if target.is_empty() {
                    first_trivia(&trivia).trim_start_matches('\n').to_string()
                } else {
                    trivia.clone()
                }
            } else if target.is_empty() {
                String::new()
            } else {
                "\n\n".to_string()
            };
            target.push_str(&lead);
            target.push_str(&piece.text);
        }
    }
    let tail = text[cursor..close.start].trim_end();
    if tail.contains("//") {
        let target = if stay.is_empty() {
            &mut main
        } else {
            &mut stay
        };
        target.push_str(tail);
    }
    if main.is_empty() {
        // Nothing moves: the block stays as it is.
        converter.findings.retain(|_| true);
        return Ok(None);
    }
    let mut end = close.end;
    let rest = &text[end..];
    let line = rest.split('\n').next().unwrap_or("");
    if line.trim() == "// verus!" {
        end += line.len();
    }
    Ok(Some(Plan {
        range: whole.start..end,
        main,
        stay,
        moved,
    }))
}

/// `text`, a crate root, with [`HYGIENE`] before its first inner attribute
/// (or its first item); `None` when it holds the attribute already.
pub fn with_hygiene(text: &str) -> Option<String> {
    if text.contains("feature(proc_macro_hygiene)") {
        return None;
    }
    let mut offset = 0;
    let mut insert = None;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//!") || trimmed.trim().is_empty() {
            offset += line.len();
            continue;
        }
        insert = Some(offset);
        if !trimmed.starts_with("#![") {
            // No inner attribute: after the docs, before the first item.
            return Some(format!(
                "{}{HYGIENE}\n\n{}",
                &text[..offset],
                &text[offset..]
            ));
        }
        break;
    }
    let at = insert.unwrap_or(text.len());
    Some(format!("{}{HYGIENE}\n{}", &text[..at], &text[at..]))
}

/// The crate root of the crate holding `file`.
fn crate_root(file: &Path) -> Option<PathBuf> {
    let mut dir = file.canonicalize().ok()?;
    dir.pop();
    loop {
        if dir.join("Cargo.toml").is_file() {
            let lib = dir.join("src/lib.rs");
            return Some(if lib.is_file() {
                lib
            } else {
                dir.join("src/main.rs")
            });
        }
        if !dir.pop() {
            return None;
        }
    }
}

/// Runs `cargo xtask verus-migrate`: whether every item moved.
pub fn run(args: &MigrateArgs) -> Result<bool> {
    let mut all_moved = true;
    let mut results: Vec<(PathBuf, String, Migrated)> = Vec::new();
    for file in &args.files {
        let text =
            std::fs::read_to_string(file).with_context(|| format!("read {}", file.display()))?;
        let migrated = migrate_source(&text).with_context(|| file.display().to_string())?;
        results.push((file.clone(), text, migrated));
    }

    // Crates whose loops now carry a contract need the hygiene attribute.
    let mut roots: Vec<PathBuf> = Vec::new();
    for (file, _, migrated) in &results {
        if migrated.loops
            && let Some(root) = crate_root(file)
            && !roots.contains(&root)
        {
            roots.push(root);
        }
    }
    let mut hygiene = Vec::new();
    for root in roots {
        let canonical = root.canonicalize()?;
        if let Some((_, _, migrated)) = results
            .iter_mut()
            .find(|(file, _, _)| file.canonicalize().ok().as_deref() == Some(&canonical))
        {
            if let Some(text) = with_hygiene(&migrated.text) {
                migrated.text = text;
                hygiene.push(root);
            }
        } else {
            let text = std::fs::read_to_string(&root)?;
            if let Some(new) = with_hygiene(&text) {
                if !args.dry_run {
                    std::fs::write(&root, new)?;
                }
                hygiene.push(root);
            }
        }
    }

    for (file, text, migrated) in &results {
        let name = file.display();
        let changed = migrated.changed(text);
        println!(
            "{name}: {} item(s) moved out of verus!, {} stay{}",
            migrated.moved,
            migrated.findings.len(),
            if changed { "" } else { " (unchanged)" }
        );
        for finding in &migrated.findings {
            if finding.by_design && !args.verbose {
                continue;
            }
            all_moved &= finding.by_design;
            println!(
                "  {name}:{}: {}: {} [{}]",
                finding.line,
                finding.what,
                finding.why,
                if finding.by_design {
                    "ghost"
                } else {
                    "NOT CONVERTED"
                }
            );
        }
        let ghost = migrated.findings.iter().filter(|f| f.by_design).count();
        if ghost > 0 && !args.verbose {
            println!("  {ghost} ghost item(s) stay in the contract block (--verbose lists them)");
        }
        if changed && !args.dry_run {
            std::fs::write(file, &migrated.text).with_context(|| format!("write {name}"))?;
        }
    }
    for root in hygiene {
        println!("{}: wrote `{HYGIENE}`", root.display());
    }
    Ok(all_moved)
}
