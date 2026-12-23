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
//! move. What moves is read again as plain Rust (`validate`); the proof
//! count of the crate (`cargo xtask verify --compare`) and the build of the
//! erased crate are the gates that it moved nothing else.

#![expect(
    clippy::string_slice,
    reason = "every range is a span of the parsed source or a line start, which are char boundaries"
)]

mod attr;
mod body;
mod convert;
pub(crate) mod source;
mod validate;
mod world;

use anyhow::{Context, Result, bail};
use clap::Args;
use convert::{Converter, Dest, Finding, first_trivia};
use source::Source;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use verus_syn::{Item, ItemMacro, MacroDelimiter};
use world::{Ctx, Refs};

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
    /// Files that are read but never changed: the code that calls what moves.
    /// A function with ghost parameters moves only when no caller there needs
    /// it where it is
    #[arg(long, value_name = "FILE")]
    pub world: Vec<PathBuf>,
    /// What a crate sees, `CRATE=DEP,DEP`: a name is read in the crate that
    /// defines it and the crates that depend on it, never in a sibling.
    /// With no `--dep` every crate sees every crate
    #[arg(long, value_name = "CRATE=DEP,..")]
    pub dep: Vec<String>,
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
    /// contract, which needs `HYGIENE` in the crate root.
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
    let mut all = migrate_files(&[text], &[])?;
    all.pop().context("no result")
}

/// What one pass over a file found, besides its new text.
struct Outcome {
    migrated: Migrated,
    failed: BTreeSet<String>,
    refs: Refs,
}

/// A file's text and the crate it belongs to.
#[derive(Debug, Clone, Copy)]
pub struct Unit<'a> {
    /// The crate: names are looked up in it and in the crates it sees.
    pub krate: &'a str,
    /// The text.
    pub text: &'a str,
}

/// Which crates each crate sees (the crates it depends on); a crate sees
/// itself, and one with no entry sees every crate.
pub type Visible = BTreeMap<String, BTreeSet<String>>;

fn sees(visible: &Visible, from: &str, to: &str) -> bool {
    from == to || visible.get(from).is_none_or(|crates| crates.contains(to))
}

/// Migrates several files of one crate together: see [`migrate_scoped`].
pub fn migrate_files(texts: &[&str], world: &[&str]) -> Result<Vec<Migrated>> {
    let texts: Vec<Unit<'_>> = texts.iter().map(|text| Unit { krate: "", text }).collect();
    let world: Vec<Unit<'_>> = world.iter().map(|text| Unit { krate: "", text }).collect();
    migrate_scoped(&texts, &world, &Visible::new())
}

/// The definitions of the crates in view of `krate`: its own, which win,
/// over those of the crates it sees.
fn view(ctxs: &BTreeMap<String, Ctx>, visible: &Visible, krate: &str) -> Ctx {
    let mut view = Ctx::default();
    for (other, ctx) in ctxs {
        if other != krate && sees(visible, krate, other) {
            view.overlay(ctx);
        }
    }
    if let Some(own) = ctxs.get(krate) {
        view.overlay(own);
    }
    view
}

/// Migrates several files together: what a function or struct needs of its
/// callers is read from all of them, and from `world`, which is never
/// changed. A name that cannot move (its function or struct stays, or code
/// that stays uses it) is taken out of the set and every file is converted
/// again, until the set holds still. A name is read in the crate that
/// defines it and the crates that see it, and nowhere else.
#[expect(
    clippy::too_many_lines,
    reason = "one fixpoint: index, convert every file, take out what cannot move, again"
)]
pub fn migrate_scoped(
    texts: &[Unit<'_>],
    world: &[Unit<'_>],
    visible: &Visible,
) -> Result<Vec<Migrated>> {
    let mut ctxs: BTreeMap<String, Ctx> = BTreeMap::new();
    for unit in texts.iter().chain(world) {
        let file = verus_syn::parse_file(unit.text).context("parse the file")?;
        ctxs.entry(unit.krate.to_string())
            .or_default()
            .index_plain(&file.items);
    }
    for unit in texts {
        for items in block_items(unit.text)? {
            ctxs.entry(unit.krate.to_string())
                .or_default()
                .index(&items);
        }
    }
    let mut world_refs: Vec<(String, Refs)> = Vec::new();
    for unit in world {
        let blocks = block_items(unit.text)?;
        // What the file defines itself is its own: a `Memo { .. }` there is
        // not ours, and nor is a call of its own `word_end`.
        let mut own = Refs::default();
        let mut file_refs = Refs::default();
        for items in &blocks {
            ctxs.entry(unit.krate.to_string())
                .or_default()
                .index_world(items);
            for item in items {
                own.merge(Refs::defined_by(item));
                file_refs.merge(Refs::of_item(item));
            }
        }
        file_refs.calls.retain(|name| !own.calls.contains(name));
        file_refs
            .literals
            .retain(|name| !own.literals.contains(name));
        world_refs.push((unit.krate.to_string(), file_refs));
    }
    loop {
        let views: BTreeMap<&str, Ctx> = texts
            .iter()
            .map(|unit| (unit.krate, view(&ctxs, visible, unit.krate)))
            .collect();
        let mut outcomes = Vec::new();
        for unit in texts {
            outcomes.push(migrate_one(unit.text, &views[unit.krate])?);
        }
        if std::env::var_os("VERUS_MIGRATE_TRACE").is_some() {
            for outcome in &outcomes {
                for finding in &outcome.migrated.findings {
                    if !finding.by_design
                        && !finding.why.starts_with("ghost parameters, and a caller")
                    {
                        eprintln!(
                            "trace: line {}: {}: {}",
                            finding.line, finding.what, finding.why
                        );
                    }
                }
            }
            eprintln!("trace: ---");
        }
        let mut next = ctxs.clone();
        // What stays in its own crate takes its name out of the set.
        for (unit, outcome) in texts.iter().zip(&outcomes) {
            if let Some(ctx) = next.get_mut(unit.krate) {
                for name in &outcome.failed {
                    ctx.stick(name);
                    ctx.structs.remove(name);
                }
            }
        }
        // What code that stays calls or builds takes its name out of the
        // set of every crate that code sees.
        let sources = texts
            .iter()
            .zip(&outcomes)
            .map(|(unit, outcome)| (unit.krate.to_string(), &outcome.refs))
            .chain(world_refs.iter().map(|(krate, refs)| (krate.clone(), refs)));
        for (from, refs) in sources {
            for (krate, ctx) in &mut next {
                if !sees(visible, &from, krate) {
                    continue;
                }
                let shadowed = |own: &Ctx, name: &str| {
                    *krate != from
                        && (own.with_fns.contains_key(name)
                            || own.stuck.contains_key(name)
                            || own.structs.contains_key(name))
                };
                let own = ctxs.get(&from);
                let gone: Vec<String> = ctx
                    .with_fns
                    .keys()
                    .filter(|name| {
                        refs.calls.contains(*name) && !own.is_some_and(|o| shadowed(o, name))
                    })
                    .cloned()
                    .collect();
                for name in gone {
                    ctx.stick(&name);
                }
                let outside = *krate != from;
                let public_fields = &ctx.public_fields;
                ctx.structs.retain(|name, fields| {
                    // Code of another crate names only a `pub` field, and
                    // builds a struct by a literal only when all are.
                    let (public, whole) = match public_fields.get(name) {
                        Some((public, whole)) if outside => (Some(public), *whole),
                        _ => (None, true),
                    };
                    let built = refs.literals.contains(name) && whole;
                    let named = fields.iter().any(|field| {
                        refs.fields.contains(field) && public.is_none_or(|p| p.contains(field))
                    });
                    (!built && !named) || own.is_some_and(|o| shadowed(o, name))
                });
            }
        }
        if next == ctxs {
            return Ok(outcomes.into_iter().map(|o| o.migrated).collect());
        }
        ctxs = next;
    }
}

/// The items of each `verus!` block of a file's text.
fn block_items(text: &str) -> Result<Vec<Vec<Item>>> {
    let file = verus_syn::parse_file(text).context("parse the file")?;
    let mut macros = Vec::new();
    collect(&file.items, &mut macros);
    let mut blocks = Vec::new();
    for mac in macros {
        if let Ok(parsed) = verus_syn::parse2::<verus_syn::File>(mac.mac.tokens.clone()) {
            blocks.push(parsed.items);
        }
    }
    Ok(blocks)
}

/// A block that could not be read: it stays, and so does everything in it.
fn report_refused(
    source: &Source<'_>,
    converter: &mut Converter<'_>,
    refused: Vec<(&ItemMacro, String)>,
) {
    for (item, why) in refused {
        let line = source.range(item).map_or(1, |r| source.line_of(r.start));
        // A block of ghost items alone (`#[cfg(verus_keep_ghost)]` round an
        // `external_type_specification`) moves nothing whatever its form.
        let ghost = verus_syn::parse2::<verus_syn::File>(item.mac.tokens.clone())
            .is_ok_and(|parsed| parsed.items.iter().all(convert::ghost_item));
        converter.findings.push(Finding {
            line,
            what: "a `verus!` block".into(),
            why: if ghost {
                format!("{why}, of ghost items alone")
            } else {
                why
            },
            by_design: ghost,
            upstream: false,
        });
        // Ghost items alone read nothing that moves (`Refs` reads exec
        // code), and their names are not exec items a caller waits on.
        if ghost {
            continue;
        }
        if let Ok(parsed) = verus_syn::parse2::<verus_syn::File>(item.mac.tokens.clone()) {
            for inner in &parsed.items {
                converter.stay_refs.merge(Refs::of_item(inner));
                if let Item::Fn(function) = inner {
                    converter.failed.insert(function.sig.ident.to_string());
                }
                if let Item::Struct(data) = inner {
                    converter.failed.insert(data.ident.to_string());
                }
            }
        }
    }
}

fn migrate_one(text: &str, ctx: &Ctx) -> Result<Outcome> {
    if text.contains('\r') {
        bail!("the file has CR characters: only LF line ends are read");
    }
    let file = verus_syn::parse_file(text).context("parse the file")?;
    let source = Source::new(text);
    let mut macros = Vec::new();
    let mut containers = Vec::new();
    collect_in(&file.items, &mut Vec::new(), &mut macros, &mut containers);

    let mut converter = Converter::new(&source, ctx);
    let mut plans = Vec::new();
    let mut refused = Vec::new();
    for (item, container) in macros.into_iter().zip(containers) {
        match plan_block(&source, &mut converter, item) {
            Ok(Some(mut plan)) => {
                plan.container = container;
                plans.push(plan);
            }
            Ok(None) => {}
            Err(why) => refused.push((item, why)),
        }
    }
    report_refused(&source, &mut converter, refused);

    // Only a block that moved something is rewritten; the ghost items of all
    // of them go to the last one.
    let moved: usize = plans.iter().map(|p| p.moved).sum();
    let mut out = String::new();
    let mut at = 0;
    for (index, plan) in plans.iter().enumerate() {
        // The ghost items of a module's blocks go to the last of them.
        let same: Vec<&Plan> = plans
            .iter()
            .filter(|other| other.container == plan.container)
            .collect();
        let is_last = plans
            .iter()
            .rposition(|other| other.container == plan.container)
            == Some(index);
        let stays: Vec<&str> = same
            .iter()
            .map(|p| p.stay.as_str())
            .filter(|s| !s.is_empty())
            .collect();
        let mut head = &text[at..plan.range.start];
        let indent = plan.indent.as_str();
        if is_last && !stays.is_empty() {
            // Run again on a file already migrated: the comment is written anew.
            head = head
                .strip_suffix(&format!("{indent}{CONTRACT_COMMENT}\n{indent}"))
                .or_else(|| head.strip_suffix(&format!("{CONTRACT_COMMENT}\n")))
                .unwrap_or(head);
        }
        // What follows starts with its own indentation.
        out.push_str(head.trim_end_matches([' ', '\t']));
        out.push_str(&plan.main);
        if is_last && !stays.is_empty() {
            if !plan.main.is_empty() {
                out.push_str("\n\n");
            }
            out.push_str(&format!(
                "{indent}{CONTRACT_COMMENT}\n{indent}verus! {{\n\n"
            ));
            out.push_str(&stays.join("\n\n"));
            out.push_str(&format!("\n\n{indent}}} // verus!"));
        }
        at = plan.range.end;
    }
    let failed = converter.failed;
    let refs = converter.stay_refs;
    if plans.is_empty() {
        return Ok(Outcome {
            migrated: Migrated {
                text: text.to_string(),
                findings: converter.findings,
                moved: 0,
                loops: false,
            },
            failed,
            refs,
        });
    }
    out.push_str(&text[at..]);
    Ok(Outcome {
        migrated: Migrated {
            text: out,
            findings: converter.findings,
            moved,
            loops: converter.loops,
        },
        failed,
        refs,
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
    /// The blanks before `verus!`, when the block is inside a module.
    indent: String,
    /// The module the block is in (the positions of the modules from the
    /// file's root).
    container: Vec<usize>,
}

/// Every `verus!` invocation among the items of a module, however deep.
pub(crate) fn collect<'a>(items: &'a [Item], found: &mut Vec<&'a ItemMacro>) {
    collect_in(items, &mut Vec::new(), found, &mut Vec::new());
}

/// Like [`collect`], with the module each block is in: the path of the
/// positions of its modules.
fn collect_in<'a>(
    items: &'a [Item],
    path: &mut Vec<usize>,
    found: &mut Vec<&'a ItemMacro>,
    containers: &mut Vec<Vec<usize>>,
) {
    for (at, item) in items.iter().enumerate() {
        match item {
            Item::Macro(mac) if mac.mac.path.is_ident("verus") => {
                found.push(mac);
                containers.push(path.clone());
            }
            Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    path.push(at);
                    collect_in(inner, path, found, containers);
                    path.pop();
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
    if !source.starts_line(whole.start) {
        return Err("a `verus!` block that does not start its line".into());
    }
    let indent = source.indent_of(whole.start).to_string();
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
                    moved += 1;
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
                format!("\n\n{indent}")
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
        indent,
        container: Vec::new(),
    }))
}

/// `text`, a crate root, with `HYGIENE` before its first inner attribute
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

/// The name of the crate holding `file`, from the nearest `Cargo.toml`.
fn crate_name(file: &Path) -> String {
    let Ok(mut dir) = file.canonicalize() else {
        return String::new();
    };
    dir.pop();
    loop {
        if let Ok(manifest) = std::fs::read_to_string(dir.join("Cargo.toml")) {
            let mut in_package = false;
            for line in manifest.lines() {
                let line = line.trim();
                if line.starts_with('[') {
                    in_package = line == "[package]";
                } else if in_package
                    && let Some(rest) = line.strip_prefix("name")
                    && let Some(value) = rest.trim_start().strip_prefix('=')
                {
                    return value.trim().trim_matches('"').to_string();
                }
            }
        }
        if !dir.pop() {
            return String::new();
        }
    }
}

/// Runs `cargo xtask verus-migrate`: whether every item moved.
#[expect(
    clippy::too_many_lines,
    reason = "read the files, migrate them, write the crate roots, print what stayed"
)]
pub fn run(args: &MigrateArgs) -> Result<bool> {
    let mut all_moved = true;
    let mut texts = Vec::new();
    for file in &args.files {
        texts.push(
            std::fs::read_to_string(file).with_context(|| format!("read {}", file.display()))?,
        );
    }
    let mut world: Vec<(PathBuf, String)> = Vec::new();
    for file in &args.world {
        let canonical = file.canonicalize().ok();
        // A file of the run is not also its own world.
        if args
            .files
            .iter()
            .any(|own| own.canonicalize().ok() == canonical)
        {
            continue;
        }
        world.push((
            file.clone(),
            std::fs::read_to_string(file).with_context(|| format!("read {}", file.display()))?,
        ));
    }
    let mut visible = Visible::new();
    for dep in &args.dep {
        let (krate, list) = dep
            .split_once('=')
            .with_context(|| format!("--dep {dep}: expected CRATE=DEP,DEP"))?;
        visible.insert(
            krate.to_string(),
            list.split(',')
                .filter(|name| !name.is_empty())
                .map(str::to_string)
                .collect(),
        );
    }
    let crates: Vec<String> = args.files.iter().map(|f| crate_name(f)).collect();
    let world_crates: Vec<String> = world.iter().map(|(f, _)| crate_name(f)).collect();
    let text_units: Vec<Unit<'_>> = texts
        .iter()
        .zip(&crates)
        .map(|(text, krate)| Unit { krate, text })
        .collect();
    let world_units: Vec<Unit<'_>> = world
        .iter()
        .zip(&world_crates)
        .map(|((_, text), krate)| Unit { krate, text })
        .collect();
    let migrated = migrate_scoped(&text_units, &world_units, &visible)?;
    let mut results: Vec<(PathBuf, String, Migrated)> = args
        .files
        .iter()
        .cloned()
        .zip(texts)
        .zip(migrated)
        .map(|((file, text), migrated)| (file, text, migrated))
        .collect();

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
        print!(
            "{}",
            report(&name.to_string(), migrated, changed, args.verbose)
        );
        all_moved &= migrated.findings.iter().all(|f| f.by_design);
        if changed && !args.dry_run {
            std::fs::write(file, &migrated.text).with_context(|| format!("write {name}"))?;
        }
    }
    for root in hygiene {
        println!("{}: wrote `{HYGIENE}`", root.display());
    }
    Ok(all_moved)
}

/// What `run` prints for one file: its counts, then each item that stays
/// (the ghost ones only with `verbose`, otherwise their number).
fn report(name: &str, migrated: &Migrated, changed: bool, verbose: bool) -> String {
    use std::fmt::Write as _;
    let mut out = format!(
        "{name}: {} item(s) moved out of verus!, {} stay{}\n",
        migrated.moved,
        migrated.findings.len(),
        if changed { "" } else { " (unchanged)" }
    );
    for finding in &migrated.findings {
        if finding.by_design && !finding.upstream && !verbose {
            continue;
        }
        let _ = writeln!(
            out,
            "  {name}:{}: {}: {} [{}]",
            finding.line,
            finding.what,
            finding.why,
            if finding.upstream {
                "stays: Verus"
            } else if finding.by_design {
                "ghost"
            } else {
                "NOT CONVERTED"
            }
        );
    }
    let ghost = migrated
        .findings
        .iter()
        .filter(|f| f.by_design && !f.upstream)
        .count();
    if ghost > 0 && !verbose {
        let _ = writeln!(
            out,
            "  {ghost} ghost item(s) stay in the contract block (--verbose lists them)"
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{Finding, Migrated, report};

    fn finding(line: usize, what: &str, by_design: bool) -> Finding {
        Finding {
            line,
            what: what.into(),
            why: "why".into(),
            by_design,
            upstream: false,
        }
    }

    fn migrated(findings: Vec<Finding>) -> Migrated {
        Migrated {
            text: String::new(),
            findings,
            moved: 2,
            loops: false,
        }
    }

    #[test]
    fn a_report_lists_the_ghost_items_only_when_verbose() {
        let both = migrated(vec![finding(3, "fn g", true), finding(7, "fn h", false)]);
        assert_eq!(
            report("a.rs", &both, true, false),
            "a.rs: 2 item(s) moved out of verus!, 2 stay\n  a.rs:7: fn h: why [NOT CONVERTED]\n  1 ghost item(s) stay in the contract block (--verbose lists them)\n"
        );
        assert_eq!(
            report("a.rs", &both, false, true),
            "a.rs: 2 item(s) moved out of verus!, 2 stay (unchanged)\n  a.rs:3: fn g: why [ghost]\n  a.rs:7: fn h: why [NOT CONVERTED]\n"
        );
    }

    #[test]
    fn a_report_lists_what_stays_for_verus_without_verbose() {
        let upstream = Finding {
            upstream: true,
            ..finding(9, "fn T::f", true)
        };
        assert_eq!(
            report("a.rs", &migrated(vec![upstream]), true, false),
            "a.rs: 2 item(s) moved out of verus!, 1 stay\n  a.rs:9: fn T::f: why [stays: Verus]\n"
        );
    }

    #[test]
    fn a_report_with_no_ghost_item_counts_none() {
        let plain = migrated(vec![finding(7, "fn h", false)]);
        let expected =
            "a.rs: 2 item(s) moved out of verus!, 1 stay\n  a.rs:7: fn h: why [NOT CONVERTED]\n";
        assert_eq!(report("a.rs", &plain, true, false), expected);
        assert_eq!(report("a.rs", &plain, true, true), expected);
    }
}
