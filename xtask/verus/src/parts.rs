//! A crate whose proof takes longer than a job of CI, proved in parts (`[parts]` of
//! `xtask/verus.toml`).
//!
//! A part is a set of the crate's modules that one `cargo xtask verify -p <crate> --part N` proves,
//! and nothing else of the crate: Verus reads the other modules and proves them not. The pin lists
//! the modules of every part but the last. An entry is a top-level module (`esql`) or one inside it
//! (`esql::dates`), and takes what is below it. Each module is in the part of the closest entry at
//! or above it ([`owner`]): `esql::dates` leaves the part that lists `esql`, and everything else
//! of `esql` stays there. The last part proves the crate's root and every module with no entry at
//! or above it. So a module added to the crate, or to a module that is split, is proved without a
//! line in the pin, and never twice.
//!
//! Verus knows a module only if it holds a proof (`verus!`, `#[verus_spec]` or `#[verus_verify]`,
//! [`scope::has_proof`]): `--verify-module esql` is an error where `esql/mod.rs` holds none, though
//! `esql::dates` does. A part therefore names each of its modules that holds a
//! proof, one by one (`--verify-only-module`), found from the sources the way the scope gate
//! finds them (a module written inside another's file, `mod checks { .. }`, is one of its own:
//! naming the file's module proves it not), and the crate's whole proof is the union of its parts by construction: a module that
//! holds a proof has one owner, or the last part has it.
//!
//! A part's work and time are those of its modules, and its budget (`tests/bench/verus.toml`) is
//! under the name [`unit()`] gives: `opentide-lower:1`. A run of the whole crate is held to the sum of
//! its parts' budgets ([`crate::budgets::budget_of`]).

use crate::Pin;
use crate::scope::{self, Source};
use anyhow::{Context, Result, bail};
use quote::ToTokens as _;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// What one part of a crate proves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Selection {
    /// The modules that hold a proof, as Verus names them (`esql::dates`), sorted.
    pub modules: Vec<String>,
    /// Whether the crate's root module (`lib.rs`) is proved.
    pub root: bool,
}

/// What a run with `--part` or `--file` proves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Chosen {
    /// The part's name in the budgets and the report: `opentide-lower:1`, or `opentide-lower:files`.
    pub unit: String,
    /// Verus's own arguments that select the part.
    pub args: Vec<String>,
}

/// The name of part `number` of `krate` in the budgets and the report.
pub fn unit(krate: &str, number: usize) -> String {
    format!("{krate}:{number}")
}

/// How many parts `krate`'s proof has: one when the pin splits it not.
pub fn count(pin: &Pin, krate: &str) -> usize {
    pin.parts.get(krate).map_or(1, |listed| listed.len() + 1)
}

/// The top-level modules `lib_rs` declares, in its order: `mod x;` and `mod x { .. }` that are not
/// for tests only, in a `verus!` block or not.
pub fn declared(lib_rs: &str) -> Result<Vec<String>> {
    use verus_syn::Item;
    let file = verus_syn::parse_file(lib_rs).map_err(|error| anyhow::anyhow!("{error}"))?;
    let mut names = Vec::new();
    for item in &file.items {
        let block = match item {
            Item::Macro(item) if item.mac.path.is_ident("verus") => block_of(item)?.items,
            _ => Vec::new(),
        };
        for item in std::iter::once(item).chain(&block) {
            if let Item::Mod(module) = item
                && !crate::functions::test_only(&module.attrs)
            {
                names.push(module.ident.to_string());
            }
        }
    }
    Ok(names)
}

/// What a `verus!` block holds.
fn block_of(item: &verus_syn::ItemMacro) -> Result<verus_syn::File> {
    verus_syn::parse2(item.mac.tokens.clone())
        .map_err(|error| anyhow::anyhow!("a `verus!` block: {error}"))
}

/// The modules of a crate that hold a proof.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Proved {
    /// Whether `lib.rs` holds one.
    pub root: bool,
    /// For each top-level module, the modules at and below it that do, as Verus names them.
    pub modules: BTreeMap<String, Vec<String>>,
}

/// The modules of the crate whose `src/` folder is `src` (from the root, `/`-separated) that hold
/// a proof, read from its `sources`: `src/a/b.rs` and `src/a/b/mod.rs` are `a::b`, and a
/// `mod c { .. }` written in either is `a::b::c`. An error names a source that does not parse.
pub fn proved(src: &str, sources: &[Source]) -> Result<Proved> {
    let mut proved = Proved::default();
    for source in sources {
        let Some(relative) = source
            .path
            .strip_prefix(src)
            .and_then(|rest| rest.strip_prefix('/'))
        else {
            continue;
        };
        if !scope::has_proof(&source.text) {
            continue;
        }
        let Some(stem) = relative.strip_suffix(".rs") else {
            continue;
        };
        let mut path: Vec<&str> = stem.split('/').collect();
        if stem == "lib" {
            proved.root = true;
            path.pop();
        } else if path.last() == Some(&"mod") {
            path.pop();
        }
        let file = path.join("::");
        let mut modules = inline(&source.text, &file)
            .with_context(|| format!("read the modules of {}", source.path))?;
        if !file.is_empty() {
            modules.push(file);
        }
        for module in modules {
            proved
                .modules
                .entry(top_of(&module).to_owned())
                .or_default()
                .push(module);
        }
    }
    for modules in proved.modules.values_mut() {
        modules.sort();
        modules.dedup();
    }
    Ok(proved)
}

/// The modules written inside the source `text` of the module `above` (`mod c { .. }`, at any
/// depth, in a `verus!` block or around one) that hold a proof and are not for tests only. Verus
/// proves none of them with the module they are written in: each has to be named.
fn inline(text: &str, above: &str) -> Result<Vec<String>> {
    let mut found = Vec::new();
    // Nearly every file has none, and a crate has a thousand: only one that may is parsed.
    if text.lines().any(|line| {
        line.split_once("mod ")
            .is_some_and(|(_, rest)| rest.contains('{'))
    }) {
        let file = verus_syn::parse_file(text).map_err(|error| anyhow::anyhow!("{error}"))?;
        inline_of(&file.items, above, false, &mut found)?;
    }
    Ok(found)
}

/// The same of `items`, which are in the module `above`, and in a `verus!` block or not (`verus`).
/// Says whether `items` hold a proof of `above` itself.
fn inline_of(
    items: &[verus_syn::Item],
    above: &str,
    verus: bool,
    found: &mut Vec<String>,
) -> Result<bool> {
    use verus_syn::Item;
    let mut holds = false;
    for item in items {
        match item {
            Item::Mod(module) if crate::functions::test_only(&module.attrs) => {}
            Item::Mod(module) => {
                let Some((_, items)) = &module.content else {
                    continue;
                };
                let name = match above {
                    "" => module.ident.to_string(),
                    _ => format!("{above}::{}", module.ident),
                };
                if inline_of(items, &name, verus, found)? {
                    found.push(name);
                }
            }
            Item::Macro(item) if item.mac.path.is_ident("verus") => {
                inline_of(&block_of(item)?.items, above, true, found)?;
                holds = true;
            }
            Item::Use(_) => {}
            _ if verus => holds = true,
            other => holds |= scope::has_proof(&other.to_token_stream().to_string()),
        }
    }
    Ok(holds)
}

/// The top-level module of a module's path: `esql` of `esql::stats_whole::wide`.
fn top_of(path: &str) -> &str {
    path.split_once("::").map_or(path, |(top, _)| top)
}

/// Whether `module` is the module of `entry` or one below it.
fn within(module: &str, entry: &str) -> bool {
    module
        .strip_prefix(entry)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
}

/// The part (from 0) that `listed` gives `module` to: the one of the longest entry that is the
/// module or above it. `None` is the last part's.
pub fn owner(listed: &[Vec<String>], module: &str) -> Option<usize> {
    listed
        .iter()
        .enumerate()
        .flat_map(|(index, entries)| entries.iter().map(move |entry| (index, entry)))
        .filter(|(_, entry)| within(module, entry))
        .max_by_key(|(_, entry)| entry.len())
        .map(|(index, _)| index)
}

/// What each part of a crate proves, when the pin lists `listed` for all but the last, the crate
/// declares `declared` and holds the `proved` proofs.
pub fn selections(listed: &[Vec<String>], declared: &[String], proved: &Proved) -> Vec<Selection> {
    let mut parts: Vec<Selection> = (0..=listed.len())
        .map(|index| Selection {
            modules: Vec::new(),
            root: index == listed.len() && proved.root,
        })
        .collect();
    let modules = proved
        .modules
        .iter()
        .filter(|(top, _)| declared.contains(top))
        .flat_map(|(_, modules)| modules);
    for module in modules {
        let index = owner(listed, module).unwrap_or(listed.len());
        parts[index].modules.push(module.clone());
    }
    for part in &mut parts {
        part.modules.sort();
    }
    parts
}

/// What is wrong with the parts the pin lists for `krate`, which declares `declared` and holds
/// the `proved` proofs.
pub fn problems(
    krate: &str,
    listed: &[Vec<String>],
    declared: &[String],
    proved: &Proved,
) -> Vec<String> {
    let mut problems = Vec::new();
    if listed.is_empty() {
        problems.push(format!(
            "{krate}: [parts] lists no part: a crate in one part is not listed"
        ));
    }
    let mut seen = BTreeSet::new();
    for (index, entries) in listed.iter().enumerate() {
        let number = index + 1;
        if entries.is_empty() {
            problems.push(format!(
                "{krate}: part {number} lists no module (the last part proves the others)"
            ));
        }
        for entry in entries {
            let top = top_of(entry);
            if !declared.iter().any(|module| module == top) {
                problems.push(format!(
                    "{krate}: part {number} lists `{entry}`, which src/lib.rs declares no module of"
                ));
            } else if entry != top
                && !proved
                    .modules
                    .get(top)
                    .is_some_and(|modules| modules.iter().any(|module| within(module, entry)))
            {
                problems.push(format!(
                    "{krate}: part {number} lists `{entry}`, and no module at or below it holds a proof"
                ));
            } else if !seen.insert(entry) {
                problems.push(format!("{krate}: `{entry}` is in two parts"));
            }
        }
    }
    for (index, part) in selections(listed, declared, proved).iter().enumerate() {
        if part.modules.is_empty() && !part.root {
            problems.push(format!(
                "{krate}: part {} holds no proof: move a module to it, or list one part fewer",
                index + 1
            ));
        }
    }
    problems
}

/// The solver limit of each proof of a crate that is proved in parts, in the unit of
/// `#[verifier::rlimit(..)]`; Verus's own is 10. Such a crate is so large that what its other
/// modules declare costs each proof some of its limit: with Verus's own, a pull request that
/// adds modules fails proofs that it doesn't touch. What a part may cost in all stays held by
/// its budget. An `rlimit` at a proof still decides for that proof.
pub const SPLIT_RLIMIT: &str = "30";

/// Verus's arguments for `selection`.
pub fn verus_args(selection: &Selection) -> Vec<String> {
    let mut args = Vec::new();
    for module in &selection.modules {
        args.push("--verify-only-module".to_owned());
        args.push(module.clone());
    }
    if selection.root {
        args.push("--verify-root".to_owned());
    }
    args
}

/// The modules `krate` declares and the proofs it holds, read from `crates/<krate>/src` under
/// `root`.
fn read_crate(root: &Path, krate: &str) -> Result<(Vec<String>, Proved)> {
    let src = format!("crates/{krate}/src");
    let lib = root.join(&src).join("lib.rs");
    let text = std::fs::read_to_string(&lib).with_context(|| format!("read {}", lib.display()))?;
    let declared =
        declared(&text).with_context(|| format!("read the modules of {}", lib.display()))?;
    let sources = scope::every_source_of(root, &src)?;
    Ok((declared, proved(&src, &sources)?))
}

/// What is wrong with the pin's `[parts]`: each crate it names is a verified one, and its parts
/// hold each module once and each a proof.
pub fn check(pin: &Pin, root: &Path) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for (krate, listed) in &pin.parts {
        if !pin.crates.verified.contains(krate) {
            found.push(format!(
                "{krate}: [parts] names it, but [crates] verified does not list it"
            ));
            continue;
        }
        let (declared, proved) = read_crate(root, krate)?;
        found.extend(problems(krate, listed, &declared, &proved));
    }
    Ok(found)
}

/// The part `number` (from 1) of the one crate `crates`, which the pin splits.
pub fn choose(pin: &Pin, root: &Path, crates: &[&str], number: usize) -> Result<Chosen> {
    let &[krate] = crates else {
        bail!("--part proves one crate: give one -p");
    };
    let Some(listed) = pin.parts.get(krate) else {
        bail!("{krate} is proved whole: xtask/verus.toml has no [parts] for it");
    };
    let (declared, proved) = read_crate(root, krate)?;
    let parts = selections(listed, &declared, &proved);
    let Some(selection) = number.checked_sub(1).and_then(|index| parts.get(index)) else {
        bail!(
            "{krate} has {} parts: --part {number} is none of them (from 1)",
            parts.len()
        );
    };
    Ok(Chosen {
        unit: unit(krate, number),
        args: verus_args(selection),
    })
}

/// The modules written in `files` (from the workspace's root) of the one crate `crates`.
///
/// It is enough to judge a change inside the body of a function there: what calls the function
/// knows its contract alone, and the contract is proved where the function is. A change of a
/// contract or of a specification needs the modules that use it too.
pub fn of_files(root: &Path, crates: &[&str], files: &[String]) -> Result<Chosen> {
    let &[krate] = crates else {
        bail!("--file proves files of one crate: give one -p");
    };
    let src = format!("crates/{krate}/src");
    let sources = scope::every_source_of(root, &src)?;
    let mut selection = Selection {
        modules: Vec::new(),
        root: false,
    };
    for file in files {
        let source = sources.iter().find(|source| source.path == *file);
        let Some(source) = source else {
            bail!("{file} is no source of {krate} ({src}/)");
        };
        let here = proved(&src, std::slice::from_ref(source))?;
        if here == Proved::default() {
            bail!("{file} holds no proof");
        }
        selection.root |= here.root;
        selection
            .modules
            .extend(here.modules.into_values().flatten());
    }
    Ok(Chosen {
        unit: format!("{krate}:files"),
        args: verus_args(&selection),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(modules: &[&str]) -> Vec<String> {
        modules.iter().map(|&module| module.to_owned()).collect()
    }

    fn source(path: &str, text: &str) -> Source {
        Source {
            path: path.to_owned(),
            text: text.to_owned(),
        }
    }

    const SRC: &str = "crates/k/src";

    /// A crate of three top-level modules and a root, as `esql/mod.rs` has no proof of its own.
    fn sources() -> Vec<Source> {
        vec![
            source(
                "crates/k/src/lib.rs",
                "pub mod a;\npub mod b;\npub mod c;\n",
            ),
            source("crates/k/src/a/mod.rs", "pub mod x;\npub mod y;\n"),
            source("crates/k/src/a/x.rs", "verus! { fn f() {} }\n"),
            source("crates/k/src/a/y.rs", "#[verus_verify]\nstruct S;\n"),
            source(
                "crates/k/src/a/z.rs",
                "// verus! only in a comment\nfn g() {}\n",
            ),
            source("crates/k/src/b.rs", "verus! { }\n"),
            source(
                "crates/k/src/c/mod.rs",
                "#[verus_spec(r => ensures r)]\nfn h() {}\n",
            ),
            source("crates/k/src/c/deep/mod.rs", "verus! { }\n"),
            source("crates/other/src/a/x.rs", "verus! { }\n"),
        ]
    }

    #[test]
    fn the_modules_a_crate_declares_are_its_top_level_ones_but_the_tests() {
        let lib = "//! Docs.\npub mod a;\nmod b;\n#[cfg(test)]\nmod tests;\n\
                   #[cfg(verus_keep_ghost)]\npub mod c;\npub mod d { pub fn f() {} }\n\
                   use std::fmt;\nfn g() {}\n";
        assert_eq!(declared(lib).unwrap(), ["a", "b", "c", "d"]);
        let block =
            "verus! {\nmod sane { proof fn a() {} }\n#[cfg(test)]\nmod tests { }\n}\nmod a;\n";
        assert_eq!(declared(block).unwrap(), ["sane", "a"]);
        assert!(declared("pub mod {").is_err());
    }

    #[test]
    fn a_module_is_proved_where_its_file_holds_a_proof_whatever_its_parents_hold() {
        let found = proved(SRC, &sources()).unwrap();
        assert!(!found.root);
        assert_eq!(
            found.modules,
            BTreeMap::from([
                ("a".to_owned(), names(&["a::x", "a::y"])),
                ("b".to_owned(), names(&["b"])),
                ("c".to_owned(), names(&["c", "c::deep"])),
            ])
        );
        let mut with_root = sources();
        with_root[0].text.push_str("verus! { }\n");
        assert!(proved(SRC, &with_root).unwrap().root);
    }

    #[test]
    fn a_module_written_inside_a_file_is_named_too_where_it_holds_a_proof() {
        let of = |path: &str, text: &str| {
            let found = proved(SRC, &[source(path, text)]).unwrap();
            (
                found.root,
                found.modules.into_values().flatten().collect::<Vec<_>>(),
            )
        };
        // In a `verus!` block, around one, inside another, and under an attribute of Verus.
        let inside = "verus! {\nspec fn a() -> bool { true }\nmod sane { use super::*; proof fn b() {} }\n}\n";
        assert_eq!(
            of("crates/k/src/a/x.rs", inside),
            (false, names(&["a::x", "a::x::sane"]))
        );
        let around = "mod sane { verus! { proof fn b() {} } }\n";
        assert_eq!(
            of("crates/k/src/a/mod.rs", around),
            (false, names(&["a", "a::sane"]))
        );
        let deep = "verus! { mod one { use super::*; pub mod two { proof fn b() {} } } }\n";
        assert_eq!(
            of("crates/k/src/a.rs", deep),
            (false, names(&["a", "a::one::two"]))
        );
        let said = "mod one {\n#[verus_spec(r => ensures r)]\nfn b() -> bool { true }\n}\n";
        assert_eq!(
            of("crates/k/src/a.rs", said),
            (false, names(&["a", "a::one"]))
        );
        // In the crate's root it is a top-level module.
        assert_eq!(of("crates/k/src/lib.rs", inside), (true, names(&["sane"])));
        // One without a proof, one for tests only, and one in another file are not named.
        let none = "verus! { }\nmod plain { pub fn c() {} }\nmod other;\n\
                    #[cfg(test)]\nmod tests { verus! { proof fn b() {} } }\n";
        assert_eq!(of("crates/k/src/a.rs", none), (false, names(&["a"])));
        let broken = [source(
            "crates/k/src/a.rs",
            "verus! { }\nmod broken { fn }\n",
        )];
        let error = format!("{:#}", proved(SRC, &broken).unwrap_err());
        assert!(error.contains("crates/k/src/a.rs"), "{error}");
    }

    #[test]
    fn the_last_part_proves_the_root_and_every_module_the_others_do_not_name() {
        let listed = vec![names(&["c"]), names(&["a"])];
        let declared = names(&["a", "b", "c"]);
        let found = proved(SRC, &sources()).unwrap();
        assert_eq!(
            selections(&listed, &declared, &found),
            [
                Selection {
                    modules: names(&["c", "c::deep"]),
                    root: false
                },
                Selection {
                    modules: names(&["a::x", "a::y"]),
                    root: false
                },
                Selection {
                    modules: names(&["b"]),
                    root: false
                },
            ]
        );
    }

    #[test]
    fn every_module_that_holds_a_proof_is_in_exactly_one_part() {
        let declared = names(&["a", "b", "c"]);
        let found = proved(SRC, &sources()).unwrap();
        for listed in [
            vec![names(&["a"])],
            vec![names(&["b", "c"])],
            vec![names(&["a"]), names(&["c"])],
            vec![names(&["a"]), names(&["a::x", "c::deep"])],
            vec![names(&["a::x"]), names(&["a::y"])],
        ] {
            let parts = selections(&listed, &declared, &found);
            let mut all: Vec<&String> = parts.iter().flat_map(|part| &part.modules).collect();
            all.sort();
            let mut wanted: Vec<&String> = found.modules.values().flatten().collect();
            wanted.sort();
            assert_eq!(all, wanted, "{listed:?}");
        }
    }

    #[test]
    fn a_module_inside_one_is_a_part_and_what_is_left_of_it_stays() {
        let declared = names(&["a", "b", "c"]);
        let found = proved(SRC, &sources()).unwrap();
        let modules = |listed: &[Vec<String>]| -> Vec<Vec<String>> {
            selections(listed, &declared, &found)
                .into_iter()
                .map(|part| part.modules)
                .collect()
        };
        // Whatever the order of the parts, the closest entry has the module.
        assert_eq!(
            modules(&[names(&["a"]), names(&["a::y", "b"])]),
            [
                names(&["a::x"]),
                names(&["a::y", "b"]),
                names(&["c", "c::deep"])
            ]
        );
        assert_eq!(
            modules(&[names(&["a::y", "b"]), names(&["a"])]),
            [
                names(&["a::y", "b"]),
                names(&["a::x"]),
                names(&["c", "c::deep"])
            ]
        );
        // Where no part lists the module above, the rest of it is the last part's.
        assert_eq!(
            modules(&[names(&["c::deep"])]),
            [names(&["c::deep"]), names(&["a::x", "a::y", "b", "c"])]
        );
    }

    #[test]
    fn an_entry_takes_what_is_below_it_and_no_module_that_starts_alike() {
        let listed = [names(&["a"]), names(&["a::x", "a::z::in"])];
        for (module, part) in [
            ("a", Some(0)),
            ("a::x", Some(1)),
            ("a::x::deep", Some(1)),
            ("a::x_proof", Some(0)),
            ("a::z", Some(0)),
            ("a::z::in::side", Some(1)),
            ("ab", None),
            ("x", None),
        ] {
            assert_eq!(owner(&listed, module), part, "{module}");
        }
    }

    /// The parts this workspace's pin lists, over this workspace's sources: what the jobs of CI
    /// prove together is each crate, once.
    #[test]
    fn the_pins_parts_prove_each_module_once_and_a_module_added_later_too() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let pin = Pin::read(&root).unwrap();
        assert!(!pin.parts.is_empty());
        for (krate, listed) in &pin.parts {
            let (mut declared, mut found) = read_crate(&root, krate).unwrap();
            assert_eq!(
                problems(krate, listed, &declared, &found),
                Vec::<String>::new()
            );
            // A module of a new name beside and below every module there is, and a new top one.
            let there: Vec<String> = found.modules.values().flatten().cloned().collect();
            for module in there {
                let top = top_of(&module).to_owned();
                let beside = module
                    .rsplit_once("::")
                    .map(|(above, _)| format!("{above}::added_later"));
                let below = format!("{module}::added_later");
                let all = found.modules.get_mut(&top).unwrap();
                all.extend(beside.into_iter().chain([below]));
                all.sort();
                all.dedup();
            }
            declared.push("added_later".to_owned());
            found
                .modules
                .insert("added_later".to_owned(), names(&["added_later"]));
            let parts = selections(listed, &declared, &found);
            assert_eq!(parts.len(), count(&pin, krate));
            let mut proved_by: Vec<&String> = parts.iter().flat_map(|part| &part.modules).collect();
            proved_by.sort();
            let mut wanted: Vec<&String> = found.modules.values().flatten().collect();
            wanted.sort();
            assert_eq!(
                proved_by, wanted,
                "{krate}: each module in exactly one part"
            );
            let last = parts.last().unwrap();
            assert!(last.modules.contains(&"added_later".to_owned()));
            assert_eq!(
                parts.iter().filter(|part| part.root).count(),
                usize::from(found.root)
            );
        }
    }

    #[test]
    fn a_part_is_verus_arguments_for_its_modules() {
        let part = Selection {
            modules: names(&["x", "y::z"]),
            root: false,
        };
        assert_eq!(
            verus_args(&part),
            ["--verify-only-module", "x", "--verify-only-module", "y::z"]
        );
        let last = Selection {
            modules: names(&["a"]),
            root: true,
        };
        assert_eq!(
            verus_args(&last),
            ["--verify-only-module", "a", "--verify-root"]
        );
    }

    #[test]
    fn a_part_that_proves_nothing_twice_or_nothing_at_all_is_refused() {
        let declared = names(&["a", "b", "c"]);
        let found = proved(SRC, &sources()).unwrap();
        let check = |listed: &[Vec<String>]| problems("k", listed, &declared, &found);
        assert!(check(&[names(&["a"])]).is_empty());
        assert!(check(&[names(&["a"]), names(&["b"])]).is_empty());
        assert_eq!(
            check(&[names(&["z"])]),
            [
                "k: part 1 lists `z`, which src/lib.rs declares no module of",
                "k: part 1 holds no proof: move a module to it, or list one part fewer"
            ]
        );
        assert_eq!(
            check(&[names(&["a", "b"]), names(&["a"])]),
            ["k: `a` is in two parts"]
        );
        // A module inside one: once, and only where a proof is.
        assert!(check(&[names(&["a"]), names(&["a::x"])]).is_empty());
        assert_eq!(
            check(&[names(&["a::x", "b"]), names(&["a::x"])]),
            ["k: `a::x` is in two parts"]
        );
        assert_eq!(
            check(&[names(&["a", "a::z"])]),
            ["k: part 1 lists `a::z`, and no module at or below it holds a proof"]
        );
        assert_eq!(
            check(&[names(&["a", "z::x"])]),
            ["k: part 1 lists `z::x`, which src/lib.rs declares no module of"]
        );
        // Every proof of `a` is another part's.
        assert_eq!(
            check(&[names(&["a"]), names(&["a::x", "a::y"])]),
            ["k: part 1 holds no proof: move a module to it, or list one part fewer"]
        );
        assert_eq!(
            check(&[names(&["a"]), Vec::new()]),
            [
                "k: part 2 lists no module (the last part proves the others)",
                "k: part 2 holds no proof: move a module to it, or list one part fewer"
            ]
        );
        assert_eq!(
            check(&[]),
            ["k: [parts] lists no part: a crate in one part is not listed"]
        );
        // `d` has no proof: a part of it proves nothing.
        let declared = names(&["a", "b", "c", "d"]);
        assert_eq!(
            problems("k", &[names(&["d"])], &declared, &found),
            ["k: part 1 holds no proof: move a module to it, or list one part fewer"]
        );
    }

    #[test]
    fn a_part_is_named_by_its_crate_and_number() {
        assert_eq!(unit("opentide-lower", 2), "opentide-lower:2");
    }
}
