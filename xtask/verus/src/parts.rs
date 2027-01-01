//! A crate whose proof takes longer than a job of CI, proved in parts (`[parts]` of
//! `xtask/verus.toml`).
//!
//! A part is a set of the crate's top-level modules that one `cargo xtask verify -p <crate> --part
//! N` proves, and nothing else of the crate: Verus reads the other modules and proves them not. The
//! pin lists the modules of every part but the last. The last proves the crate's root and every
//! module the others do not name, so that a module added to the crate is proved without a line in
//! the pin, and never twice.
//!
//! Verus knows a module only if it holds a proof (`verus!`, `#[verus_spec]` or `#[verus_verify]`,
//! [`scope::has_proof`]): `--verify-module esql` is an error where `esql/mod.rs` holds none, though
//! `esql::dates` does. A part therefore names each module of its top-level modules that holds a
//! proof, one by one (`--verify-only-module`), found from the sources the way the scope gate
//! finds them, and the crate's whole proof is the union of its parts by construction: a module that
//! holds a proof is in the part of its top-level module.
//!
//! A part's work and time are those of its modules, and its budget (`tests/bench/verus.toml`) is
//! under the name [`unit()`] gives: `opentide-lower:1`. A run of the whole crate is held to the sum of
//! its parts' budgets ([`crate::budgets::budget_of`]).

use crate::Pin;
use crate::scope::{self, Source};
use anyhow::{Context, Result, bail};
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

/// What a run with `--part` proves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Chosen {
    /// The part's name in the budgets and the report: `opentide-lower:1`.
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
/// for tests only.
pub fn declared(lib_rs: &str) -> Result<Vec<String>> {
    let file = verus_syn::parse_file(lib_rs).map_err(|error| anyhow::anyhow!("{error}"))?;
    Ok(file
        .items
        .iter()
        .filter_map(|item| match item {
            verus_syn::Item::Mod(module) if !crate::functions::test_only(&module.attrs) => {
                Some(module.ident.to_string())
            }
            _ => None,
        })
        .collect())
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
/// a proof, read from its `sources`: `src/a/b.rs` and `src/a/b/mod.rs` are `a::b`.
pub fn proved(src: &str, sources: &[Source]) -> Proved {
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
        if stem == "lib" {
            proved.root = true;
            continue;
        }
        let mut path: Vec<&str> = stem.split('/').collect();
        if path.last() == Some(&"mod") {
            path.pop();
        }
        if let Some(&top) = path.first() {
            proved
                .modules
                .entry(top.to_owned())
                .or_default()
                .push(path.join("::"));
        }
    }
    for modules in proved.modules.values_mut() {
        modules.sort();
        modules.dedup();
    }
    proved
}

/// What each part of a crate proves, when the pin lists `listed` for all but the last, the crate
/// declares `declared` and holds the `proved` proofs.
pub fn selections(listed: &[Vec<String>], declared: &[String], proved: &Proved) -> Vec<Selection> {
    let named: BTreeSet<&str> = listed.iter().flatten().map(String::as_str).collect();
    let of = |tops: &mut dyn Iterator<Item = &str>| {
        let mut modules: Vec<String> = tops
            .filter_map(|top| proved.modules.get(top))
            .flatten()
            .cloned()
            .collect();
        modules.sort();
        modules
    };
    let mut parts: Vec<Selection> = listed
        .iter()
        .map(|tops| Selection {
            modules: of(&mut tops.iter().map(String::as_str)),
            root: false,
        })
        .collect();
    parts.push(Selection {
        modules: of(&mut declared
            .iter()
            .map(String::as_str)
            .filter(|top| !named.contains(top))),
        root: proved.root,
    });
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
    for (index, tops) in listed.iter().enumerate() {
        let number = index + 1;
        if tops.is_empty() {
            problems.push(format!(
                "{krate}: part {number} lists no module (the last part proves the others)"
            ));
        }
        for top in tops {
            if !declared.contains(top) {
                problems.push(format!(
                    "{krate}: part {number} lists `{top}`, which src/lib.rs declares no module of"
                ));
            } else if !seen.insert(top) {
                problems.push(format!("{krate}: `{top}` is in two parts"));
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
    let sources = scope::sources_of(root, &src)?;
    Ok((declared, proved(&src, &sources)))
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
        assert!(declared("pub mod {").is_err());
    }

    #[test]
    fn a_module_is_proved_where_its_file_holds_a_proof_whatever_its_parents_hold() {
        let found = proved(SRC, &sources());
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
        assert!(proved(SRC, &with_root).root);
    }

    #[test]
    fn the_last_part_proves_the_root_and_every_module_the_others_do_not_name() {
        let listed = vec![names(&["c"]), names(&["a"])];
        let declared = names(&["a", "b", "c"]);
        let found = proved(SRC, &sources());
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
        let found = proved(SRC, &sources());
        for listed in [
            vec![names(&["a"])],
            vec![names(&["b", "c"])],
            vec![names(&["a"]), names(&["c"])],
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
        let found = proved(SRC, &sources());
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
            check(&[names(&["a"]), names(&["a"])]),
            ["k: `a` is in two parts"]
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
