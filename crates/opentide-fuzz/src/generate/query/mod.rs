//! Generators for query languages (#2769): a query of KQL or SPL drawn from the
//! bytes of an input, so that a fuzzer that mutates the bytes mutates a query's
//! structure and not its characters.
//!
//! - [`combine`]: the small module the generators are written with: weighted
//!   choice, lengths drawn before content, a depth bound, and a flaw that makes
//!   a query slightly wrong (a missing argument, an unknown name, an empty list).
//! - [`catalog`]: what the generators read at run time: the functions with their
//!   arity and kind, the operators and the tables of the engines' catalogs.
//! - [`kql`], [`spl`], [`esql`] and [`eql`]: a generator for each language. ES|QL's
//!   also takes the Elastic stack the target's setting drew (#2768), and writes the
//!   commands and functions that release line accepts.
//!
//! (The module is `query`, not `gen`: `gen` is a reserved word of edition 2024.)
//!
//! Like every generator here, each is a pure function of its bytes, and running
//! out of bytes is not an error: the choices left take their first option, so a
//! short input is a short, plain query. Generators are kept apart from the
//! oracles that judge what the engines make of a query (wasm-smith's way).

pub mod catalog;
pub mod combine;
pub mod cql;
pub mod datadog;
pub mod embedded;
pub mod eql;
pub mod esql;
pub mod exabeam;
pub mod falco;
pub mod fieldcat;
pub mod fieldquery;
pub mod kql;
pub mod kuery;
pub mod lucene;
pub mod spl;
pub mod yara;
pub mod yaral;

#[cfg(test)]
mod constructs;
#[cfg(test)]
mod rule_validity;

#[cfg(test)]
mod elastic;
#[cfg(test)]
mod field_validity;
#[cfg(test)]
mod validity;

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;
    use opentide_analysis::{LanguageId, engines};

    /// How many draws the validity tests make.
    const DRAWS: usize = 10_000;

    /// The seed of the draws: fixed, so that the rate is the same on every run.
    const SEED: u64 = 0x2769_0000_0001;

    /// `n` buffers of bytes of 64 to 1,024 bytes each, from `seed` (splitmix64).
    pub(super) fn buffers(n: usize, seed: u64) -> Vec<Vec<u8>> {
        let mut state = seed;
        let mut next = move || {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        (0..n)
            .map(|_| {
                let length = 64 + usize::try_from(next() % 961).unwrap_or(0);
                (0..length).map(|_| next().to_le_bytes()[0]).collect()
            })
            .collect()
    }

    /// The `generated-*` seeds of `seeds/kql` and `seeds/spl`: each name, and what the
    /// query its bytes draw must contain. The bytes are read through the
    /// generator and the engines' catalogs, so a change to a catalog can change
    /// what a seed draws: this test says which seed no longer draws its construct
    /// (`regenerate_seeds` writes new bytes; run it with `--ignored`).
    const NAMED: &[(LanguageId, &str, &[&str])] = &[
        (LanguageId::Kql, "arg-max-with-columns", &["arg_max("]),
        (LanguageId::Kql, "arg-min-star", &["arg_min(", ", *)"]),
        (LanguageId::Kql, "project-stage", &["| project "]),
        (LanguageId::Kql, "join-subquery", &["| join "]),
        (LanguageId::Kql, "let-function", &["let ", ") {"]),
        (LanguageId::Kql, "mv-expand", &["| mv-expand "]),
        (
            LanguageId::Kql,
            "summarize-by-bin",
            &["| summarize ", " by bin("],
        ),
        (LanguageId::Kql, "extend-stage", &["| extend "]),
        (LanguageId::Spl, "append-subsearch", &["| append ["]),
        (LanguageId::Spl, "lookup-output", &["| lookup ", " OUTPUT "]),
        (LanguageId::Spl, "rex", &["| rex "]),
        (LanguageId::Spl, "stats-by", &["| stats ", " by "]),
        (LanguageId::Spl, "subsearch-join", &["| join ", " [search "]),
        (LanguageId::Spl, "timechart", &["| timechart "]),
        (LanguageId::Spl, "tstats", &["| tstats "]),
        (LanguageId::Spl, "unknown-command", &["| no_such_"]),
    ];

    /// What the zero-argument aggregate looks like: the shape of #2272, which
    /// no saved input may draw (`tests/bug_history.rs` requires none reproduces it).
    const BUG_SHAPES: &[&str] = &["arg_max()", "arg_min()", "argmax()", "argmin()"];

    fn seed_path(language: LanguageId, name: &str) -> std::path::PathBuf {
        let dir = if language == LanguageId::Kql {
            "kql"
        } else {
            "spl"
        };
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("seeds")
            .join(dir)
            .join(format!("generated-{name}"))
    }

    fn draws(language: LanguageId, name: &str, needles: &[&str]) -> bool {
        let bytes = std::fs::read(seed_path(language, name))
            .unwrap_or_else(|error| panic!("generated-{name}: {error}"));
        let text = generated(language, bytes.get(4..).unwrap_or_default());
        needles.iter().all(|n| text.contains(n)) && !BUG_SHAPES.iter().any(|n| text.contains(n))
    }

    #[test]
    fn each_generated_seed_still_draws_the_construct_in_its_name() {
        for (language, name, needles) in NAMED {
            assert!(
                draws(*language, name, needles),
                "seeds/{language:?}/generated-{name} no longer draws {needles:?} (or draws the shape of #2272): run `cargo test -p opentide-fuzz --lib regenerate_seeds -- --ignored`"
            );
        }
    }

    #[test]
    #[ignore = "writes the seeds"]
    fn regenerate_seeds() {
        for (language, name, needles) in NAMED {
            if std::fs::metadata(seed_path(*language, name)).is_ok()
                && draws(*language, name, needles)
            {
                continue;
            }
            let found = buffers(200_000, 0x2769_5eed)
                .into_iter()
                .find_map(|bytes| {
                    let mut u = Unstructured::new(&bytes);
                    let text = match language {
                        LanguageId::Kql => super::kql::query(&mut u),
                        _ => super::spl::query(&mut u),
                    };
                    let used = bytes.len() - u.len();
                    let fits = needles.iter().all(|n| text.contains(n))
                        && !BUG_SHAPES.iter().any(|n| text.contains(n))
                        && text.len() < 220
                        && !has_syntax_error(*language, &text);
                    fits.then(|| bytes[..used].to_vec())
                })
                .unwrap_or_else(|| panic!("no draw for {name}"));
            let mut seed = vec![1, 0, 0, 0];
            seed.extend(found);
            std::fs::write(seed_path(*language, name), seed).unwrap();
            println!("wrote {name}");
        }
    }

    fn generated(language: LanguageId, bytes: &[u8]) -> String {
        let mut u = Unstructured::new(bytes);
        match language {
            LanguageId::Kql => super::kql::query(&mut u),
            _ => super::spl::query(&mut u),
        }
    }

    /// Whether `text` has a syntax error as an engine reads it by default.
    fn has_syntax_error(language: LanguageId, text: &str) -> bool {
        engines::engine(language)
            .map(|engine| engine.analyze(text))
            .is_some_and(|found| {
                found
                    .diagnostics
                    .iter()
                    .any(|d| d.code.ends_with("_parse_error"))
            })
    }

    /// The draws that parse, in tenths of a percent, and the first that do not.
    fn validity(language: LanguageId) -> (usize, Vec<String>) {
        let mut valid = 0usize;
        let mut invalid = Vec::new();
        for bytes in buffers(DRAWS, SEED) {
            let text = generated(language, &bytes);
            if has_syntax_error(language, &text) {
                if invalid.len() < 8 {
                    invalid.push(text);
                }
            } else {
                valid += 1;
            }
        }
        (valid * 1000 / DRAWS, invalid)
    }

    #[test]
    fn at_least_four_kql_queries_in_five_parse() {
        let (rate, invalid) = validity(LanguageId::Kql);
        eprintln!("kql: {}.{}% of {DRAWS} draws parse", rate / 10, rate % 10);
        assert!(
            rate >= 800,
            "{}.{}% of {DRAWS} KQL draws parse; some that do not:\n{}",
            rate / 10,
            rate % 10,
            invalid.join("\n---\n")
        );
    }

    #[test]
    fn at_least_four_spl_queries_in_five_parse() {
        let (rate, invalid) = validity(LanguageId::Spl);
        eprintln!("spl: {}.{}% of {DRAWS} draws parse", rate / 10, rate % 10);
        assert!(
            rate >= 800,
            "{}.{}% of {DRAWS} SPL draws parse; some that do not:\n{}",
            rate / 10,
            rate % 10,
            invalid.join("\n---\n")
        );
    }

    #[test]
    fn a_query_is_a_function_of_its_bytes() {
        for language in [LanguageId::Kql, LanguageId::Spl] {
            for bytes in buffers(50, SEED ^ 1) {
                assert_eq!(generated(language, &bytes), generated(language, &bytes));
            }
        }
    }

    #[test]
    fn no_bytes_is_a_short_plain_query() {
        for language in [LanguageId::Kql, LanguageId::Spl] {
            let text = generated(language, &[]);
            assert!(
                !text.is_empty() && text.len() < 200,
                "{language:?}: {text:?}"
            );
            assert!(!has_syntax_error(language, &text), "{language:?}: {text:?}");
        }
    }

    /// What the draws cover: every construct the issue names, drawn at least once.
    fn covers(language: LanguageId, needles: &[&str]) {
        let texts: Vec<String> = buffers(DRAWS, SEED ^ 2)
            .iter()
            .map(|bytes| generated(language, bytes))
            .collect();
        for needle in needles {
            let seen = texts.iter().filter(|text| text.contains(needle)).count();
            assert!(seen > 0, "{language:?}: no draw of {DRAWS} has `{needle}`");
        }
        let mut distinct = texts.clone();
        distinct.sort();
        distinct.dedup();
        assert!(
            distinct.len() * 10 > DRAWS * 9,
            "{language:?}: only {} of {DRAWS} draws are different",
            distinct.len()
        );
    }

    #[test]
    fn kql_draws_cover_the_constructs_of_the_issue() {
        covers(
            LanguageId::Kql,
            &[
                "let ",
                "| summarize ",
                " by ",
                "arg_max(",
                "arg_min(",
                "arg_max()",
                "count()",
                "| join ",
                "| mv-expand ",
                "| where ",
                "| extend ",
                "| project ",
                "| take ",
                "| sort by ",
                "| top ",
                " has ",
                "contains",
                "datatable(",
                "ago(",
            ],
        );
    }

    #[test]
    fn spl_draws_cover_the_constructs_of_the_issue() {
        covers(
            LanguageId::Spl,
            &[
                "| stats ",
                " by ",
                "| eval ",
                "| where ",
                "| table ",
                "| fields ",
                "| sort ",
                "| rex ",
                "| top ",
                "| timechart ",
                "| lookup ",
                "| join ",
                "| append [search ",
                "| tstats ",
                "| dedup ",
                "NOT ",
                " IN (",
            ],
        );
    }
}
