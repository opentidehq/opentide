//! Each language's plain `parses`, which the throughput benchmark times,
//! gives the verdict its `debug_kinds` gives (the corpus gate's): over every
//! file of its corpus and of its external set.

use std::path::{Path, PathBuf};

fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries =
        std::fs::read_dir(dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            files(&path, out);
        } else {
            out.push(path);
        }
    }
}

fn texts(language: &str) -> Vec<(PathBuf, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata");
    let mut paths = Vec::new();
    files(&root.join("corpus").join(language), &mut paths);
    files(
        &root.join("conformance/external").join(language),
        &mut paths,
    );
    paths.sort();
    paths
        .into_iter()
        .map(|p| {
            let text = std::fs::read_to_string(&p)
                .unwrap_or_else(|error| panic!("{}: {error}", p.display()));
            (p, text)
        })
        .collect()
}

type Pair = (fn(&str) -> bool, fn(&str) -> (bool, Vec<String>));

#[test]
fn a_plain_parse_gives_the_verdict_of_debug_kinds() {
    let languages: [(&str, Pair); 9] = [
        ("spl", (opentide_spl::parses, opentide_spl::debug_kinds)),
        ("cql", (opentide_cql::parses, opentide_cql::debug_kinds)),
        (
            "falco",
            (opentide_falco::parses, opentide_falco::debug_kinds),
        ),
        ("yara", (opentide_yara::parses, opentide_yara::debug_kinds)),
        (
            "exabeam",
            (opentide_exabeam::parses, opentide_exabeam::debug_kinds),
        ),
        (
            "yaral",
            (opentide_yaral::parses, opentide_yaral::debug_kinds),
        ),
        (
            "datadog",
            (opentide_datadog::parses, opentide_datadog::debug_kinds),
        ),
        ("s1ql", (opentide_s1ql::parses, opentide_s1ql::debug_kinds)),
        (
            "sigma",
            (opentide_sigma::parses, opentide_sigma::debug_kinds),
        ),
    ];
    for (language, (parses, debug_kinds)) in languages {
        let texts = texts(language);
        assert!(texts.len() > 20, "{language}: {} files", texts.len());
        for (path, text) in texts {
            let (error, _) = debug_kinds(&text);
            if language == "yara" {
                // YARA's verdict is the AST's, whose builder adds errors the
                // parser does not emit (an integer out of range, a bad
                // escape): a text the parser fails, the AST fails too.
                assert!(parses(&text) || error, "{language}: {}", path.display());
            } else {
                assert_eq!(parses(&text), !error, "{language}: {}", path.display());
            }
        }
    }
}

/// ES|QL's `parses` was a parse counter until #1953 made it the plain parse
/// of the others (the counter is `parse_count`); its debug_kinds names its
/// kinds as `&'static str`, so it cannot join the table above.
#[test]
fn esql_plain_parse_gives_the_verdict_of_debug_kinds() {
    let texts = texts("esql");
    assert!(texts.len() > 20, "esql: {} files", texts.len());
    let mut accepted = 0;
    let mut rejected = 0;
    for (path, text) in texts {
        let (error, _) = opentide_esql::debug_kinds(&text);
        assert_eq!(
            opentide_esql::parses(&text),
            !error,
            "esql: {}",
            path.display()
        );
        if error {
            rejected += 1;
        } else {
            accepted += 1;
        }
    }
    assert!(accepted > 0 && rejected > 0, "{accepted} / {rejected}");
}
