//! exabeam.

#![expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]

use std::path::PathBuf;

use opentide_exabeam::Profile as Runs;
use opentide_lower::exabeam::{lower, profile};
use opentide_lower::session::Refused;

use crate::common::{cases as run, census as held, corpus as read, root};

/// What `with` says a case's query is: a search, or a correlation rule's.
fn runs(with: Option<&str>) -> Runs {
    match with {
        Some("rule") => Runs::Rule,
        _ => Runs::Search,
    }
}

#[test]
fn census() {
    let catalogue = opentide_exabeam::completions("", 0)
        .into_iter()
        .filter_map(|item| match item.kind.as_str() {
            "function" => Some(("function", item.label)),
            "keyword" => Some(("keyword", item.label)),
            _ => None,
        });
    held(profile().unwrap(), catalogue, &[]);
}

/// The names of the boxes a module has.
fn boxes(query: &str, runs: Runs) -> Vec<String> {
    let lowered = lower(query, runs).unwrap();
    assert_eq!(lowered.gave_up, None, "{query}");
    let written = lowered.module.write();
    written
        .split("\"box\":\"")
        .skip(1)
        .filter_map(|rest| rest.split('"').next().map(str::to_owned))
        .collect()
}

#[test]
fn a_text_that_is_no_query_is_refused() {
    assert!(matches!(lower("  ", Runs::Rule), Err(Refused::Empty)));
    for broken in [
        "/user:\"a\"",
        "user:(",
        "a AND",
        "user:\"a",
        // A name that `AS` gives has no dot and begins with no `$`.
        "SELECT user AS a.b",
        "SELECT user AS $x",
    ] {
        assert!(
            matches!(lower(broken, Runs::Search), Err(Refused::Syntax(..))),
            "{broken}"
        );
    }
    // An empty search returns every event.
    assert_eq!(boxes("", Runs::Search), Vec::<String>::new());
}

#[test]
fn what_is_not_read_is_a_box() {
    for (query, runs, name) in [
        ("user:\"a\" | user:\"b\"", Runs::Rule, "advanced search"),
        ("SELECT user LIMIT 1", Runs::Rule, "advanced search"),
        ("user != \"a\"", Runs::Search, "!="),
        ("user: @dest_host", Runs::Search, "@"),
        ("SELECT user, COUNT(*) AS n", Runs::Search, "GROUP-BY"),
        ("SELECT user FROM nowhere", Runs::Search, "FROM"),
        ("FOREACH user [ SELECT user ]", Runs::Search, "FOREACH"),
        ("time:\"2026-01-01T00:00:00Z\"", Runs::Search, "time value"),
        ("dest_ip:[fe80::/10]", Runs::Search, "CIDR"),
        ("user:RGX(\"(?=a)\")", Runs::Search, "RGX"),
        ("RGX_EXTRACT(user, \"a\")", Runs::Search, "RGX_EXTRACT"),
        ("RGX(\"^adm\")", Runs::Rule, "RGX"),
        ("SELECT user AS x, host AS x", Runs::Search, "SELECT"),
        ("WLDi(\"adm*\")", Runs::Rule, "WLDI"),
        ("user:\"a `B` c\"", Runs::Search, "`"),
        ("\"a `B` c\"", Runs::Search, "`"),
        ("bytes_in:[1 TO 10.0.0.1]", Runs::Search, "range"),
        ("user IN \"Table\"", Runs::Rule, "key column"),
        (
            "SELECT RGX_EXTRACT(user, \"a\")",
            Runs::Search,
            "column name",
        ),
    ] {
        assert_eq!(boxes(query, runs), [name], "{query}");
    }
}

#[test]
fn a_deep_or_long_query_neither_gives_up_nor_overflows() {
    let nested = |open: &str, close: &str, deep: usize| {
        format!("{}a:1{}", open.repeat(deep), close.repeat(deep))
    };
    let queries = [
        nested("NOT ", "", 199),
        nested("(b:1 OR ", ")", 199),
        nested("(b:1 AND NOT (", "))", 90),
        nested("(", ")", 900),
        nested("(b:1 OR ", ")", 900),
        nested("(b:1 OR (c:1 AND ", "))", 400),
        nested("NOT ", "", 900),
        vec!["a:1"; 5_000].join(" OR "),
        vec!["a:1"; 2_000].join(" "),
        vec!["a:1"; 400].join(" | "),
        format!("a:({})", vec!["\"v\""; 5_000].join(",")),
        format!(
            "x | {}",
            vec!["SELECT * WHERE a:1 LIMIT 5"; 100].join(" | ")
        ),
    ];
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            for query in &queries {
                let lowered = lower(query, Runs::Search);
                let short: String = query.chars().take(40).collect();
                match lowered {
                    Ok(lowered) => assert_eq!(lowered.gave_up, None, "{short}"),
                    Err(Refused::Syntax(..)) => {}
                    Err(refused) => panic!("{short}: {refused}"),
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn cases() {
    run(profile().unwrap(), |case| {
        lower(&case.query, runs(case.with.as_str()))
    });
}

/// `(name, query)` of the parser's fixtures, whose first line is a tag,
/// and of the conformance queries that are not broken.
fn queries() -> Vec<(String, String)> {
    let root = root().join("crates/testdata");
    let mut files: Vec<PathBuf> = Vec::new();
    for folder in [
        "corpus/exabeam",
        "conformance/exabeam/valid",
        "conformance/external/exabeam",
    ] {
        for entry in std::fs::read_dir(root.join(folder)).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let wanted = if folder.starts_with("corpus") {
                name.ends_with("__valid.exabeam")
            } else {
                name.ends_with(".exabeam") && !name.contains(".broken.")
            };
            if wanted {
                files.push(path);
            }
        }
    }
    files.sort();
    files
        .into_iter()
        .map(|path| {
            let text = std::fs::read_to_string(&path).unwrap();
            let text = match text.split_once('\n') {
                Some((tag, query)) if tag.starts_with("# prod:") => query.to_owned(),
                _ => text,
            };
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, text.trim_end().to_owned())
        })
        .collect()
}

#[test]
fn corpus() {
    let queries = queries();
    read(profile().unwrap(), &queries, |query| {
        let rule = queries
            .iter()
            .any(|(name, q)| q == query && name.contains(".rule."));
        lower(query, if rule { Runs::Rule } else { Runs::Search })
    });
}

#[test]
fn an_odd_value_or_name_has_a_module() {
    for query in [
        "user IN \"\"",
        "user IN \"T\".\"\"",
        "user:\"\"",
        "user:\"``\"",
        "user:\"`\"",
        "user:\"*\"",
        "user:\"//\"",
        "user:\"_-\"",
        "user:\" * \"",
        "user:\"\\\\\"",
        "user:WLD(\"\")",
        "user:WLDi(\"\\\\*\")",
        "user:RGX(\"\")",
        "user:RGX(\"\\\\\\\\\")",
        "\"\"",
        "\"é?\"",
        "\"``\"",
        "time:[* TO *]",
        "time > 99999999999999999999",
        "time > 1",
        "bytes_in > 99999999999999999999999",
        "bytes_in:1.5",
        "user:($a, \"b\")",
        "SELECT user, user",
        "SELECT user AS x, host AS x",
        "SELECT user, host AS user",
        "SELECT *, host AS user",
        "SELECT *, *",
        "SELECT COUNT(*) AS n, COUNT(user) AS n",
        "SELECT COUNT(*) AS user, user GROUP-BY user",
        "SELECT RGX_EXTRACT(user, \"a\") AS n, RGX_EXTRACT(user, \"b\") AS n",
        "SELECT RGX_EXTRACT(\"a\"), COUNT(*)",
        "SELECT DISTINCT user, user",
        "GROUP-BY user, user",
        "GROUP-BY user, USER",
        "ORDER-BY user, user LIMIT 1",
        "SELECT user ORDER-BY host, host DESC LIMIT 1",
        "SELECT user LIMIT 99999999999",
        "SELECT user | FOREACH host [ user: @host ]",
        "x | FOREACH host [ SELECT user LIMIT 1 ] LIMIT 2 | GROUP-BY host",
    ] {
        match lower(query, Runs::Search) {
            Ok(lowered) => assert_eq!(lowered.gave_up, None, "{query}"),
            Err(Refused::Syntax(..)) => println!("refused: {query}"),
            Err(refused) => panic!("{query}: {refused}"),
        }
    }
}
