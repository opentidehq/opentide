//! What a proved connector sends goes by a `Wire` (`src/wire.rs`), which
//! refuses, in the proof, what its licence does not allow. The proof holds the
//! functions that have a wire; this file holds, by reading the source, what it
//! cannot: that no other function of the connector sends anything to a rule,
//! and which licences there are. `src/wire_tests.rs` holds the rest of what is
//! trusted: the request on the network is the call.
#![expect(clippy::unwrap_used, reason = "a test: a failed read is a failure")]

use std::path::{Path, PathBuf};

/// A connector whose sending is proved: its files, the licences its wires are
/// opened under, and the functions that send beside a wire, which only read.
struct Proved {
    files: &'static [&'static str],
    licences: &'static [(&'static str, &'static str)],
    beside: &'static [&'static str],
    /// How a function sends beside a wire, and the functions that are the
    /// connection itself: they send what they are given.
    by: &'static [&'static str],
    connection: &'static [&'static str],
    /// Those of them that post: a query, never a rule.
    posts: &'static [&'static str],
    /// What makes evidence of an answer, and the functions that may: a
    /// caller the proof does not read could claim what never happened.
    evidence: &'static [(&'static str, &'static [&'static str])],
}

/// The types that carry evidence, for every connector: nothing Verus does not
/// read may stand in this file, since it could write their fields.
const EVIDENCE: &str = "deploy/listed.rs";

const PROVED: [Proved; 3] = [SHARED, SENTINEL_ONE, DATADOG];

/// The listing of every connector: it reads.
const SHARED: Proved = Proved {
    files: &[EVIDENCE],
    licences: &[("list", "reads_only()")],
    beside: &[],
    by: &[],
    connection: &[],
    posts: &[],
    evidence: &[],
};

const SENTINEL_ONE: Proved = Proved {
    files: &[
        "sentinel_one.rs",
        "sentinel_one/deploy.rs",
        "sentinel_one/listed.rs",
        "sentinel_one/read.rs",
    ],
    licences: &[
        // The SDK's call of one rule: that call, once.
        ("alone", "only(call@)"),
        ("deploy", "deploys(*rule.ask, at@)"),
        ("retire", "retires(*copy, at@)"),
    ],
    beside: &["probe", "validate_query", "run", "get_rule"],
    by: &["Self::call(", "SentinelOne::call("],
    connection: &["call"],
    posts: &["validate_query", "run"],
    evidence: &[("Made::new(", &["send_to"]), ("Gone::new(", &["remove"])],
};

const DATADOG: Proved = Proved {
    files: &[
        "datadog.rs",
        "datadog/body.rs",
        "datadog/deploy.rs",
        "datadog/listed.rs",
        "datadog/read.rs",
    ],
    licences: &[
        // The SDK's deploy of one rule.
        ("alone", "one(order_of(*rule), org.at@)"),
        ("deploy", "deploys(*rule.ask, org.at@)"),
        ("retire", "retires(*copy, org.at@)"),
    ],
    beside: &["read_held", "validate_rule", "search", "probe"],
    by: &[".request(", ".sent("],
    connection: &["request", "sent", "builder", "fetch", "carry"],
    posts: &["validate_rule", "search"],
    evidence: &[
        ("Made::new(", &["made"]),
        (
            "Gone::new(",
            &["confirmed_gone", "gone", "remove", "clean", "clean"],
        ),
    ],
};

fn source() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("src")
}

/// The code of *file* that ships: no comment, ghost block or unit test.
fn shipped(file: &str) -> String {
    let text = std::fs::read_to_string(source().join(file)).unwrap();
    let text = text.split("\n#[cfg(test)]\nmod ").next().unwrap();
    let mut ghost = false;
    let mut code = String::new();
    for line in text.lines() {
        ghost |= line == "verus! {";
        if !ghost && !line.trim_start().starts_with("//") {
            code.push_str(line);
            code.push('\n');
        }
        ghost &= line != "} // verus!";
    }
    assert!(!ghost, "{file}: a ghost block that does not end");
    code
}

/// The name of the function that holds the byte *at* of *code*.
fn function(code: &str, at: usize) -> &str {
    let name = code.get(..at).unwrap().lines().rev().find_map(|line| {
        let (_, after) = line.split_once("fn ")?;
        is_function(line).then(|| after.split(['(', '<']).next().unwrap())
    });
    name.unwrap()
}

/// The functions of *files* that say *what*, each as often as it does, and
/// where.
fn who<'c>(codes: &'c [String], what: &str) -> Vec<(&'c str, &'c str)> {
    codes
        .iter()
        .flat_map(|code| {
            code.match_indices(what)
                .map(|(at, _)| (function(code, at), code.get(..at).unwrap()))
        })
        .collect()
}

#[test]
fn a_proved_connector_sends_by_a_wire_alone() {
    for proved in &PROVED {
        let codes: Vec<String> = proved.files.iter().map(|file| shipped(file)).collect();
        // Each wire is opened under its licence, in the statement before it.
        let opened: Vec<(&str, &str)> = who(&codes, "Wire::open(")
            .into_iter()
            .map(|(name, before)| {
                let licence = before.rsplit("proof_with! { Ghost(").next().unwrap();
                (name, licence.split(") }\n").next().unwrap())
            })
            .collect();
        assert_eq!(opened, proved.licences);
        // The connection makes a request of its own, which these ask for one.
        let others = |what: &[&str]| -> Vec<&str> {
            let mut names: Vec<&str> = what
                .iter()
                .flat_map(|what| who(&codes, what))
                .map(|(name, _)| name)
                .filter(|name| !proved.connection.contains(name))
                .collect();
            names.dedup();
            names
        };
        let built = others(&[".http\n", ".http.", "answer::exchange(", "reqwest"]);
        assert_eq!(built, [""; 0], "sends without a wire");
        assert_eq!(others(proved.by), proved.beside, "send beside a wire");
        for (made, by) in proved.evidence {
            let makers: Vec<&str> = who(&codes, made)
                .into_iter()
                .map(|(name, _)| name)
                .collect();
            assert_eq!(makers, *by, "{made}");
        }
        // And never to write a rule: what is posted is a query, elsewhere.
        for write in ["Method::PUT", "Method::DELETE", "Method::PATCH"] {
            assert_eq!(others(&[write]), [""; 0], "{write} beside a wire");
        }
        // Nor by hand what a wire does for a call.
        assert_eq!(others(&[".carry("]), [""; 0], "carries a call itself");
        let posts: Vec<&str> = who(&codes, "Method::POST")
            .into_iter()
            .map(|(name, _)| name)
            .collect();
        assert_eq!(posts, proved.posts);
        for (_, body) in codes.iter().flat_map(|code| functions(code)) {
            assert!(
                !body.contains("Method::POST") || !body.contains("RULES_PATH"),
                "posts to the rules: {body}"
            );
        }
    }
}

/// What Verus does not read cannot send on a wire or make evidence: no function
/// it takes on trust (`external_body`) is given a wire, none that opens one is
/// left unread, a ghost block holds no code that runs, and the file whose types
/// carry evidence has nothing unread that could reach into them.
#[test]
fn nothing_unread_touches_a_wire_or_evidence() {
    for file in PROVED.iter().flat_map(|proved| proved.files) {
        let text = std::fs::read_to_string(source().join(file)).unwrap();
        let mut ghost = false;
        for line in text.lines() {
            ghost |= line == "verus! {";
            ghost &= line != "} // verus!";
            let code = line.split("//").next().unwrap();
            assert!(
                !ghost
                    || !code.contains("fn ")
                    || code.contains("spec fn ")
                    || code.contains("proof fn "),
                "{file}: code that runs in a ghost block: {line}"
            );
        }
        let code = shipped(file);
        for (attributes, body) in functions(&code) {
            let read = attributes.contains("verus_spec") || attributes.contains("verus_verify");
            let trusted = attributes.contains("external");
            let sends = ["Wire", ".send("].iter().any(|what| body.contains(what));
            assert!(
                !sends || (read && !trusted),
                "{file}: unread, on a wire: {body}"
            );
            // Evidence, by any way to name its type.
            let evidence = ["Made", "Gone"].iter().any(|made| {
                ["::new(", ">::new(", " {", "<Place>::new("]
                    .iter()
                    .any(|how| names(&body, &format!("{made}{how}")))
            });
            assert!(
                !evidence || (read && !trusted),
                "{file}: unread, makes evidence: {body}"
            );
            // `Self {` and the fields: only what Verus reads makes or changes them.
            assert!(
                *file != EVIDENCE || (read && !trusted),
                "{file}: unread beside evidence: {body}"
            );
        }
    }
}

/// Whether *body* says *what*, a name and what follows it, where the name is
/// no longer one's end, nor an enum's variant.
fn names(body: &str, what: &str) -> bool {
    body.match_indices(what).any(|(at, _)| {
        let before = body.get(..at).unwrap();
        !before.ends_with("::") && !before.ends_with(|c: char| c.is_alphanumeric() || c == '_')
    })
}

#[test]
fn a_name_is_not_the_end_of_another() {
    for (body, named) in [
        ("let made = Made::new(at);", true),
        ("<Gone>::new(at, id)", true),
        ("Cleaned::Gone {", false),
        ("HandMade::new(", false),
    ] {
        let found = ["Made::new(", "Gone>::new(", "Gone {"]
            .iter()
            .any(|what| names(body, what));
        assert_eq!(found, named, "{body}");
    }
}

/// The functions of *code*, each with its own attributes (and those of its
/// `impl`), from its `fn` to its end.
fn functions(code: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut attributes = String::new();
    let mut around = String::new();
    let mut lines = code.lines();
    while let Some(line) = lines.next() {
        let bare = line.trim_start();
        let indent = line.len() - bare.len();
        if indent == 0 && bare.starts_with("impl") {
            around = std::mem::take(&mut attributes);
        } else if indent == 0 && bare == "}" {
            around.clear();
            attributes.clear();
        } else if indent <= 4 && is_function(bare) {
            let mut body = bare.to_owned();
            let end = format!("{}}}", " ".repeat(indent));
            for next in lines.by_ref() {
                body.push('\n');
                body.push_str(next);
                if next == end {
                    break;
                }
            }
            found.push((format!("{around}{attributes}"), body));
            attributes.clear();
            if indent == 0 {
                around.clear();
            }
        } else if bare.is_empty() {
            attributes.clear();
        } else {
            attributes.push_str(line);
            attributes.push('\n');
        }
    }
    found
}

/// Whether *line* begins a function.
fn is_function(line: &str) -> bool {
    line.split_once("fn ").is_some_and(|(before, _)| {
        before
            .split_whitespace()
            .all(|word| matches!(word, "async" | "const") || word.starts_with("pub"))
    })
}

/// `alone` sends whatever call it is given: only the two calls of the SDK go
/// that way, never a deploy.
#[test]
fn a_call_alone_is_the_sdks() {
    let code = [
        shipped("sentinel_one.rs"),
        shipped("sentinel_one/deploy.rs"),
    ];
    let callers: Vec<&str> = who(&code, "deploy::alone(")
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    assert_eq!(callers, ["create_update_rule", "by_filter"]);
    let filters: Vec<&str> = who(&code, "by_filter(")
        .into_iter()
        .map(|(name, _)| name)
        // Its own definition.
        .filter(|name| !name.is_empty())
        .collect();
    assert_eq!(filters, ["disable_rule", "delete_rule"]);
}

/// The state of the listing cache is proved step by step, so nothing Verus does
/// not read may take one: every function beside its fields is read, and those
/// of the cache that are not leave the locks alone.
#[test]
fn nothing_unread_steps_the_listing_cache() {
    for file in ["state", "clock", "lock"] {
        let code = shipped(&format!("deploy/listing/{file}.rs"));
        let functions = functions(&code);
        assert!(functions.len() > 3, "{file}: {}", functions.len());
        for (attributes, body) in functions {
            let read = attributes.contains("verus_spec") || attributes.contains("verus_verify");
            assert!(
                read || attributes.contains("#[cfg(test)]"),
                "{file}: unread beside the state: {body}"
            );
        }
    }
    for (attributes, body) in functions(&shipped("deploy/listing.rs")) {
        let read = attributes.contains("verus_spec") && !attributes.contains("external");
        let steps = [".run(", ".turns", ".begun"]
            .iter()
            .any(|what| body.contains(what));
        assert!(read || !steps, "unread, on the cache's locks: {body}");
    }
}

/// Every wire of the crate, and all evidence of an answer, belongs to a
/// connector this file holds.
#[test]
fn no_other_file_opens_a_wire_or_makes_evidence() {
    let mut folders = vec![source()];
    let mut open = Vec::new();
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                folders.push(path);
                continue;
            }
            let name = path.strip_prefix(source()).unwrap().to_string_lossy();
            let name = name.replace('\\', "/");
            let held = PROVED
                .iter()
                .any(|proved| proved.files.contains(&name.as_str()));
            if !held
                && !matches!(name.as_str(), "wire.rs" | "wire_tests.rs")
                && ["Wire::open(", "Made::new(", "Gone::new("]
                    .iter()
                    .any(|what| std::fs::read_to_string(&path).unwrap().contains(what))
            {
                open.push(name);
            }
        }
    }
    assert_eq!(open, [""; 0]);
}
