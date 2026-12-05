//! Every connector marks the headers that carry its credentials sensitive at
//! the point it builds the request (#2793): `secret_header`, whatever the
//! platform names the header, so [`Credentials::of`] masks them in every
//! quote of an answer. A header sent through plain `header` must be one this
//! list knows to carry no credential; a new platform's own header name, put
//! through `header`, fails here until it is `secret_header` or listed.
//!
//! [`Credentials::of`]: opentide_connectors::answer::Credentials::of

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};

/// Headers that carry no credential.
const BENIGN: [&str; 8] = [
    "accept",
    "content-type",
    "user-agent",
    "x-requested-by",
    "prefer",
    "elastic-api-version",
    "kbn-xsrf",
    "metadata-flavor",
];

/// The sources that send a credential header, one per platform (Graylog's
/// is `basic_auth`, sensitive by construction), and what each sends.
const CARRIERS: [(&str, &str); 14] = [
    ("sentinel.rs", "secret_header(\"Authorization\""),
    ("microsoft_defender.rs", "secret_header(\"Authorization\""),
    ("splunk.rs", "secret_header(\"Authorization\""),
    ("sentinel_one.rs", "secret_header("),
    ("crowdstrike.rs", "secret_header(\"Authorization\""),
    ("harfanglab.rs", "secret_header(\"Authorization\""),
    ("carbon_black.rs", "secret_header(\"X-Auth-Token\""),
    ("elastic.rs", "secret_header(\"Authorization\""),
    ("sysdig.rs", "secret_header(\"Authorization\""),
    ("bitdefender.rs", "secret_header(\"X-API-Key\""),
    ("graylog.rs", "basic_auth("),
    ("exabeam.rs", "secret_header(\"Authorization\""),
    ("google_secops/client.rs", "secret_header(name"),
    ("datadog.rs", "secret_header(\"DD-API-KEY\""),
];

fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            sources(&path, found);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            found.push(path);
        }
    }
}

/// The text of a source without its test module (the tests are last).
fn production(path: &Path) -> String {
    let text = std::fs::read_to_string(path).unwrap();
    // The test module, not a `#[cfg(test)] mod previous;` declared earlier.
    let production = text
        .split_once("#[cfg(test)]\nmod tests")
        .map_or(text.as_str(), |(production, _)| production);
    // Comments name headers without sending them.
    production
        .lines()
        .filter(|line| !line.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The header name of the call whose argument list begins at *args*: the
/// string literal in lower case, a `header::NAME` constant as its name, or
/// `None` for a name held in a variable.
fn header_name(args: &str) -> Option<String> {
    let first = args.split(',').next().unwrap().trim();
    if let Some(literal) = first
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
    {
        return Some(literal.to_ascii_lowercase());
    }
    let constant = first.rsplit("::").next().unwrap();
    constant
        .chars()
        .all(|c| c.is_ascii_uppercase() || c == '_')
        .then(|| constant.to_ascii_lowercase().replace('_', "-"))
}

#[test]
fn a_header_is_benign_or_goes_through_secret_header() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    sources(&root, &mut files);
    let mut checked = 0;
    for file in files {
        let relative = file
            .strip_prefix(&root)
            .unwrap()
            .to_str()
            .unwrap()
            .to_owned();
        // The transport defines the builder; test files are not connectors.
        if relative == "transport.rs"
            || relative.ends_with("tests.rs")
            || relative.contains("/tests/")
        {
            continue;
        }
        let text = production(&file);
        // Each piece after `.header(` starts with that call's arguments.
        for piece in text.split(".header(").skip(1) {
            let args = piece.split(')').next().unwrap();
            checked += 1;
            match header_name(args) {
                Some(name) => assert!(
                    BENIGN.contains(&name.as_str()),
                    "{relative}: `.header({})` sends `{name}` unmarked: use `.secret_header` if it \
                     holds a credential, or list it in BENIGN if it does not",
                    args.trim()
                ),
                // A name held in a variable: Google SecOps' loop, which
                // sends the bearer token through `secret_header`.
                None => assert!(
                    relative == "google_secops/client.rs",
                    "{relative}: `.header({})` names its header in a variable",
                    args.trim()
                ),
            }
        }
    }
    assert!(checked > 20, "the scan found only {checked} header calls");
}

#[test]
fn every_platform_marks_the_header_that_carries_its_credential() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    for (file, carrier) in CARRIERS {
        let text = production(&root.join(file));
        assert!(
            text.contains(carrier),
            "{file} must send its credential with `{carrier}`"
        );
    }
}
