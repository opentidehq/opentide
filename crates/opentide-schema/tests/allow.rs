//! Allow comments (`specs/linting.md`, "Allow comments"), against the
//! specifications repository's fixtures (`tests/fixtures/linting/allow/`,
//! copied verbatim: a new case there is a new case here).

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a fixture that does not parse fails the test"
)]

use opentide_schema::configuration::allow::{
    Allow, Comment, Finding, Found, Judged, insertion, judge, read, split,
};
use opentide_schema::configuration::lints::CATALOGUE;
use opentide_schema::node::load;
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    file: String,
    about: String,
    findings: Vec<At>,
    stay: Vec<At>,
    allowed: Vec<At>,
    /// The codes that were looked for; every one without it.
    ran: Option<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(deny_unknown_fields)]
struct At {
    code: String,
    line: usize,
    #[serde(default = "yes")]
    allow: bool,
}

fn yes() -> bool {
    true
}

fn comments(text: &str) -> Vec<Allow> {
    read(&load(text).unwrap())
}

fn found(code: &str, line: usize) -> Found<'_> {
    Found {
        code,
        line: Some(line),
        allow: true,
    }
}

/// Every lint was looked for everywhere.
fn everything(_: &str, _: &Allow) -> bool {
    true
}

/// The code and line of each of `items`, in order.
fn places(mut items: Vec<At>) -> Vec<(String, usize)> {
    items.sort();
    items.into_iter().map(|at| (at.code, at.line)).collect()
}

#[test]
fn every_fixture_keeps_and_allows_what_it_says() {
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/linting/allow/");
    let cases = std::fs::read_to_string(format!("{folder}cases.json")).unwrap();
    let cases: Vec<Case> = serde_json::from_str(&cases).unwrap();
    let files = std::fs::read_dir(folder).unwrap().count();
    assert_eq!(cases.len() + 1, files, "each file is a case");
    for case in cases {
        let comments =
            comments(&std::fs::read_to_string(format!("{folder}{}", case.file)).unwrap());
        let findings: Vec<Found<'_>> = case
            .findings
            .iter()
            .map(|at| Found {
                allow: at.allow,
                ..found(&at.code, at.line)
            })
            .collect();
        let judged = judge(&comments, &findings, |code, _| {
            case.ran
                .as_ref()
                .is_none_or(|ran| ran.iter().any(|own| own == code))
        });
        let (mut stay, mut allowed) = (Vec::new(), Vec::new());
        for (at, by) in case.findings.iter().zip(&judged.allowed) {
            if by.is_some() {
                &mut allowed
            } else {
                &mut stay
            }
            .push(at.clone());
        }
        stay.extend(judged.faults.iter().map(|fault| At {
            code: fault.code.to_owned(),
            line: comments[fault.comment].line,
            allow: true,
        }));
        let about = &case.about;
        assert_eq!(places(stay), places(case.stay), "{about}");
        assert_eq!(places(allowed), places(case.allowed), "{about}");
    }
}

#[test]
fn a_comment_is_its_codes_its_reason_and_its_place() {
    let of = |text: &str| {
        comments(text)
            .into_iter()
            .map(|c| (c.codes.join("|"), c.reason, c.column, c.end_column))
            .collect::<Vec<_>>()
    };
    let one = |codes: &str, reason: &str, column, end| {
        vec![(codes.to_owned(), reason.to_owned(), column, end)]
    };
    assert_eq!(
        of("é: 1 # opentide:allow a, b,c d -- why -- now  \n"),
        one("a|b|c|d", "why -- now", 6, 45)
    );
    assert_eq!(of("a: 1 #opentide:allow a\n"), one("a", "", 6, 23));
    assert_eq!(of("a: 1 # opentide:allow\n"), one("", "", 6, 22));
    assert_eq!(of("a: 1 # opentide:allow -- why\n"), one("", "why", 6, 29));
    assert_eq!(of("a: 1 # opentide:allow--why\n"), one("", "why", 6, 27));
    // After another comment, on the same line.
    assert_eq!(
        of("a: 1 # é # opentide:allow a -- why\n"),
        one("a", "why", 10, 35)
    );
    for other in [
        "# opentide:allowed a -- b",
        "# opentide:allow_a",
        "# allow a -- b",
        "# see opentide:allow a -- b",
    ] {
        assert_eq!(of(&format!("a: 1 {other}\n")), [], "{other}");
    }
}

#[test]
fn a_comment_knows_the_block_it_is_in() {
    let platforms: Vec<Option<String>> = comments(
        "name: a # opentide:allow a -- b\nconfigurations: # opentide:allow a -- b\n  # opentide:allow a -- b\n  splunk: # opentide:allow a -- b\n    query: a # opentide:allow a -- b\n  sentinel:\n    query: a # opentide:allow a -- b\nresponse: 1 # opentide:allow a -- b\n",
    )
    .into_iter()
    .map(|comment| comment.platform)
    .collect();
    let named = |name: &str| Some(name.to_owned());
    assert_eq!(
        platforms,
        [
            None,
            None,
            named("splunk"),
            named("splunk"),
            named("splunk"),
            named("sentinel"),
            None
        ]
    );
    // Blocks that are none, and a document that is no mapping.
    for text in [
        "configurations: 1 # opentide:allow a -- b\n",
        "- 1 # opentide:allow a -- b\n",
    ] {
        assert_eq!(comments(text)[0].platform, None, "{text}");
    }
}

fn faults(text: &str, findings: &[Found<'_>]) -> Vec<(&'static str, String, String)> {
    judge(&comments(text), findings, everything)
        .faults
        .into_iter()
        .map(|fault| (fault.code, fault.message, fault.help))
        .collect()
}

#[test]
fn a_fault_says_what_is_wrong_and_what_to_write() {
    let one = |comment: &str| {
        let mut all = faults(&format!("a: 1 # opentide:allow {comment}\n"), &[]);
        assert_eq!(all.len(), 1, "{all:?}");
        all.remove(0)
    };
    let (code, message, help) = one("query_copied, name_unused");
    assert_eq!(code, "allow_reason_missing");
    assert_eq!(
        message,
        "The allow comment gives no reason, so it allows nothing"
    );
    assert_eq!(
        help,
        "write # opentide:allow query_copied, name_unused -- <reason>"
    );
    let (code, message, help) = one("-- why");
    assert_eq!(code, "allow_reason_missing");
    assert_eq!(
        message,
        "The allow comment names no code, so it allows nothing"
    );
    assert_eq!(help, "write # opentide:allow <code> -- <reason>");
    let (code, message, help) = one("query_copied -- why");
    assert_eq!(code, "allow_unused");
    assert_eq!(
        message,
        "The allow comment on query_copied covers no finding of it"
    );
    assert_eq!(help, "delete query_copied from the comment");
    for (name, says, does) in [
        (
            "query_copid",
            "is no code of a lint",
            "did you mean query_copied?",
        ),
        (
            "zzzzzzzzzzzz",
            "is no code of a lint",
            "name the code as the finding shows it",
        ),
        (
            "performance",
            "names the group \"performance\"",
            "name each code it is about",
        ),
        (
            "kql_parse_error",
            "only opentide validate reports",
            "no comment allows it",
        ),
        (
            "filename_slug",
            "is retired: lint reports it as filename_mismatch",
            "name a code that lint reports",
        ),
    ] {
        let (code, message, help) = one(&format!("{name} -- why"));
        assert_eq!(code, "allow_code_unknown", "{name}");
        assert!(message.contains(says), "{message}");
        assert!(help.contains(does), "{help}");
    }
}

#[test]
fn each_code_of_a_comment_counts_on_its_own() {
    let text = "a: 1 # opentide:allow query_copied, nope, name_unused -- why\n";
    let judged = judge(&comments(text), &[found("name_unused", 1)], everything);
    assert_eq!(judged.allowed, [Some(0)]);
    let codes: Vec<&str> = judged.faults.iter().map(|fault| fault.code).collect();
    assert_eq!(codes, ["allow_unused", "allow_code_unknown"]);
}

#[test]
fn a_finding_that_no_comment_may_allow_still_uses_it() {
    let text = "a: 1 # opentide:allow query_copied -- why\n";
    let kept = Found {
        allow: false,
        ..found("query_copied", 1)
    };
    let judged = judge(&comments(text), &[kept], everything);
    assert_eq!((judged.allowed, judged.faults), (vec![None], vec![]));
}

#[test]
fn a_finding_before_or_after_the_lines_does_not_use_a_comment() {
    let text = "a: 1\nb: 2 # opentide:allow query_copied -- why\nc: 3\n";
    for (line, unused) in [(1, 1), (2, 0), (3, 1)] {
        let judged = judge(&comments(text), &[found("query_copied", line)], everything);
        assert_eq!(judged.faults.len(), unused, "{line}");
        assert_eq!(judged.allowed[0].is_none(), unused == 1, "{line}");
    }
}

#[test]
fn a_finding_of_no_lint_or_without_a_line_is_never_allowed() {
    let first = CATALOGUE.lints.keys().next().unwrap();
    let text = format!("a: 1 # opentide:allow {first} -- why\n");
    let nowhere = Found {
        line: None,
        ..found(first, 1)
    };
    let judged = judge(
        &comments(&text),
        &[nowhere, found("kql_parse_error", 1)],
        everything,
    );
    assert_eq!(judged.allowed, [None, None]);
    assert_eq!(judged.faults[0].code, "allow_unused");
}

#[test]
fn a_replaced_code_is_unused_only_where_neither_was_found() {
    let text = "a: 1 # opentide:allow microsoft_defender_no_entities -- why\n";
    let only = |ran: &'static str| {
        let judged: Judged = judge(&comments(text), &[], move |code, _| code == ran);
        judged.faults.len()
    };
    assert_eq!(only("entities_missing"), 1);
    assert_eq!(only("microsoft_defender_no_entities"), 1);
    assert_eq!(only("name_unused"), 0);
}

#[test]
fn split_gives_the_first_comment_that_covers_a_finding() {
    let finding = |code, line, allow| Finding { code, line, allow };
    let comment = |code, first, last, reason_len| Comment {
        code,
        first,
        last,
        reason_len,
    };
    let comments = [
        comment(1, 2, 4, 0),
        comment(2, 2, 4, 3),
        comment(1, 2, 4, 3),
        comment(1, 1, 9, 3),
    ];
    let findings = [
        finding(1, 1, true),
        finding(1, 2, true),
        finding(1, 4, true),
        finding(1, 5, true),
        finding(1, 10, true),
        finding(1, 3, false),
        finding(2, 3, true),
        finding(3, 3, true),
    ];
    assert_eq!(
        split(&findings, &comments),
        [
            Some(3),
            Some(2),
            Some(2),
            Some(3),
            None,
            None,
            Some(1),
            None
        ]
    );
    assert_eq!(split(&findings[..1], &[]), [None]);
}

/// `text` after the insertion for `code` on `line`, and the lines it covers.
fn inserted(text: &str, line: usize, code: &str) -> Option<String> {
    let edit = insertion(&load(text).unwrap(), line, code)?;
    let mut lines: Vec<String> = text.split('\n').map(str::to_owned).collect();
    let own: Vec<char> = lines[edit.line - 1].chars().collect();
    let (before, after) = own.split_at(edit.column - 1);
    lines[edit.line - 1] = before
        .iter()
        .chain(&edit.text.chars().collect::<Vec<_>>())
        .chain(after)
        .collect();
    Some(lines.join("\n"))
}

#[test]
fn an_insertion_ends_the_line_or_joins_the_comment_that_is_there() {
    for (text, line, wanted) in [
        (
            "é: 1  \nb: 2\n",
            1,
            "é: 1  # opentide:allow name_unused --   \nb: 2\n",
        ),
        (
            "q: | # why\n  one\n  two\n",
            3,
            "q: | # why  # opentide:allow name_unused -- \n  one\n  two\n",
        ),
        (
            "a: 1 # opentide:allow query_copied -- why\n",
            1,
            "a: 1 # opentide:allow query_copied, name_unused -- why\n",
        ),
        (
            "a: 1 # opentide:allow -- why\n",
            1,
            "a: 1 # opentide:allow name_unused -- why\n",
        ),
        (
            "a: 1 # opentide:allow\n",
            1,
            "a: 1 # opentide:allow name_unused\n",
        ),
        // One on another line is left alone.
        (
            "a: 1 # opentide:allow query_copied -- why\nb: 2\n",
            2,
            "a: 1 # opentide:allow query_copied -- why\nb: 2  # opentide:allow name_unused -- \n",
        ),
        // A comment above the line does not stop one on it.
        (
            "# opentide:allow query_copied -- why\na: 1\n",
            2,
            "# opentide:allow query_copied -- why\na: 1  # opentide:allow name_unused -- \n",
        ),
    ] {
        assert_eq!(
            inserted(text, line, "name_unused").as_deref(),
            Some(wanted),
            "{text}"
        );
    }
    // Named already, inside a quoted text, and past the end.
    assert_eq!(
        inserted("a: 1 # opentide:allow name_unused\n", 1, "name_unused"),
        None
    );
    assert_eq!(
        inserted(
            "# opentide:allow name_unused -- why\na: 1\n",
            2,
            "name_unused"
        ),
        None
    );
    assert_eq!(inserted("a: 'x\n  y'\n", 1, "name_unused"), None);
    assert_eq!(inserted("a: 1\n", 9, "name_unused"), None);
}
