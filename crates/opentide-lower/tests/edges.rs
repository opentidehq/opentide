//! Small decisions of the shared lowering code, each at the case that turns it:
//! what a box lists, which pattern becomes one, what a profile says of itself,
//! and where a refused query is said to be wrong.
#![expect(clippy::unwrap_used, reason = "a test")]

use std::sync::LazyLock;
use std::time::Duration;

use opentide_core::ByteSpan;
use opentide_exabeam::Profile as Surface;
use opentide_lower::alert::{Alert, Schedule, Setting, Unit, When};
use opentide_lower::exabeam;
use opentide_lower::form::{Plan, Why};
use opentide_lower::language::{self, Given};
use opentide_lower::profile::{Lowers, Profile, unnamed_open};
use opentide_lower::session::{LeftOut, Lowered, Refused, Session};
use opentide_lower::words::{Depends, OnFailure, Repeats};
use opentide_mir::read_text;

static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[r#"
profile = "toy/1"
language = "toy"

[[open]]
name = "limit"
reason = "Nobody says."

[[open]]
name = "past"
reason = "Nobody says either."
"#])
    .unwrap()
});

fn at(from: usize, to: usize) -> ByteSpan {
    ByteSpan::new(from, to)
}

fn source() -> Plan {
    Plan::source(&["T".to_owned()])
}

/// The module of a draft that is one node over the events.
fn sealed(node: &str) -> Lowered {
    let draft = read_text(node).unwrap_or_else(|at| panic!("{at}: {node}"));
    Session::new(&PROFILE, "q")
        .finish_boxing(Plan::from_json(draft))
        .unwrap()
}

fn matching(pattern: &str, dialect: &str, case: &str) -> Lowered {
    sealed(&format!(
        r#"{{"node":"filter","input":{{"node":"source","name":"T"}},"where":{{"test":{{"field":"a"}},"op":"regex","values":[{{"const":"{pattern}"}}],"case":{case},"dialect":"{dialect}","span":"part","missing":false}}}}"#
    ))
}

fn computed(term: &str) -> Lowered {
    sealed(&format!(
        r#"{{"node":"map","input":{{"node":"source","name":"T"}},"set":[["x",{term}]]}}"#
    ))
}

/// A class of letters is read with exact case only, so under another letter
/// case it is a box, whether the case is set or one of those left open.
#[test]
fn a_pattern_is_read_under_each_letter_case_it_may_have() {
    let class = r"\\p{L}";
    assert!(
        matching(class, "java", r#""exact""#).unread.is_empty(),
        "exact"
    );
    for case in [
        r#""ascii""#,
        r#""simple""#,
        r#"{"open":["exact","ascii"],"id":"toy:case","reason":"y"}"#,
        r#"{"open":["exact","simple"],"id":"toy:case","reason":"y"}"#,
    ] {
        let lowered = matching(class, "java", case);
        assert_eq!(lowered.gave_up, None, "{case}");
        assert_eq!(lowered.unread, [r"\p{L}"], "{case}");
    }
}

#[test]
fn a_pattern_of_the_rust_dialect_that_is_not_read_is_a_box() {
    assert!(matching("a", "rust", r#""exact""#).unread.is_empty());
    let lowered = matching("(?=a)", "rust", r#""exact""#);
    assert_eq!(lowered.gave_up, None);
    assert_eq!(lowered.unread, ["(?=a)"]);
}

/// A dialect on a call that takes none is a broken draft. It is not taken for a
/// replace, whose box would hide it.
#[test]
fn only_a_replace_is_boxed_as_one() {
    let lowered = computed(
        r#"{"call":"lower","args":[{"field":"a"},{"const":"\\p{Greek}"}],"case":"ascii","dialect":"java"}"#,
    );
    assert_eq!(
        lowered.gave_up.as_deref(),
        Some("this key has no place here")
    );
    assert!(lowered.unread.is_empty());
}

/// The candidates of an open option are made constants. A list it shows as an
/// example is not one of them.
#[test]
fn an_open_option_in_a_box_keeps_its_example() {
    let lowered = computed(
        r#"{"call":"capture","args":[{"field":"a"}],"pattern":"\\p{L}","dialect":"java","case":"simple","flags":{"open":["s","m"],"id":"toy:flags","reason":"y","example":["s"]}}"#,
    );
    assert_eq!(lowered.gave_up, None);
    let written = lowered.module.write();
    assert!(
        written.contains(
            r#"["flags",{"open":[{"const":"s"},{"const":"m"}],"id":"toy:flags","reason":"y","example":["s"]}]"#
        ),
        "{written}"
    );
}

#[test]
fn a_stage_that_the_module_lacks_gives_the_query_as_a_box() {
    let mut session = Session::new(&PROFILE, "T | a");
    session.stage(at(4, 5));
    let done = session.finish(source()).unwrap();
    assert_eq!(done.gave_up.as_deref(), Some("the draft has no `a`"));
}

#[test]
fn how_deep_in_expansions_is_how_many_were_entered() {
    let mut session = Session::new(&PROFILE, "f(g())");
    assert_eq!(session.expansions(), 0);
    session.enter("f", at(0, 6), "query");
    session.enter("g", at(2, 5), "query");
    assert_eq!(session.expansions(), 2);
    session.leave();
    assert_eq!(session.expansions(), 1);
}

/// A union's inputs are a list, and each of them counts as a level.
#[test]
fn unions_that_nest_too_deep_are_given_a_name() {
    let nested =
        |unions: usize| (0..unions).fold(source(), |below, _| Plan::union(vec![below, source()]));
    // Fifteen plans in each other stay as they are, sixteen are named.
    for (unions, named) in [(14, false), (15, true)] {
        let mut session = Session::new(&PROFILE, "q");
        let _ = session.eased(nested(unions));
        assert_eq!(session.has_plan("part::1"), named, "{unions}");
    }
}

#[test]
fn what_is_wrong_with_a_profile_is_what_it_prints() {
    let wrong = Profile::read(&[]).err().unwrap();
    assert_eq!(wrong.to_string(), "no text");
}

#[test]
fn a_profile_names_its_open_values() {
    let mut names: Vec<&str> = PROFILE.open_values().collect();
    names.sort_unstable();
    assert_eq!(names, ["limit", "past"]);
}

#[test]
fn a_box_row_names_the_word_that_no_box_has() {
    let unread = |signature: &str| {
        let text = format!(
            "profile = \"toy/1\"\nlanguage = \"toy\"\n\n[[row]]\nof = \"function\"\n\
             names = [\"f\"]\nbox = {{ {signature} }}\nstatus = \"open\"\nsource = \"a page\"\n"
        );
        let profile = Profile::read(&[&text]).unwrap();
        let Lowers::Box(of) = &profile.row("function", "f").unwrap().lowers else {
            panic!("no box: {signature}");
        };
        of.unread().map(str::to_owned)
    };
    let all = r#"why = "closed", reads = "args", same_answer = "run", on_failure = "drop""#;
    assert_eq!(unread(all), None);
    assert_eq!(unread(r#"why = "shut""#).as_deref(), Some("why"));
    for (key, signature) in [
        ("reads", r#"why = "closed", reads = "all""#),
        ("same_answer", r#"why = "closed", same_answer = "often""#),
        ("on_failure", r#"why = "closed", on_failure = "stop""#),
    ] {
        assert_eq!(unread(signature).as_deref(), Some(key), "{signature}");
    }
}

/// The open value may be anywhere in an expression: an element of a list, or a
/// member of an object.
#[test]
fn an_open_value_without_a_name_in_the_profile_is_found_at_any_depth() {
    let found = |of: &str| unnamed_open(&PROFILE, &read_text(of).unwrap());
    let nobody = r#"{"open":"any","id":"toy:nobody","reason":"y"}"#;
    for of in [
        format!("[1,{nobody}]"),
        format!(r#"{{"a":1,"b":{nobody}}}"#),
        format!(r#"{{"call":"f","args":[{{"field":"a"}},{nobody}]}}"#),
    ] {
        assert_eq!(found(&of).as_deref(), Some("toy:nobody"), "{of}");
    }
    let known = r#"{"a":[{"open":"any","id":"toy:limit","reason":"y"}]}"#;
    assert_eq!(found(known), None);
}

fn kql(query: &str) -> Lowered {
    language::lower("kql", query, &Given::default()).unwrap()
}

/// A `let` is read by its whole name: `a` is not read where `abc` is.
#[test]
fn a_box_lists_a_let_that_it_names_as_a_word() {
    let lowered = kql("let a = 5; T | evaluate foo(abc)");
    let written = lowered.module.write();
    assert!(written.contains("evaluate foo(abc)"), "{written}");
    assert!(!written.contains("let a = 5;"), "{written}");
    assert_eq!(
        lowered.left_out,
        [LeftOut {
            at: at(0, 10),
            because: "nothing uses this `let`",
        }]
    );
    // By a name that is a word, and by one that is more than a word.
    for (query, definition) in [
        ("let a = 5; T | evaluate foo(a)", "let a = 5;"),
        (
            "let ['a b'] = 5; T | evaluate foo(['a b'])",
            "let ['a b'] = 5;",
        ),
    ] {
        let lowered = kql(query);
        let written = lowered.module.write();
        assert!(written.contains(definition), "{written}");
        assert!(lowered.left_out.is_empty(), "{query}");
    }
}

/// A query that starts with `/` is refused at that character, wherever the
/// blanks before it end.
#[test]
fn an_exabeam_query_that_starts_with_a_slash_is_refused_at_it() {
    let refused = exabeam::lower("   /abc", Surface::Search).err().unwrap();
    assert_eq!(
        refused,
        Refused::Syntax(Some(at(3, 4)), "a query cannot start with `/`".to_owned())
    );
}

#[test]
fn an_exabeam_query_that_does_not_parse_says_the_first_error() {
    let refused = exabeam::lower(r#"user:"a" AND"#, Surface::Search)
        .err()
        .unwrap();
    assert_eq!(
        refused,
        Refused::Syntax(Some(at(12, 12)), "expected a term".to_owned())
    );
}

#[test]
fn an_exabeam_stage_that_is_not_lowered_is_a_box_with_its_text() {
    let lowered = exabeam::lower(r#"user:"a" | SELECT DISTINCT *"#, Surface::Search).unwrap();
    assert_eq!(lowered.gave_up, None);
    let written = lowered.module.write();
    assert!(
        written.contains(r#"{"const":"SELECT DISTINCT *"}"#),
        "{written}"
    );
}

#[test]
fn a_box_row_gives_its_box_what_it_says() {
    let boxed = |signature: &str| {
        let text = format!(
            "profile = \"toy/1\"\nlanguage = \"toy\"\n\n[[row]]\nof = \"function\"\n\
             names = [\"f\"]\nbox = {{ {signature} }}\nstatus = \"open\"\nsource = \"a page\"\n"
        );
        let profile = Profile::read(&[&text]).unwrap();
        let Lowers::Box(of) = &profile.row("function", "f").unwrap().lowers else {
            panic!("no box: {signature}");
        };
        let of = of.of("f", Vec::new());
        (of.why, of.reads, of.same_answer, of.on_failure)
    };
    let (why, reads, same, fails) =
        boxed(r#"why = "dynamic", reads = "group", same_answer = "run", on_failure = "drop""#);
    assert_eq!(why, Why::Dynamic);
    assert!(matches!(reads, Some(Depends::Group)));
    assert!(matches!(same, Some(Repeats::Run)));
    assert!(matches!(fails, Some(OnFailure::Drop)));
    let (why, reads, same, fails) =
        boxed(r#"why = "closed", reads = "table", on_failure = "fail""#);
    assert_eq!(why, Why::Closed);
    assert!(matches!(reads, Some(Depends::Table)));
    assert!(same.is_none());
    assert!(matches!(fails, Some(OnFailure::Fail)));
}

#[test]
fn an_alert_level_of_the_session_is_written_into_its_module() {
    let written = |alert: Option<Alert>| {
        let mut session = Session::new(&PROFILE, "q");
        if let Some(alert) = alert {
            session.alert(alert);
        }
        session.finish(source()).unwrap().module.write()
    };
    let every = When::Every(Setting::rule(Duration::from_secs(300)));
    let alert = Alert {
        schedule: Schedule::new(every, Some(Setting::rule(Duration::from_secs(600)))),
        active: Vec::new(),
        unit: Unit::Row,
        trigger: None,
        cap: None,
        dedup: None,
        consumes: None,
        suppression: None,
        guardrails: Vec::new(),
        payload: Vec::new(),
    };
    assert!(!written(None).contains(r#""alert":{"#));
    let module = written(Some(alert));
    assert!(module.contains(r#""alert":{"#), "{module}");
}

/// A filter in a statement matches words, so the module says how text is cut.
#[test]
fn an_exabeam_search_with_a_pipe_declares_how_its_filter_cuts_text() {
    let lowered = exabeam::lower(r#"user:WLD("a*") | SELECT DISTINCT *"#, Surface::Search).unwrap();
    assert_eq!(lowered.gave_up, None);
    let written = lowered.module.write();
    assert!(written.contains(r#""tokenizers":"#), "{written}");
    assert!(written.contains("exabeam_joined"), "{written}");
}
