//! The drift policy (`.opentide/configurations/drift.toml`, `drift.policy::1.0`):
//! the loader, the validation (`drift_policy_invalid`) and the matcher, held
//! against the specifications' fixtures (`tests/fixtures/drift/policy/`) and
//! every bullet of `specs/drift.md`, *The drift policy*.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_connectors::drift::path::{self, Segment};
use opentide_connectors::drift::policy::{
    CODE, DEFAULT_INFLIGHT_MAX_AGE, Direction, FILE, Invalid, KINDS, Policy, RULE,
};
use opentide_connectors::sysdig::kinds::{FALCO_DEFINITION, POLICY_MEMBERSHIP, POLICY_NAME};
use opentide_workspace::fs::MemoryFs;
use proptest::prelude::*;

const TENANT: Option<Direction> = Some(Direction::Tenant);
const REPOSITORY: Option<Direction> = Some(Direction::Repository);

fn fixtures(folder: &str) -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift/policy")
        .join(folder);
    let mut files: Vec<(String, String)> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            (
                path.file_name().unwrap().to_string_lossy().into_owned(),
                std::fs::read_to_string(&path).unwrap(),
            )
        })
        .collect();
    files.sort();
    files
}

fn policy(text: &str) -> Policy {
    Policy::parse(text, &[]).unwrap_or_else(|error| panic!("{text}\n=> {error}"))
}

fn invalid(text: &str) -> Invalid {
    match Policy::parse(text, &[]) {
        Ok(policy) => panic!("{text}\n=> accepted as {policy:?}"),
        Err(error) => error,
    }
}

/// The text of the one fault `text` has: every test of a fault checks its
/// message, so that it fails for the cause it names.
fn fault(text: &str) -> String {
    let error = invalid(text);
    assert_eq!(error.code(), CODE);
    assert_eq!(error.issues.len(), 1, "{error:?}");
    error.issues[0].message.clone()
}

fn path_of(text: &str) -> Vec<Segment> {
    path::split(text).unwrap()
}

// ---- the specifications' fixtures ----

#[test]
fn every_valid_fixture_loads() {
    let files = fixtures("valid");
    assert!(files.len() >= 4, "the valid fixtures are not here");
    for (name, text) in files {
        if let Err(error) = Policy::parse(&text, &[]) {
            panic!("valid/{name} must load: {error}");
        }
    }
}

#[test]
fn every_invalid_fixture_raises_the_code_on_its_first_line() {
    let files = fixtures("invalid");
    assert!(files.len() >= 9, "the invalid fixtures are not here");
    for (name, text) in files {
        let first = text.lines().next().unwrap();
        let expected = first
            .strip_prefix("# expect: ")
            .unwrap_or_else(|| panic!("invalid/{name} names no code on its first line"));
        assert_eq!(expected, CODE, "invalid/{name}");
        let error = invalid(&text);
        assert_eq!(error.code(), expected, "invalid/{name}");
        assert!(!error.issues.is_empty(), "invalid/{name}");
    }
}

#[test]
fn the_rfc_example_resolves_as_the_rfc_says() {
    let text = fixtures("valid")
        .into_iter()
        .find(|(name, _)| name == "rfc-example.toml")
        .unwrap()
        .1;
    let policy = policy(&text);
    let search = path_of("search");
    // The repository wins for every rule …
    assert_eq!(
        policy.direction(RULE, "sentinel", "prod", Some(&path_of("properties.query"))),
        TENANT
    );
    assert_eq!(
        policy.direction(RULE, "splunk", "other", Some(&search)),
        TENANT
    );
    assert_eq!(policy.direction(RULE, "sentinel", "prod", None), TENANT);
    // … except a Splunk search tuned by hand in production.
    assert_eq!(
        policy.direction(RULE, "splunk", "splunk-prod", Some(&search)),
        REPOSITORY
    );
    assert_eq!(
        policy.direction(RULE, "splunk", "splunk-prod", Some(&path_of("description"))),
        TENANT
    );
    assert_eq!(
        policy.direction(RULE, "splunk", "splunk-prod", None),
        TENANT
    );
    assert_eq!(
        policy.direction(FALCO_DEFINITION, "sysdig", "t", Some(&path_of("condition"))),
        REPOSITORY
    );
    assert_eq!(
        policy.direction(POLICY_NAME, "sysdig", "t", None),
        REPOSITORY
    );
    // No rule and a `default` of report.
    assert_eq!(
        policy.direction(POLICY_MEMBERSHIP, "sysdig", "t", None),
        None
    );
    assert_eq!(policy.inflight_max_age(), 14);
}

#[test]
fn the_specificity_fixture_lets_the_most_specific_rule_win() {
    let text = fixtures("valid")
        .into_iter()
        .find(|(name, _)| name == "specificity.toml")
        .unwrap()
        .1;
    let policy = policy(&text);
    assert_eq!(policy.inflight_max_age(), 7);
    assert_eq!(policy.direction(RULE, "splunk", "x", None), TENANT);
    assert_eq!(policy.direction(RULE, "sentinel", "x", None), REPOSITORY);
    // `report` at tenant level is a rule like any other: it wins, and is no
    // direction.
    assert_eq!(policy.direction(RULE, "sentinel", "prod", None), None);
}

// ---- no file, defaults ----

#[test]
fn a_missing_file_is_default_report_with_no_rules() {
    let fs = MemoryFs::default();
    let policy = Policy::load_workspace(&fs, Path::new("/ws"), &[]).unwrap();
    assert_eq!(policy, Policy::default());
    assert_eq!(policy.inflight_max_age(), 14);
    assert_eq!(policy.inflight_max_age(), DEFAULT_INFLIGHT_MAX_AGE);
    for kind in KINDS {
        assert_eq!(policy.direction(kind, "splunk", "t", None), None);
        assert_eq!(
            policy.direction(kind, "splunk", "t", Some(&path_of("a"))),
            None
        );
    }
}

#[test]
fn an_empty_file_is_the_default_policy() {
    assert_eq!(policy(""), Policy::default());
    assert_eq!(policy("# only a comment\n"), Policy::default());
}

#[test]
fn load_reads_the_file_of_the_workspace() {
    let fs = MemoryFs::default();
    fs.write(
        format!("/ws/{FILE}"),
        "default = \"tenant\"\ninflight_max_age = 3\n",
    );
    let policy = Policy::load_workspace(&fs, Path::new("/ws"), &[]).unwrap();
    assert_eq!(policy.direction(RULE, "splunk", "t", None), TENANT);
    assert_eq!(policy.inflight_max_age(), 3);
    // Another workspace's file is not this one's.
    assert_eq!(
        Policy::load_workspace(&fs, Path::new("/other"), &[]).unwrap(),
        Policy::default()
    );
}

#[test]
fn the_file_is_where_the_configuration_files_are() {
    assert_eq!(FILE, ".opentide/configurations/drift.toml");
}

#[test]
fn a_file_that_is_not_utf8_is_unreadable() {
    let fs = MemoryFs::default();
    fs.write(format!("/ws/{FILE}"), vec![0xff, 0xfe, b'x']);
    let error = Policy::load_workspace(&fs, Path::new("/ws"), &[]).unwrap_err();
    assert_eq!(error.code(), CODE);
    assert!(error.to_string().contains("cannot be read"), "{error}");
    assert!(error.to_string().contains("UTF-8"), "{error}");
}

#[test]
fn a_file_that_cannot_be_read_is_invalid() {
    // A directory where the file belongs: not "not found", and not a policy.
    let fs = MemoryFs::default();
    fs.create_dir(format!("/ws/{FILE}"));
    let error = Policy::load_workspace(&fs, Path::new("/ws"), &[]).unwrap_err();
    assert_eq!(error.code(), CODE);
    assert!(error.to_string().contains("cannot be read"), "{error}");
}

#[test]
fn toml_that_does_not_parse_names_the_position() {
    let error = invalid("default = \n");
    assert_eq!(error.code(), CODE);
    let issue = &error.issues[0];
    assert!(issue.message.contains("not valid TOML"), "{issue:?}");
    assert!(issue.span.is_some(), "{issue:?}");
}

// ---- top-level keys ----

#[test]
fn default_takes_the_three_words() {
    assert_eq!(
        policy("default = \"tenant\"").direction(RULE, "splunk", "t", None),
        TENANT
    );
    assert_eq!(
        policy("default = \"repository\"").direction(RULE, "splunk", "t", None),
        REPOSITORY
    );
    assert_eq!(
        policy("default = \"report\"").direction(RULE, "splunk", "t", None),
        None
    );
}

#[test]
fn a_bad_default_is_invalid() {
    assert_eq!(
        fault("default = \"both\""),
        "default must be report, tenant or repository, not \"both\""
    );
    assert_eq!(
        fault("default = true"),
        "default must be report, tenant or repository, not boolean"
    );
    assert_eq!(
        fault("default = \"Tenant\""),
        "default must be report, tenant or repository, not \"Tenant\""
    );
}

#[test]
fn an_unknown_top_level_key_is_invalid() {
    assert_eq!(
        fault("mode = \"strict\""),
        "unknown key `mode`: expected `default`, `inflight_max_age` or `policy`"
    );
    // A misspelt table is an unknown key too.
    assert!(fault("[policies]\nkind = \"rule\"").contains("unknown key `policies`"));
}

#[test]
fn inflight_max_age_is_a_whole_number_of_days_of_at_least_one() {
    assert_eq!(policy("inflight_max_age = 1").inflight_max_age(), 1);
    assert_eq!(policy("inflight_max_age = 2").inflight_max_age(), 2);
    assert_eq!(policy("inflight_max_age = 365").inflight_max_age(), 365);
    assert_eq!(
        policy("inflight_max_age = 9223372036854775807").inflight_max_age(),
        9_223_372_036_854_775_807
    );
    assert_eq!(
        fault("inflight_max_age = 0"),
        "`inflight_max_age` must be at least 1 day, not 0"
    );
    assert_eq!(
        fault("inflight_max_age = -3"),
        "`inflight_max_age` must be at least 1 day, not -3"
    );
    assert_eq!(
        fault("inflight_max_age = 7.5"),
        "`inflight_max_age` must be a whole number of days, not float"
    );
    assert_eq!(
        fault("inflight_max_age = \"14\""),
        "`inflight_max_age` must be a whole number of days, not string"
    );
}

#[test]
fn policy_is_an_array_of_tables() {
    assert_eq!(
        fault("policy = \"rule\""),
        "`policy` must be an array of tables (`[[policy]]`), not string"
    );
    assert_eq!(
        fault("[policy]\nkind = \"rule\"\ndirection = \"tenant\""),
        "`policy` must be an array of tables (`[[policy]]`), not table"
    );
    assert_eq!(
        fault("policy = [1]"),
        "policy 1 must be a table, not integer"
    );
}

// ---- the rules ----

#[test]
fn a_rule_needs_a_kind_and_a_direction() {
    assert_eq!(
        fault("[[policy]]\ndirection = \"tenant\""),
        "policy 1: `kind` is required"
    );
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\""),
        "policy 1: `direction` is required"
    );
    assert_eq!(invalid("[[policy]]").issues.len(), 2);
}

#[test]
fn a_rule_names_a_registered_kind() {
    for kind in KINDS {
        policy(&format!(
            "[[policy]]\nkind = \"{kind}\"\ndirection = \"report\""
        ));
    }
    assert_eq!(
        fault("[[policy]]\nkind = \"sentinel_rule\"\ndirection = \"tenant\""),
        "policy 1: unknown kind `sentinel_rule`: expected `rule`, \
         `sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name` or \
         `splunk_search_macro`"
    );
    assert_eq!(
        fault("[[policy]]\nkind = 4\ndirection = \"tenant\""),
        "policy 1: `kind` must be a string, not integer"
    );
    assert_eq!(
        fault("[[policy]]\nkind = \"\"\ndirection = \"tenant\""),
        "policy 1: `kind` must not be empty"
    );
}

#[test]
fn the_kinds_are_those_the_command_compares() {
    assert_eq!(
        KINDS,
        [
            "rule",
            "sysdig_falco_definition",
            "sysdig_policy_membership",
            "sysdig_policy_name",
            "splunk_search_macro"
        ]
    );
}

#[test]
fn a_rule_direction_takes_the_three_words() {
    let of = |word: &str| {
        policy(&format!(
            "[[policy]]\nkind = \"rule\"\ndirection = \"{word}\"\n"
        ))
        .direction(RULE, "splunk", "t", None)
    };
    assert_eq!(of("tenant"), TENANT);
    assert_eq!(of("repository"), REPOSITORY);
    assert_eq!(of("report"), None);
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\ndirection = \"both\""),
        "policy 1: `direction` must be report, tenant or repository, not \"both\""
    );
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\ndirection = 1"),
        "policy 1: `direction` must be report, tenant or repository, not integer"
    );
}

#[test]
fn an_unknown_key_of_a_rule_is_invalid() {
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\ndirection = \"tenant\"\nstatus = \"x\""),
        "policy 1: unknown key `status`: expected `kind`, `platform`, `tenant`, `fields` or \
         `direction`"
    );
}

#[test]
fn platform_and_tenant_are_names() {
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\nplatform = 3\ndirection = \"tenant\""),
        "policy 1: `platform` must be a string, not integer"
    );
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\ntenant = \"\"\ndirection = \"tenant\""),
        "policy 1: `tenant` must not be empty"
    );
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\ntenant = [\"a\"]\ndirection = \"tenant\""),
        "policy 1: `tenant` must be a string, not array"
    );
}

#[test]
fn fields_are_path_patterns() {
    policy(
        "[[policy]]\nkind = \"rule\"\nfields = [\"a\", \"queries[].query\", \"x.*\", \"a\\\\.b\", \
         \"\\\\e\"]\ndirection = \"tenant\"",
    );
    // TOML literal strings, so that the backslashes are the pattern's own.
    for bad in ["queries[", "a..b", "\\", "a.\\ex", "a[x]"] {
        let message = fault(&format!(
            "[[policy]]\nkind = \"rule\"\nfields = ['{bad}']\ndirection = \"tenant\""
        ));
        assert_eq!(
            message,
            format!("policy 1: `fields` holds \"{bad}\", which is not a path pattern")
        );
    }
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\nfields = \"a\"\ndirection = \"tenant\""),
        "policy 1: `fields` must be an array of path patterns, not string"
    );
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\nfields = [1]\ndirection = \"tenant\""),
        "policy 1: `fields` holds integer, not a path pattern"
    );
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\nfields = []\ndirection = \"tenant\""),
        "policy 1: `fields` must name at least one path pattern"
    );
}

#[test]
fn every_fault_of_the_file_is_reported() {
    let error = invalid(
        "default = \"x\"\nmode = 1\n[[policy]]\nkind = \"nope\"\ndirection = \"y\"\n\
         [[policy]]\nplatform = \"splunk\"\n",
    );
    assert_eq!(error.issues.len(), 6, "{error:?}");
    let shown = error.to_string();
    assert!(shown.contains("; "), "{shown}");
    assert!(shown.starts_with("default must be"), "{shown}");
    // In the order of the file.
    let starts: Vec<usize> = error
        .issues
        .iter()
        .map(|issue| issue.span.clone().unwrap().start)
        .collect();
    assert!(
        starts.windows(2).all(|pair| pair[0] <= pair[1]),
        "{starts:?}"
    );
}

// ---- kinds that support one direction ----

#[test]
fn a_policy_name_is_never_resolved_toward_the_tenant() {
    assert_eq!(
        fault("[[policy]]\nkind = \"sysdig_policy_name\"\ndirection = \"tenant\""),
        "policy 1: kind `sysdig_policy_name` supports only the direction `repository`, not \
         `tenant`"
    );
    // Narrowed or not, and the other kinds take both.
    fault(
        "[[policy]]\nkind = \"sysdig_policy_name\"\nplatform = \"sysdig\"\n\
         tenant = \"t\"\nfields = [\"name\"]\ndirection = \"tenant\"",
    );
    for kind in [RULE, FALCO_DEFINITION, POLICY_MEMBERSHIP] {
        for word in ["tenant", "repository", "report"] {
            policy(&format!(
                "[[policy]]\nkind = \"{kind}\"\ndirection = \"{word}\""
            ));
        }
    }
    for word in ["repository", "report"] {
        policy(&format!(
            "[[policy]]\nkind = \"sysdig_policy_name\"\ndirection = \"{word}\""
        ));
    }
}

#[test]
fn a_default_a_kind_does_not_support_leaves_its_findings_without_direction() {
    let policy = policy("default = \"tenant\"");
    assert_eq!(policy.direction(POLICY_NAME, "sysdig", "t", None), None);
    assert_eq!(
        policy.direction(POLICY_NAME, "sysdig", "t", Some(&path_of("name"))),
        None
    );
    assert_eq!(policy.direction(RULE, "sysdig", "t", None), TENANT);
    assert_eq!(
        policy.direction(POLICY_MEMBERSHIP, "sysdig", "t", None),
        TENANT
    );
    assert_eq!(
        policy.direction(FALCO_DEFINITION, "sysdig", "t", None),
        TENANT
    );
    let policy = self::policy("default = \"repository\"");
    assert_eq!(
        policy.direction(POLICY_NAME, "sysdig", "t", None),
        REPOSITORY
    );
}

#[test]
fn directions_support_what_the_kinds_register() {
    assert!(Direction::Tenant.supported_by(RULE));
    assert!(Direction::Tenant.supported_by(FALCO_DEFINITION));
    assert!(Direction::Tenant.supported_by(POLICY_MEMBERSHIP));
    assert!(!Direction::Tenant.supported_by(POLICY_NAME));
    for kind in KINDS {
        assert!(Direction::Repository.supported_by(kind));
    }
    assert_eq!(Direction::Tenant.as_str(), "tenant");
    assert_eq!(Direction::Repository.as_str(), "repository");
}

// ---- matching ----

fn rules(body: &[&str]) -> Policy {
    let mut text = String::from("default = \"report\"\n");
    for rule in body {
        text.push_str("[[policy]]\n");
        text.push_str(rule);
        text.push('\n');
    }
    policy(&text)
}

#[test]
fn the_most_specific_rule_wins_fields_tenant_platform_kind_default() {
    let policy = policy(
        "default = \"report\"\n\
         [[policy]]\nkind = \"rule\"\ndirection = \"tenant\"\n\
         [[policy]]\nkind = \"rule\"\nplatform = \"splunk\"\ndirection = \"repository\"\n\
         [[policy]]\nkind = \"rule\"\ntenant = \"prod\"\ndirection = \"tenant\"\n\
         [[policy]]\nkind = \"rule\"\nfields = [\"search\"]\ndirection = \"repository\"\n",
    );
    let search = path_of("search");
    let other = path_of("other");
    // fields > tenant > platform > kind.
    assert_eq!(
        policy.direction(RULE, "splunk", "prod", Some(&search)),
        REPOSITORY
    );
    assert_eq!(
        policy.direction(RULE, "splunk", "prod", Some(&other)),
        TENANT
    );
    assert_eq!(
        policy.direction(RULE, "splunk", "dev", Some(&other)),
        REPOSITORY
    );
    assert_eq!(
        policy.direction(RULE, "sentinel", "dev", Some(&other)),
        TENANT
    );
    assert_eq!(policy.direction(RULE, "sentinel", "dev", None), TENANT);
    // Another kind has no rule: the default.
    assert_eq!(
        policy.direction(FALCO_DEFINITION, "splunk", "prod", Some(&search)),
        None
    );
}

#[test]
fn a_rule_is_as_specific_as_the_highest_key_it_sets() {
    // platform + tenant is tenant-level; tenant + fields is fields-level.
    let policy = rules(&[
        "kind = \"rule\"\nplatform = \"splunk\"\ndirection = \"repository\"",
        "kind = \"rule\"\ntenant = \"prod\"\nplatform = \"sentinel\"\ndirection = \"tenant\"",
        "kind = \"rule\"\ntenant = \"prod\"\nfields = [\"x\"]\ndirection = \"repository\"",
    ]);
    let x = path_of("x");
    assert_eq!(
        policy.direction(RULE, "sentinel", "prod", Some(&x)),
        REPOSITORY
    );
    assert_eq!(policy.direction(RULE, "sentinel", "prod", None), TENANT);
    assert_eq!(policy.direction(RULE, "sentinel", "dev", None), None);
    assert_eq!(policy.direction(RULE, "splunk", "dev", None), REPOSITORY);
    assert_eq!(
        policy.direction(RULE, "splunk", "prod", Some(&x)),
        REPOSITORY
    );
    // A platform rule loses to a tenant rule that names the tenant only.
    let policy = rules(&[
        "kind = \"rule\"\nplatform = \"splunk\"\ndirection = \"repository\"",
        "kind = \"rule\"\ntenant = \"prod\"\ndirection = \"tenant\"",
    ]);
    assert_eq!(policy.direction(RULE, "splunk", "prod", None), TENANT);
    assert_eq!(policy.direction(RULE, "splunk", "dev", None), REPOSITORY);
}

#[test]
fn a_rule_matches_only_its_kind_platform_and_tenant() {
    let policy = rules(&[
        "kind = \"rule\"\nplatform = \"splunk\"\ntenant = \"prod\"\ndirection = \"tenant\"",
    ]);
    assert_eq!(policy.direction(RULE, "splunk", "prod", None), TENANT);
    assert_eq!(policy.direction(RULE, "splunk", "dev", None), None);
    assert_eq!(policy.direction(RULE, "sentinel", "prod", None), None);
    assert_eq!(
        policy.direction(FALCO_DEFINITION, "splunk", "prod", None),
        None
    );
    assert_eq!(policy.direction("", "splunk", "prod", None), None);
}

#[test]
fn a_rule_of_report_shadows_the_rules_less_specific_than_it() {
    let policy = policy(
        "default = \"tenant\"\n\
         [[policy]]\nkind = \"rule\"\ndirection = \"repository\"\n\
         [[policy]]\nkind = \"rule\"\nplatform = \"splunk\"\ndirection = \"report\"\n",
    );
    assert_eq!(policy.direction(RULE, "splunk", "t", None), None);
    assert_eq!(policy.direction(RULE, "sentinel", "t", None), REPOSITORY);
    // And a default reaches only what no rule matches.
    assert_eq!(
        policy.direction(FALCO_DEFINITION, "sysdig", "t", None),
        TENANT
    );
}

#[test]
fn a_rule_with_fields_covers_what_is_below_its_pattern() {
    let policy = rules(&["kind = \"rule\"\nfields = [\"queries\"]\ndirection = \"tenant\""]);
    assert_eq!(
        policy.direction(RULE, "splunk", "t", Some(&path_of("queries"))),
        TENANT
    );
    assert_eq!(
        policy.direction(RULE, "splunk", "t", Some(&path_of("queries[0].query"))),
        TENANT
    );
    assert_eq!(
        policy.direction(RULE, "splunk", "t", Some(&path_of("other"))),
        None
    );
    // The pattern is the member, not a prefix of its name.
    assert_eq!(
        policy.direction(RULE, "splunk", "t", Some(&path_of("queries2"))),
        None
    );
    // A pattern does not cover the object above it.
    let deep = rules(&["kind = \"rule\"\nfields = [\"a.b\"]\ndirection = \"tenant\""]);
    assert_eq!(
        deep.direction(RULE, "splunk", "t", Some(&path_of("a"))),
        None
    );
    assert_eq!(
        deep.direction(RULE, "splunk", "t", Some(&path_of("a.b.c"))),
        TENANT
    );
}

#[test]
fn wildcards_match_one_key_or_one_index() {
    let policy = rules(&[
        "kind = \"rule\"\nfields = [\"action.*\", \"items[].name\"]\ndirection = \"repository\"",
    ]);
    let of = |text: &str| policy.direction(RULE, "splunk", "t", Some(&path_of(text)));
    assert_eq!(of("action.x"), REPOSITORY);
    assert_eq!(of("action.\\*"), REPOSITORY);
    assert_eq!(of("action"), None);
    assert_eq!(of("items[3].name"), REPOSITORY);
    assert_eq!(of("items[3].other"), None);
    assert_eq!(of("items.name"), None);
    // An escaped `\*` in a pattern is the literal key.
    let literal = rules(&["kind = \"rule\"\nfields = [\"a.\\\\*\"]\ndirection = \"tenant\""]);
    assert_eq!(
        literal.direction(RULE, "splunk", "t", Some(&path_of("a.\\*"))),
        TENANT
    );
    assert_eq!(
        literal.direction(RULE, "splunk", "t", Some(&path_of("a.b"))),
        None
    );
}

#[test]
fn a_rule_with_fields_never_matches_a_finding_with_no_field() {
    // `missing`, `lingering` and `not_deployed` carry no field: they take the
    // direction of the kind, platform and tenant, so they fall through the
    // `fields` rule to the next one.
    let policy = policy(
        "default = \"report\"\n\
         [[policy]]\nkind = \"rule\"\nfields = [\"a\"]\ndirection = \"repository\"\n\
         [[policy]]\nkind = \"rule\"\nplatform = \"splunk\"\ndirection = \"tenant\"\n",
    );
    assert_eq!(policy.direction(RULE, "splunk", "t", None), TENANT);
    assert_eq!(policy.direction(RULE, "sentinel", "t", None), None);
    assert_eq!(
        policy.direction(RULE, "splunk", "t", Some(&path_of("a"))),
        REPOSITORY
    );
}

#[test]
fn a_path_as_a_finding_prints_it_is_read_back() {
    let policy =
        rules(&["kind = \"rule\"\nfields = [\"queries[].query\"]\ndirection = \"tenant\""]);
    assert_eq!(
        policy.direction_of(RULE, "splunk", "t", Some("queries[0].query")),
        TENANT
    );
    assert_eq!(
        policy.direction_of(RULE, "splunk", "t", Some("queries[0].x")),
        None
    );
    assert_eq!(policy.direction_of(RULE, "splunk", "t", None), None);
    // Text that is no path has no field: only a rule without `fields` takes it.
    assert_eq!(
        policy.direction_of(RULE, "splunk", "t", Some("queries[")),
        None
    );
    let kind = rules(&["kind = \"rule\"\ndirection = \"repository\""]);
    assert_eq!(
        kind.direction_of(RULE, "splunk", "t", Some("queries[")),
        REPOSITORY
    );
    assert_eq!(
        kind.direction_of(RULE, "splunk", "t", Some("a.b")),
        REPOSITORY
    );
    assert_eq!(kind.direction_of(RULE, "splunk", "t", None), REPOSITORY);
}

// ---- overlap ----

fn overlaps(first: &str, second: &str) -> bool {
    let text = format!("[[policy]]\n{first}\n[[policy]]\n{second}\n");
    match Policy::parse(&text, &[]) {
        Ok(_) => false,
        Err(error) => {
            assert_eq!(error.issues.len(), 1, "{error:?}");
            let message = &error.issues[0].message;
            assert!(
                message.starts_with("policy 1 (line 1) and policy 2 (line ")
                    && message.contains(") overlap: both can match"),
                "{message}"
            );
            true
        }
    }
}

const RULE_TENANT: &str = "kind = \"rule\"\ndirection = \"tenant\"";
const RULE_REPOSITORY: &str = "kind = \"rule\"\ndirection = \"repository\"";

#[test]
fn two_rules_of_one_specificity_that_could_match_one_difference_overlap() {
    // The same kind, nothing narrowing: the direction does not matter.
    assert!(overlaps(RULE_TENANT, RULE_REPOSITORY));
    assert!(overlaps(RULE_TENANT, RULE_TENANT));
    // Other kinds do not meet.
    assert!(!overlaps(
        RULE_TENANT,
        "kind = \"sysdig_falco_definition\"\ndirection = \"tenant\""
    ));
}

#[test]
fn rules_of_different_specificity_may_overlap() {
    let platform = "kind = \"rule\"\nplatform = \"splunk\"\ndirection = \"repository\"";
    let tenant = "kind = \"rule\"\ntenant = \"prod\"\ndirection = \"repository\"";
    let fields = "kind = \"rule\"\nfields = [\"a\"]\ndirection = \"repository\"";
    for (first, second) in [
        (RULE_TENANT, platform),
        (RULE_TENANT, tenant),
        (RULE_TENANT, fields),
        (platform, tenant),
        (platform, fields),
        (tenant, fields),
    ] {
        assert!(!overlaps(first, second), "{first} / {second}");
        assert!(!overlaps(second, first), "{second} / {first}");
    }
}

#[test]
fn platform_and_tenant_must_be_unset_in_either_rule_or_equal_in_both() {
    let with = |platform: Option<&str>, tenant: Option<&str>| {
        let mut text = String::from("kind = \"rule\"\n");
        if let Some(platform) = platform {
            text.push_str(&format!("platform = \"{platform}\"\n"));
        }
        if let Some(tenant) = tenant {
            text.push_str(&format!("tenant = \"{tenant}\"\n"));
        }
        text.push_str("direction = \"tenant\"");
        text
    };
    // Same level (platform): equal platforms overlap, different ones do not.
    assert!(overlaps(
        &with(Some("splunk"), None),
        &with(Some("splunk"), None)
    ));
    assert!(!overlaps(
        &with(Some("splunk"), None),
        &with(Some("sentinel"), None)
    ));
    // Same level (tenant): the tenant is set in both, the platform may be
    // unset in one.
    assert!(overlaps(&with(None, Some("t")), &with(None, Some("t"))));
    assert!(!overlaps(&with(None, Some("t")), &with(None, Some("u"))));
    assert!(overlaps(
        &with(None, Some("t")),
        &with(Some("splunk"), Some("t"))
    ));
    assert!(overlaps(
        &with(Some("splunk"), Some("t")),
        &with(None, Some("t"))
    ));
    assert!(overlaps(
        &with(Some("splunk"), Some("t")),
        &with(Some("splunk"), Some("t"))
    ));
    assert!(!overlaps(
        &with(Some("splunk"), Some("t")),
        &with(Some("sentinel"), Some("t"))
    ));
    assert!(!overlaps(
        &with(Some("splunk"), Some("t")),
        &with(Some("splunk"), Some("u"))
    ));
    assert!(!overlaps(
        &with(None, Some("t")),
        &with(Some("splunk"), Some("u"))
    ));
}

/// A `fields` rule over `patterns`, written as TOML literal strings (no
/// escapes: a pattern's backslashes stay as they are).
fn fields_rule(platform: Option<&str>, tenant: Option<&str>, patterns: &[&str]) -> String {
    let mut text = String::from("kind = \"rule\"\n");
    if let Some(platform) = platform {
        text.push_str(&format!("platform = \"{platform}\"\n"));
    }
    if let Some(tenant) = tenant {
        text.push_str(&format!("tenant = \"{tenant}\"\n"));
    }
    let quoted: Vec<String> = patterns
        .iter()
        .map(|pattern| format!("'{pattern}'"))
        .collect();
    text.push_str(&format!(
        "fields = [{}]\ndirection = \"tenant\"",
        quoted.join(", ")
    ));
    text
}

#[test]
fn at_the_fields_level_platform_and_tenant_still_have_to_meet() {
    let a = |platform, tenant| fields_rule(platform, tenant, &["a"]);
    assert!(overlaps(&a(None, None), &a(None, None)));
    assert!(overlaps(&a(Some("splunk"), None), &a(None, None)));
    assert!(overlaps(&a(Some("splunk"), Some("t")), &a(None, None)));
    assert!(!overlaps(
        &a(Some("splunk"), None),
        &a(Some("sentinel"), None)
    ));
    assert!(!overlaps(&a(None, Some("t")), &a(None, Some("u"))));
}

#[test]
fn field_patterns_overlap_as_the_specification_defines() {
    let overlap = |left: &str, right: &str| {
        let first = fields_rule(None, None, &[left]);
        let second = fields_rule(None, None, &[right]);
        let both = overlaps(&first, &second);
        assert_eq!(both, overlaps(&second, &first), "{left} / {right}");
        both
    };
    // The specification's examples.
    assert!(overlap("items[]", "items[0]"));
    assert!(overlap("a.*", "a.b"));
    assert!(overlap("queries", "queries[0].query"));
    assert!(overlap("queries[]", "queries[0].query"));
    // A pattern is compatible with itself and with its prefixes.
    assert!(overlap("a.b", "a.b"));
    assert!(overlap("a", "a.b.c"));
    assert!(overlap("a.b.c", "a"));
    assert!(overlap("*", "a"));
    assert!(overlap("*", "*"));
    assert!(overlap("a[]", "a[]"));
    assert!(overlap("a[1]", "a[1]"));
    assert!(overlap("a[]", "a[1]"));
    assert!(overlap("a[1]", "a[]"));
    assert!(overlap("*.b", "a.*"));
    assert!(overlap("a.\\*", "a.*"));
    assert!(overlap("a.*", "a.\\*"));
    // Different keys, different indexes, a key against an index.
    assert!(!overlap("a", "b"));
    assert!(!overlap("a.b", "a.c"));
    assert!(!overlap("a.b", "c.b"));
    assert!(!overlap("a[0]", "a[1]"));
    assert!(!overlap("a[0].x", "a[1].x"));
    assert!(!overlap("a[]", "a.b"));
    assert!(!overlap("a[0]", "a.b"));
    assert!(!overlap("a.*", "a[]"));
    assert!(!overlap("a.\\*", "a.b"));
    assert!(!overlap("a.b", "a.\\*"));
    // Any one of the patterns of a rule meets any of the other's.
    let first = fields_rule(None, None, &["x", "y.z"]);
    let second = fields_rule(None, None, &["q", "y.*"]);
    let third = fields_rule(None, None, &["q", "r"]);
    assert!(overlaps(&first, &second));
    assert!(!overlaps(&first, &third));
    // They share `q`.
    assert!(overlaps(&second, &third));
}

#[test]
fn overlap_is_decided_on_the_file_alone_and_names_the_rules() {
    let error = invalid(&format!(
        "[[policy]]\n{RULE_TENANT}\n[[policy]]\nkind = \"sysdig_policy_name\"\n\
         direction = \"repository\"\n[[policy]]\n{RULE_REPOSITORY}\n"
    ));
    assert_eq!(error.issues.len(), 1);
    assert_eq!(
        error.issues[0].message,
        "policy 1 (line 1) and policy 3 (line 7) overlap: both can match one difference of \
         kind `rule` at the same specificity, so the direction is ambiguous"
    );
    // Every pair is reported.
    let error = invalid(&format!(
        "[[policy]]\n{RULE_TENANT}\n[[policy]]\n{RULE_TENANT}\n[[policy]]\n{RULE_TENANT}\n"
    ));
    assert_eq!(error.issues.len(), 3);
}

#[test]
fn a_rule_with_a_fault_of_its_own_takes_no_part_in_overlaps() {
    // The unknown kind is the one fault: the rules after it are compared as
    // they are.
    let error = invalid(&format!(
        "[[policy]]\nkind = \"x\"\ndirection = \"tenant\"\n[[policy]]\n{RULE_TENANT}\n\
         [[policy]]\n{RULE_TENANT}\n"
    ));
    assert_eq!(error.issues.len(), 2);
    assert!(
        error.issues[1]
            .message
            .starts_with("policy 2 (line 4) and policy 3 (line 7) overlap")
    );
}

// ---- properties ----

fn pattern_text() -> impl Strategy<Value = String> {
    let key = prop_oneof![Just("a"), Just("b"), Just("*")];
    let index = prop_oneof![Just(""), Just("[0]"), Just("[1]"), Just("[]")];
    prop::collection::vec((key, index), 1..=3).prop_map(|segments| {
        segments
            .iter()
            .map(|(key, index)| format!("{key}{index}"))
            .collect::<Vec<_>>()
            .join(".")
    })
}

/// Every path of up to three `key` + optional index segments over the keys
/// `a`, `b` and the indexes 0 and 1: a witness for any pair of patterns of
/// `pattern_text` that both cover some path.
fn witnesses() -> Vec<String> {
    let mut paths = Vec::new();
    let mut level: Vec<String> = vec![String::new()];
    for _ in 0..3 {
        let mut next = Vec::new();
        for prefix in &level {
            for key in ["a", "b"] {
                for index in ["", "[0]", "[1]"] {
                    let dot = if prefix.is_empty() { "" } else { "." };
                    next.push(format!("{prefix}{dot}{key}{index}"));
                }
            }
        }
        paths.extend(next.iter().cloned());
        level = next;
    }
    paths
}

fn covers_text(pattern: &str, path: &str) -> bool {
    path::covers_text(pattern, &path_of(path))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Two rules at the fields level overlap exactly when some path is
    /// covered by a pattern of each.
    #[test]
    fn overlap_is_exactly_some_path_covered_by_both(
        left in pattern_text(),
        right in pattern_text(),
    ) {
        let first = fields_rule(None, None, &[left.as_str()]);
        let second = fields_rule(None, None, &[right.as_str()]);
        let witnessed = witnesses()
            .iter()
            .any(|path| covers_text(&left, path) && covers_text(&right, path));
        prop_assert_eq!(overlaps(&first, &second), witnessed, "{} / {}", left, right);
        prop_assert_eq!(overlaps(&second, &first), witnessed);
    }

    /// The matcher is the specification's: the highest specificity among the
    /// rules that match, the default when none does.
    #[test]
    fn the_matcher_agrees_with_a_reference_model(
        default in prop_oneof![Just("report"), Just("tenant"), Just("repository")],
        generated in prop::collection::vec(
            (
                prop::option::of(prop_oneof![Just("splunk"), Just("sentinel")]),
                prop::option::of(prop_oneof![Just("t"), Just("u")]),
                prop::option::of(pattern_text()),
                prop_oneof![Just("report"), Just("tenant"), Just("repository")],
            ),
            0..5,
        ),
        platform in prop_oneof![Just("splunk"), Just("sentinel"), Just("elastic")],
        tenant in prop_oneof![Just("t"), Just("u"), Just("v")],
        path in prop::option::of(prop::sample::select(witnesses())),
    ) {
        let mut text = format!("default = \"{default}\"\n");
        for (platform, tenant, fields, direction) in &generated {
            text.push_str("[[policy]]\nkind = \"rule\"\n");
            if let Some(platform) = platform {
                text.push_str(&format!("platform = \"{platform}\"\n"));
            }
            if let Some(tenant) = tenant {
                text.push_str(&format!("tenant = \"{tenant}\"\n"));
            }
            if let Some(fields) = fields {
                text.push_str(&format!("fields = [\"{fields}\"]\n"));
            }
            text.push_str(&format!("direction = \"{direction}\"\n"));
        }
        // Ambiguous files are refused; the matcher is for the others.
        let Ok(policy) = Policy::parse(&text, &[]) else {
            return Ok(());
        };
        let segments = path.as_ref().map(|path| path_of(path));
        let got = policy.direction(RULE, platform, tenant, segments.as_deref());
        let mut best: Option<(u8, &str)> = None;
        for (rule_platform, rule_tenant, fields, direction) in &generated {
            let applies = rule_platform.is_none_or(|own| own == platform)
                && rule_tenant.is_none_or(|own| own == tenant)
                && fields.as_ref().is_none_or(|pattern| {
                    path.as_ref().is_some_and(|path| covers_text(pattern, path))
                });
            if !applies {
                continue;
            }
            let level = if fields.is_some() {
                3
            } else if rule_tenant.is_some() {
                2
            } else {
                u8::from(rule_platform.is_some())
            };
            // No two matching rules share a level: the file is not ambiguous.
            prop_assert!(best.is_none_or(|(seen, _)| seen != level));
            if best.is_none_or(|(seen, _)| level > seen) {
                best = Some((level, direction));
            }
        }
        let word = best.map_or(default, |(_, direction)| direction);
        let expected = match word {
            "tenant" => TENANT,
            "repository" => REPOSITORY,
            _ => None,
        };
        prop_assert_eq!(got, expected);
    }
}

#[test]
fn the_witness_paths_are_paths_and_numerous() {
    // The property above would pass for an empty universe.
    let paths = witnesses();
    assert_eq!(paths.len(), 6 + 36 + 216);
    for path in &paths {
        assert!(path::split(path).is_some(), "{path}");
    }
}

// ---- `validate`'s check ----

#[test]
fn the_validate_check_reports_each_fault_and_the_position_of_a_syntax_error() {
    use opentide_connectors::drift::policy::Check;
    use opentide_workspace::validate::DriftPolicyCheck;

    let fs = MemoryFs::default();
    let root = Path::new("/ws");
    // No file, a valid file: nothing.
    assert!(
        Check
            .check(&fs, &[root.join(".opentide/configurations")], &[])
            .is_empty()
    );
    fs.write(format!("/ws/{FILE}"), "default = \"report\"\n");
    assert!(
        Check
            .check(&fs, &[root.join(".opentide/configurations")], &[])
            .is_empty()
    );
    // Two faults: both, with the messages of the loader and no position.
    fs.write(format!("/ws/{FILE}"), "default = \"x\"\nmode = 1\n");
    let faults = Check.check(&fs, &[root.join(".opentide/configurations")], &[]);
    let expected = invalid("default = \"x\"\nmode = 1\n");
    assert_eq!(faults.len(), 2);
    for (fault, issue) in faults.iter().zip(&expected.issues) {
        assert_eq!(fault.message, issue.message);
        assert_eq!(fault.span, issue.span);
        assert!(fault.span.is_some());
    }
    // The text alone: the same faults, and none for a valid text.
    let faults = Check.check_text("default = \"x\"\nmode = 1\n", &[]);
    assert_eq!(faults.len(), 2);
    for (fault, issue) in faults.iter().zip(&expected.issues) {
        assert_eq!(fault.message, issue.message);
        assert_eq!(fault.span, issue.span);
    }
    assert!(Check.check_text("default = \"report\"\n", &[]).is_empty());
    // A syntax error carries the position TOML names.
    fs.write(format!("/ws/{FILE}"), "a = \n");
    let faults = Check.check(&fs, &[root.join(".opentide/configurations")], &[]);
    assert_eq!(faults.len(), 1);
    assert!(faults[0].span.is_some());
}

// ---- where a fault is ----

/// The text of *text* a fault points at.
fn at<'t>(text: &'t str, issue: &opentide_connectors::drift::policy::Issue) -> &'t str {
    text.get(issue.span.clone().unwrap()).unwrap()
}

#[test]
fn a_fault_points_at_the_key_or_the_value_at_fault() {
    let text = "default = \"both\"\nmode = 1\ninflight_max_age = 0\n\n[[policy]]\nkind = \"nope\"\n\
                direction = \"x\"\nstatus = 1\nfields = [\"a\", \"b[\"]\n";
    let error = invalid(text);
    let found: Vec<(&str, &str)> = error
        .issues
        .iter()
        .map(|issue| (at(text, issue), issue.message.as_str()))
        .collect();
    let spans: Vec<&str> = found.iter().map(|(span, _)| *span).collect();
    // Values at fault: the word, the number, the bad pattern; keys at fault:
    // the unknown ones.
    assert!(spans.contains(&"\"both\""), "{found:?}");
    assert!(spans.contains(&"mode"), "{found:?}");
    assert!(spans.contains(&"0"), "{found:?}");
    assert!(spans.contains(&"\"nope\""), "{found:?}");
    assert!(spans.contains(&"\"x\""), "{found:?}");
    assert!(spans.contains(&"status"), "{found:?}");
    assert!(spans.contains(&"\"b[\""), "{found:?}");
    // And every message names the key.
    for (_, message) in &found {
        assert!(
            message.contains('`') || message.contains("default"),
            "{message}"
        );
    }
}

#[test]
fn an_overlap_points_at_the_later_rule() {
    let text = format!("[[policy]]\n{RULE_TENANT}\n[[policy]]\n{RULE_REPOSITORY}\n");
    let error = invalid(&text);
    let span = error.issues[0].span.clone().unwrap();
    // The second table, not the first.
    assert!(span.start > text.find("[[policy]]").unwrap(), "{span:?}");
    assert!(
        text.get(span.start..).unwrap().contains("repository"),
        "{span:?}"
    );
}

#[test]
fn a_syntax_error_and_a_fault_of_the_meaning_each_have_a_position() {
    let text = "default = \n";
    assert!(invalid(text).issues[0].span.is_some());
    let text = "# c\nmode = 1\n";
    let issue = &invalid(text).issues[0];
    assert_eq!(at(text, issue), "mode");
}

// ---- the platforms ----

#[test]
fn a_platform_is_a_registered_platform_in_its_own_case() {
    for name in ["splunk", "sentinel", "sysdig", "datadog", "google_secops"] {
        policy(&format!(
            "[[policy]]\nkind = \"rule\"\nplatform = \"{name}\"\ndirection = \"tenant\""
        ));
    }
    for bad in ["Splunk", "splunkk", "SPLUNK", "splunk "] {
        let message = fault(&format!(
            "[[policy]]\nkind = \"rule\"\nplatform = \"{bad}\"\ndirection = \"tenant\""
        ));
        assert!(
            message.starts_with(&format!(
                "policy 1: unknown platform `{bad}`: expected one of "
            )),
            "{message}"
        );
        assert!(message.contains("`splunk`"), "{message}");
    }
}

#[test]
fn a_plugin_platform_is_a_platform_when_the_caller_names_it() {
    let text = "[[policy]]\nkind = \"rule\"\nplatform = \"acme\"\ndirection = \"tenant\"";
    assert!(Policy::parse(text, &[]).is_err());
    let plugins = vec!["acme".to_owned()];
    let policy = Policy::parse(text, &plugins).unwrap();
    assert_eq!(policy.direction(RULE, "acme", "t", None), TENANT);
    // A built-in platform stays one, and the list names the plugin.
    let message = Policy::parse(&text.replace("acme", "nope"), &plugins)
        .unwrap_err()
        .issues[0]
        .message
        .clone();
    assert!(
        message.contains("`acme`") && message.contains("`splunk`"),
        "{message}"
    );
}

#[test]
fn a_sysdig_kind_is_not_on_another_platform() {
    for kind in [FALCO_DEFINITION, POLICY_MEMBERSHIP, POLICY_NAME] {
        policy(&format!(
            "[[policy]]\nkind = \"{kind}\"\nplatform = \"sysdig\"\ndirection = \"repository\""
        ));
        assert_eq!(
            fault(&format!(
                "[[policy]]\nkind = \"{kind}\"\nplatform = \"splunk\"\ndirection = \"repository\""
            )),
            format!(
                "policy 1: kind `{kind}` is a Sysdig kind: it has no objects on platform `splunk`"
            )
        );
    }
    // `rule` is on every platform.
    policy("[[policy]]\nkind = \"rule\"\nplatform = \"splunk\"\ndirection = \"repository\"");
}

#[test]
fn a_splunk_search_macro_is_only_on_splunk_and_takes_both_directions() {
    let kind = opentide_connectors::splunk::kinds::SEARCH_MACRO;
    for direction in ["tenant", "repository"] {
        let parsed = policy(&format!(
            "[[policy]]\nkind = \"{kind}\"\nplatform = \"splunk\"\nfields = [\"definition\"]\ndirection = \"{direction}\""
        ));
        let segments = [opentide_connectors::drift::path::Segment::Key(
            "definition".to_owned(),
        )];
        assert_eq!(
            parsed
                .direction(kind, "splunk", "prod", Some(&segments))
                .map(Direction::as_str),
            Some(direction)
        );
        // Another field of the kind is not the rule's.
        let other = [opentide_connectors::drift::path::Segment::Key(
            "sharing".to_owned(),
        )];
        assert_eq!(parsed.direction(kind, "splunk", "prod", Some(&other)), None);
    }
    for platform in ["sysdig", "sentinel"] {
        assert_eq!(
            fault(&format!(
                "[[policy]]\nkind = \"{kind}\"\nplatform = \"{platform}\"\ndirection = \"tenant\""
            )),
            format!(
                "policy 1: kind `{kind}` is a Splunk kind: it has no objects on platform `{platform}`"
            )
        );
    }
    assert_eq!(
        opentide_connectors::drift::policy::platform_of(kind),
        Some("splunk")
    );
    assert_eq!(
        opentide_connectors::drift::policy::platform_of(POLICY_NAME),
        Some("sysdig")
    );
    assert_eq!(opentide_connectors::drift::policy::platform_of(RULE), None);
}

// ---- an empty pattern ----

#[test]
fn an_empty_pattern_covers_every_path_and_is_refused() {
    assert_eq!(
        fault("[[policy]]\nkind = \"rule\"\nfields = [\"\"]\ndirection = \"tenant\""),
        "policy 1: `fields` holds an empty pattern, which covers every path: name the path"
    );
    assert_eq!(
        invalid("[[policy]]\nkind = \"rule\"\nfields = [\"a\", \"\"]\ndirection = \"tenant\"")
            .issues
            .len(),
        1
    );
    // The empty key is a pattern: `\e`.
    policy("[[policy]]\nkind = \"rule\"\nfields = ['\\e']\ndirection = \"tenant\"");
}

// ---- layers ----

fn layered(workspace: Option<&str>, parent: Option<&str>) -> MemoryFs {
    let fs = MemoryFs::default();
    for (folder, text) in [
        ("/ws/.opentide/configurations", workspace),
        ("/.opentide/configurations", parent),
    ] {
        fs.create_dir(folder);
        if let Some(text) = text {
            fs.write(format!("{folder}/drift.toml"), text);
        }
    }
    fs
}

fn folders() -> Vec<std::path::PathBuf> {
    vec![
        "/ws/.opentide/configurations".into(),
        "/.opentide/configurations".into(),
    ]
}

#[test]
fn the_parent_instances_file_is_the_later_layer_and_wins() {
    // Only one layer has a file: it applies, whichever it is.
    let fs = layered(None, Some("default = \"tenant\"\ninflight_max_age = 3\n"));
    let policy = Policy::load(&fs, &folders(), &[]).unwrap();
    assert_eq!(policy.direction(RULE, "splunk", "t", None), TENANT);
    assert_eq!(policy.inflight_max_age(), 3);
    let fs = layered(Some("default = \"tenant\"\ninflight_max_age = 3\n"), None);
    let policy = Policy::load(&fs, &folders(), &[]).unwrap();
    assert_eq!(policy.direction(RULE, "splunk", "t", None), TENANT);
    // A key the parent sets replaces the workspace's; one it does not set
    // keeps the workspace's.
    let fs = layered(
        Some("default = \"repository\"\ninflight_max_age = 3\n"),
        Some("default = \"tenant\"\n"),
    );
    let policy = Policy::load(&fs, &folders(), &[]).unwrap();
    assert_eq!(policy.direction(RULE, "splunk", "t", None), TENANT);
    assert_eq!(policy.inflight_max_age(), 3);
    // `[[policy]]` is an array: the parent's replaces the workspace's whole.
    let workspace = "[[policy]]\nkind = \"rule\"\nplatform = \"splunk\"\ndirection = \"tenant\"\n\
                     [[policy]]\nkind = \"sysdig_falco_definition\"\ndirection = \"tenant\"\n";
    let parent =
        "[[policy]]\nkind = \"rule\"\nplatform = \"sentinel\"\ndirection = \"repository\"\n";
    let policy = Policy::load(&layered(Some(workspace), Some(parent)), &folders(), &[]).unwrap();
    assert_eq!(policy.direction(RULE, "sentinel", "t", None), REPOSITORY);
    assert_eq!(policy.direction(RULE, "splunk", "t", None), None);
    assert_eq!(
        policy.direction(FALCO_DEFINITION, "sysdig", "t", None),
        None
    );
    // A parent that sets no `policy` keeps the workspace's array.
    let policy = Policy::load(
        &layered(Some(workspace), Some("default = \"repository\"\n")),
        &folders(),
        &[],
    )
    .unwrap();
    assert_eq!(policy.direction(RULE, "splunk", "t", None), TENANT);
    assert_eq!(policy.direction(RULE, "sentinel", "t", None), REPOSITORY);
    // Neither has one: the default.
    assert_eq!(
        Policy::load(&layered(None, None), &folders(), &[]).unwrap(),
        Policy::default()
    );
}

#[test]
fn every_check_runs_on_each_layers_file_on_its_own() {
    // The parent's array replaces the workspace's whole, so the merged policy
    // is valid; the workspace's own file is not, and is reported all the same.
    let workspace = "[[policy]]\nkind = \"rule\"\ndirection = \"tenant\"\n\
                     [[policy]]\nkind = \"rule\"\ndirection = \"repository\"\n";
    let parent = "[[policy]]\nkind = \"rule\"\ndirection = \"tenant\"\n";
    let error = Policy::load(&layered(Some(workspace), Some(parent)), &folders(), &[]).unwrap_err();
    assert_eq!(error.issues.len(), 1, "{error:?}");
    assert_eq!(
        error.issues[0].file.as_deref(),
        Some(Path::new("/ws/.opentide/configurations/drift.toml"))
    );
    // And a bad value in a file the next layer overrides.
    let error = Policy::load(
        &layered(Some("default = \"x\"\n"), Some("default = \"tenant\"\n")),
        &folders(),
        &[],
    )
    .unwrap_err();
    assert_eq!(error.issues.len(), 1);
}

#[test]
fn a_fault_in_the_parents_file_is_reported_at_that_file() {
    let fs = layered(Some("default = \"tenant\"\n"), Some("mode = 1\n"));
    let error = Policy::load(&fs, &folders(), &[]).unwrap_err();
    assert_eq!(error.issues.len(), 1, "{error:?}");
    assert_eq!(
        error.issues[0].file.as_deref(),
        Some(Path::new("/.opentide/configurations/drift.toml"))
    );
    // Both files' faults are found, each with its file.
    let fs = layered(Some("default = \"x\"\n"), Some("mode = 1\n"));
    let error = Policy::load(&fs, &folders(), &[]).unwrap_err();
    let files: Vec<_> = error
        .issues
        .iter()
        .map(|issue| issue.file.clone().unwrap())
        .collect();
    assert_eq!(
        files,
        [
            Path::new("/ws/.opentide/configurations/drift.toml"),
            Path::new("/.opentide/configurations/drift.toml")
        ]
    );
    // A parent's file that cannot be read.
    let fs = layered(None, None);
    fs.write("/.opentide/configurations/drift.toml", vec![0xff, 0xfe]);
    let error = Policy::load(&fs, &folders(), &[]).unwrap_err();
    assert_eq!(
        error.issues[0].file.as_deref(),
        Some(Path::new("/.opentide/configurations/drift.toml"))
    );
}

#[test]
fn directions_are_parsed_by_the_one_type() {
    assert_eq!(Direction::parse("tenant"), Some(Direction::Tenant));
    assert_eq!(Direction::parse("repository"), Some(Direction::Repository));
    assert_eq!(Direction::parse("report"), None);
    assert_eq!(Direction::parse("Tenant"), None);
}

// ---- `validate` through the library: the parent instance ----

fn validated(fs: &std::sync::Arc<MemoryFs>) -> opentide_workspace::validate::Validation {
    use opentide_workspace::validate::{Check as Which, Options};
    use opentide_workspace::{FileSystem, RootOptions, Workspace};
    let workspace = Workspace::open(
        std::sync::Arc::clone(fs) as std::sync::Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some("/top/ws".into()),
                cwd: "/top/ws".into(),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    workspace.validate(&Options {
        check: Some(Which::Configuration),
        drift_policy: Some(&opentide_connectors::drift::policy::Check),
        ..Options::default()
    })
}

#[test]
fn validate_reads_the_parent_instances_policy_and_names_its_file() {
    let fs = std::sync::Arc::new(MemoryFs::default());
    for dir in [
        "/top/.opentide/configurations",
        "/top/ws/.opentide/configurations",
        "/top/ws/objects/rules",
    ] {
        fs.create_dir(dir);
    }
    fs.write(
        "/top/ws/.opentide/configurations/drift.toml",
        "default = \"tenant\"\n",
    );
    fs.write(
        "/top/.opentide/configurations/drift.toml",
        "# parent\nmode = 1\n",
    );
    let validation = validated(&fs);
    let found: Vec<_> = validation
        .report
        .issues
        .iter()
        .filter(|issue| issue.code == "drift_policy_invalid")
        .collect();
    assert_eq!(found.len(), 1, "{:?}", validation.report.issues);
    let issue = found[0];
    assert_eq!(
        issue.file_path.as_deref(),
        Some(Path::new("/top/.opentide/configurations/drift.toml"))
    );
    assert_eq!((issue.line, issue.column), (Some(2), Some(1)));
    assert_eq!(issue.end_column, Some(5));
    assert!(validation.failed);
    // Without the parent's fault, the run is clean.
    fs.write(
        "/top/.opentide/configurations/drift.toml",
        "inflight_max_age = 2\n",
    );
    let validation = validated(&fs);
    assert!(
        validation
            .report
            .issues
            .iter()
            .all(|issue| issue.code != "drift_policy_invalid"),
        "{:?}",
        validation.report.issues
    );
}

#[test]
fn validate_reports_the_workspaces_own_fault_at_its_own_file() {
    let fs = std::sync::Arc::new(MemoryFs::default());
    for dir in ["/top/ws/.opentide/configurations", "/top/ws/objects/rules"] {
        fs.create_dir(dir);
    }
    fs.write(
        "/top/ws/.opentide/configurations/drift.toml",
        "[[policy]]\nkind = \"rule\"\nplatform = \"Splunk\"\ndirection = \"tenant\"\n",
    );
    let validation = validated(&fs);
    let issue = validation
        .report
        .issues
        .iter()
        .find(|issue| issue.code == "drift_policy_invalid")
        .unwrap();
    assert_eq!(
        issue.path.as_deref(),
        Some(".opentide/configurations/drift.toml")
    );
    assert_eq!(issue.line, Some(3));
    assert!(issue.message.contains("unknown platform `Splunk`"));
}

// ---- `validate --watch` ----

#[test]
fn a_watch_pass_checks_the_policy_when_it_is_given_the_check() {
    use opentide_workspace::validate::{Check as Which, Selection};
    use opentide_workspace::watch::{Validate as _, WorkspaceValidate};
    use opentide_workspace::{FileSystem, RootOptions, Workspace};
    let fs = std::sync::Arc::new(MemoryFs::default());
    for dir in ["/top/ws/.opentide/configurations", "/top/ws/objects/rules"] {
        fs.create_dir(dir);
    }
    fs.write("/top/ws/.opentide/configurations/drift.toml", "mode = 1\n");
    let workspace = Workspace::open(
        std::sync::Arc::clone(&fs) as std::sync::Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some("/top/ws".into()),
                cwd: "/top/ws".into(),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let mut watch = WorkspaceValidate::new(workspace, Selection::default());
    watch.check = Some(Which::Configuration);
    // Without the check the file is not read ...
    let (found, _) = watch.validate(None);
    assert!(
        found
            .iter()
            .all(|issue| issue.code != "drift_policy_invalid")
    );
    // ... and with it, the pass reports the fault.
    watch.drift_policy = Some(&opentide_connectors::drift::policy::Check);
    let (found, _) = watch.validate(None);
    let issue = found
        .iter()
        .find(|issue| issue.code == "drift_policy_invalid")
        .unwrap_or_else(|| panic!("{found:?}"));
    assert_eq!(issue.line, Some(1));
}

// ---- a narrowed run ----

#[test]
fn a_run_narrowed_to_one_file_still_checks_the_policy() {
    use opentide_workspace::validate::{Options, Selection};
    use opentide_workspace::{FileSystem, RootOptions, Workspace};
    let fs = std::sync::Arc::new(MemoryFs::default());
    for dir in ["/top/ws/.opentide/configurations", "/top/ws/objects/rules"] {
        fs.create_dir(dir);
    }
    fs.write(
        "/top/ws/objects/rules/a.yaml",
        "name: A\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  schema: rule::1.1\n",
    );
    fs.write("/top/ws/.opentide/configurations/drift.toml", "mode = 1\n");
    let open = || {
        Workspace::open(
            std::sync::Arc::clone(&fs) as std::sync::Arc<dyn FileSystem>,
            opentide_workspace::Options {
                roots: RootOptions {
                    repo: Some("/top/ws".into()),
                    cwd: "/top/ws".into(),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap()
    };
    let narrowed = Selection {
        files: vec!["/top/ws/objects/rules/a.yaml".into()],
        ..Selection::default()
    };
    for selection in [
        &narrowed,
        &Selection {
            uuids: vec!["11111111-1111-4111-8111-111111111111".into()],
            ..Selection::default()
        },
        &Selection::default(),
    ] {
        let validation = open().validate(&Options {
            selection: Some(selection),
            drift_policy: Some(&opentide_connectors::drift::policy::Check),
            ..Options::default()
        });
        let found: Vec<_> = validation
            .report
            .issues
            .iter()
            .filter(|issue| issue.code == "drift_policy_invalid")
            .collect();
        assert_eq!(
            found.len(),
            1,
            "{selection:?}: {:?}",
            validation.report.issues
        );
        assert!(validation.failed);
    }
    // A run of another check alone does not read it.
    let validation = open().validate(&Options {
        check: Some(opentide_workspace::validate::Check::UuidFormat),
        drift_policy: Some(&opentide_connectors::drift::policy::Check),
        ..Options::default()
    });
    assert!(
        validation
            .report
            .issues
            .iter()
            .all(|issue| issue.code != "drift_policy_invalid")
    );
}
