use opentide_core::codes;

use super::*;

const RULE: &str = "00000000-0000-4000-8003-000000000010";

/// One valid entry, targeted by a flag, for tenant `fabrikam`.
const SCANNER: &str = r#"
[[exclusions]]
name = "scanner"
reason = "The vulnerability scanner"
owner = "soc"
expires = 2027-03-31

[exclusions.conditions]
tenants = ["fabrikam"]
flags = ["network-scan"]

[[exclusions.match.sentinel]]
field = "SourceIP"
cidr = "10.20.0.0/24"
"#;

fn one(text: &str) -> WorkspaceExclusions {
    read_layers([("exclusions.toml", text)])
}

fn found(read: &WorkspaceExclusions) -> Vec<&'static str> {
    read.issues.iter().map(|issue| issue.code).collect()
}

#[test]
fn an_entry_reads_as_its_platform_reads_it() {
    let read = one(SCANNER);
    assert_eq!(read.issues, []);
    assert_eq!(read.fault(), None);
    assert_eq!(read.settings, Settings::default());
    let [entry] = read.entries.as_slice() else {
        panic!("one entry: {:?}", read.entries);
    };
    assert_eq!(entry.place, (0, 0));
    let on = entry.on("sentinel").unwrap();
    assert_eq!(on.name, "scanner");
    assert_eq!(on.expires.as_deref(), Some("2027-03-31"));
    assert_eq!(on.tenants, Some(vec!["fabrikam".to_owned()]));
    assert!(on.enabled && on.raw.is_none() && on.r#let.is_none());
    assert_eq!(on.r#match.map(|found| found.len()), Some(1));
    assert_eq!(entry.on("splunk"), None);
    assert_eq!(
        entry.platforms["sentinel"].written,
        serde_json::json!([{"field": "SourceIP", "cidr": "10.20.0.0/24"}])
    );
}

#[test]
fn an_entry_targets_a_block_that_meets_every_condition() {
    let read = one(&SCANNER.replace(
        "flags = [\"network-scan\"]",
        &format!("flags = [\"network-scan\"]\nrules = [\"{RULE}\"]\nstatus = [\"PRODUCTION\"]"),
    ));
    let entry = &read.entries[0];
    let flags = vec!["other".to_owned(), "network-scan".to_owned()];
    assert!(entry.targets(RULE, "sentinel", "PRODUCTION", &flags));
    assert!(entry.targets(&RULE.to_uppercase(), "sentinel", "PRODUCTION", &flags));
    assert!(!entry.targets(RULE, "splunk", "PRODUCTION", &flags));
    assert!(!entry.targets(
        "00000000-0000-4000-8003-000000000011",
        "sentinel",
        "PRODUCTION",
        &flags
    ));
    assert!(!entry.targets(RULE, "sentinel", "STAGING", &flags));
    assert!(!entry.targets(RULE, "sentinel", "PRODUCTION", &["other".to_owned()]));
}

#[test]
fn each_shape_fault_has_its_code_and_makes_the_file_faulty() {
    let cases = [
        (
            SCANNER.replace("owner = \"soc\"\n", ""),
            codes::EXCLUSION_INVALID,
        ),
        (SCANNER.replace("owner", "ownr"), codes::EXCLUSION_INVALID),
        (
            SCANNER.replace("name = \"scanner\"", "name = \"Scan_ner\""),
            codes::EXCLUSION_INVALID,
        ),
        (
            SCANNER.replace("owner = \"soc\"", "owner = \"soc\"\nraw = \"| where true\""),
            codes::EXCLUSION_INVALID,
        ),
        (
            SCANNER.replace("owner = \"soc\"", "owner = \"soc\"\ntenants = [\"a\"]"),
            codes::EXCLUSION_INVALID,
        ),
        (
            SCANNER.replace("match.sentinel", "match.sentinal"),
            codes::EXCLUSION_INVALID,
        ),
        (
            SCANNER.replace("tenants = [\"fabrikam\"]", "tenants = []"),
            codes::EXCLUSION_INVALID,
        ),
        (
            SCANNER.replace("10.20.0.0/24", "10.20.0.7/24"),
            codes::EXCLUSION_INVALID,
        ),
        (
            SCANNER.replace("expires = 2027-03-31\n", ""),
            codes::EXCLUSION_MISSING_EXPIRY,
        ),
        (
            SCANNER.replace("flags = [\"network-scan\"]\n", ""),
            codes::EXCLUSION_TARGETS,
        ),
        (
            SCANNER.replace("\"SourceIP\"", "\"Source IP\""),
            codes::EXCLUSION_FIELD,
        ),
        (format!("{SCANNER}{SCANNER}"), codes::EXCLUSION_DUPLICATE),
        (
            format!("[settings]\nwarn_before = \"0d\"\n{SCANNER}"),
            codes::EXCLUSION_INVALID,
        ),
        (
            format!("[settings]\nmax_lifetime = \"1y\"\n{SCANNER}"),
            codes::EXCLUSION_INVALID,
        ),
        (
            format!("schema = \"exclusions.policy::2.0\"\n{SCANNER}"),
            codes::EXCLUSION_INVALID,
        ),
        ("[[exclusions]\n".to_owned(), codes::EXCLUSION_INVALID),
    ];
    for (text, code) in cases {
        let read = one(&text);
        assert!(
            !read.issues.is_empty() && found(&read).iter().all(|found| *found == code),
            "{text}\n{:?}",
            read.issues
        );
        assert!(
            read.fault().unwrap().starts_with("exclusions.toml: "),
            "{text}"
        );
    }
}

#[test]
fn a_string_date_and_the_contract_are_taken() {
    let text = SCANNER.replace(
        "expires = 2027-03-31",
        "expires = \"2027-03-31\"\nenabled = false",
    );
    let read = one(&format!("schema = \"exclusions.policy::1.0\"\n{text}"));
    assert_eq!(read.issues, []);
    assert!(!read.entries[0].enabled);
    assert_eq!(read.entries[0].expires.as_deref(), Some("2027-03-31"));
}

#[test]
fn settings_merge_by_key_and_entries_are_replaced_whole_by_name() {
    let later = SCANNER
        .replace("10.20.0.0/24", "10.30.0.0/24")
        .replace("tenants = [\"fabrikam\"]\n", "");
    let other = SCANNER.replace("name = \"scanner\"", "name = \"backup\"");
    let first = format!("[settings]\nwarn_before = \"30d\"\n{SCANNER}{other}");
    let second = format!("[settings]\nmax_lifetime = \"90d\"\n{later}");
    let read = read_layers([("own", first.as_str()), ("parent", second.as_str())]);
    assert_eq!(read.issues, []);
    assert_eq!(
        read.settings,
        Settings {
            max_lifetime_days: 90,
            warn_before_days: 30
        }
    );
    let names: Vec<&str> = read
        .entries
        .iter()
        .map(|entry| entry.name.as_str())
        .collect();
    assert_eq!(names, ["scanner", "backup"]);
    // The later layer's entry, whole, in the earlier one's place.
    assert_eq!(read.entries[0].place, (1, 0));
    assert_eq!(read.entries[0].tenants, None);
    assert_eq!(
        read.entries[0].platforms["sentinel"].written[0]["cidr"],
        "10.30.0.0/24"
    );
    assert_eq!(read.files, ["own", "parent"]);
}
