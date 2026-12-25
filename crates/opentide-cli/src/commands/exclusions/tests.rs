use super::*;

const SCAN: &str = "00000000-0000-4000-8047-0000000000e1";

/// A Sentinel and HarfangLab YARA rule with entries in every state, two tenants each,
/// one Sentinel tenant with a modifier, and `exclusions.toml`.
fn workspace() -> tempfile::TempDir {
    let rule = format!(
        "name: Encoded PowerShell\nmetadata:\n  uuid: {SCAN}\n  schema: rule::1.0\n\
         configurations:\n  sentinel:\n    status: PRODUCTION\n    query: T\n    exclusions:\n\
         \x20     - {{name: soon, reason: r, owner: Blue, expires: 2026-06-11, tenants: [lab], match: [{{field: Computer, is: a}}]}}\n\
         \x20     - {{name: gone, reason: r, owner: red, expires: 2026-05-31, match: [{{field: Computer, is: b}}]}}\n\
         \x20 harfanglab:\n    status: PRODUCTION\n    yara: {{condition: a}}\n"
    );
    let platform = |name: &str, extra: &str| {
        format!(
            "[platform]\nenabled = true\nname = \"{name}\"\n\
             [[tenants]]\nname = \"lab\"\n[[tenants]]\nname = \"prod\"\n{extra}"
        )
    };
    let modifier = "[[modifiers]]\nname = \"m\"\n[modifiers.conditions]\ntenants = [\"prod\"]\n\
                    [modifiers.set]\nquery = \"P\"\n";
    let shared = format!(
        "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"blue\"\n\
         expires = 2027-01-01\n[exclusions.conditions]\nrules = [\"{SCAN}\"]\n\
         tenants = [\"prod\"]\n[[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"s\"\n\
         [[exclusions.match.harfanglab]]\nfield = \"Image\"\nis = \"s\"\n"
    );
    let record = format!(
        "{{\"object_uuid\": \"{SCAN}\", \"platforms\": {{\"sentinel\": {{\"lab\": \
         [{{\"digest\": \"sha256:{}\", \"expires\": \"2026-05-31\", \"name\": \"gone\", \
         \"source\": \"rule\"}}]}}}}, \"schema\": \"exclusions.state::1.0\"}}",
        "0".repeat(64)
    );
    let dir = tempfile::tempdir().unwrap();
    for (path, text) in [
        ("objects/rules/r.yaml".to_owned(), rule),
        (
            ".opentide/configurations/platforms/sentinel.toml".to_owned(),
            platform("Microsoft Sentinel", modifier),
        ),
        (
            ".opentide/configurations/platforms/harfanglab.toml".to_owned(),
            platform("HarfangLab", ""),
        ),
        (
            ".opentide/configurations/exclusions.toml".to_owned(),
            shared,
        ),
        (format!(".opentide/states/exclusions/{SCAN}.json"), record),
    ] {
        let path = dir.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

fn run<T>(dir: &Path, with: impl FnOnce(&Context<'_>) -> T) -> T {
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    with(&Context {
        repo: Some("."),
        env: &env,
        cwd: dir,
        now: "2026-06-01T12:00:00Z".parse().unwrap(),
    })
}

fn rows(dir: &Path, filters: &Filters) -> Vec<Json> {
    let report = run(dir, |cx| list(filters, cx));
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    items_of(report.outcome.data.get("exclusions").unwrap()).to_vec()
}

fn items_of(value: &Json) -> &[Json] {
    value.as_array().unwrap()
}

fn names(rows: &[Json]) -> Vec<&str> {
    rows.iter().map(|row| text(row, "name")).collect()
}

/// `platform/tenant applies record` of each row of an entry's targets.
fn held(entry: &Json) -> Vec<String> {
    items(entry, "targets")
        .iter()
        .flat_map(|target| {
            items(target, "tenants").iter().map(|tenant| {
                format!(
                    "{}/{} {} {}",
                    text(target, "platform"),
                    text(tenant, "tenant"),
                    tenant.get("applies") == Some(&Json::Bool(true)),
                    text(tenant, "record")
                )
            })
        })
        .collect()
}

#[test]
fn list_says_what_each_entry_targets_and_what_the_record_holds() {
    let dir = workspace();
    let found = rows(dir.path(), &Filters::default());
    assert_eq!(names(&found), ["gone", "scanner", "soon"]);
    // Expired, and the record still holds another text under its name.
    assert_eq!(text(&found[0], "status"), "expired");
    assert_eq!(
        held(&found[0]),
        ["sentinel/lab false changed", "sentinel/prod false none"]
    );
    // The file's entry, on the tenant it names, on both platforms: a YARA rule
    // takes none.
    assert_eq!(text(&found[1], "source"), "workspace");
    assert_eq!(
        held(&found[1]),
        ["sentinel/prod true none", "harfanglab/prod true none"]
    );
    let harfanglab = &items(&found[1], "targets")[1];
    assert_eq!(harfanglab.get("compiles"), Some(&Json::Bool(false)));
    assert!(
        text(harfanglab, "reason").contains("a YARA rule"),
        "{harfanglab:?}"
    );
    assert_eq!(held(&found[2]), ["sentinel/lab true none"]);
}

#[test]
fn list_s_filters_narrow_the_entries() {
    let dir = workspace();
    let kept = |filters: Filters| -> Vec<String> {
        names(&rows(dir.path(), &filters))
            .into_iter()
            .map(str::to_owned)
            .collect()
    };
    let expiring = |days| Filters {
        expiring: Some(days),
        ..Filters::default()
    };
    // `soon` ends in ten days: within ten, not within nine.
    assert_eq!(kept(expiring(10)), ["soon"]);
    assert!(kept(expiring(9)).is_empty());
    assert_eq!(
        kept(Filters {
            expired: true,
            ..Filters::default()
        }),
        ["gone"]
    );
    assert_eq!(
        kept(Filters {
            owner: Some("BLUE".to_owned()),
            ..Filters::default()
        }),
        ["scanner", "soon"]
    );
    let lab = Filters {
        tenant: Some("lab".to_owned()),
        ..Filters::default()
    };
    assert_eq!(kept(lab), ["gone", "soon"]);
    for rule in [SCAN, "encoded powershell"] {
        let filters = Filters {
            rule: Some(rule.to_owned()),
            ..Filters::default()
        };
        assert_eq!(kept(filters), ["gone", "scanner", "soon"]);
    }
    assert!(
        kept(Filters {
            rule: Some("another".to_owned()),
            ..Filters::default()
        })
        .is_empty()
    );
}

#[test]
fn explain_compiles_after_the_tenant_s_modifiers_and_fails_what_cannot() {
    let dir = workspace();
    let report = run(dir.path(), |cx| explain(SCAN, "prod", None, cx));
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(report.outcome.status, Status::Issues);
    let platforms = items_of(report.outcome.data.get("platforms").unwrap());
    assert_eq!(platforms.len(), 2);
    let sentinel = &items(&platforms[0], "queries")[0];
    assert_eq!(text(sentinel, "base"), "P");
    assert_eq!(
        text(sentinel, "compiled"),
        "P\n| where not((Computer =~ \"s\"))"
    );
    // A YARA rule has no query to show.
    assert!(items(&platforms[1], "queries").is_empty());
    assert!(text(&platforms[1], "error").starts_with("exclusion_unsupported: "));

    let report = run(dir.path(), |cx| {
        explain("Encoded PowerShell", "lab", Some("sentinel"), cx)
    });
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    let platforms = items_of(report.outcome.data.get("platforms").unwrap());
    let entries: Vec<(&str, &str)> = items(&platforms[0], "entries")
        .iter()
        .map(|entry| (text(entry, "name"), text(entry, "status")))
        .collect();
    assert_eq!(entries, [("gone", "expired"), ("soon", "applied")]);
}

#[test]
fn explain_refuses_an_unknown_rule_or_tenant() {
    let dir = workspace();
    for (rule, tenant, platform, code) in [
        ("nope", "lab", None, "rule_not_found"),
        (SCAN, "nowhere", None, "exclusion_unknown_tenant"),
        (SCAN, "lab", Some("elastic"), "exclusion_unknown_tenant"),
    ] {
        let report = run(dir.path(), |cx| explain(rule, tenant, platform, cx));
        assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{rule} {tenant}");
        assert_eq!(report.outcome.failure.as_ref().unwrap().code, code);
    }
}

/// Deploy sends a `manual` tenant only the rules that list it, so no entry of
/// another rule is said to reach it.
#[test]
fn a_manual_tenant_takes_the_entries_of_the_rules_that_list_it() {
    let dir = workspace();
    let sentinel = dir
        .path()
        .join(".opentide/configurations/platforms/sentinel.toml");
    let written = std::fs::read_to_string(&sentinel).unwrap();
    std::fs::write(
        &sentinel,
        written.replace("name = \"prod\"\n", "name = \"prod\"\nmanual = true\n"),
    )
    .unwrap();
    let only = Some("sentinel");
    let found = rows(dir.path(), &Filters::default());
    assert_eq!(names(&found), ["gone", "scanner", "soon"]);
    assert_eq!(held(&found[0]), ["sentinel/lab false changed"]);
    assert_eq!(held(&found[1]), ["harfanglab/prod true none"]);
    let report = run(dir.path(), |cx| explain(SCAN, "prod", only, cx));
    assert_ne!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(
        report
            .outcome
            .data
            .get("platforms")
            .is_none_or(|platforms| items_of(platforms).is_empty()),
        "{report:?}"
    );

    let rule = dir.path().join("objects/rules/r.yaml");
    let text_of = std::fs::read_to_string(&rule).unwrap();
    std::fs::write(
        &rule,
        text_of.replacen("    query: T\n", "    tenants: [prod]\n    query: T\n", 1),
    )
    .unwrap();
    let found = rows(dir.path(), &Filters::default());
    assert_eq!(held(&found[0]), ["sentinel/prod false none"]);
    assert_eq!(
        held(&found[1]),
        ["sentinel/prod true none", "harfanglab/prod true none"]
    );
    let report = run(dir.path(), |cx| explain(SCAN, "prod", only, cx));
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
}

/// A Google SecOps rule is no query: `explain` shows its `events` with the
/// entries, and fails for one they cannot hold.
#[test]
fn explain_shows_the_events_of_a_google_secops_rule() {
    let dir = workspace();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::write(
        platforms.join("google_secops.toml"),
        "[platform]\nenabled = true\nname = \"Google Security Operations\"\n\
         [[tenants]]\nname = \"lab\"\n",
    )
    .unwrap();
    for (value, compiled, fails) in [
        (
            "scanner",
            Some("$e.x = 1\nnot ($e.principal.hostname = \"scanner\" nocase)"),
            false,
        ),
        ("0", None, true),
    ] {
        let value = if fails {
            value.to_owned()
        } else {
            format!("\"{value}\"")
        };
        std::fs::write(
            dir.path().join("objects/rules/s.yaml"),
            format!(
                "name: S\nmetadata:\n  uuid: 00000000-0000-4000-8047-0000000000e2\n  \
                 schema: rule::1.0\nconfigurations:\n  google_secops:\n    status: PRODUCTION\n    \
                 events: $e.x = 1\n    condition: $e\n    exclusions:\n      \
                 - {{name: a, reason: r, owner: o, match: [{{field: $e.principal.hostname, is: {value}}}]}}\n"
            ),
        )
        .unwrap();
        let report = run(dir.path(), |cx| explain("S", "lab", None, cx));
        let platforms = items_of(report.outcome.data.get("platforms").unwrap());
        let row = &items(&platforms[0], "queries")[0];
        assert_eq!(text(row, "base"), "$e.x = 1");
        assert_eq!(row.get("compiled").and_then(Json::as_str), compiled);
        assert_eq!(
            report.outcome.exit_code == ExitCode::Failure,
            fails,
            "{report:?}"
        );
    }
}

/// `explain` says where each filter lands and what the rule takes (exclusions,
/// "What the finding says"), in `--json` and in the text modes.
#[test]
fn explain_says_where_the_filter_lands_and_what_the_rule_takes() {
    let dir = workspace();
    let report = run(dir.path(), |cx| explain(SCAN, "prod", None, cx));
    let platforms = items_of(report.outcome.data.get("platforms").unwrap());
    assert_eq!(
        platforms[0].get("lands").and_then(Json::as_str),
        Some("rows")
    );
    let takes = |row: &Json| row.get("takes").unwrap().to_compact();
    assert_eq!(takes(&platforms[0]), r#"{"kind":"every"}"#);
    // CrowdStrike compiles none here.
    assert_eq!(platforms[1].get("lands"), Some(&Json::Null));
    assert!(
        takes(&platforms[1]).starts_with(r#"{"kind":"none","reason":""#),
        "{platforms:?}"
    );
    // The text modes' lines.
    let lines = |row: &Json| {
        super::platform_lines(row)
            .iter()
            .map(crate::render::text::Text::as_plain)
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(lines(&platforms[0]).contains("lands on: the rows the query returns"));
    assert!(lines(&platforms[0]).contains("takes: any entry"));
    assert!(!lines(&platforms[1]).contains("lands on"));
    assert!(lines(&platforms[1]).contains("takes: no entry: "));
}
