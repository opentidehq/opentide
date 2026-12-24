use super::*;

const SCAN: &str = "00000000-0000-4000-8047-0000000000e1";

/// A Sentinel and CrowdStrike rule with entries in every state, two tenants each,
/// one Sentinel tenant with a modifier, and `exclusions.toml`.
fn workspace() -> tempfile::TempDir {
    let rule = format!(
        "name: Encoded PowerShell\nmetadata:\n  uuid: {SCAN}\n  schema: rule::1.0\n\
         configurations:\n  sentinel:\n    status: PRODUCTION\n    query: T\n    exclusions:\n\
         \x20     - {{name: soon, reason: r, owner: Blue, expires: 2026-06-11, tenants: [lab], match: [{{field: Computer, is: a}}]}}\n\
         \x20     - {{name: gone, reason: r, owner: red, expires: 2026-05-31, match: [{{field: Computer, is: b}}]}}\n\
         \x20 crowdstrike:\n    status: PRODUCTION\n    query: T\n"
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
         [[exclusions.match.crowdstrike]]\nfield = \"host\"\nis = \"s\"\n"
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
            ".opentide/configurations/platforms/crowdstrike.toml".to_owned(),
            platform("CrowdStrike Falcon", ""),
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
    // The file's entry, on the tenant it names, on both platforms: CrowdStrike's
    // compiles none.
    assert_eq!(text(&found[1], "source"), "workspace");
    assert_eq!(
        held(&found[1]),
        ["sentinel/prod true none", "crowdstrike/prod true none"]
    );
    let crowdstrike = &items(&found[1], "targets")[1];
    assert_eq!(crowdstrike.get("compiles"), Some(&Json::Bool(false)));
    assert!(
        text(crowdstrike, "reason").contains("yet"),
        "{crowdstrike:?}"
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
    assert_eq!(
        items(&platforms[1], "queries")[0].get("compiled"),
        Some(&Json::Null)
    );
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
