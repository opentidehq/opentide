//! Splunk's SPL.

use std::path::Path;

use opentide_core::splunk_macros::{Macro, MacroWorkspace, Origin, Sharing, Tenant};
use opentide_lower::spl::{Context, Macros, lower, profile};
use opentide_spl::Catalog;

use crate::common;

#[test]
fn census() {
    let of = Catalog::cached();
    let commands = of.commands.iter().map(|c| ("command", c.name.clone()));
    let functions = of
        .functions
        .iter()
        .map(|f| (f.kind.as_deref().unwrap_or("eval"), f.name.clone()));
    let options = of
        .options
        .iter()
        .map(|o| ("option", format!("{}:{}", o.command, o.name)));
    let macros = of.macros.iter().map(|m| ("macro", m.name.clone()));
    let all = commands.chain(functions).chain(options).chain(macros);
    common::census(profile(), all, &[]);
}

/// `with` is the time zone of the user the search runs as.
#[test]
fn cases() {
    common::cases(profile(), |case| {
        let context = Context {
            zone: Some(case.with.as_str().unwrap_or("UTC")),
            ..Context::default()
        };
        lower(&case.query, &context)
    });
}

/// The public rules and the searches Splunk's own parser was asked about.
fn corpus_of_searches() -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (folder, only) in [
        ("corpus/spl", "__valid"),
        ("oracles/spl", ""),
        ("conformance/external/spl", ""),
    ] {
        let wanted = |name: &str| {
            Path::new(name).extension().is_some_and(|e| e == "spl")
                && !name.contains(".broken")
                && name.contains(only)
        };
        for (name, text) in crate::queries(folder, wanted) {
            // The corpus has a line of its own before the search.
            let search = match text.split_once('\n') {
                Some((head, rest)) if head.starts_with("``` prod:") => rest.to_owned(),
                _ => text,
            };
            found.push((name, search));
        }
    }
    found.sort();
    found
}

#[test]
fn corpus() {
    common::corpus(profile(), &corpus_of_searches(), |search| {
        lower(search, &Context::default())
    });
}

fn defined(name: &str, args: &[&str], definition: &str) -> Macro {
    Macro {
        name: name.to_owned(),
        args: args.iter().map(|a| (*a).to_owned()).collect(),
        definition: definition.to_owned(),
        iseval: false,
        validation: String::new(),
        description: String::new(),
        app: None,
        sharing: Sharing::Global,
        tenants: vec!["one".to_owned()],
        origin: Origin::File(0),
    }
}

/// A macro is read as its definition, and a part of the module says that it
/// comes from one; a macro nobody defined is a box.
#[test]
fn a_macro_is_its_definition() {
    let workspace = MacroWorkspace {
        macros: vec![
            defined("events_of", &["host"], "index=main h=$host$"),
            defined("allowed", &[], "search NOT u=svc OR u=root"),
        ]
        .into(),
        ..MacroWorkspace::default()
    };
    let tenant = Tenant {
        name: "one".to_owned(),
        app: "search".to_owned(),
    };
    let macros = Some(Macros {
        workspace: &workspace,
        tenant: &tenant,
        catalogue: &|_| Vec::new(),
    });
    let search = "`events_of(web1)` | `allowed` | stats count by u";
    let known = lower(search, &Context { macros, zone: None }).unwrap();
    assert_eq!(known.gave_up, None);
    let known = known.module.write();
    assert!(!known.contains("\"box\""), "{known}");
    assert!(known.contains("\"via\""), "{known}");
    assert!(known.contains("\"web1\""), "{known}");

    let unknown = lower(search, &Context::default()).unwrap();
    assert_eq!(unknown.gave_up, None);
    let unknown = unknown.module.write();
    assert!(unknown.contains("\"unresolved\""), "{unknown}");
}

/// A test right before a macro that writes nothing is where the test is, and
/// not over the call too.
#[test]
fn a_test_ends_before_an_empty_macro() {
    let workspace = MacroWorkspace {
        macros: vec![defined("nothing", &[], "")].into(),
        ..MacroWorkspace::default()
    };
    let tenant = Tenant {
        name: "one".to_owned(),
        app: "search".to_owned(),
    };
    let macros = Some(Macros {
        workspace: &workspace,
        tenant: &tenant,
        catalogue: &|_| Vec::new(),
    });
    let search = "index=main u=bob`nothing` | stats count";
    let lowered = lower(search, &Context { macros, zone: None }).unwrap();
    let module = lowered.module.write();
    assert!(module.contains("\"at\":[11,16]"), "{module}");
    assert!(!module.contains("\"at\":[11,25]"), "{module}");
}

/// A zone is a name of the IANA database. Another text says nothing, so the
/// zone is open, as without one: `PST` is no name, and `GMT-8` is 8 hours ahead
/// of UTC to a POSIX system.
#[test]
fn a_zone_with_no_name_is_open() {
    let written = |zone| {
        let context = Context { macros: None, zone };
        let search = "index=main | eval d=strftime(_time, \"%F\")";
        lower(search, &context).unwrap().module.write()
    };
    assert!(written(Some("Asia/Kolkata")).contains("Asia/Kolkata"));
    for other in ["PST", "GMT-8", "-8", ""] {
        assert_eq!(written(Some(other)), written(None), "{other}");
    }
}

/// `eval "a{f}"=1` sets the field that `a` and the value of `f` name, so
/// which one is not known (measured).
#[test]
fn a_field_named_by_a_value_is_a_box() {
    for search in [
        "index=main | eval \"a{f}\"=1",
        "index=main | eval b=1, \"{f}\"=2",
    ] {
        let lowered = lower(search, &Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = lowered.module.write();
        assert!(module.contains("\"box\""), "{module}");
        assert!(!module.contains("{f}\","), "{module}");
    }
}

fn levels(of: &serde_json::Value) -> usize {
    match of {
        serde_json::Value::Array(all) => 1 + all.iter().map(levels).max().unwrap_or(0),
        serde_json::Value::Object(all) => 1 + all.values().map(levels).max().unwrap_or(0),
        _ => 0,
    }
}

/// `opentide-mir` reads 64 levels. A long search stays under them, by plans
/// of their own for its stages and a box for an expression that nests more.
#[test]
fn a_long_search_nests_little() {
    let of = |join: &str, one: fn(usize) -> String| (0..70).map(one).collect::<Vec<_>>().join(join);
    for search in [
        format!("index=main | eval x={}", of("+", |i| format!("f{i}"))),
        format!("index=main | eval x={}", of(".", |i| format!("f{i}"))),
        format!("index=main | eval {}", of(", ", |i| format!("x=x+{i}"))),
        format!("index=main {}", of(" ", |i| format!("| eval x=x+{i}"))),
        format!("index=main | where {}", of(" XOR ", |i| format!("f{i}=1"))),
        format!("index=main | where {}", of(" OR ", |i| format!("f{i}=1"))),
        format!(
            "index=main | eval x={}f{}",
            "lower(".repeat(50),
            ")".repeat(50)
        ),
    ] {
        let lowered = lower(&search, &Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = serde_json::from_str(&lowered.module.write()).unwrap();
        assert!(
            levels(&module) <= 64,
            "{} levels: {search}",
            levels(&module)
        );
    }
}

/// Without the user's zone, where a day begins is open.
#[test]
fn a_zone_nobody_gave_is_open() {
    let search = "index=main | bin _time span=1d | stats count by _time";
    let of = |zone| {
        let context = Context { macros: None, zone };
        lower(search, &context).unwrap().module.write()
    };
    assert!(of(None).contains("spl:zone"), "{}", of(None));
    assert!(!of(Some("Europe/Paris")).contains("spl:zone"));
}
