//! `setup ci --hygiene` (#hygiene): the nightly hygiene pipeline each
//! provider gets, and, on GitLab, that a scheduled pipeline runs the hygiene
//! job alone, never a deploy.

#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken case is a failure"
)]

use indexmap::IndexMap;
use opentide_compile::Json;
use opentide_compile::ci::{HYGIENE_RUN, Options, Provider, hygiene, render, render_hygiene};

fn options(provider: Provider, hygiene: bool) -> Options {
    let mut credentials = IndexMap::new();
    credentials.insert(
        "sentinel".to_owned(),
        vec!["AZURE_CLIENT_SECRET".to_owned()],
    );
    Options {
        provider,
        platforms: vec!["sentinel".into()],
        staging: true,
        inflight: true,
        sharing: true,
        lint_changed: false,
        explorer_pages: false,
        python_version: "3.12".into(),
        opentide_version: "1.0.0".into(),
        default_branch: "main".into(),
        docs_output: "docs".into(),
        rules_folder: "objects/rules".into(),
        credentials,
        sharing_credentials: Vec::new(),
        variable_groups: Vec::new(),
        app_token: false,
        prune: true,
        hygiene,
        user_region: None,
    }
}

fn data(text: &str) -> Json {
    let document = opentide_schema::node::load(text).unwrap_or_else(|error| {
        panic!("not YAML: {error:?}\n{text}");
    });
    Json::from_node(document.root_node().unwrap())
}

#[test]
fn github_and_azure_get_a_scheduled_pipeline_of_their_own() {
    for (provider, path) in [
        (Provider::GitHub, ".github/workflows/opentide-hygiene.yml"),
        (Provider::Azure, "opentide-hygiene.yml"),
    ] {
        let (written, text) = render_hygiene(&options(provider, true)).unwrap().unwrap();
        assert_eq!(written, path);
        assert!(hygiene(&text), "{text}");
        assert!(
            text.contains("opentide --json hygiene --format markdown"),
            "{text}"
        );
        assert!(text.contains("AZURE_CLIENT_SECRET"), "{text}");
        let document = data(&text);
        match provider {
            Provider::GitHub => {
                let on = document.get("on").unwrap();
                assert!(on.get("schedule").is_some(), "{text}");
                assert!(
                    on.get("push").is_none() && on.get("pull_request").is_none(),
                    "{text}"
                );
                let job = document.get("jobs").unwrap().get("hygiene").unwrap();
                assert_eq!(
                    job.get("environment").and_then(Json::as_str),
                    Some("production")
                );
                assert_eq!(
                    document
                        .get("permissions")
                        .unwrap()
                        .get("issues")
                        .and_then(Json::as_str),
                    Some("write")
                );
            }
            _ => {
                assert_eq!(document.get("trigger").and_then(Json::as_str), Some("none"));
                assert_eq!(document.get("pr").and_then(Json::as_str), Some("none"));
                assert!(document.get("schedules").is_some(), "{text}");
            }
        }
        // The main pipeline records the flag, so a regenerate keeps it.
        assert!(hygiene(&render(&options(provider, true)).unwrap()));
    }
}

#[test]
fn without_hygiene_nothing_changes() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        assert!(render_hygiene(&options(provider, false)).unwrap().is_none());
        let text = render(&options(provider, false)).unwrap();
        assert!(!text.contains("hygiene"), "{text}");
    }
    // GitLab keeps its job in the main pipeline.
    assert!(
        render_hygiene(&options(Provider::GitLab, true))
            .unwrap()
            .is_none()
    );
}

#[test]
fn a_gitlab_schedule_runs_the_hygiene_job_alone() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let document = data(&text);
    let schedule_never = |rules: &Json| {
        rules.as_array().unwrap().first().is_some_and(|rule| {
            rule.get("if").and_then(Json::as_str) == Some("$CI_PIPELINE_SOURCE == \"schedule\"")
                && rule.get("when").and_then(Json::as_str) == Some("never")
        })
    };
    let jobs: Vec<(&String, &Json)> = document
        .as_object()
        .unwrap()
        .iter()
        .filter(|(_, value)| value.get("stage").is_some())
        .collect();
    assert!(
        jobs.iter()
            .any(|(name, _)| name.as_str() == "deploy_production")
    );
    for (name, job) in &jobs {
        let rules = job
            .get("rules")
            .unwrap_or_else(|| panic!("{name} has no rules"));
        if name.as_str() == "hygiene" {
            let only = rules.as_array().unwrap();
            assert_eq!(only.len(), 1);
            assert_eq!(
                only[0].get("if").and_then(Json::as_str),
                Some("$CI_PIPELINE_SOURCE == \"schedule\" && $OPENTIDE_HYGIENE == \"true\"")
            );
        } else {
            assert!(
                schedule_never(rules),
                "{name} runs in a scheduled pipeline:\n{text}"
            );
        }
    }
    let script = document.get("hygiene").unwrap().get("script").unwrap();
    let script = script.as_array().unwrap()[0].as_str().unwrap();
    assert!(script.starts_with(HYGIENE_RUN), "{script}");
    assert!(script.contains("OPENTIDE_HYGIENE_TOKEN"), "{script}");
    assert!(script.trim_end().ends_with("exit \"$code\""), "{script}");
    // A schedule without the variable starts nothing.
    let workflow = document.get("workflow").unwrap().get("rules").unwrap();
    assert!(schedule_never(&Json::Array(
        workflow.as_array().unwrap()[1..].to_vec()
    )));
}
