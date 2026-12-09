//! A comment never changes SPL's findings, in the lints that need a declared
//! workspace as well (#2803): `spl_dataset_not_declared` reads `sourcetype=`
//! values and `spl_unknown_datamodel*` the data model of `tstats` and `from
//! datamodel`, both with scans of their own. `opentide-spl`'s
//! `tests/comment_trivia.rs` holds the lints that fire without a declaration.
//! One test: the declared datasets are process-wide.

use opentide_analysis::{AnalyzeRequest, Catalog, MemoryWorkspace, analyze, install_catalog};
use opentide_core::LanguageId;

const SPLUNK: &str = r#"[[logsources]]
name = "WinEventLog:Security"
description = "Domain controller security log."
system = "splunk"
"#;

const COMMENT: &str = "```note```";

/// The findings as (code, suggestion), sorted: where a comment sits moves the ranges, not these.
fn findings(text: &str) -> Vec<(String, Option<String>)> {
    let host = MemoryWorkspace {
        files: vec![("a.spl".into(), text.into())],
    };
    let mut found: Vec<_> = analyze(
        &host,
        AnalyzeRequest {
            uri: "a.spl".into(),
            language: LanguageId::Spl,
            text: text.into(),
        },
    )
    .diagnostics
    .into_iter()
    .map(|d| (d.code, d.suggestion))
    .collect();
    found.sort();
    found
}

#[test]
fn comments_never_change_the_findings_of_the_declared_and_data_model_lints() {
    install_catalog(&Catalog {
        visibility: Some(SPLUNK.to_string()),
        ..Catalog::default()
    })
    .unwrap();
    let queries = [
        "sourcetype=syslog",
        "index=a sourcetype=syslog OR sourcetype=WinEventLog:Security | stats count",
        "sourcetype = syslog",
        "sourcetype != syslog",
        "sourcetype IN (syslog, WinEventLog:Security) | head 1",
        "NOT sourcetype=syslog sourcetype=other",
        "| tstats count where sourcetype=syslog by host",
        "| tstats count from datamodel=Endpoint.Processes by Processes.proces_name",
        "| tstats count from datamodel=Endpont.Processes by Processes.process_name",
        "| tstats count from datamodel = Endpont.Processes",
        "| from datamodel:Endpont.Processes | stats count",
        "| from datamodel Endpont.Processes",
        "| tstats count from datamodel=Endpoint.Processes where nodename = Endpoint.Processes by Processes.proces_name",
        "| datamodel Endpont Processes search",
        // #2842: a comment glued to `datamodel`, and a line break before `=`.
        "| from datamodel```note``` Endpont.Processes",
        "| from datamodel```note```:Endpont.Processes",
        "| from datamodel```note```=Endpont.Processes",
        "sourcetype\n=syslog",
        "sourcetype\r\n!=syslog | head 1",
        "sourcetype\tIN (syslog)",
        "sourcetype\n\n= syslog",
    ];
    let mut firing = 0;
    for query in queries {
        let base = findings(query);
        // A line break or a tab is a blank (#2842): the same text with each turned into a space
        // has the same findings.
        assert_eq!(
            base,
            findings(&query.replace(['\n', '\r', '\t'], " ")),
            "{query:?} differs from its text with blanks for line breaks"
        );
        firing += usize::from(
            base.iter()
                .any(|(code, _)| code == "spl_dataset_not_declared" || code.contains("datamodel")),
        );
        let mut variants = vec![
            format!("{COMMENT}{query}"),
            format!("{query}\n{COMMENT}"),
            format!("{COMMENT}\n{query}\n{COMMENT}"),
        ];
        for (at, c) in query.char_indices() {
            // Not inside a two-character operator (`!=`), which blanks split as well.
            let splits = c == '='
                && query
                    .get(..at)
                    .is_some_and(|before| before.ends_with(['!', '<', '>', '=']));
            if matches!(c, ' ' | '|' | '=' | ',' | '(' | ')') && !splits {
                let mut inside = query.to_owned();
                inside.insert_str(at, &format!(" {COMMENT} "));
                variants.push(inside);
            }
        }
        for variant in variants {
            // The control: the same text with the comment turned into blanks.
            let blank = variant.replace(COMMENT, &" ".repeat(COMMENT.len()));
            let blanked = findings(&blank);
            assert_eq!(
                findings(&variant),
                blanked,
                "{variant:?} differs from its blanked text"
            );
            assert_eq!(blanked, base, "{query:?} became {blank:?} (blanks)");
        }
    }
    // Not vacuous for the line break: the undeclared sourcetype is a finding across it.
    assert!(
        findings("sourcetype\n=syslog")
            .iter()
            .any(|(code, _)| code == "spl_dataset_not_declared")
    );
    // The test would be vacuous where nothing fires.
    assert!(firing >= 8, "{firing} of the queries have a finding");
}
