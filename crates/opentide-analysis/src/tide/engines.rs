//! The query-engine registry (#1953): one [`QueryEngine`] per query
//! language, keyed by its [`LanguageId`].
//!
//! Crates above opentide-analysis read it as `opentide_analysis::engines`. A
//! new query language adds its engine to [`ENGINES`], and a dispatcher that
//! looks the language up here needs no new arm.

use opentide_core::LanguageId;
use opentide_highlight::QueryEngine;

/// Every query language's engine, one per [`LanguageId`]. Tide YAML and the
/// configuration files are documents, not queries: they have none.
pub static ENGINES: &[&dyn QueryEngine] = &[
    &opentide_kql::Engine,
    &opentide_spl::Engine,
    &opentide_esql::Engine,
    &opentide_eql::Engine,
    &opentide_kuery::Engine {
        lucene_parses: opentide_lucene::parses,
    },
    &opentide_lucene::Engine,
    &opentide_falco::Engine,
    &opentide_cql::Engine,
    &opentide_yara::Engine,
    &opentide_exabeam::Engine,
    &opentide_yaral::Engine,
    &opentide_datadog::Engine,
    &opentide_s1ql::Engine,
    &opentide_sigma::Engine,
];

/// The engine of `language`, or `None` for a language that is not a query
/// language (Tide YAML, a configuration file).
#[must_use]
pub fn engine(language: LanguageId) -> Option<&'static dyn QueryEngine> {
    ENGINES
        .iter()
        .copied()
        .find(|engine| engine.language() == language)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_language_has_one_engine_that_reads_it() {
        let mut seen = Vec::new();
        for registered in ENGINES {
            let language = registered.language();
            assert!(!seen.contains(&language), "{language:?} registered twice");
            assert!(
                LanguageId::QUERY_LANGUAGES.contains(&language),
                "{language:?} has an engine but is not a query language"
            );
            seen.push(language);
            let found = engine(language).map(QueryEngine::language);
            assert_eq!(found, Some(language));
        }
        for &language in LanguageId::QUERY_LANGUAGES {
            assert!(
                seen.contains(&language),
                "{language:?} has no engine in ENGINES"
            );
        }
        assert!(engine(LanguageId::TideYaml).is_none());
        assert!(engine(LanguageId::Config).is_none());
    }

    #[test]
    fn an_engine_analyses_as_its_crate_does() {
        let kql = engine(LanguageId::Kql).map(|e| e.analyze("NoSuchTable | take 1"));
        let direct = opentide_kql::analyze("NoSuchTable | take 1", opentide_kql::Dialect::Sentinel);
        assert_eq!(
            kql.map(|r| (r.diagnostics, r.tokens)),
            Some((direct.diagnostics, direct.tokens))
        );
        let kuery = engine(LanguageId::Kuery).map(|e| e.analyze("process.name: (a OR"));
        let direct = opentide_kuery::analyze("process.name: (a OR", opentide_lucene::parses);
        assert_eq!(
            kuery.map(|r| (r.diagnostics, r.tokens)),
            Some((direct.diagnostics, direct.tokens))
        );
    }

    /// Every query crate's `analyze` returns the one
    /// [`opentide_highlight::AnalyzeResult`] (#1953): a crate that declared
    /// a struct of its own would not compile here.
    #[test]
    fn every_crate_analyzes_into_the_shared_result() {
        use opentide_highlight::AnalyzeResult;
        let _: [AnalyzeResult; 11] = [
            opentide_cql::analyze(""),
            opentide_datadog::analyze(""),
            opentide_eql::analyze(""),
            opentide_esql::analyze(""),
            opentide_kql::analyze("", opentide_kql::Dialect::Sentinel),
            opentide_kuery::analyze("", opentide_lucene::parses),
            opentide_lucene::analyze(""),
            opentide_s1ql::analyze(""),
            opentide_spl::analyze(""),
            opentide_yara::analyze(""),
            opentide_yaral::analyze(""),
        ];
    }

    use opentide_highlight::{Profile, Setting};

    /// What `language`'s engine finds on each of `sources` under `setting`,
    /// as diagnostics and tokens.
    fn through(
        language: LanguageId,
        sources: &[&str],
        setting: Setting<'_>,
    ) -> Vec<(
        Vec<opentide_core::Diagnostic>,
        Vec<opentide_highlight::HighlightToken>,
    )> {
        sources
            .iter()
            .map(|source| {
                let r = engine(language).map(|e| e.analyze_for(source, &setting));
                let r = r.unwrap_or_default();
                (r.diagnostics, r.tokens)
            })
            .collect()
    }

    fn setting(platform: &str, profile: Profile) -> Setting<'_> {
        Setting {
            platform,
            profile,
            stack: None,
        }
    }

    /// Each engine maps a setting onto the dialect, profile and stack its
    /// crate takes, as `analyze_query` and Tide's injections chose them
    /// before they went through the trait (#1953). Each row names the
    /// behaviour its setting should get; [`assert_classes`] holds two rows
    /// with the same name to the same findings and two with different names
    /// to different ones, so the inputs tell every mapping apart.
    #[test]
    fn a_setting_selects_what_the_crate_takes() {
        kql_setting_is_mapped();
        lucene_setting_is_mapped();
        yara_setting_is_mapped();
        esql_setting_is_mapped();
        cql_exabeam_and_datadog_setting_is_mapped();
        yaral_setting_is_mapped();
        s1ql_setting_is_mapped();
        sigma_setting_is_mapped();
    }

    /// S1QL's profile: a hunt is a pipeline, and everything else a rule body.
    fn s1ql_setting_is_mapped() {
        let s1ql =
            ["event.type = 'Process Creation' AND src.process.name contains 'é😀' | limit 1"];
        let mut seen = Vec::new();
        for (profile, ctx, class) in [
            (Profile::File, opentide_s1ql::Context::RULE, "rule"),
            (Profile::Search, opentide_s1ql::Context::SEARCH, "search"),
            (Profile::Rule, opentide_s1ql::Context::RULE, "rule"),
        ] {
            let r = opentide_s1ql::analyze_with(s1ql[0], &ctx);
            assert_eq!(
                r.diagnostics.is_empty(),
                class == "search",
                "a pipe is a finding in a rule body only"
            );
            let direct = vec![(r.diagnostics, r.tokens)];
            for platform in ["", "sentinel_one"] {
                let found = through(LanguageId::S1ql, &s1ql, setting(platform, profile));
                assert_eq!(found, direct, "{platform} {profile:?}");
            }
            seen.push((class, direct));
        }
        assert_classes("s1ql", &seen);
    }

    /// KQL's dialect and profile.
    fn kql_setting_is_mapped() {
        use opentide_kql::{Dialect, Profile as Kql};
        let kql = [
            // Sentinel's rule refuses `search *`.
            "search * | where x == 'é😀' | take 1",
            // A Sentinel table Defender's catalog does not have.
            "SecurityEvent | where Account == 'é😀' | take 1",
            // A Defender table.
            "DeviceProcessEvents | where FileName == 'é😀' | take 1",
        ];
        let direct = |dialect: Dialect, profile: Option<Kql>| {
            kql.iter()
                .map(|source| {
                    let mut r = opentide_kql::analyze(source, dialect);
                    if let Some(profile) = profile {
                        opentide_kql::apply_profile(source, dialect, profile, &mut r.diagnostics);
                    }
                    (r.diagnostics, r.tokens)
                })
                .collect::<Vec<_>>()
        };
        let mut seen = Vec::new();
        // KQL's search profile adds nothing to `analyze` in any dialect, and
        // Defender's rule takes none of Sentinel's limits (`rule_findings`):
        // File, Search and Defender's Rule are the same checks, so they share
        // a class. File applies no profile, as `analyze_query` did.
        for (platform, dialect, classes) in [
            (
                "",
                Dialect::Sentinel,
                ["sentinel", "sentinel", "sentinel rule"],
            ),
            (
                "sentinel",
                Dialect::Sentinel,
                ["sentinel", "sentinel", "sentinel rule"],
            ),
            ("microsoft_defender", Dialect::Defender, ["defender"; 3]),
        ] {
            for ((profile, kql_profile), class) in [
                (Profile::File, None),
                (Profile::Search, Some(Kql::Search)),
                (Profile::Rule, Some(Kql::Rule)),
            ]
            .into_iter()
            .zip(classes)
            {
                let direct = direct(dialect, kql_profile);
                assert_eq!(
                    through(LanguageId::Kql, &kql, setting(platform, profile)),
                    direct,
                    "{platform} {profile:?}"
                );
                seen.push((class, direct));
            }
        }
        assert_classes("kql", &seen);
    }

    /// Lucene's dialect.
    fn lucene_setting_is_mapped() {
        let lucene = [
            "process.name:a* and 'é😀' AND cb_field:x",
            // Graylog refuses a leading wildcard.
            "message:*é😀",
        ];
        let mut seen = Vec::new();
        for (platform, dialect, class) in [
            ("", opentide_lucene::Dialect::Elastic, "elastic"),
            // Every platform but Carbon Black and Graylog is Elastic's.
            ("elastic", opentide_lucene::Dialect::Elastic, "elastic"),
            (
                "carbon_black_cloud",
                opentide_lucene::Dialect::CarbonBlack,
                "carbon black",
            ),
            ("graylog", opentide_lucene::Dialect::Graylog, "graylog"),
        ] {
            let direct: Vec<_> = lucene
                .iter()
                .map(|source| {
                    let r = opentide_lucene::analyze_with(source, dialect);
                    (r.diagnostics, r.tokens)
                })
                .collect();
            let found = through(
                LanguageId::Lucene,
                &lucene,
                setting(platform, Profile::Rule),
            );
            assert_eq!(found, direct, "{platform}");
            seen.push((class, direct));
        }
        assert_classes("lucene", &seen);
    }

    /// YARA's dialect.
    fn yara_setting_is_mapped() {
        let yara = [
            "rule é { strings: $a = \"😀\" condition: $a and pe.is_dll() }",
            // HarfangLab knows a fixed set of contexts.
            "rule a { meta: context = \"nowhere\" condition: true }",
        ];
        let mut seen = Vec::new();
        // A platform with no YARA dialect checks as a raw `.yar` file does.
        for (platform, class) in [
            ("", "no dialect"),
            ("sentinel", "no dialect"),
            ("harfanglab", "harfanglab"),
            ("bitdefender", "bitdefender"),
        ] {
            let ctx = opentide_yara::Dialect::for_platform(platform)
                .map(opentide_yara::Context::for_profile)
                .unwrap_or_default();
            let direct: Vec<_> = yara
                .iter()
                .map(|source| {
                    let r = opentide_yara::analyze_with(source, &ctx);
                    (r.diagnostics, r.tokens)
                })
                .collect();
            let found = through(LanguageId::Yara, &yara, setting(platform, Profile::Search));
            assert_eq!(found, direct, "{platform}");
            seen.push((class, direct));
        }
        assert_classes("yara", &seen);
    }

    /// ES|QL's stack.
    fn esql_setting_is_mapped() {
        let esql = [
            "FROM logs-* | WHERE a == \"é😀\" | LOOKUP JOIN x ON a",
            // FORK is new in 9.1.
            "FROM logs-* | FORK (WHERE a == \"é😀\") (WHERE b > 1)",
            // DAY is new in 9.6, the newest line: serverless has it.
            "ROW d = DAY(NOW()) // é😀",
        ];
        let mut seen = Vec::new();
        // A stack that does not parse is no stack.
        for (stack, class) in [
            (None, "every stack"),
            (Some("nine"), "every stack"),
            (Some("8.19"), "8.19"),
            (Some("9.5"), "9.5"),
            (Some("serverless"), "serverless"),
        ] {
            let target = stack.and_then(opentide_esql::StackTarget::parse);
            let direct: Vec<_> = esql
                .iter()
                .map(|source| {
                    let r = opentide_esql::analyze_with(source, target);
                    (r.diagnostics, r.tokens)
                })
                .collect();
            let found = through(
                LanguageId::Esql,
                &esql,
                Setting {
                    stack,
                    ..Setting::default()
                },
            );
            assert_eq!(found, direct, "{stack:?}");
            seen.push((class, direct));
        }
        assert_classes("esql", &seen);
    }

    /// CQL's, Exabeam's and Datadog's profile.
    fn cql_exabeam_and_datadog_setting_is_mapped() {
        // CQL, Exabeam and Datadog have no file profile: a file is checked
        // as a search, the crate's default.
        let cql = [
            "correlate(A: { #event_simpleName=UserLogon }, B: { #event_simpleName=ProcessRollup2 | aid <=> A.aid }, within=10m) | groupBy(aid) // é😀",
        ];
        let mut seen = Vec::new();
        for (profile, ctx, class) in [
            (Profile::File, opentide_cql::Profile::default(), "search"),
            (Profile::Search, opentide_cql::Profile::default(), "search"),
            (
                Profile::Rule,
                opentide_cql::Profile::CORRELATION_RULE,
                "rule",
            ),
        ] {
            let r = opentide_cql::analyze_with(cql[0], &ctx);
            let direct = vec![(r.diagnostics, r.tokens)];
            assert_eq!(through(LanguageId::Cql, &cql, setting("", profile)), direct);
            seen.push((class, direct));
        }
        assert_classes("cql", &seen);

        let exabeam = ["activity_type:\"process-create\" | select user // é😀"];
        let mut seen = Vec::new();
        for (profile, ctx, class) in [
            (Profile::File, opentide_exabeam::Context::SEARCH, "search"),
            (Profile::Search, opentide_exabeam::Context::SEARCH, "search"),
            (Profile::Rule, opentide_exabeam::Context::RULE, "rule"),
        ] {
            let r = opentide_exabeam::analyze_with(exabeam[0], &ctx);
            let direct = vec![(r.diagnostics, r.tokens)];
            let found = through(LanguageId::Exabeam, &exabeam, setting("", profile));
            assert_eq!(found, direct);
            seen.push((class, direct));
        }
        assert_classes("exabeam", &seen);

        let datadog = ["*:é😀 #name source:windows"];
        let mut seen = Vec::new();
        for (profile, ctx, class) in [
            (Profile::File, opentide_datadog::Context::SEARCH, "search"),
            (Profile::Search, opentide_datadog::Context::SEARCH, "search"),
            (Profile::Rule, opentide_datadog::Context::RULE, "rule"),
        ] {
            let r = opentide_datadog::analyze_with(datadog[0], &ctx);
            let direct = vec![(r.diagnostics, r.tokens)];
            let found = through(LanguageId::Datadog, &datadog, setting("", profile));
            assert_eq!(found, direct);
            seen.push((class, direct));
        }
        assert_classes("datadog", &seen);
    }

    /// YARA-L's profile.
    fn yaral_setting_is_mapped() {
        let yaral = [
            "$e.metadata.event_type = \"PROCESS_LAUNCH\" and $e.principal.hostname = \"é😀\"",
            // A file reads a `rule` header as a rule, which needs `meta`; a
            // search does not.
            "rule r { events: $e.principal.hostname = \"é😀\" condition: $e }",
        ];
        let mut seen = Vec::new();
        for (profile, ctx, class) in [
            (Profile::File, opentide_yaral::Context::FILE, "file"),
            (Profile::Search, opentide_yaral::Context::SEARCH, "search"),
            (Profile::Rule, opentide_yaral::Context::SECTIONS, "sections"),
        ] {
            let direct: Vec<_> = yaral
                .iter()
                .map(|source| {
                    let r = opentide_yaral::analyze_with(source, &ctx);
                    (r.diagnostics, r.tokens)
                })
                .collect();
            let found = through(LanguageId::Yaral, &yaral, setting("", profile));
            assert_eq!(found, direct);
            seen.push((class, direct));
        }
        assert_classes("yaral", &seen);
    }

    /// Sigma's dialect: the platform `harfanglab` reads the HarfangLab catalogue, any other the
    /// standard taxonomy; a profile changes nothing.
    fn sigma_setting_is_mapped() {
        use opentide_sigma::Dialect;
        // An unknown field is a hint in the standard dialect and a warning in HarfangLab's.
        let sigma = [
            "title: é😀\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    Imagee: 'é😀'\n  condition: selection\n",
        ];
        let mut seen = Vec::new();
        for (platform, dialect, class) in [
            ("", Dialect::Standard, "standard"),
            ("sentinel", Dialect::Standard, "standard"),
            ("harfanglab", Dialect::HarfangLab, "harfanglab"),
        ] {
            for profile in [Profile::File, Profile::Search, Profile::Rule] {
                let direct: Vec<_> = sigma
                    .iter()
                    .map(|source| {
                        let r = opentide_sigma::analyze(source, dialect);
                        (r.diagnostics, r.tokens)
                    })
                    .collect();
                let found = through(LanguageId::Sigma, &sigma, setting(platform, profile));
                assert_eq!(found, direct, "{platform} {profile:?}");
                seen.push((class, direct));
            }
        }
        assert_classes("sigma", &seen);
    }

    /// Two settings of `language` in the same class give the same findings,
    /// and two in different classes give different ones: a mapping onto the
    /// wrong dialect, profile or stack fails the comparisons above.
    fn assert_classes<T: PartialEq + std::fmt::Debug>(language: &str, seen: &[(&str, T)]) {
        for (i, (class, found)) in seen.iter().enumerate() {
            for (other_class, other) in &seen[i + 1..] {
                if class == other_class {
                    assert_eq!(found, other, "{language}: {class} gives two results");
                } else {
                    assert_ne!(
                        found, other,
                        "{language}: {class} and {other_class} give the same findings"
                    );
                }
            }
        }
    }

    /// Queries that parse and that do not, in every query language, with
    /// non-ASCII text.
    const EDITOR_SAMPLES: &[&str] = &[
        "",
        "é 😀",
        "SecurityEvent | where Account == 'é😀' | summarize count() by bin(",
        "index=main user=\"é😀\" | stats count by (",
        "FROM logs-* | WHERE user.name == \"é😀\" | EVAL x = CONCAT(",
        "process where process.name : \"é😀\" and (",
        "process.name: \"é😀\" and (a OR",
        "#event_simpleName=ProcessRollup2 user=\"é😀\" | count(",
        "spawned_process and proc.name = \"é😀\" and (",
        "rule r { strings: $a = \"é😀\" condition: uint16(0) == 0x5a4d and $a }",
        "rule r { events: $e.principal.user.userid = \"é😀\" condition: $e }",
        "activity_type:\"é😀\" AND (",
        "@usr.name:\"é😀\" AND (service:web OR",
        "event.type = 'é😀' AND src.process.name contains (",
    ];

    /// An engine's `highlight` gives the tokens its analysis gives, whether
    /// it overrides the default (YARA, YARA-L, Exabeam, Datadog) or not.
    #[test]
    fn highlight_is_the_analysis_tokens() {
        for registered in ENGINES {
            for source in EDITOR_SAMPLES {
                assert_eq!(
                    registered.highlight(source),
                    registered.analyze(source).tokens,
                    "{:?}: {source:?}",
                    registered.language()
                );
            }
        }
    }

    /// The editor hooks call what the language's crate offers, under the
    /// dialect the setting's platform names, as `opentide_analysis`'s
    /// matches did before they went through the trait (#1953).
    #[test]
    fn editor_hooks_answer_as_the_crate_does() {
        fn at(source: &str) -> impl Iterator<Item = usize> + use<'_> {
            (0..=source.len()).filter(move |&i| source.is_char_boundary(i))
        }
        for platform in ["", "sentinel", "microsoft_defender"] {
            let hooks = engine(LanguageId::Kql);
            let setting = setting(platform, Profile::File);
            let dialect = opentide_kql::Dialect::for_platform(platform);
            for source in EDITOR_SAMPLES {
                for offset in at(source) {
                    let e = hooks.map(|e| {
                        (
                            e.hover(source, offset, &setting),
                            e.completions(source, offset, &setting),
                            e.signature_help(source, offset, &setting),
                        )
                    });
                    let direct = (
                        opentide_kql::hover(source, offset, dialect),
                        opentide_kql::completions(source, offset, dialect),
                        opentide_kql::signature_help(source, offset, dialect),
                    );
                    assert_eq!(e, Some(direct), "kql {platform}: {source:?} at {offset}");
                }
            }
        }
        for platform in ["", "elastic", "carbon_black_cloud", "graylog"] {
            let setting = setting(platform, Profile::File);
            let dialect = opentide_lucene::Dialect::for_platform(platform);
            for source in EDITOR_SAMPLES {
                for offset in at(source) {
                    let e = engine(LanguageId::Lucene).map(|e| {
                        (
                            e.hover(source, offset, &setting),
                            e.completions(source, offset, &setting),
                            e.signature_help(source, offset, &setting),
                        )
                    });
                    // What the removed arms called: `hover` and
                    // `completions` in the Elastic dialect.
                    let direct = if dialect == opentide_lucene::Dialect::Elastic {
                        (
                            opentide_lucene::hover(source, offset),
                            opentide_lucene::completions(source, offset),
                            None,
                        )
                    } else {
                        (
                            opentide_lucene::hover_dialect(source, offset, dialect),
                            opentide_lucene::completions_dialect(source, offset, dialect),
                            None,
                        )
                    };
                    assert_eq!(e, Some(direct), "lucene {platform}: {source:?} at {offset}");
                }
            }
        }
        let none = Setting::default();
        let ctx = opentide_falco::Context::default();
        for source in EDITOR_SAMPLES {
            for offset in at(source) {
                let e = engine(LanguageId::Falco).map(|e| {
                    (
                        e.hover(source, offset, &none),
                        e.completions(source, offset, &none),
                    )
                });
                let direct = (
                    opentide_falco::hover(source, offset, &ctx),
                    opentide_falco::completions(source, offset, &ctx),
                );
                assert_eq!(e, Some(direct), "falco: {source:?} at {offset}");
                let e = engine(LanguageId::Yara).map(|e| {
                    (
                        e.hover(source, offset, &none),
                        e.completions(source, offset, &none),
                        e.signature_help(source, offset, &none),
                    )
                });
                let direct = (
                    opentide_yara::editor::hover(source, offset),
                    opentide_yara::editor::completions(source, offset),
                    opentide_yara::editor::signature_help(source, offset),
                );
                assert_eq!(e, Some(direct), "yara: {source:?} at {offset}");
            }
        }
    }

    /// Falco's and Exabeam's `analyze` return the one
    /// [`opentide_highlight::AnalyzeResult`] (#1953), as the other query
    /// crates' do: a crate that declared a struct of its own would not
    /// compile here.
    #[test]
    fn falco_and_exabeam_analyze_into_the_shared_result() {
        use opentide_highlight::AnalyzeResult;
        let _: [AnalyzeResult; 2] = [opentide_falco::analyze(""), opentide_exabeam::analyze("")];
    }
}
