use super::*;
use crate::assist::*;
use crate::catalog::*;
use opentide_core::{CompletionKind, Diagnostic, codes};
use serde::Deserialize;

fn commands_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/spl/commands.toml")
}
fn fields_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/spl/fields.toml")
}
fn datamodels_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/spl/datamodels.toml")
}
fn macros_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/spl/macros.toml")
}
fn options_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/spl/command-options.toml")
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CommandsFile {
    commands: Vec<CommandRow>,
    #[serde(default)]
    functions: Vec<FunctionRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FieldsFile {
    fields: Vec<FieldRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DatamodelsFile {
    #[serde(default)]
    models: Vec<String>,
    datamodels: Vec<DatamodelRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MacrosFile {
    macros: Vec<MacroRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OptionsFile {
    options: Vec<CommandOption>,
}

/// What the build stored is the whole-file parse, field for field (#1743).
#[test]
fn the_stored_catalogs_are_the_whole_files() {
    let (commands, functions, fields, datamodels, extra_models, macros, options) = model();
    let whole: CommandsFile = toml::from_str(commands_toml()).unwrap();
    assert_eq!(format!("{commands:?}"), format!("{:?}", whole.commands));
    assert_eq!(format!("{functions:?}"), format!("{:?}", whole.functions));
    let whole: FieldsFile = toml::from_str(fields_toml()).unwrap();
    assert_eq!(format!("{fields:?}"), format!("{:?}", whole.fields));
    let whole: DatamodelsFile = toml::from_str(datamodels_toml()).unwrap();
    assert_eq!(format!("{datamodels:?}"), format!("{:?}", whole.datamodels));
    assert_eq!(extra_models, whole.models);
    let whole: MacrosFile = toml::from_str(macros_toml()).unwrap();
    assert_eq!(format!("{macros:?}"), format!("{:?}", whole.macros));
    let whole: OptionsFile = toml::from_str(options_toml()).unwrap();
    assert_eq!(format!("{options:?}"), format!("{:?}", whole.options));
}

/// #179: tree-sitter's `prev_sibling()` cycled between a MISSING `)` and a
/// zero-width node, so `analyze` never returned on this query.
#[test]
fn a_recovered_tree_with_zero_width_nodes_does_not_hang_analysis() {
    let query = "index=main | eval s=case(bytes>1, 1, true((), 0), t=if(us lik\r\ne \"a%\", 1,";
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let result = analyze(query);
        let _ = done.send(result.diagnostics.len());
    });
    let found = finished
        .recv_timeout(std::time::Duration::from_secs(10))
        .expect("analyze returned within 10 s");
    assert!(found > 0, "the broken query is reported");
}

#[test]
fn a_query_that_parses_clean_has_its_tree_and_a_broken_one_none() {
    let source = "index=main sourcetype=\"wineventlog\" | stats count by host";
    let root = syntax_tree(source).expect("a clean query has a tree");
    assert_eq!(root.kind(), SyntaxKind::SOURCE_FILE);
    assert_eq!(root.text().to_string(), source);
    // the pipe is the tree's, read off it, not off the text
    assert_eq!(
        root.descendants_with_tokens()
            .filter(|element| element.kind() == SyntaxKind::PIPE)
            .count(),
        1
    );
    for broken in ["", "index=main | stats count by (", "index=main | eval x="] {
        assert!(!parses(broken), "{broken}");
        assert_eq!(syntax_tree(broken), None, "{broken}");
    }
}

#[test]
fn catalog_has_core_commands() {
    let c = Catalog::load();
    for name in ["search", "where", "eval", "stats", "rex", "tstats"] {
        assert!(c.command(name).is_some(), "{name}");
    }
}

#[test]
fn unknown_command_is_not_silent() {
    let r = analyze("index=main | bogus foo=bar | head 1");
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == codes::SPL_UNKNOWN_COMMAND && d.message.contains("bogus")),
        "{:?}",
        r.diagnostics
    );
}

fn unknown_commands(src: &str) -> Vec<Diagnostic> {
    analyze(src)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::SPL_UNKNOWN_COMMAND)
        .collect()
}

#[test]
fn unknown_command_is_a_warning_an_app_may_explain() {
    let found = unknown_commands("index=a | mispsearch field=user");
    assert_eq!(found.len(), 1, "{found:?}");
    let d = &found[0];
    assert_eq!(d.severity, opentide_core::Severity::Warning, "{d:?}");
    assert_eq!(
        d.message,
        "'mispsearch' is not a command opentide knows; if an app on the search head provides it, set `spl_unknown_command = \"info\"` under `[queries.codes]` in lint.toml"
    );
}

#[test]
fn misspelt_command_keeps_its_suggestion() {
    let found = unknown_commands("index=a | stast count");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].suggestion.as_deref(), Some("stats"), "{found:?}");
    // One edit from a known command is a typo Splunk rejects.
    assert_eq!(found[0].severity, opentide_core::Severity::Error);
    assert_eq!(
        found[0].message,
        "'stast' is not a command opentide knows; it looks like a misspelt known command, so check the spelling"
    );
    let typo = unknown_commands("index=a | statz count");
    assert_eq!(typo.len(), 1, "{typo:?}");
    assert_eq!(typo[0].severity, opentide_core::Severity::Error, "{typo:?}");
    assert_eq!(typo[0].suggestion.as_deref(), Some("stats"));
    // Two swaps are still one typo, and the error names the command.
    let swaps = unknown_commands("index=a | tsast count");
    assert_eq!(
        swaps[0].severity,
        opentide_core::Severity::Error,
        "{swaps:?}"
    );
    assert_eq!(swaps[0].suggestion.as_deref(), Some("stats"), "{swaps:?}");
    // Further away it may be an app's command: a warning, still with a
    // hint while the shared rule finds one (two edits in a long name).
    let far = unknown_commands("index=a | evntstatss count");
    assert_eq!(far[0].severity, opentide_core::Severity::Warning, "{far:?}");
    assert_eq!(far[0].suggestion.as_deref(), Some("eventstats"), "{far:?}");
    // Two edits side by side in a six-letter name: a warning (not one
    // typo), still with its hint (a third of the word, two edits).
    let short = unknown_commands("index=a | stattz count");
    assert_eq!(
        short[0].severity,
        opentide_core::Severity::Warning,
        "{short:?}"
    );
    assert_eq!(short[0].suggestion.as_deref(), Some("stats"), "{short:?}");
    // Three edits in a five-letter name: no hint.
    let far = unknown_commands("index=a | xtatzz count");
    assert_eq!(far[0].suggestion, None, "{far:?}");
}

#[test]
fn one_typo_is_one_edit_or_swapped_neighbours() {
    assert!(!one_typo("stats", "stats"));
    assert!(one_typo("stats", "stast"));
    assert!(one_typo("stats", "tsast"));
    assert!(one_typo("stats", "tsats"));
    assert!(one_typo("stats", "statz"));
    assert!(one_typo("stats", "stat"));
    assert!(one_typo("stats", "sstats"));
    // Two edits, one of them not a swap: not one typo.
    assert!(!one_typo("stats", "tsatz"));
    assert!(!one_typo("stats", "stattz"));
    assert!(!one_typo("stats", "sats1"));
    assert!(!one_typo("", "abc"));
    assert!(!one_typo("head", "tail"));
    assert!(only_swaps("abcd", "badc"));
    assert!(!only_swaps("abc", "cba"));
    assert!(!only_swaps("abc", "ab"));
}

#[test]
fn mltk_commands_are_catalogued_as_an_app() {
    let c = Catalog::load();
    for name in [
        "fit",
        "apply",
        "score",
        "summary",
        "listmodels",
        "deletemodel",
    ] {
        let row = c.command(name).unwrap_or_else(|| panic!("{name}"));
        assert_eq!(row.app.as_deref(), Some("MLTK"), "{name}");
    }
    assert!(c.command("stats").unwrap().app.is_none());
    for src in [
        "index=a | apply m",
        "index=a | fit LinearRegression y from x into m",
        "| listmodels",
    ] {
        let r = analyze(src);
        assert!(
            !r.diagnostics
                .iter()
                .any(|d| d.code == codes::SPL_UNKNOWN_COMMAND),
            "{src}: {:?}",
            r.diagnostics
        );
    }
    let h = hover("index=a | apply m", 11).expect("hover");
    assert!(h.contains("MLTK"), "{h}");
}

#[test]
fn recovery_fragments_are_not_unknown_commands() {
    // The stray `=` breaks the stats by-list; recovery strands `head`,
    // `x` and `y`, none of which is in command position.
    let src = "index=a | stats count by host , , = head x y";
    let r = analyze(src);
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == codes::SPL_PARSE_ERROR),
        "{:?}",
        r.diagnostics
    );
    assert!(unknown_commands(src).is_empty(), "{:?}", r.diagnostics);
}

#[test]
fn unknown_command_in_command_position_is_reported() {
    for (src, name) in [
        ("index=a | bogus x", "bogus"),
        ("| bogus x", "bogus"),
        ("index=a | join k [ bogus x ]", "bogus"),
        ("index=a | join k [ search index=b | bogus x ]", "bogus"),
        ("index=a | ```note``` bogus x", "bogus"),
    ] {
        let found = unknown_commands(src);
        assert_eq!(found.len(), 1, "{src}: {found:?}");
        assert!(found[0].message.contains(name), "{src}: {found:?}");
    }
}

#[test]
fn known_pipeline_has_no_unknown_command() {
    let r = analyze("index=main | stats count by host | head 1");
    assert!(
        !r.diagnostics
            .iter()
            .any(|d| d.code == codes::SPL_UNKNOWN_COMMAND),
        "{:?}",
        r.diagnostics
    );
}

#[test]
fn authored_text_is_not_rewritten() {
    // Implicit `| search` is semantic; the source stays `index=main`.
    let r = analyze("index=main | head 1");
    assert!(r.tokens.iter().any(|t| t.capture == "property"));
    assert!(!r.tokens.iter().any(|t| t.capture == "keyword" && {
        let s = "index=main | head 1".get(t.span.start..t.span.end).unwrap();
        s == "search"
    }));
}

#[test]
fn highlight_has_pipe() {
    let r = analyze("index=main | head 1");
    assert!(r.tokens.iter().any(|t| t.capture == "operator.pipe"));
}

#[test]
fn completions_after_pipe_include_catalog_commands() {
    let items = completions("index=main | ", 14);
    assert!(items.iter().any(|i| i.label == "stats"));
    assert!(items.iter().any(|i| i.label == "timechart"));
    assert!(items.iter().any(|i| i.kind == CompletionKind::Command));
}

#[test]
fn hover_stats() {
    let h = hover("index=main | stats count by host", 14);
    assert!(h.unwrap().to_lowercase().contains("stats"));
}

#[test]
fn hover_function_from_catalog() {
    let h = hover("index=main | eval x=lower(user)", 22);
    let text = h.expect("hover");
    assert!(text.to_lowercase().contains("lower"), "{text}");
}

#[test]
fn catalog_includes_trig_and_stats_aliases() {
    let c = Catalog::load();
    assert!(c.function("sin").is_some());
    assert!(c.function("acos").is_some());
    assert!(c.function("c").is_some());
    assert!(c.function("distinct_count").is_some());
    assert!(c.functions.len() >= 140, "{}", c.functions.len());
}

#[test]
fn catalog_covers_es_surface() {
    let c = Catalog::load();
    for name in [
        "timechart",
        "eventstats",
        "inputlookup",
        "makeresults",
        "spath",
    ] {
        assert!(c.command(name).is_some(), "{name}");
    }
    assert!(c.function("if").is_some());
    assert!(c.function("count").is_some());
    assert!(c.commands.len() > 140, "{}", c.commands.len());
    assert!(c.functions.len() > 80, "{}", c.functions.len());
    assert!(c.command("abstract").is_some());
    assert!(c.command("predict").is_some());
    assert!(c.command("timechart").is_some());
}

#[test]
fn highlight_scm_query_emits_spl_keywords() {
    let src = "index=main | stats count by host | head 1";
    let r = analyze(src);
    let slice = |t: &opentide_highlight::HighlightToken| {
        src.get(t.span.start..t.span.end).unwrap().to_string()
    };
    assert!(
        r.tokens
            .iter()
            .any(|t| t.capture == "keyword" && slice(t) == "stats"),
        "{:?}",
        r.tokens
            .iter()
            .map(|t| (t.capture.as_str(), slice(t)))
            .collect::<Vec<_>>()
    );
    assert!(
        r.tokens
            .iter()
            .any(|t| t.capture == "keyword" && slice(t) == "head")
    );
    assert!(r.tokens.iter().any(|t| t.capture == "operator.pipe"));
    assert!(
        r.tokens.iter().any(|t| {
            slice(t) == "count" && (t.capture == "function" || t.capture == "function.builtin")
        }),
        "{:?}",
        r.tokens
            .iter()
            .map(|t| (t.capture.as_str(), slice(t)))
            .collect::<Vec<_>>()
    );
}

#[test]
fn tstats_as_and_where_are_keywords() {
    let src = "| tstats count min(_time) as firstTime from datamodel=Endpoint.Processes where Processes.user=foo by Processes.user";
    let r = analyze(src);
    let pairs: Vec<(&str, &str)> = r
        .tokens
        .iter()
        .map(|t| {
            (
                t.capture.as_str(),
                src.get(t.span.start..t.span.end).unwrap(),
            )
        })
        .collect();
    assert!(
        pairs.iter().any(|(c, t)| *c == "keyword" && *t == "as"),
        "as should be a keyword: {pairs:?}"
    );
    assert!(
        pairs.iter().any(|(c, t)| *c == "keyword" && *t == "where"),
        "tstats where should be a keyword: {pairs:?}"
    );
    assert!(
        pairs.iter().any(|(c, t)| *c == "keyword" && *t == "from"),
        "{pairs:?}"
    );
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "type" && *t == "Endpoint.Processes"),
        "{pairs:?}"
    );
}

#[test]
fn macros_are_not_comments() {
    let src = "| tstats `security_content_summariesonly` count from datamodel=Endpoint.Processes by Processes.user";
    let r = analyze(src);
    let pairs: Vec<(&str, &str)> = r
        .tokens
        .iter()
        .map(|t| {
            (
                t.capture.as_str(),
                src.get(t.span.start..t.span.end).unwrap(),
            )
        })
        .collect();
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "macro" && t.contains("security_content_summariesonly")),
        "{pairs:?}"
    );
    assert!(
        !pairs
            .iter()
            .any(|(c, t)| *c == "comment" && t.contains("security_content_summariesonly")),
        "macro must not highlight as comment: {pairs:?}"
    );
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "property" && *t == "Processes.user")
            || pairs
                .iter()
                .any(|(c, t)| *c == "variable" && t.contains("user")),
        "{pairs:?}"
    );
    let h = hover(src, src.find("Processes.user").unwrap() + 11);
    assert!(
        h.as_deref().unwrap_or("").to_lowercase().contains("user"),
        "{h:?}"
    );
    let items = completions(src, src.find("by ").unwrap() + 3);
    assert!(
        items
            .iter()
            .any(|i| i.label.contains("user") || i.label.contains("process_name")),
        "{:?}",
        items.iter().map(|i| &i.label).take(15).collect::<Vec<_>>()
    );
    let help = signature_help(src, src.find("tstats").unwrap() + 6).expect("tstats signature");
    assert!(help.signatures[0].label.contains("tstats"));
}

#[test]
fn drop_dm_object_name_hover() {
    let src = "index=main | `drop_dm_object_name(Processes)`";
    let h = hover(src, 16).expect("macro hover");
    assert!(h.contains("drop_dm_object_name"), "{h}");
}

#[test]
fn eval_signatures_come_from_search_reference() {
    let c = Catalog::load();
    let mut problems = Vec::new();
    for f in &c.functions {
        let sig = f.signature.as_deref().unwrap_or("");
        let citation = f.citation.as_deref().unwrap_or("");
        if !sig.starts_with(&f.name) || !sig.contains('(') {
            problems.push(format!("{} missing signature ({sig})", f.name));
        }
        if !citation
            .starts_with("https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/")
        {
            problems.push(format!("{} missing citation", f.name));
        }
    }
    assert!(problems.is_empty(), "{problems:?}");
    let evals = c
        .functions
        .iter()
        .filter(|f| f.kind.as_deref() == Some("eval"))
        .count();
    let aggs = c
        .functions
        .iter()
        .filter(|f| f.kind.as_deref() == Some("aggregate"))
        .count();
    assert_eq!(evals, 126, "{evals}");
    assert!(aggs >= 39, "{aggs}");
    assert!(
        c.functions
            .iter()
            .filter(|f| f.name == "sum")
            .any(|f| f.kind.as_deref() == Some("aggregate")),
    );
}

/// Functions Splunk runs, some of them undocumented (#5109): the hover knows them, and says so.
#[test]
fn newer_eval_functions_have_a_hover() {
    let hover_of = |call: &str| {
        let src = format!("| makeresults | eval x={call}");
        let at = src.find(call).expect("the call") + 1;
        assert!(analyze(&src).diagnostics.is_empty(), "{call}");
        hover(&src, at).expect(call)
    };
    assert!(hover_of("json_delete(a, \"b\")").contains("json_delete(json, keys...)"));
    assert!(hover_of("tomv(a)").contains("Convert a JSON array to a multivalue"));
    assert!(hover_of("mvreverse(a)").contains("does not document it"));
}

#[test]
fn eval_signature_help_uses_real_parameters() {
    let src = "| eval x=if(1, ";
    let help = signature_help(src, src.len()).expect("if");
    assert_eq!(help.signatures[0].label, "if(X,Y,Z)");
    let labels: Vec<&str> = help.signatures[0]
        .parameters
        .iter()
        .map(|p| p.label.as_str())
        .collect();
    assert_eq!(labels, ["X", "Y", "Z"]);
    assert_eq!(help.active_parameter, 1);
    assert!(labels.iter().all(|l| *l != "args"));

    let lower = "| eval x=lower(";
    let help = signature_help(lower, lower.len()).expect("lower");
    assert_eq!(help.signatures[0].label, "lower(X)");
    assert_eq!(help.signatures[0].parameters[0].label, "X");

    let pi = "| eval x=pi(";
    let help = signature_help(pi, pi.len()).expect("pi");
    assert_eq!(help.signatures[0].label, "pi()");
    assert!(help.signatures[0].parameters.is_empty());
}

#[test]
fn stats_sum_hovers_as_aggregate() {
    let src = "| stats sum(bytes) avg(bytes) min(bytes) max(bytes) by host";
    for name in ["sum", "avg", "min", "max"] {
        let at = src.find(&format!("{name}(")).unwrap();
        let text = hover(src, at).expect(name);
        assert!(text.contains("(aggregate)"), "{name}: {text}");
        assert!(text.contains(&format!("{name}(field)")), "{name}: {text}");
        assert!(!text.contains("eval args"), "{name}: {text}");
    }
    let eval_src = "| eval total=sum(a, b)";
    let at = eval_src.find("sum(").unwrap();
    let text = hover(eval_src, at).expect("eval sum");
    assert!(text.contains("(eval)"), "{text}");
    assert!(text.contains("sum(X,...)"), "{text}");

    let call = "| stats sum(";
    let help = signature_help(call, call.len()).expect("agg sum");
    assert_eq!(help.signatures[0].label, "sum(field)");
    let eval_call = "| eval total=sum(";
    let help = signature_help(eval_call, eval_call.len()).expect("eval sum");
    assert_eq!(help.signatures[0].label, "sum(X,...)");
}

#[test]
fn macro_signature_is_unchanged() {
    let src = "| `drop_dm_object_name(";
    let help = signature_help(src, src.len()).expect("macro");
    assert_eq!(help.signatures[0].label, "drop_dm_object_name(object)");
    assert_eq!(help.signatures[0].parameters[0].label, "object");
    let bare = "| `security_content_ctime(firstTime)`";
    let h = hover(bare, bare.find("security_content_ctime").unwrap()).expect("macro hover");
    assert!(h.contains("security_content_ctime(field)"), "{h}");

    let notable = "| `notable(";
    let help = signature_help(notable, notable.len()).expect("notable");
    assert_eq!(help.signatures[0].label, "notable");
    assert!(
        help.signatures[0].parameters.is_empty(),
        "a macro signature without parentheses has no parameters: {:?}",
        help.signatures[0].parameters
    );
}

#[test]
#[expect(
    clippy::cast_possible_truncation,
    reason = "positions in a test document of a few lines"
)]
fn command_options_drive_signature_help() {
    let src = "| tstats ";
    let help = signature_help(src, src.len()).expect("tstats");
    let label = &help.signatures[0].label;
    assert!(label.starts_with("tstats "), "{label}");
    for arg in ["summariesonly=", "from", "where", "by", "datamodel="] {
        assert!(label.contains(arg), "{arg} missing from {label}");
    }
    assert!(
        help.signatures[0]
            .parameters
            .iter()
            .any(|p| p.label == "summariesonly")
    );
    let rex = "| rex field=_raw ";
    let help = signature_help(rex, rex.len()).expect("rex");
    assert!(
        help.signatures[0].label.contains("[field=]"),
        "{:?}",
        help.signatures[0].label
    );
    assert!(help.signatures[0].label.contains("[mode=]"));
    let by = help.signatures[0]
        .parameters
        .iter()
        .position(|p| p.label == "field")
        .unwrap() as u32;
    assert_eq!(help.active_parameter, by);
}

#[derive(Debug, Deserialize)]
struct ArgumentFixture {
    cases: Vec<ArgumentCase>,
}

#[derive(Debug, Deserialize)]
struct ArgumentCase {
    command: String,
    source: String,
    citation: String,
    expect: Vec<String>,
    #[serde(default)]
    absent: Vec<String>,
}

#[test]
fn argument_completion_matches_search_reference_fixture() {
    let raw = include_str!(concat!(
        env!("OPENTIDE_ASSETS"),
        "/crates/testdata/conformance/spl/argument-completion.toml"
    ));
    let fixture: ArgumentFixture = toml::from_str(raw).expect("argument fixture");
    let required = [
        "tstats",
        "stats",
        "rex",
        "lookup",
        "join",
        "timechart",
        "dedup",
        "transaction",
        "streamstats",
        "eventstats",
        "mvexpand",
        "top",
        "rare",
        "head",
        "map",
        "append",
        "makemv",
        "spath",
    ];
    for command in required {
        assert!(
            fixture.cases.iter().any(|c| c.command == command),
            "fixture missing {command}"
        );
    }
    for case in &fixture.cases {
        assert!(
            case.citation.starts_with(
                "https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/"
            ),
            "{} citation {}",
            case.command,
            case.citation
        );
        let items = completions(&case.source, case.source.len());
        let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
        for expected in &case.expect {
            assert!(
                labels.iter().any(|l| l.eq_ignore_ascii_case(expected)),
                "{} missing {expected} in {:?}",
                case.command,
                labels.iter().take(20).collect::<Vec<_>>()
            );
        }
        for banned in &case.absent {
            assert!(
                !labels.iter().any(|l| l.eq_ignore_ascii_case(banned)),
                "{} should not offer {banned}",
                case.command
            );
        }
    }
}

/// The same word is an option of one command and a clause of another.
#[test]
fn a_signature_writes_options_with_their_equals_sign_and_clauses_bare() {
    for (source, written) in [
        ("| map ", "[search=]"),
        ("| datamodel ", "[search]"),
        ("| spath ", "[output=]"),
        ("| lookup ", "[output]"),
        ("| dedup host ", "[sortby]"),
        ("| dedup host ", "[keepevents=]"),
        ("| streamstats ", "[by]"),
        ("| from ", "[datamodel]"),
        ("| tstats ", "[datamodel=]"),
    ] {
        let help = signature_help(source, source.len()).expect(source);
        let label = &help.signatures[0].label;
        assert!(label.contains(written), "{written} missing from {label}");
    }
}

/// In an expression a name is the expression's, though the command has an option so named.
#[test]
fn hover_reads_an_option_outside_an_expression_only() {
    let hovered = |source: &str, word: &str| hover(source, source.find(word).unwrap() + 1);
    let option = hovered("| head null=true (x>1)", "null").expect("option");
    assert!(option.contains("`head` argument"), "{option}");
    let function = hovered("| head (x=null())", "null").expect("function");
    assert!(!function.contains("argument)"), "{function}");
    assert_eq!(function, hovered("| where x=null()", "null").unwrap());
}

/// An option named in an earlier stage is not the one being written.
#[test]
fn the_active_option_is_of_the_stage_the_cursor_is_in() {
    let source = "| stats count by host | top ";
    let help = signature_help(source, source.len()).expect("top");
    assert_eq!(help.active_parameter, 0);
    let source = "| stats count by host | top showperc=";
    let help = signature_help(source, source.len()).expect("top");
    let active = &help.signatures[0].parameters[help.active_parameter as usize];
    assert_eq!(active.label, "showperc");
}

/// A command's option is named once, and every row's command is a known one.
#[test]
fn command_option_rows_are_unique_and_name_known_commands() {
    let catalog = Catalog::cached();
    let mut seen = std::collections::BTreeSet::new();
    for option in &catalog.options {
        assert!(
            catalog.command(&option.command).is_some(),
            "{} is not a command",
            option.command
        );
        assert!(
            seen.insert((option.command.as_str(), option.name.as_str())),
            "{} {} is listed twice",
            option.command,
            option.name
        );
    }
}

#[test]
fn bucket_signature_uses_bin_arguments() {
    let src = "| bucket ";
    let help = signature_help(src, src.len()).expect("bucket");
    assert!(
        help.signatures[0].label.starts_with("bucket "),
        "{}",
        help.signatures[0].label
    );
    assert!(
        help.signatures[0]
            .parameters
            .iter()
            .any(|p| p.label == "bins"),
        "{:?}",
        help.signatures[0].parameters
    );
    assert!(
        help.signatures[0]
            .documentation
            .as_deref()
            .unwrap_or("")
            .contains("Search Reference"),
        "{:?}",
        help.signatures[0].documentation
    );

    let minspan = "| bin minspan=";
    let help = signature_help(minspan, minspan.len()).expect("minspan");
    assert_eq!(
        help.signatures[0].parameters[help.active_parameter as usize].label, "minspan",
        "`span` is a suffix of `minspan` and must not steal the active parameter: {:?}",
        help.signatures[0].parameters
    );

    let span = "| bin span=";
    let help = signature_help(span, span.len()).expect("span");
    assert_eq!(
        help.signatures[0].parameters[help.active_parameter as usize].label,
        "span"
    );
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = "index=main user=\"\u{e9}\" | stats count";
    let inside = src.find('\u{e9}').unwrap() + 1;
    assert!(completions(src, inside).is_empty());
    assert_eq!(hover(src, inside), None);
    assert!(signature_help(src, inside).is_none());
}

/// Queries with multi-byte text in every place the scanners cut: the
/// data model checks, declared sourcetypes, the performance and search
/// operator checks, parentheses, directives and signs. The spans they
/// cut are checked in debug builds (`scan::cut`).
const MULTI_BYTE: &[&str] = &[
    "index=é sourcetype=\"😀\" | tstats count from datamodel=Endpoint.Processes where Processes.é😀=* by Processes.user | rename Processes.* as é",
    "| datamodel Endpoint Processes search | search Processes.process_name=é*😀 Processes.usér=x",
    "search é*😀 \"é😀\" TERM(é😀) CASE(é) PREFIX(😀) | eval x=é😀(1) | fields + é😀+x - y | sort -é",
    "index=x é😀==200 ``` é😀 ``` | where é😀=\"x\" | stats count(é😀) as n by é😀",
    "index=x (é😀 | eval a=\"(é\" | stats count",
    "`é😀(1)` | inputlookup é😀 where é=1 | tstats count where index=é by dst=é",
    "index=x sourcetype=é😀 sourcetype IN (é, \"😀\") | search NOT é😀=*x* | rename é😀 as 'é'x",
    "index=x a=\"é\"😀\\é b='😀'é | `drop_dm_object_name(é😀)` | eval y=coalesce(é, \"😀\", ",
];

#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    for query in MULTI_BYTE {
        let result = analyze(query);
        for token in &result.tokens {
            assert!(
                query.get(token.span.start..token.span.end).is_some(),
                "{query}"
            );
        }
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = hover(query, offset);
            let _ = completions(query, offset);
            let _ = signature_help(query, offset);
        }
    }
}

#[test]
fn helpers_read_multi_byte_text() {
    let source = "é😀 abc.d é";
    let at = source.find('b').unwrap();
    assert_eq!(spl_word_at(source, at).as_deref(), Some("abc.d"));
    assert_eq!(spl_word_at(source, 0), None);
    assert_eq!(spl_word_at(source, source.len()), None);
    assert_eq!(spl_word_at("aé", 1), None);
    assert_eq!(
        innermost_call("eval x=coalesce(é, \"😀\", "),
        Some(("coalesce".to_owned(), 2))
    );
    assert_eq!(innermost_call("é😀(é"), None);
    let labels = |sig: &str| -> Vec<String> {
        parameters_from_signature(sig)
            .into_iter()
            .map(|p| format!("{:?}", p.label))
            .collect()
    };
    assert_eq!(labels("f(é, 😀)").len(), 2);
    assert_eq!(labels("f(é").len(), 1);
    assert!(labels(")é(x").is_empty());
    assert!(labels("é()").is_empty());
    assert!(labels("é").is_empty());
    assert_eq!(
        hover("index=x | eval y=é😀", "index=x | eval y=é".len()),
        None
    );
}

#[test]
fn code_start_skips_white_space_and_comments() {
    assert_eq!(code_start("index=x"), 0);
    assert_eq!(code_start("  | tstats"), 2);
    assert_eq!(code_start("```c```\n| tstats"), 8);
    assert_eq!(code_start("```a``` ```b``` search x"), 16);
    assert_eq!(code_start(""), 0);
    assert_eq!(code_start("  "), 2);
    assert_eq!(code_start("```only a comment```"), 20);
    // An unclosed comment is no token to skip: the lexer's error token stands, at its first
    // backtick (the old bound, `<= 19`, held for every value: the text is 19 bytes).
    assert_eq!(code_start("```never closed | x"), 0);
    assert_eq!(code_start("```a``` ```never closed | x"), 8);
    assert_eq!(code_start("  ```never closed"), 2);
}

/// A call left open before a `|` is not the call the next stage is in: signature
/// help at `lookup` in `in(ex=main | lookup` is `lookup`'s, not the `in` function's
/// (nightly fuzz findings #4001 and #4002).
#[test]
fn signature_help_after_an_unclosed_call_and_a_pipe_is_the_commands() {
    for src in [
        "in(ex=main | lookup",
        "in(ex,main | lookup",
        "eval x=in(a, b | lookup d ",
    ] {
        let help = signature_help(src, src.len()).expect(src);
        assert_eq!(
            help.signatures[0]
                .documentation
                .as_deref()
                .map(|d| d.contains("Enrich events")),
            Some(true),
            "{src}"
        );
        assert!(help.signatures[0].label.starts_with("lookup "), "{src}");
    }
}

/// A `"` that never closes is a stray character to the lexer: the pipe after it starts a
/// stage, whose signature help is that command's (nightly fuzz finding #5656, `fillnull`'s
/// help was the alias `c`'s). Calls are read on the lexer's tokens, so a pipe or a
/// parenthesis a backslash escapes, or one in a `'` string, is text too.
#[test]
fn calls_are_read_where_the_lexer_reads_them() {
    for src in [
        r#"ookup dnslook c("| fillnull"#,
        r#"a=\" | stats count by x="y" | eval z=c(" | fillnull"#,
        r#"| where 'a"b'=1 AND c(x) | fillnull"#,
    ] {
        let help = signature_help(src, src.find("fillnull").unwrap() + 8).expect(src);
        assert!(help.signatures[0].label.starts_with("fillnull "), "{src}");
        let docs = help.signatures[0].documentation.as_deref();
        assert!(docs.is_some_and(|d| d.contains("Replace nulls")), "{src}");
    }
    // The author is still typing the string: what follows in the stage is its text.
    assert_eq!(
        innermost_call(r#"eval x=replace(y, "a,("#),
        Some(("replace".to_owned(), 1))
    );
    assert_eq!(innermost_call(r"eval x=len('a(,') , "), None);
    assert_eq!(
        innermost_call(r"a=x\( | b=x\| c(d\"),
        Some(("c".to_owned(), 0))
    );
    // Inside a macro's arguments and a `name()`, which are one token each.
    let inside = "| `m(a, b)` x";
    assert_eq!(
        signature_help(inside, inside.find('b').unwrap()).map(|h| h.active_parameter),
        signature_help("| `m(a, ", 8).map(|h| h.active_parameter)
    );
    assert_eq!(innermost_call("eval x=now("), Some(("now".to_owned(), 0)));
    let call = "eval x=now() ";
    let help = signature_help(call, call.find(')').unwrap()).expect("now");
    assert!(help.signatures[0].label.starts_with("now("), "{help:?}");
}

#[test]
fn innermost_call_stops_at_a_stage_and_reads_strings_and_subsearches() {
    assert_eq!(innermost_call("in(a | "), None);
    assert_eq!(innermost_call("eval x=if(a | b, c"), None);
    // The pipe is text in a string, and so is a comma or a parenthesis.
    assert_eq!(
        innermost_call(r#"eval x=replace(y, "a|b,(", "#),
        Some(("replace".to_owned(), 2))
    );
    // A subsearch is a stage of its own; the call before it is back in force after it.
    assert_eq!(innermost_call("eval x=if(a, [search b | head 1"), None);
    assert_eq!(
        innermost_call("eval x=if(a, [search b | head 1], "),
        Some(("if".to_owned(), 2))
    );
    assert_eq!(
        innermost_call("eval x=if(a, [search b | eval y=len("),
        Some(("len".to_owned(), 0))
    );
    assert_eq!(innermost_call("eval x=if(a), "), None);
    // An escaped quote does not close the string: the comma after it is text.
    assert_eq!(
        innermost_call(r#"eval x=f("a\", b"#),
        Some(("f".to_owned(), 0))
    );
}

/// A `|` or a bracket in a string that is still being typed, a regular expression's
/// among them, ends no stage: help is that of the call, or the command, around it.
#[test]
fn an_unclosed_string_keeps_its_call_and_command() {
    let help_at_end = |src: &str| signature_help(src, src.len()).expect(src);
    for (src, label) in [
        (r#"| where match(user, "["#, "match("),
        (r#"| where match(user, "adm|root"#, "match("),
        (r#"| eval x=replace(user, "[a-z](b|c), "#, "replace("),
        (r#"| rex field=_raw "(?<a>x|"#, "rex "),
        (r#"ookup dnslook c("| fillnull"#, "fillnull "),
    ] {
        let label_found = help_at_end(src).signatures[0].label.clone();
        assert!(label_found.starts_with(label), "{src}: {label_found}");
    }
    // A backslash escapes a parenthesis in the word the cursor is in.
    assert_eq!(
        innermost_call(r"search len(a\(b"),
        Some(("len".to_owned(), 0))
    );
    let src = r"| eval x=if(a\(bcd, 1, 2)";
    let at = src.find("cd").unwrap();
    assert!(signature_help(src, at).is_some(), "{src}");
}

/// A subsearch with no `]` runs to the end it is read to.
#[test]
fn an_unclosed_subsearch_ends_where_the_reading_does() {
    assert_eq!(crate::scan::end_of_brackets("[a", 0, 2), 2);
    assert_eq!(crate::scan::end_of_brackets("[a] b", 0, 5), 3);
}

/// The name of the innermost call may start the text.
#[test]
fn the_innermost_call_may_be_the_first_word() {
    assert_eq!(innermost_call("len("), Some(("len".to_string(), 0)));
    assert_eq!(innermost_call("x len(a,"), Some(("len".to_string(), 1)));
    assert_eq!(innermost_call("("), None);
}

/// The findings of a search are those of its lower-case spelling (#4691): a
/// check that reads a command's name reads it in any case too.
#[test]
fn the_case_of_a_command_changes_no_finding() {
    let mut found = 0;
    for (lower, upper) in [
        (
            "index=a | join b [search c=1]",
            "index=a | JOIN b [SEARCH c=1]",
        ),
        (
            "index=a | append [search c=1]",
            "index=a | APPEND [SEARCH c=1]",
        ),
        ("index=a | transaction b", "index=a | TRANSACTION b"),
        ("search c=1", "SEARCH c=1"),
        ("index=a | search b == 1", "index=a | SEARCH b == 1"),
        ("index=a | where b <> 1", "index=a | WHERE b <> 1"),
        ("index=a | eval b=nosuch(c)", "index=a | EVAL b=nosuch(c)"),
        ("index=a | stats nosuch(c)", "index=a | STATS nosuch(c)"),
        ("index=a | statz count", "index=a | STATZ count"),
        ("index=a | where", "index=a | WHERE"),
        ("index=a | stats", "index=a | STATS"),
        ("index=a | eventstats", "index=a | EventStats"),
        ("index=a | sistats", "index=a | SISTATS"),
        (
            "index=a | append [ | inputlookup ]",
            "index=a | append [ | INPUTLOOKUP ]",
        ),
        (
            "| tstats count from datamodel=Nosuch where c=\"*a\"",
            "| TSTATS count from datamodel=Nosuch where c=\"*a\"",
        ),
        ("index=a | sort b nosuch=1", "index=a | SORT b nosuch=1"),
    ] {
        let codes = |source: &str| -> Vec<(String, opentide_core::Range)> {
            crate::analyze(source)
                .diagnostics
                .iter()
                .map(|d| (d.code.clone(), d.range))
                .collect()
        };
        let expected = codes(lower);
        found += expected.len();
        assert_eq!(codes(upper), expected, "{upper}");
    }
    assert!(found > 6, "the searches have findings to compare: {found}");
}
