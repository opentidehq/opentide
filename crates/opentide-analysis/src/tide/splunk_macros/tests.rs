use super::*;
use opentide_core::splunk_macros::{Origin, Piece, Sharing};

fn mac(name: &str, definition: &str) -> Macro {
    Macro {
        name: name.into(),
        args: Vec::new(),
        definition: definition.into(),
        iseval: false,
        validation: String::new(),
        description: "why".into(),
        app: None,
        sharing: Sharing::App,
        tenants: vec!["prod".into()],
        origin: Origin::File(0),
    }
}

fn workspace(macros: Vec<Macro>) -> Arc<MacroWorkspace> {
    Arc::new(MacroWorkspace {
        macros: macros.into(),
        tenants: vec![
            Tenant {
                name: "prod".into(),
                app: "search".into(),
            },
            Tenant {
                name: "dr".into(),
                app: "search".into(),
            },
        ],
        snapshots: std::collections::BTreeMap::new(),
        path: "splunk.toml".into(),
    })
}

#[test]
fn the_scope_is_the_calls_and_is_restored() {
    assert!(scoped().is_none());
    let outer = workspace(vec![mac("a", "x")]);
    with_splunk_macros(Some(Arc::clone(&outer)), || {
        assert_eq!(scoped().map(|w| w.macros.len()), Some(1));
        // `None` keeps the enclosing scope.
        with_splunk_macros(None, || assert!(scoped().is_some()));
        with_splunk_macros(Some(workspace(vec![])), || {
            assert_eq!(scoped().map(|w| w.macros.len()), Some(0));
        });
        assert_eq!(scoped().map(|w| w.macros.len()), Some(1));
    });
    assert!(scoped().is_none());
}

#[test]
fn the_catalogue_gives_each_names_arity_from_its_signature() {
    assert_eq!(catalogue("drop_dm_object_name"), [1]);
    assert_eq!(catalogue("security_content_summariesonly"), [0]);
    assert!(catalogue("no_such_macro").is_empty());
}

#[test]
fn an_empty_group_an_expansion_wrote_is_blanked_for_the_check() {
    let expanded = Expanded {
        text: "() x ( ) (a) ()".into(),
        pieces: vec![Piece {
            range: 0..12,
            call: 0..3,
            chain: vec!["m".into()],
        }],
        findings: Vec::new(),
    };
    assert_eq!(checked_text(&expanded), "   x     (a) ()");
}

#[test]
fn diagnostics_need_a_scope_with_something_in_it() {
    let search = "`a` | `b`";
    assert!(query_diagnostics(search, None).is_empty());
    with_splunk_macros(Some(workspace(vec![])), || {
        assert!(query_diagnostics(search, None).is_empty());
    });
    with_splunk_macros(Some(workspace(vec![mac("a", "x")])), || {
        let found = query_diagnostics(search, None);
        let codes: Vec<(&str, u32)> = found
            .iter()
            .map(|d| (d.code.as_str(), d.range.start.character))
            .collect();
        // `b` on both tenants; `a` is not defined for `dr`.
        assert_eq!(
            codes,
            [
                ("splunk_macro_unknown", 6),
                ("splunk_macro_not_deployed", 0),
                ("splunk_macro_unknown", 6)
            ]
        );
        assert!(
            found
                .iter()
                .all(|d| d.severity != Severity::Error || d.code == "splunk_macro_not_deployed")
        );
    });
}

#[test]
fn hover_and_completion_need_a_call_and_a_scope() {
    let ws = workspace(vec![mac("a", "index=x"), mac("b", "y")]);
    assert!(hover("`a`", 1, None).is_none());
    with_splunk_macros(Some(ws), || {
        let md = hover("s `a` t", 3, Some(&["prod".to_owned()])).unwrap_or_default();
        assert!(
            md.contains("**prod**: `a` in app 'search' (app), from splunk.toml"),
            "{md}"
        );
        assert!(
            md.contains("```spl\nindex=x\n```") && md.contains("why"),
            "{md}"
        );
        assert!(hover("s `a` t", 0, None).is_none(), "outside the call");
        assert!(
            hover("s `a` t", 2, None).is_none(),
            "on its opening backtick"
        );
        let both = hover("`a`", 1, None).unwrap_or_default();
        assert!(both.contains("**dr**: `a` is a macro that"), "{both}");
        let items = completions("x `", 3, None).unwrap_or_default();
        let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
        assert_eq!(labels, ["a", "b"]);
        assert!(
            completions("x `a` y", 7, None).is_none(),
            "after a closed call"
        );
        assert!(completions("x `a b", 6, None).is_none(), "past the name");
        assert!(completions("x", 1, None).is_none());
    });
}

#[test]
fn a_blocks_tenants_and_the_call_under_the_cursor() {
    let source = "configurations:\n  splunk:\n    tenants: [a, b]\n    query: x\n";
    assert_eq!(
        object_tenants(source),
        Some(vec!["a".to_owned(), "b".to_owned()])
    );
    assert_eq!(
        object_tenants("configurations:\n  splunk:\n    query: x\n"),
        None
    );
    let call = call_at("x `m(1)` y", 4).map(|c| c.name);
    assert_eq!(call.as_deref(), Some("m"));
    assert!(call_at("x `m(1)` y", 8).is_none());
    assert!(call_at("x `m(1` y", 4).is_none());
}

#[test]
fn the_engine_check_keeps_errors_and_leaves_warnings() {
    assert!(engine_errors("index=a | stats count").is_empty());
    // A command one edit from a known one is an error, at its bytes (the command and its arguments).
    let errors = engine_errors("index=a | stast count");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(
        (errors[0].0.as_str(), errors[0].1, errors[0].2),
        ("spl_unknown_command", 10, 21)
    );
    assert!(errors[0].3.contains("'stast'"), "{errors:?}");
    // One the engine only warns of (an app may provide it) is no error.
    let warned = opentide_spl::analyze("index=a | mispsearch field=user").diagnostics;
    assert!(
        warned.iter().all(|d| d.severity == Severity::Warning) && !warned.is_empty(),
        "{warned:?}"
    );
    assert!(engine_errors("index=a | mispsearch field=user").is_empty());
}

#[test]
fn a_name_typed_so_far_may_hold_letters_digits_underscores_and_hyphens() {
    let ws = workspace(vec![mac("a_b-1", "x")]);
    with_splunk_macros(Some(ws), || {
        for typed in ["x `a", "x `A", "x `7", "x `a_", "x `a-", "x `a_b-1"] {
            let items = completions(typed, typed.len(), None);
            assert!(items.is_some(), "{typed}");
        }
        for typed in ["x `a.", "x `a(", "x `a$"] {
            assert!(completions(typed, typed.len(), None).is_none(), "{typed}");
        }
    });
}

#[test]
fn an_expansion_that_breaks_the_search_is_reported_once_at_the_call() {
    let ws = workspace(vec![mac("piped", "index=a |")]);
    let tenants = vec!["prod".to_owned()];
    let found = search_findings("`piped` | stats count", &ws, Some(&tenants));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "splunk_macro_expansion");
    assert_eq!(found[0].span, 0..7);
}

/// An error next to two expansions, inside neither, is at the call just
/// before it.
#[test]
fn an_error_after_two_expansions_is_at_the_nearest_call_before_it() {
    let text = "index=a x=1 y=2 | | stats count";
    let at = engine_errors(text)[0].1;
    assert!(at > 15, "the error is past both pieces: {at}");
    let piece = |range: Range<usize>, call: Range<usize>, name: &str| Piece {
        range,
        call,
        chain: vec![name.to_owned()],
    };
    let expanded = Expanded {
        text: text.to_owned(),
        pieces: vec![piece(8..11, 8..11, "x"), piece(12..15, 12..15, "y")],
        findings: Vec::new(),
    };
    let ws = workspace(Vec::new());
    let mut found = Vec::new();
    expansion_findings(&expanded, &ws.tenants[0], &[], &mut found);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].span, 12..15);
}
