use super::*;

fn mac(name: &str, args: &[&str], definition: &str) -> Macro {
    Macro {
        name: name.to_owned(),
        args: args.iter().map(|a| (*a).to_owned()).collect(),
        definition: definition.to_owned(),
        iseval: false,
        validation: String::new(),
        description: String::new(),
        app: None,
        sharing: Sharing::App,
        tenants: vec!["prod".to_owned()],
        origin: Origin::File(0),
    }
}

fn tenant(name: &str, app: &str) -> Tenant {
    Tenant {
        name: name.to_owned(),
        app: app.to_owned(),
    }
}

fn workspace(macros: Vec<Macro>) -> MacroWorkspace {
    MacroWorkspace {
        macros: macros.into(),
        tenants: vec![tenant("prod", "search"), tenant("es", "ES")],
        snapshots: BTreeMap::new(),
        path: "f".to_owned(),
    }
}

fn none(_: &str) -> Vec<usize> {
    Vec::new()
}

fn only_calls(text: &str) -> Vec<(String, Vec<String>)> {
    calls(text)
        .into_iter()
        .filter_map(|s| match s {
            Scanned::Call(c) => Some((c.name, c.args)),
            Scanned::Malformed { .. } => None,
        })
        .collect()
}

fn malformed(text: &str) -> Vec<String> {
    calls(text)
        .into_iter()
        .filter_map(|s| match s {
            Scanned::Malformed { message, .. } => Some(message),
            Scanned::Call(_) => None,
        })
        .collect()
}

#[test]
fn calls_are_read_between_backticks_outside_quotes_and_comments() {
    assert_eq!(
        only_calls("index=a `m` | `n(x, \"y, z\", f(a, b))` ```a `c` comment``` x=\"`q`\" \\`e"),
        [
            ("m".to_owned(), vec![]),
            (
                "n".to_owned(),
                vec!["x".to_owned(), "\"y, z\"".to_owned(), "f(a, b)".to_owned()]
            ),
        ]
    );
    // Surrounding white space is ignored; the spans are the text's.
    let text = "a ` m( 1 ,2 ) ` b";
    let Scanned::Call(call) = &calls(text)[0] else {
        panic!("a call");
    };
    assert_eq!(call.args, ["1", "2"]);
    assert_eq!(text.get(call.span.clone()), Some("` m( 1 ,2 ) `"));
    assert_eq!(text.get(call.name_span.clone()), Some("m"));
    assert_eq!(call.arity(), 2);
    // An unclosed comment hides the rest.
    assert!(calls("```a `m`").is_empty());
    assert_eq!(only_calls("a ``` x ``` `m`").len(), 1);
}

#[test]
fn malformed_calls_say_why() {
    for (text, why) in [
        ("x `m | head 1", "never closed"),
        ("`m(a, b`", "parentheses"),
        ("`m(a))`", "parentheses"),
        ("`m(a, )`", "empty"),
        ("`m()`", "empty"),
        ("`m(\"a)`", "quotes"),
        ("``", "empty call"),
        ("` `", "empty call"),
        ("`(a)`", "starts with"),
        ("`m x`", "is `name` or"),
        ("`m(a(b)`", "parentheses"),
    ] {
        let found = malformed(text);
        assert_eq!(found.len(), 1, "{text}: {found:?}");
        assert!(found[0].contains(why), "{text}: {found:?}");
    }
    // An unbalanced quote inside the parentheses of a closed call.
    assert!(
        malformed("`m(\"a)` x `n`\"")
            .iter()
            .any(|m| m.contains("quotes"))
    );
}

/// `substitute` as it was written before it was proved, on `str::find`.
fn substitute_reference(definition: &str, names: &[String], values: &[String]) -> String {
    let mut out = String::with_capacity(definition.len());
    let mut rest = definition;
    while let Some(open) = rest.find('$') {
        out.push_str(rest.get(..open).unwrap_or_default());
        let after = rest.get(open + 1..).unwrap_or_default();
        let replaced = after.find('$').and_then(|close| {
            let word = after.get(..close)?;
            let at = names.iter().position(|name| name == word)?;
            Some((values.get(at)?, close))
        });
        if let Some((value, close)) = replaced {
            out.push_str(value);
            rest = after.get(close + 1..).unwrap_or_default();
        } else {
            out.push('$');
            rest = after;
        }
    }
    out.push_str(rest);
    out
}

#[test]
fn substitution_is_the_plain_reference_on_every_small_text() {
    let pieces = ["$", "a", "b", "é"];
    let configs: [(&[&str], &[&str]); 7] = [
        (&[], &[]),
        (&["a"], &["1"]),
        (&["a", "b"], &["$b$", "é"]),
        (&["ab", "a"], &["x", "$"]),
        (&["", "a"], &["", "y"]),
        (&["a", "a"], &["1", "2"]),
        (&["a", "b"], &["1"]),
    ];
    let mut texts = vec![String::new()];
    let mut frontier = vec![String::new()];
    for _ in 0..7 {
        let mut next = Vec::new();
        for text in &frontier {
            for piece in pieces {
                next.push(format!("{text}{piece}"));
            }
        }
        texts.extend(next.iter().cloned());
        frontier = next;
    }
    for text in &texts {
        for (names, values) in configs {
            let names: Vec<String> = names.iter().map(|n| (*n).to_owned()).collect();
            let values: Vec<String> = values.iter().map(|v| (*v).to_owned()).collect();
            assert_eq!(
                substitute(text, &names, &values),
                substitute_reference(text, &names, &values),
                "{text:?} with {names:?} and {values:?}"
            );
        }
    }
}

#[test]
fn substitution_replaces_named_arguments_only() {
    let names = vec!["a".to_owned(), "bb".to_owned()];
    let values = vec!["1".to_owned(), "$a$".to_owned()];
    assert_eq!(
        substitute("x=$a$ y=\"$bb$\" z=$c$ $ $a", &names, &values),
        "x=1 y=\"$a$\" z=$c$ $ $a"
    );
    assert_eq!(substitute("$a$$a$", &names, &values), "11");
    assert_eq!(substitute("no args", &[], &[]), "no args");
    assert_eq!(substitute("$x$a$", &names, &values), "$x1");
}

#[test]
fn resolution_prefers_the_apps_own_then_global_then_the_snapshot() {
    let mut global = mac("m", &[], "g");
    global.sharing = Sharing::Global;
    global.app = Some("other".to_owned());
    let local = mac("m", &[], "l");
    let ws = workspace(vec![global.clone(), local]);
    let prod = tenant("prod", "search");
    let found = resolve(&ws, &prod, "m", 0, &none);
    assert!(matches!(found, Ok(Found::Macro(m)) if m.definition == "l"));
    let ws = workspace(vec![global]);
    assert!(
        matches!(resolve(&ws, &prod, "m", 0, &none), Ok(Found::Macro(m)) if m.definition == "g")
    );
    // Two globals: the app first in ASCII order.
    let mut a = mac("g", &[], "from b");
    a.sharing = Sharing::Global;
    a.app = Some("b".to_owned());
    let mut b = mac("g", &[], "from a");
    b.sharing = Sharing::Global;
    b.app = Some("a".to_owned());
    let mut ws = workspace(vec![]);
    ws.snapshots.insert("prod".to_owned(), vec![a, b].into());
    assert!(
        matches!(resolve(&ws, &prod, "g", 0, &none), Ok(Found::Macro(m)) if m.definition == "from a")
    );
}

/// A wrong-arity call lists the arities of the macros of its name that its
/// app sees (its own, or global), never those private to another app.
#[test]
fn an_arity_error_lists_only_the_arities_the_app_sees() {
    let prod = tenant("prod", "search");
    let mut hidden = mac("m", &["a"], "d");
    hidden.app = Some("soc".to_owned());
    let mut shared = mac("m", &["a", "b"], "d");
    shared.app = Some("soc".to_owned());
    shared.sharing = Sharing::Global;
    let own = mac("m", &["a", "b", "c"], "d");
    let message = |macros: Vec<Macro>| {
        let ws = workspace(macros);
        resolve(&ws, &prod, "m", 0, &none).unwrap_err()
    };
    // Only a macro of another app, not shared: no arity to offer.
    let lone = message(vec![hidden.clone()]);
    assert_eq!(lone.code, "splunk_macro_unknown");
    // A global one of another app is seen, a private one is not.
    let seen = message(vec![hidden.clone(), shared.clone()]);
    assert_eq!(seen.code, "splunk_macro_arity");
    assert!(seen.message.contains("`m` takes 2 argument(s)"), "{seen:?}");
    // The app's own too, in order.
    let all = message(vec![hidden, shared, own]);
    assert!(
        all.message.contains("`m` takes 2 or 3 argument(s)"),
        "{all:?}"
    );
}

#[test]
fn unresolved_calls_take_the_first_code_that_applies() {
    let code = |ws: &MacroWorkspace, t: &Tenant, name: &str, arity: usize, cat: Catalogue<'_>| {
        resolve(ws, t, name, arity, cat)
            .map(|_| ("ok", Severity::Hint))
            .unwrap_or_else(|u| (u.code, u.severity))
    };
    let prod = tenant("prod", "search");
    let es = tenant("es", "ES");
    let mut elsewhere = mac("x", &[], "d");
    elsewhere.app = Some("soc".to_owned());
    let ws = workspace(vec![elsewhere, mac("y", &["a"], "d")]);
    let cat = |name: &str| if name == "c" { vec![1] } else { Vec::new() };
    assert_eq!(
        code(&ws, &prod, "x", 0, &none),
        ("splunk_macro_not_visible", Severity::Error)
    );
    assert_eq!(
        code(&ws, &es, "y", 1, &none),
        ("splunk_macro_not_deployed", Severity::Error)
    );
    assert_eq!(
        code(&ws, &prod, "y", 2, &none),
        ("splunk_macro_arity", Severity::Error)
    );
    assert_eq!(code(&ws, &prod, "c", 1, &cat), ("ok", Severity::Hint));
    assert_eq!(
        code(&ws, &prod, "c", 0, &cat),
        ("splunk_macro_arity", Severity::Warning)
    );
    assert_eq!(
        code(&ws, &prod, "z", 0, &cat),
        ("splunk_macro_unknown", Severity::Warning)
    );
    // With a snapshot, the catalogue is skipped and an unknown name is an error.
    let mut ws = ws;
    let mut shared = mac("s", &[], "d");
    shared.app = Some("soc".to_owned());
    ws.snapshots.insert("prod".to_owned(), vec![shared].into());
    assert_eq!(
        code(&ws, &prod, "c", 1, &cat),
        ("splunk_macro_unknown", Severity::Error)
    );
    assert_eq!(
        code(&ws, &prod, "s", 0, &cat),
        ("splunk_macro_not_visible", Severity::Error)
    );
    let message = resolve(&ws, &prod, "y", 2, &none).unwrap_err().message;
    assert!(
        message.contains("`y` takes 1") && message.contains("'prod'"),
        "{message}"
    );
}

#[test]
fn expansion_substitutes_nests_and_maps_back() {
    let ws = workspace(vec![
        mac("outer", &["u"], "`inner($u$)` | stats count"),
        mac("inner", &["v"], "user=$v$"),
        {
            let mut e = mac("ev", &["d"], "\"x\" . \"$d$\"");
            e.iseval = true;
            e
        },
    ]);
    let prod = tenant("prod", "search");
    let search = "index=a `outer(bob)` | eval t=`ev(7)` | `catalogued` x";
    let cat = |name: &str| {
        if name == "catalogued" {
            vec![0]
        } else {
            Vec::new()
        }
    };
    let out = expand(search, &ws, &prod, &cat);
    assert_eq!(
        out.text,
        "index=a user=bob | stats count | eval t=\"opentide_iseval_ev\" | `catalogued` x"
    );
    assert!(out.findings.is_empty(), "{:?}", out.findings);
    let chains: Vec<Vec<String>> = out.pieces.iter().map(|p| p.chain.clone()).collect();
    assert_eq!(
        chains,
        [
            vec!["outer(1)".to_owned()],
            vec!["outer(1)".to_owned(), "inner(1)".to_owned()],
            vec!["ev(1)".to_owned()]
        ]
    );
    let inner = out.text.find("user").unwrap_or_default();
    assert_eq!(out.piece_at(inner).map(|p| p.chain.len()), Some(2));
    assert_eq!(out.piece_at(inner).map(|p| p.call.clone()), Some(8..20));
    // Outside the pieces, an offset maps back to the search's.
    let tail = out.text.find("| `catalogued`").unwrap_or_default();
    assert_eq!(
        out.source_offset(tail),
        search.find("| `catalogued`").unwrap_or_default()
    );
    assert_eq!(out.source_offset(0), 0);
    assert_eq!(out.source_offset(inner), 8);
    assert!(out.piece_at(0).is_none());
}

#[test]
fn cycles_and_depth_stop_at_the_outermost_call() {
    let prod = tenant("prod", "search");
    let ws = workspace(vec![mac("a", &[], "x `b`"), mac("b", &[], "`a` y")]);
    let out = expand("s `a` t", &ws, &prod, &none);
    assert_eq!(out.text, "s `a` t");
    assert!(out.pieces.is_empty());
    let codes: Vec<&str> = out.findings.iter().map(|f| f.code).collect();
    assert_eq!(codes, ["splunk_macro_cycle"]);
    assert_eq!(out.findings[0].span, 2..5);
    assert!(
        out.findings[0].message.contains("`a` → `b` → `a`"),
        "{}",
        out.findings[0].message
    );
    // A chain of 16 expands; one of 17 is too deep.
    let chain = |n: usize| {
        let macros: Vec<Macro> = (0..n)
            .map(|i| {
                if i + 1 < n {
                    mac(&format!("m{i}"), &[], &format!("`m{}`", i + 1))
                } else {
                    mac(&format!("m{i}"), &[], "end")
                }
            })
            .collect();
        expand("`m0`", &workspace(macros), &prod, &none)
    };
    let ok = chain(DEPTH_LIMIT);
    assert_eq!(ok.text, "end");
    assert!(ok.findings.is_empty());
    let deep = chain(DEPTH_LIMIT + 1);
    assert_eq!(deep.text, "`m0`");
    assert_eq!(
        deep.findings.iter().map(|f| f.code).collect::<Vec<_>>(),
        ["splunk_macro_depth"]
    );
}

#[test]
fn a_fan_out_stops_at_the_budget_at_the_outermost_call() {
    let prod = tenant("prod", "search");
    // 12 macros, each calling the next 8 times: 8^11 calls within the depth
    // limit, which must stop at the budget rather than exhaust memory.
    let macros: Vec<Macro> = (0..12)
        .map(|i| {
            if i < 11 {
                let call = format!("`m{}` ", i + 1);
                mac(&format!("m{i}"), &[], &call.repeat(8))
            } else {
                mac(&format!("m{i}"), &[], "end")
            }
        })
        .collect();
    let ws = workspace(macros);
    let started = std::time::Instant::now();
    let out = expand("index=main `m0` | stats count", &ws, &prod, &none);
    assert!(started.elapsed() < std::time::Duration::from_secs(10));
    assert_eq!(out.text, "index=main `m0` | stats count");
    assert!(out.pieces.is_empty());
    let found: Vec<(&str, Range<usize>)> = out
        .findings
        .iter()
        .map(|f| (f.code, f.span.clone()))
        .collect();
    assert_eq!(found, [("splunk_macro_depth", 11..15)]);
    assert!(out.findings[0].message.contains("grows past"));

    // Within the budget, a smaller fan-out expands in full.
    let small = workspace(vec![
        mac("a", &[], &"`b` ".repeat(8)),
        mac("b", &[], &"`c` ".repeat(8)),
        mac("c", &[], "x"),
    ]);
    let out = expand("`a`", &small, &prod, &none);
    assert!(out.findings.is_empty());
    assert_eq!(out.pieces.len(), 1 + 8 + 64);
}

#[test]
fn outermost_calls_past_the_search_budget_stay_as_written() {
    let prod = tenant("prod", "search");
    // Each `a` expands 1 + 8 + 64 + 512 = 585 calls: the 18th outermost call
    // passes CALL_LIMIT, and it and the rest stay as written.
    let ws = workspace(vec![
        mac("a", &[], &"`b` ".repeat(8)),
        mac("b", &[], &"`c` ".repeat(8)),
        mac("c", &[], &"`d` ".repeat(8)),
        mac("d", &[], "x"),
    ]);
    let search = "`a` ".repeat(20);
    let out = expand(&search, &ws, &prod, &none);
    let kept = CALL_LIMIT / 585;
    assert_eq!(out.outermost().count(), kept);
    assert_eq!(out.findings.len(), 20 - kept);
    assert!(out.findings.iter().all(|f| f.code == "splunk_macro_depth"));
    assert!(out.text.ends_with(&"`a` ".repeat(20 - kept)));
}

#[test]
fn a_large_expansion_stops_at_the_size_limit() {
    let prod = tenant("prod", "search");
    let big = "x".repeat(SIZE_LIMIT / 4 + 1);
    let ws = workspace(vec![mac("a", &[], &"`b` ".repeat(8)), mac("b", &[], &big)]);
    let out = expand("`a`", &ws, &prod, &none);
    assert_eq!(out.text, "`a`");
    assert_eq!(
        out.findings.iter().map(|f| f.code).collect::<Vec<_>>(),
        ["splunk_macro_depth"]
    );
}

/// `a` calls `b` and `c`; `b` calls `d`. The pieces `Expanded::pieces` lists are in pre-order:
/// an outer piece before the pieces inside it, and a piece before the ones after it.
#[test]
fn pieces_are_listed_in_pre_order() {
    let prod = tenant("prod", "search");
    let ws = workspace(vec![
        mac("a", &[], "[`b`|`c`]"),
        mac("b", &[], "B`d`"),
        mac("c", &[], "C"),
        mac("d", &[], "D"),
    ]);
    let out = expand("x `a` y `c` z", &ws, &prod, &none);
    assert_eq!(out.text, "x [BD|C] y C z");
    let seen: Vec<(String, std::ops::Range<usize>)> = out
        .pieces
        .iter()
        .map(|p| (p.chain.join(">"), p.range.clone()))
        .collect();
    assert_eq!(
        seen,
        [
            ("a".to_owned(), 2..8),
            ("a>b".to_owned(), 3..5),
            ("a>b>d".to_owned(), 4..5),
            ("a>c".to_owned(), 6..7),
            ("c".to_owned(), 11..12),
        ]
    );
    // Pre-order: each piece starts at or after the one before it, and one that starts
    // inside an earlier piece ends inside it.
    for (i, later) in out.pieces.iter().enumerate() {
        for earlier in &out.pieces[..i] {
            assert!(earlier.range.start <= later.range.start);
            if later.range.start < earlier.range.end {
                assert!(later.range.end <= earlier.range.end);
            }
        }
    }
}

/// The 1 MiB budget counts each macro's text as it is built, the call text an inner expansion
/// replaces afterwards included: `a` (3 bytes, a call of `b`) and `b` count together.
#[test]
fn the_size_budget_counts_a_macros_text_as_built_even_when_a_call_in_it_is_replaced() {
    let prod = tenant("prod", "search");
    let run = |b_len: usize| {
        let ws = workspace(vec![
            mac("a", &[], "`b`"),
            mac("b", &[], &"y".repeat(b_len)),
        ]);
        expand("`a`", &ws, &prod, &none)
    };
    // 3 + (SIZE_LIMIT - 3) bytes counted: exactly the budget, so it fits.
    let fits = run(SIZE_LIMIT - 3);
    assert!(fits.findings.is_empty(), "{:?}", fits.findings);
    assert_eq!(fits.text.len(), SIZE_LIMIT - 3);
    // One byte more passes it, though the text written (`b`'s alone) is under the limit.
    let over = run(SIZE_LIMIT - 2);
    assert_eq!(over.text, "`a`");
    assert_eq!(
        over.findings.iter().map(|f| f.code).collect::<Vec<_>>(),
        ["splunk_macro_depth"]
    );
    assert!(over.findings[0].message.contains("grows past"));
}

#[test]
fn an_argument_doubled_at_each_level_stops_at_the_size_limit() {
    let prod = tenant("prod", "search");
    // Each level calls the next with its argument twice: the text at the
    // innermost level is 2^15 times the argument, with no call before it
    // that the budget could stop at.
    let levels = DEPTH_LIMIT;
    let macros: Vec<Macro> = (0..levels)
        .map(|i| {
            if i + 1 < levels {
                mac(&format!("m{i}"), &["a"], &format!("`m{}($a$ $a$)`", i + 1))
            } else {
                mac(&format!("m{i}"), &["a"], "$a$")
            }
        })
        .collect();
    let ws = workspace(macros);
    let search = format!("`m0({})`", "x".repeat(100));
    let out = expand(&search, &ws, &prod, &none);
    assert!(
        out.text.len() <= search.len() + SIZE_LIMIT,
        "{} bytes from a search of {}",
        out.text.len(),
        search.len()
    );
    assert_eq!(out.text, search);
    assert!(out.pieces.is_empty());
    assert_eq!(
        out.findings.iter().map(|f| f.code).collect::<Vec<_>>(),
        ["splunk_macro_depth"]
    );
    assert!(out.findings[0].message.contains("grows past"));
}

#[test]
fn a_nested_unknown_call_is_reported_at_the_outermost_call_and_stays() {
    let prod = tenant("prod", "search");
    let ws = workspace(vec![mac("a", &[], "x `nope` `bad(`")]);
    let out = expand("`a`", &ws, &prod, &none);
    assert_eq!(out.text, "x `nope` `bad(`");
    let found: Vec<(&str, Range<usize>)> = out
        .findings
        .iter()
        .map(|f| (f.code, f.span.clone()))
        .collect();
    assert_eq!(
        found,
        [("splunk_macro_unknown", 0..3), ("splunk_macro_call", 0..3)]
    );
    assert!(
        out.findings[0]
            .message
            .starts_with("in the expansion of `a`")
    );
}

#[test]
fn file_cycles_resolve_in_the_entrys_own_app() {
    let prod = tenant("prod", "search");
    let a = mac("a", &[], "`b`");
    let b = mac("b", &[], "`a`");
    assert_eq!(file_cycle(&[&a, &b], &prod), Some(vec![0, 1]));
    let mut b_other = b.clone();
    b_other.app = Some("soc".to_owned());
    assert_eq!(file_cycle(&[&a, &b_other], &prod), None);
    let selfish = mac("s", &[], "`s`");
    assert_eq!(file_cycle(&[&selfish], &prod), Some(vec![0]));
    let c = mac("c", &[], "`d(1)`");
    let d = mac("d", &[], "`c`");
    assert_eq!(file_cycle(&[&c, &d], &prod), None, "d(1) is not d");
}

#[test]
fn a_macro_says_its_stanza_signature_and_app() {
    let mut m = mac("m", &["a", "b"], "d");
    assert_eq!(m.stanza(), "m(2)");
    assert_eq!(m.signature(), "m(a, b)");
    assert_eq!(m.app_on("search"), "search");
    m.app = Some("x".to_owned());
    assert_eq!(m.app_on("search"), "x");
    assert_eq!(stanza("n", 0), "n");
    assert_eq!(mac("n", &[], "").signature(), "n");
    assert_eq!(Sharing::parse("global"), Some(Sharing::Global));
    assert_eq!(Sharing::parse("app"), Some(Sharing::App));
    assert_eq!(Sharing::parse("user"), None);
    assert_eq!(Sharing::Global.as_str(), "global");
    assert_eq!(Sharing::App.as_str(), "app");
    let ws = workspace(vec![]);
    assert!(ws.is_empty());
    assert_eq!(ws.rule_tenants(Some(&["es".to_owned()])).len(), 1);
    assert_eq!(ws.rule_tenants(None).len(), 2);
    assert_eq!(ws.rule_tenants(Some(&[])).len(), 2);
    assert_eq!(ws.tenant("es").map(|t| t.app.as_str()), Some("ES"));
}

#[test]
fn a_workspace_is_empty_only_without_entries_and_without_snapshots() {
    let mut ws = workspace(vec![]);
    assert!(ws.is_empty());
    // An entry of the file alone is something to resolve against.
    let with_entry = workspace(vec![mac("m", &[], "d")]);
    assert!(!with_entry.is_empty());
    // A tenant's snapshot alone too, even one with no macro in it.
    ws.snapshots.insert("prod".to_owned(), Vec::new().into());
    assert!(!ws.is_empty());
    ws.snapshots.clear();
    assert!(ws.is_empty());
}

#[test]
fn a_backslash_skips_exactly_the_next_character_wherever_it_stands() {
    // The backslash is at byte 3, not 0: the escaped quote (byte 4) is skipped
    // and the call that starts at byte 5 is found. Skipping by doubling the
    // position (to byte 6) would step over the call's opening backtick.
    let text = "abc\\\"`m` | head";
    assert_eq!(text.find("`m`"), Some(5));
    assert_eq!(only_calls(text), [("m".to_owned(), Vec::new())]);
}

#[test]
fn a_wrong_arity_of_a_file_macro_stays_an_error_when_the_catalogue_knows_the_name() {
    let prod = tenant("prod", "search");
    let ws = workspace(vec![mac("m", &["a", "b"], "d")]);
    // The catalogue knows `m` with one argument, the file with two: the
    // file's definition is a real one, so a call of three is an error, and
    // not the warning that the catalogue alone would give.
    let catalogue = |name: &str| if name == "m" { vec![1] } else { Vec::new() };
    let error = resolve(&ws, &prod, "m", 3, &catalogue).unwrap_err();
    assert_eq!(error.code, "splunk_macro_arity");
    assert_eq!(error.severity, Severity::Error);
    assert!(
        error.message.contains("takes 1 or 2 argument(s)"),
        "{error:?}"
    );
    // With no macro of the file's by that name, the catalogue's arity is
    // only a warning.
    let bare = workspace(Vec::new());
    let warning = resolve(&bare, &prod, "m", 3, &catalogue).unwrap_err();
    assert_eq!(warning.code, "splunk_macro_arity");
    assert_eq!(warning.severity, Severity::Warning);
}

#[test]
fn the_source_map_is_bounded_monotone_and_agrees_with_the_pieces() {
    // Growing, shrinking and nested macros, a stop and a malformed call.
    let ws = workspace(vec![
        mac("grow", &["x"], "[$x$ $x$ `shrink(z)` $x$]"),
        mac("shrink", &["y"], ""),
        mac("two", &[], "`grow(ab)`:`grow(c)`"),
        mac("loop", &[], "`loop`"),
    ]);
    let prod = tenant("prod", "search");
    for search in [
        "a `grow(qq)` b `two` c `shrink(1)` d",
        "`two``two`",
        "x `loop` y `grow(1)",
        "`shrink(1)``grow(é)`é`two`",
        "",
    ] {
        let out = expand(search, &ws, &prod, &none);
        let mut last = 0;
        for at in 0..=out.text.len() {
            let source = out.source_offset(at);
            assert!(source <= search.len(), "{search:?} at {at}: {source}");
            assert!(source >= last, "{search:?} at {at}: {source} < {last}");
            last = source;
            if let Some(piece) = out.piece_at(at) {
                assert!(piece.range.contains(&at));
                assert_eq!(source, piece.call.start, "{search:?} at {at}");
            }
        }
        // Outside every piece the offset is the byte's own place less the
        // growth of the pieces before it.
        let mut shift = 0_isize;
        for piece in out.outermost() {
            assert_eq!(
                piece.range.start.cast_signed() - piece.call.start.cast_signed(),
                shift,
                "{search:?}"
            );
            shift += piece.range.len().cast_signed() - piece.call.len().cast_signed();
        }
        assert_eq!(
            out.text.len().cast_signed() - shift,
            search.len().cast_signed()
        );
    }
}

/// The macros over a range, and where the search writes it, are those of the
/// pieces around it, whatever the range.
#[test]
fn a_range_is_where_the_pieces_around_it_say() {
    let ws = workspace(vec![
        mac("grow", &["x"], "[$x$ $x$ `shrink(z)` $x$]"),
        mac("shrink", &["y"], ""),
        mac("two", &[], "`grow(ab)`:`grow(c)`"),
    ]);
    let prod = tenant("prod", "search");
    for search in [
        "a `grow(qq)` b `two` c `shrink(1)` d",
        "`two``two`",
        "`shrink(1)``grow(1)`e`two`f",
        "plain",
        "",
    ] {
        let out = expand(search, &ws, &prod, &none);
        let len = out.text.len();
        for (start, end) in (0..=len).flat_map(|s| (s..=len).map(move |e| (s, e))) {
            let around: Vec<&Piece> = out
                .pieces
                .iter()
                .filter(|p| p.range.contains(&start) && end <= p.range.end)
                .collect();
            let names: Vec<&String> = around.iter().filter_map(|p| p.chain.last()).collect();
            let over = out.piece_over(start, end);
            let chain: Vec<&String> = over.iter().flat_map(|p| &p.chain).collect();
            assert_eq!(chain, names, "{search:?} {start}..{end}");

            let (from, to) = out.source_range(start, end);
            assert!(
                from <= to && to <= search.len(),
                "{search:?} {start}..{end}"
            );
            if let Some(piece) = around.first() {
                assert_eq!(from..to, piece.call, "{search:?} {start}..{end}");
            } else if !out
                .outermost()
                .any(|p| p.range.start < end && start < p.range.end.max(p.range.start + 1))
            {
                // It touches no piece, so it is written as it is.
                assert_eq!(
                    search.as_bytes()[from..to],
                    out.text.as_bytes()[start..end],
                    "{search:?}"
                );
            }
        }
    }
}

#[test]
fn a_range_ends_before_a_macro_that_writes_nothing() {
    let ws = workspace(vec![mac("nothing", &[], ""), mac("some", &[], "u=b")]);
    let prod = tenant("prod", "search");
    let out = expand("u=a`nothing` `some`", &ws, &prod, &none);
    assert_eq!(out.text, "u=a u=b");
    assert_eq!(out.source_range(0, 3), (0, 3));
    assert_eq!(out.source_range(4, 7), (13, 19));
    assert_eq!(out.source_range(5, 6), (13, 19));
    assert_eq!(out.source_range(0, 5), (0, 19));
    assert!(out.piece_over(0, 5).is_none());
}

/// Whether some node of the graph reaches itself in one step or more: the
/// plain definition, by the transitive closure.
fn has_cycle(edges: &[Vec<usize>]) -> bool {
    let n = edges.len();
    let mut reach = vec![vec![false; n]; n];
    for (from, targets) in edges.iter().enumerate() {
        for &to in targets {
            if to < n {
                reach[from][to] = true;
            }
        }
    }
    for via in 0..n {
        for from in 0..n {
            for to in 0..n {
                if reach[from][via] && reach[via][to] {
                    reach[from][to] = true;
                }
            }
        }
    }
    (0..n).any(|node| reach[node][node])
}

#[test]
fn the_cycle_search_is_the_plain_definition_on_every_small_graph() {
    for n in 0..=4_usize {
        for bits in 0..(1_u32 << (n * n)) {
            let edges: Vec<Vec<usize>> = (0..n)
                .map(|from| {
                    (0..n)
                        .filter(|to| bits >> (from * n + to) & 1 == 1)
                        .collect()
                })
                .collect();
            let found = find_cycle(&edges);
            assert_eq!(found.is_some(), has_cycle(&edges), "{edges:?}");
            if let Some(cycle) = found {
                assert!(!cycle.is_empty(), "{edges:?}");
                for pair in cycle.windows(2) {
                    assert!(edges[pair[0]].contains(&pair[1]), "{edges:?}: {cycle:?}");
                }
                assert!(
                    edges[cycle[cycle.len() - 1]].contains(&cycle[0]),
                    "{edges:?}: {cycle:?}"
                );
            }
        }
    }
    // A target past the last node is no node.
    assert_eq!(find_cycle(&vec![vec![5], vec![0]]), None);
}

/// Inside a call, a backslash hides the byte after it and a backtick in double quotes is
/// text: neither closes the call.
#[test]
fn an_escaped_or_quoted_backtick_does_not_close_a_call() {
    let escaped = "`mm(ab\\`)` x";
    let spans: Vec<(usize, usize)> = calls(escaped)
        .iter()
        .map(|scanned| (scanned.span().start, scanned.span().end))
        .collect();
    assert_eq!(spans, [(0, 10)]);
    let quoted = "`m(\"a`b\")` x";
    assert_eq!(
        only_calls(quoted),
        [("m".to_owned(), vec!["\"a`b\"".to_owned()])]
    );
    assert_eq!(calls(quoted)[0].span(), 0..10);
}

/// A call whose quote is never closed is malformed up to and with its closing backtick.
#[test]
fn a_call_with_an_unclosed_quote_spans_to_its_backtick() {
    assert_eq!(
        calls("ab `m(\"x)` y"),
        [Scanned::Malformed {
            span: 3..10,
            message: "the call's quotes are not balanced".to_owned(),
        }]
    );
}

/// A backslash hides the byte after it, and parentheses and commas in quotes are text.
#[test]
fn arguments_split_outside_quotes_and_escapes() {
    assert_eq!(
        split_arguments("\"a\\\",b\", \"(\", \")\", x"),
        Ok(vec![
            "\"a\\\",b\"".to_owned(),
            "\"(\"".to_owned(),
            "\")\"".to_owned(),
            "x".to_owned(),
        ])
    );
}
