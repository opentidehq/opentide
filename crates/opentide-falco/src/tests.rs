//! The unit tests of the checks, the loader, the event types, the highlight
//! and the assists.

use super::*;
use crate::check::{FIELD_SETS_PREPARED, field_near_miss};
use crate::event_types::{CodeSet, EventCodes, MACRO_PARSES, MACRO_RESOLUTIONS, evt_num_invariant};
use crate::loader::{Expanded, expand_lists, leading_bool_op, resolve_list};
use opentide_core::CompletionKind;

/// The prepared names suggest what preparing them per call suggested,
/// for every source and a source the catalog does not list, over typos
/// of the fields, other names and unrelated ones.
#[test]
fn a_field_suggestion_is_the_one_preparing_per_call_gave() {
    let catalog = Catalog::cached();
    let mut sources: Vec<&str> = catalog.sources.iter().map(|s| s.name.as_str()).collect();
    sources.extend(["no_such_source", ""]);
    let mut probes: Vec<String> = Vec::new();
    for f in catalog.fields.iter().step_by(7) {
        let name = &f.name;
        probes.push(name.clone());
        probes.push(format!("{name}x"));
        probes.push(name.chars().skip(1).collect());
        probes.push(name.to_uppercase());
    }
    probes.extend(
        [
            "proc.nmae",
            "fd.nmae",
            "evt.tpye",
            "ka.verbx",
            "zzz",
            "",
            "é.name",
        ]
        .map(str::to_owned),
    );
    for source in sources {
        for probe in &probes {
            assert_eq!(
                field_near_miss(catalog, probe, source),
                near_miss(probe, catalog.field_names_for(source).into_iter()),
                "{source}: {probe}"
            );
        }
    }
}

/// A source's field names are prepared once, not for each unknown field
/// (ADR 0014, rule 7).
#[test]
fn unknown_fields_prepare_their_source_names_once() {
    let ctx = Context::default();
    let _ = analyze_with("proc.nmae = bash", &ctx);
    let prepared = FIELD_SETS_PREPARED.get();
    let codes = codes_of("proc.nmae = bash and fd.nmae = x and evt.tpye = open", &ctx);
    assert_eq!(
        codes
            .iter()
            .filter(|c| *c == codes::FALCO_UNKNOWN_FIELD)
            .count(),
        3,
        "{codes:?}"
    );
    assert_eq!(FIELD_SETS_PREPARED.get() - prepared, 0);
}

fn codes_of(text: &str, ctx: &Context) -> Vec<String> {
    analyze_with(text, ctx)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

/// A condition with no event-type check (as a macro's): most tests
/// are about one check, not about narrowing a rule's event types.
fn plain(text: &str) -> Vec<String> {
    codes_of(
        text,
        &Context {
            macro_condition: true,
            ..Context::default()
        },
    )
}

fn rule(text: &str) -> Vec<String> {
    codes_of(text, &Context::default())
}

#[test]
fn a_default_rule_condition_is_clean() {
    let text = "spawned_process and container and shell_procs and proc.tty != 0 \
                and container_entrypoint and not user_expected_terminal_shell_in_container_conditions";
    let r = analyze(text);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    assert!(r.tokens.iter().any(|t| t.capture == "macro"));
    assert!(r.tokens.iter().any(|t| t.capture == "property"));
    assert!(r.tokens.iter().any(|t| t.capture == "keyword"));
}

#[test]
fn syntax_errors_are_errors() {
    for text in [
        "proc.name =",
        "(proc.name = bash",
        "proc.name in (bash, sh",
        "and and proc.name = x",
        "proc.name not = bash",
    ] {
        assert!(
            plain(text).contains(&codes::FALCO_PARSE_ERROR.to_string()),
            "{text}"
        );
    }
    let d = analyze("(proc.name = bash").diagnostics;
    assert_eq!(d[0].severity, Severity::Error);
}

#[test]
fn fields_are_checked_for_the_source() {
    let c = plain("proc.nmae = bash");
    assert_eq!(c, vec![codes::FALCO_UNKNOWN_FIELD]);
    let d = analyze("proc.nmae = bash").diagnostics;
    assert_eq!(d[0].suggestion.as_deref(), Some("proc.name"));
    assert_eq!(plain("ka.verb = create"), vec![codes::FALCO_UNKNOWN_FIELD]);
    let k8s = Context {
        source: Some("k8s_audit".into()),
        ..Context::default()
    };
    assert!(codes_of("ka.verb = create and ka.target.resource = pods", &k8s).is_empty());
    assert_eq!(
        codes_of("proc.name = bash", &k8s),
        vec![codes::FALCO_UNKNOWN_FIELD]
    );
    // Arguments: bracketed and dotted.
    assert!(plain("proc.aname[2] = sshd and evt.arg.flags contains O_TRUNC").is_empty());
    // An unknown source is not checked.
    let custom = Context {
        source: Some("my_plugin".into()),
        ..Context::default()
    };
    assert!(codes_of("my.field = 1", &custom).is_empty());
}

#[test]
fn macros_and_lists_resolve_through_the_block() {
    assert_eq!(plain("my_private_macro"), vec![codes::FALCO_UNKNOWN_MACRO]);
    let mut ctx = Context {
        macro_condition: true,
        ..Context::default()
    };
    ctx.macros
        .insert("my_private_macro".into(), "proc.name = x".into());
    ctx.lists.insert("my_list".into(), vec!["a".into()]);
    assert!(codes_of("my_private_macro and proc.name in (my_list, b)", &ctx).is_empty());
    assert_eq!(codes_of("my_list", &ctx), vec![codes::FALCO_MISPLACED_LIST]);
    assert_eq!(plain("shell_binaries"), vec![codes::FALCO_MISPLACED_LIST]);
    assert!(codes_of("proc.name in my_list", &ctx).is_empty());
    assert_eq!(
        plain("proc.name in nope_list"),
        vec![codes::FALCO_UNKNOWN_LIST]
    );
    let d = analyze("spawned_proces").diagnostics;
    assert_eq!(d[0].suggestion.as_deref(), Some("spawned_process"));
}

#[test]
fn operators_and_values_follow_the_field_type() {
    // libsinsp compares strings with `<` and `>`; a number value is a string.
    assert!(plain("proc.name > 5").is_empty());
    assert_eq!(
        plain("proc.pid contains 5"),
        vec![codes::FALCO_OPERATOR_TYPE]
    );
    assert_eq!(plain("proc.pid = abc"), vec![codes::FALCO_VALUE_TYPE]);
    assert_eq!(plain("evt.failed = maybe"), vec![codes::FALCO_VALUE_TYPE]);
    assert!(plain("evt.failed = true and proc.pid > 1 and len(proc.args) > 10").is_empty());
    assert_eq!(
        plain("len(proc.args) startswith x"),
        vec![codes::FALCO_OPERATOR_TYPE]
    );
    assert!(plain("tolower(proc.name) startswith bash").is_empty());
    assert_eq!(plain("fd.sip = 10.0.0.300"), vec![codes::FALCO_VALUE_TYPE]);
    assert!(plain("fd.snet in (10.0.0.0/8, 192.168.0.0/16)").is_empty());
    assert_eq!(
        plain("evt.buffer bcontains 4865Z0"),
        vec![codes::FALCO_VALUE_TYPE]
    );
    assert_eq!(
        plain("proc.name regex '('"),
        vec![codes::FALCO_INVALID_REGEX]
    );
    assert_eq!(
        plain("proc.name = val(proc.pid)"),
        vec![codes::FALCO_RHS_FIELD]
    );
    assert_eq!(plain("proc.name[1] = x"), vec![codes::FALCO_FIELD_ARGUMENT]);
    assert_eq!(
        plain("evt.arg.nosuch = x"),
        vec![codes::FALCO_FIELD_ARGUMENT]
    );
}

/// A transformer's hover is its doc, wherever the pointer is on its name or
/// its `(`: the token is `tolower(`, `(` included, and the doc is under
/// `tolower`.
#[test]
fn a_transformers_hover_is_its_doc() {
    let ctx = Context::default();
    for (name, doc) in [
        ("tolower", "The field's value in lower case."),
        ("toupper", "The field's value in upper case."),
        ("b64", "The field's value, base64-decoded."),
        ("basename", "The last path element of the field's value."),
        ("len", "The length of the field's value"),
        ("join", "Joins a list into one string"),
        ("concat", "Concatenates strings"),
        (
            "getopt",
            "Parses command-line options from a list of strings",
        ),
    ] {
        let text = format!("{name}(proc.name) = x");
        for at in [0, 1, name.len()] {
            let shown = hover(&text, at, &ctx).unwrap_or_default();
            assert!(
                shown.starts_with(&format!("**`{name}`** (Falco)\n\n{doc}")),
                "{name} at {at}: {shown:?}"
            );
        }
    }
    // `val(` is a transformer-name token too (`val(` included), so its doc
    // shows on `v`, `a` and its `(`, as a transformer's does.
    let text = "proc.pname = val(proc.name)";
    for at in [13, 14, 16] {
        let shown = hover(text, at, &ctx).unwrap_or_default();
        assert!(
            shown.starts_with("**`val`** (Falco)\n\nThe value of another field"),
            "val at {at}: {shown:?}"
        );
    }
    // The field inside is still the field's.
    let shown = hover("tolower(proc.name) = x", 8, &ctx).unwrap_or_default();
    assert!(shown.contains("proc.name"), "{shown:?}");
    assert!(!shown.contains("lower case"), "{shown:?}");
}

/// The example in a multivalue transformer's hover is a check Falco loads:
/// it compiles, its one finding `falco_newer_syntax` (transformers need a
/// recent Falco), and no transformer, field or parse finding (#3604). libsinsp's `getopt`
/// and `join` take a list (`getopt() first argument must be a list`,
/// `join() second argument must be a list`,
/// `sinsp_filtercheck_multivalue_transformer.cpp`); `proc.args` and
/// `proc.aname` are one `CHARBUF` each, not lists (no `EPF_IS_LIST`,
/// `sinsp_filtercheck_thread.cpp`), and `fd.types` is one. So `getopt`'s
/// example lists `proc.args[0]` and `proc.args[1]` and `join`'s takes
/// `fd.types`; the two old examples stay refused.
#[test]
fn a_multivalue_transformers_hover_example_compiles() {
    let ctx = Context::default();
    for (name, example) in [
        ("getopt", "getopt((proc.args[0], proc.args[1]), \"nt:\")[t]"),
        ("join", "join(\",\", fd.types)"),
        ("concat", "concat(proc.name, \"-\", proc.pname)"),
    ] {
        let text = format!("{name}(proc.name, proc.pname) = x");
        let shown = hover(&text, 1, &ctx).unwrap_or_default();
        assert_eq!(shown.split('`').nth(3), Some(example), "{shown:?}");
        let found = plain(&format!("{example} = x"));
        assert_eq!(found, vec![codes::FALCO_NEWER_SYNTAX], "{example}");
    }
    for refused in [
        "getopt(proc.args, \"nt:\")[t] = x",
        "join(\",\", proc.aname) = x",
    ] {
        assert!(
            plain(refused).iter().any(|c| c == codes::FALCO_TRANSFORMER),
            "{refused}"
        );
    }
}

#[test]
fn libsinsp_syntax_beyond_the_basics() {
    for text in [
        "proc.name = anyof (bash, sh)",
        "proc.name startswith oneof (/usr, /bin)",
        "not(proc.name = x)",
        "proc.pid > 0x10 and proc.pid < 1e+9",
        "getopt(proc.args, \"nt:\")[t] = x",
        "concat(proc.name, \"-\", proc.pname) = a-b",
        "join(\",\", (proc.name, proc.pname)) = \"a,b\"",
        "fd.name exists and proc.name in ()",
    ] {
        let c = plain(text);
        assert!(
            !c.iter().any(|c| c == codes::FALCO_PARSE_ERROR),
            "{text}: {c:?}"
        );
    }
    assert_eq!(
        plain("proc.name = anyof (bash, sh)"),
        vec![codes::FALCO_NEWER_SYNTAX]
    );
    // libsinsp parses hex numbers, then refuses them as integer values.
    assert_eq!(plain("proc.pid = 0x10"), vec![codes::FALCO_VALUE_TYPE]);
    // A word operator needs a blank after it.
    assert_eq!(
        plain("proc.name contains(x)"),
        vec![codes::FALCO_PARSE_ERROR]
    );
}

#[test]
fn falco_loader_warnings() {
    assert_eq!(
        plain("proc.name = bash and evt.dir = <"),
        vec![codes::FALCO_DEPRECATED_FIELD]
    );
    assert!(rule("open_read and evt.dir = <").contains(&codes::FALCO_DEPRECATED_FIELD.to_string()));
    let k8s = Context {
        source: Some("k8s_audit".into()),
        ..Context::default()
    };
    assert_eq!(
        codes_of("ka.user.name = <NA>", &k8s),
        vec![codes::FALCO_UNSAFE_NA_CHECK]
    );
    // No evt.type: every event (warned); a macro narrows it.
    assert_eq!(rule("proc.name = bash"), vec![codes::FALCO_NO_EVTTYPE]);
    assert!(rule("spawned_process and proc.name = bash").is_empty());
    assert!(rule("evt.type in (open, openat) and not proc.name = bash").is_empty());
    assert_eq!(rule("not evt.type = open"), vec![codes::FALCO_NO_EVTTYPE]);
    let macro_ctx = Context {
        macro_condition: true,
        ..Context::default()
    };
    assert!(codes_of("proc.name = bash", &macro_ctx).is_empty());
    assert_eq!(
        rule("proc.name regex bash"),
        vec![codes::FALCO_REGEX_SIMPLE, codes::FALCO_NO_EVTTYPE]
    );
}

#[test]
fn lists_expand_as_falco_expands_them() {
    let mut ctx = Context::default();
    ctx.lists
        .insert("two".into(), vec!["a".into(), "b c".into()]);
    ctx.lists.insert("one".into(), vec!["a".into()]);
    assert!(codes_of("spawned_process and proc.name in (two, x)", &ctx).is_empty());
    assert!(codes_of("spawned_process and proc.name in one", &ctx).is_empty());
    assert_eq!(
        codes_of("spawned_process and proc.name = two", &ctx),
        vec![codes::FALCO_MISPLACED_LIST]
    );
    assert_eq!(
        codes_of("spawned_process and proc.name in two", &ctx),
        vec![codes::FALCO_MISPLACED_LIST]
    );
    // A value of an expanded list maps back to the list's name.
    ctx.lists
        .insert("pids".into(), vec!["1".into(), "x".into()]);
    let d = analyze_with("spawned_process and proc.pid in (pids)", &ctx).diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, codes::FALCO_VALUE_TYPE);
    assert_eq!(d[0].range.start.character, 33);
}

#[test]
fn a_condition_its_lists_make_too_long_is_an_error() {
    let mut ctx = Context::default();
    // Each list names the next twice, so the text doubles at each.
    for n in 0..40 {
        let next = format!("l{:02}", n + 1);
        ctx.lists
            .insert(format!("l{n:02}"), vec![next.clone(), next]);
    }
    assert_eq!(
        codes_of("proc.name in (l00)", &ctx),
        vec![codes::FALCO_PARSE_ERROR]
    );
    let exception = crate::exceptions::Exception {
        name: "e".into(),
        fields: Some(crate::exceptions::Strs::One("proc.name".into())),
        comps: None,
        values: vec![crate::exceptions::Item::Scalar("l00".into())],
    };
    let found: Vec<_> = crate::exceptions::check(&[exception], &ctx)
        .into_iter()
        .map(|f| (f.code, f.message))
        .collect();
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, codes::FALCO_EXCEPTION);
    assert!(found[0].1.contains(crate::loader::TOO_LONG), "{found:?}");
}

/// Falco 0.45.2 loads 1200 exception rows that each name a list of 27 items.
#[test]
fn many_exception_rows_that_name_a_list_are_checked() {
    let mut ctx = Context::default();
    let items: Vec<String> = (0..27).map(|i| format!("binary{i:02}")).collect();
    ctx.lists.insert("mine".to_owned(), items);
    let row = crate::exceptions::Item::List(vec![
        crate::exceptions::Item::Scalar("mine".into()),
        crate::exceptions::Item::Scalar("/etc/x".into()),
    ]);
    let exception = crate::exceptions::Exception {
        name: "e".into(),
        fields: Some(crate::exceptions::Strs::Many(vec![
            "proc.name".into(),
            "fd.name".into(),
        ])),
        comps: Some(crate::exceptions::Strs::Many(vec!["in".into(), "=".into()])),
        values: vec![row; 1200],
    };
    let found = crate::exceptions::check(&[exception], &ctx);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn tunings_append_with_and_or_or() {
    let tuning = Context {
        append: Some(true),
        ..Context::default()
    };
    let rule = Context {
        append: Some(false),
        ..Context::default()
    };
    assert!(codes_of("and not proc.pname in (sshd)", &tuning).is_empty());
    assert_eq!(
        codes_of("not proc.pname in (sshd)", &tuning),
        vec![codes::FALCO_APPEND_CONDITION]
    );
    assert_eq!(
        codes_of("and proc.name = x", &rule),
        vec![codes::FALCO_APPEND_CONDITION]
    );
    assert!(plain("or proc.name = x").is_empty());
}

#[test]
fn an_empty_condition_is_refused() {
    // Falco's rules schema: "Value must be non-empty".
    assert_eq!(
        codes_of("   ", &Context::default()),
        vec![codes::FALCO_PARSE_ERROR]
    );
}

#[test]
fn a_tuning_is_judged_on_the_tuned_rule_with_it_appended() {
    let tuning = |rule: &str| Context {
        append: Some(true),
        tuned_rule: Some(rule.into()),
        ..Context::default()
    };
    // Falco warns LOAD_NO_EVTTYPE: `<rule condition> or proc.name = sshd`.
    assert_eq!(
        codes_of(
            "or proc.name = sshd",
            &tuning("Terminal shell in container")
        ),
        vec![codes::FALCO_NO_EVTTYPE]
    );
    // An `and not` keeps the tuned rule's event types.
    assert!(
        codes_of(
            "and not proc.pname in (kubectl)",
            &tuning("Terminal shell in container")
        )
        .is_empty()
    );
    // A rule the defaults do not have: nothing to judge (Tide reports falco_unknown_rule).
    assert!(codes_of("or proc.name = sshd", &tuning("No such rule")).is_empty());
}

#[test]
fn hover_names_differing_later_definitions() {
    let h = hover(
        "evt.type = connect and inbound_outbound",
        26,
        &Context::default(),
    )
    .unwrap();
    // First defined in the incubating file; the sandbox file differs.
    assert!(
        h.contains("Defined in `falcosecurity/rules/rules/falco-incubating_rules.yaml`"),
        "{h}"
    );
    assert!(
        h.contains("Defined differently later") && h.contains("falco-sandbox_rules.yaml"),
        "{h}"
    );
}

#[test]
fn default_definitions_follow_the_stable_rules_file() {
    let catalog = Catalog::cached();
    assert!(
        catalog.macros["spawned_process"]
            .origin
            .ends_with("/falco_rules.yaml")
    );
    assert!(catalog.rules.contains_key("Terminal shell in container"));
}

#[test]
fn output_fields_are_checked() {
    let r = analyze_output(
        "Shell (user=%user.name proc=%proc.nmae parent=%proc.aname[2] %container.info)",
        &Context::default(),
    );
    let codes: Vec<_> = r.diagnostics.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(
        codes,
        vec![codes::FALCO_UNKNOWN_FIELD, codes::FALCO_DEPRECATED_FIELD]
    );
    assert_eq!(r.diagnostics[0].suggestion.as_deref(), Some("proc.name"));
    assert_eq!(r.tokens.len(), 3);
}

#[test]
fn hover_explains_fields_macros_lists_and_operators() {
    let ctx = Context::default();
    let text = "spawned_process and proc.name in (shell_binaries) and fd.name startswith /etc";
    let at = |needle: &str| text.find(needle).unwrap() + 1;
    assert!(
        hover(text, at("proc.name"), &ctx)
            .unwrap()
            .contains("CHARBUF")
    );
    assert!(
        hover(text, at("spawned_process"), &ctx)
            .unwrap()
            .contains("macro")
    );
    assert!(
        hover(text, at("shell_binaries"), &ctx)
            .unwrap()
            .contains("bash")
    );
    assert!(
        hover(text, at("startswith"), &ctx)
            .unwrap()
            .contains("starts with")
    );
}

#[test]
fn completion_offers_what_fits_the_position() {
    let ctx = Context::default();
    let labels = |text: &str| -> Vec<String> {
        completions(text, text.len(), &ctx)
            .into_iter()
            .map(|i| i.label)
            .collect()
    };
    // Filtered by the dotted prefix already typed.
    let start = labels("proc.");
    assert!(start.iter().any(|l| l == "proc.name"));
    assert!(start.iter().all(|l| l.starts_with("proc.")));
    let check = labels("proc.name = bash and ");
    assert!(check.iter().any(|l| l == "spawned_process"));
    assert!(check.iter().any(|l| l == "proc.name"));
    // After an operator, a free string field takes no suggestion.
    assert!(labels("proc.name startswith ").is_empty());
    assert!(labels("fd.l4proto = ").iter().any(|l| l == "tcp"));
    let ops = labels("proc.name ");
    assert!(ops.iter().any(|l| l == "startswith"));
    assert!(!ops.iter().any(|l| l == "proc.name"));
    let list = labels("evt.type in (open, ");
    assert!(list.iter().any(|l| l == "shell_binaries"));
    assert!(list.iter().any(|l| l == "execve"));
}

#[test]
fn severities_match_the_codes_table() {
    for (code, severity) in CODES {
        assert!(codes::describe(code).is_some(), "{code}");
        let _ = severity;
    }
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = "proc.name = \u{e9}";
    let inside = src.find('\u{e9}').unwrap() + 1;
    let ctx = Context::default();
    assert!(completions(src, inside, &ctx).is_empty());
    assert!(output_completions(src, inside, &ctx).is_empty());
    assert_eq!(hover(src, inside, &ctx), None);
}

/// Found turning on `clippy::string_slice` (#1946): after a list at the
/// start of the text, or a name that starts with a multi-byte character,
/// the search went on from inside a character, which `get` read as the
/// end of the text: the occurrences after it stayed unexpanded. Falco's
/// byte search finds them.
#[test]
fn a_list_expands_after_a_multi_byte_character() {
    let expand = |text: &str, name: &str| {
        let mut t = Expanded::new(text);
        resolve_list(&mut t, name, &["a".to_owned(), "b c".to_owned()]);
        t.text().to_owned()
    };
    assert_eq!(expand("l é in (l)", "l"), "a, \"b c\" é in ( a, \"b c\" )");
    assert_eq!(expand("éx é (é)", "é"), "éx a, \"b c\" ( a, \"b c\" )");
    assert_eq!(expand("😀x (😀)", "😀"), "😀x ( a, \"b c\" )");
}

/// Conditions and outputs with multi-byte text in every place the crate
/// cuts: the field classes' arguments (`evt.arg`, `evt.type.is`,
/// `proc.aname`, `proc.env`, `thread.cgroup`, `fd.types`, a plugin
/// field), list expansion, field names used as values, tunings and output
/// placeholders. The ranges are checked in debug builds (`cut`).
const MULTI_BYTE: &[&str] = &[
    "evt.arg[é😀] = é and evt.arg.é😀 = 😀 and evt.rawarg.😀 = 1 and evt.around[é]",
    "evt.type.is.é😀 and proc.aname[é😀] = x and proc.env[😀] = é and proc.env[é",
    "thread.cgroup.é😀 = x and fd.types[é😀] = 1 and fd.types[😀 and container.mount[é😀] = x",
    "é😀_list and proc.name in (é😀_list, é😀) and fd.name = proc.name[é😀] and fd.name = \"proc.args[😀]\"",
    "and é😀 = 1 or proc.name pmatch (é😀) and fd.name regex '^é😀.*$' and proc.cmdline contains \"😀",
];
const MULTI_BYTE_OUTPUTS: &[&str] = &[
    "%é😀 %proc.name[é😀] %evt.arg.😀 %12é %container.info😀 %(é😀 %proc.aname[😀] é%",
    "*user=%user.name😀 cmd=%proc.cmdline é😀 %fd.types[é😀]%",
];

#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    let mut ctx = Context::default();
    ctx.lists.insert(
        "é😀_list".to_owned(),
        vec!["é😀".to_owned(), "a b".to_owned()],
    );
    ctx.macros
        .insert("é😀".to_owned(), "proc.name = é😀".to_owned());
    for (texts, output) in [(MULTI_BYTE, false), (MULTI_BYTE_OUTPUTS, true)] {
        for text in texts {
            let result = if output {
                analyze_output(text, &ctx)
            } else {
                analyze_with(text, &ctx)
            };
            for token in &result.tokens {
                assert!(
                    text.get(token.span.start..token.span.end).is_some(),
                    "{text}"
                );
            }
            let _ = check_position_names(text, &ctx);
            let _ = fields(text);
            for (offset, _) in text.char_indices().chain([(text.len(), ' ')]) {
                let _ = hover(text, offset, &ctx);
                let _ = completions(text, offset, &ctx);
                let _ = output_completions(text, offset, &ctx);
                let prefix = text.get(..offset).unwrap();
                let _ = analyze_with(prefix, &ctx);
                let _ = analyze_output(prefix, &ctx);
                let _ = occurs_delimited(text, prefix);
                let _ = occurs_delimited(text, text.get(offset..).unwrap());
            }
        }
    }
}

#[test]
fn helpers_read_multi_byte_text() {
    assert_eq!(cut("é😀x", 0, 2), "é");
    assert_eq!(cut("é😀x", 2, 7), "😀x");
    assert!(occurs_delimited("é (😀) x", "😀"));
    assert!(!occurs_delimited("é😀 x", "😀"));
    assert!(occurs_delimited("é😀 x é😀", "é😀"));
    assert_eq!(leading_bool_op(" \u{a0}and x"), Some((3, 6)));
    assert_eq!(leading_bool_op("\t and (x"), Some((2, 5)));
    assert_eq!(leading_bool_op("\u{8} or\u{8}x"), Some((2, 4)));
}

mod event_code_tests {
    use super::*;
    use std::collections::BTreeSet;

    /// The resolver as it was: sets of code strings, each macro expanded and
    /// parsed at each use.
    struct ByStrings<'a> {
        ctx: &'a Context,
        all: BTreeSet<String>,
    }

    impl ByStrings<'_> {
        fn names_to_codes(names: &[&str]) -> BTreeSet<String> {
            let catalog = Catalog::cached();
            let mut out = BTreeSet::new();
            for n in names {
                if let Some(codes) = catalog.event_codes(n) {
                    out.extend(codes.iter().cloned());
                } else if catalog.syscalls.contains(*n)
                    && let Some(generic) = catalog.event_codes("syscall")
                {
                    out.extend(generic.iter().cloned());
                }
            }
            out
        }

        fn invert(&self, set: &BTreeSet<String>) -> BTreeSet<String> {
            self.all.difference(set).cloned().collect()
        }

        fn codes(&self, e: &expr::Expr, negated: bool, depth: usize) -> Option<BTreeSet<String>> {
            use expr::Expr;
            if depth > 32 {
                return None;
            }
            let all = || self.all.clone();
            Some(match e {
                Expr::And(children, _) | Expr::Or(children, _) => {
                    let conjunction = matches!(e, Expr::And(..)) != negated;
                    let mut acc = if conjunction { all() } else { BTreeSet::new() };
                    for c in children {
                        let s = self.codes(c, negated, depth + 1)?;
                        acc = if conjunction {
                            acc.intersection(&s).cloned().collect()
                        } else {
                            acc.union(&s).cloned().collect()
                        };
                    }
                    acc
                }
                Expr::Not(child, _) => self.codes(child, !negated, depth + 1)?,
                Expr::Identifier(name, _) => {
                    let condition = self.ctx.macros.get(name).cloned().or_else(|| {
                        Catalog::cached()
                            .macros
                            .get(name)
                            .map(|m| m.condition.clone())
                    })?;
                    let expanded = expand_lists(&condition, self.ctx);
                    let ast = crate::lower::parse_plain(expanded.text()).ok()?;
                    self.codes(&ast, negated, depth + 1)?
                }
                Expr::Binary {
                    left, op, right, ..
                } => {
                    let evttype = matches!(&**left, Expr::Field { name, arg: None, .. } if name == "evt.type" || name == "syscall.type");
                    if evttype && matches!(op.as_str(), "==" | "=" | "!=" | "in") {
                        let names: Vec<&str> = match &**right {
                            Expr::Value(v, _) => vec![v.as_str()],
                            Expr::List(values, _) => {
                                values.iter().map(|(v, _)| v.as_str()).collect()
                            }
                            _ => return Some(all()),
                        };
                        let mut set = Self::names_to_codes(&names);
                        if op == "!=" {
                            set = self.invert(&set);
                        }
                        if negated {
                            set = self.invert(&set);
                        }
                        set
                    } else if let Some(known) = evt_num_invariant(left, op, right) {
                        let set = if known { all() } else { BTreeSet::new() };
                        if negated { self.invert(&set) } else { set }
                    } else {
                        all()
                    }
                }
                _ => all(),
            })
        }
    }

    fn names(set: &CodeSet) -> BTreeSet<String> {
        Catalog::cached()
            .all_codes
            .iter()
            .enumerate()
            .filter(|(i, _)| set.0[i / 64] & (1 << (i % 64)) != 0)
            .map(|(_, c)| c.clone())
            .collect()
    }

    /// Every condition of the bundled catalog, its macros' and its rules', and
    /// a few written here: compiled in, no file read (`check-io-free.sh`).
    fn conditions() -> Vec<String> {
        let catalog = Catalog::cached();
        let mut out: Vec<String> = catalog
            .macros
            .values()
            .map(|m| m.condition.clone())
            .collect();
        out.extend(catalog.rules.values().map(|r| r.condition.clone()));
        out.extend(
            [
                "evt.type != open and not (evt.type in (execve, connect) or proc.name = sh)",
                "not evt.type = execve and evt.num > 0",
                "evt.num = 0 or evt.type in (open, openat, read)",
                "spawned_process and not unknown_macro",
                "evt.type = no_such_event or syscall.type = openat2",
            ]
            .map(str::to_owned),
        );
        out
    }

    /// The bit sets give the string sets' codes, for every condition and both
    /// signs, unknown macros (`None`) included (ADR 0014 §1).
    #[test]
    fn the_bit_sets_are_the_string_sets() {
        // A block of its own: a list and a macro that replace the catalog's,
        // so the catalog macros' shared expansion must not serve it.
        let mut block = Context::default();
        let catalog = Catalog::cached();
        if let Some(list) = catalog.lists.keys().next() {
            block.lists.insert(list.clone(), vec!["execve".to_owned()]);
        }
        block.macros.insert(
            "spawned_process".to_owned(),
            "evt.type = connect".to_owned(),
        );
        let (mut compared, mut unknown) = (0, 0);
        for ctx in [Context::default(), block] {
            let ctx = &ctx;
            let old = ByStrings {
                ctx,
                all: Catalog::cached().all_codes.clone(),
            };
            for condition in conditions() {
                let Ok(ast) = crate::lower::parse_plain(expand_lists(&condition, ctx).text())
                else {
                    continue;
                };
                for negated in [false, true] {
                    let mut new = EventCodes::new(ctx);
                    let bits = new.codes(&ast, negated, 0);
                    let strings = old.codes(&ast, negated, 0);
                    assert_eq!(bits.as_ref().map(names), strings, "{condition:?} {negated}");
                    assert_eq!(bits.map(|b| b.len()), strings.map(|s| s.len()));
                    compared += 1;
                    unknown += usize::from(new.codes(&ast, negated, 0).is_none());
                }
            }
        }
        assert!(
            compared > 200 && unknown > 0,
            "{compared} compared, {unknown} unknown"
        );
    }

    /// The thread's catalog-macro expansions serve no block that redefines a
    /// macro or defines lists, even after another analysis filled them.
    #[test]
    fn a_block_is_not_served_the_catalogs_expansion() {
        let condition = "spawned_process";
        let plain = Context::default();
        let ast = crate::lower::parse_plain(condition).expect("a condition");
        let filled = EventCodes::new(&plain)
            .codes(&ast, false, 0)
            .map(|s| s.len());
        // A block that redefines the macro, with no lists.
        let mut redefined = Context::default();
        redefined.macros.insert(
            "spawned_process".to_owned(),
            "evt.type = connect".to_owned(),
        );
        let connect = EventCodes::names_to_codes(&["connect"]);
        assert_eq!(
            EventCodes::new(&redefined).codes(&ast, false, 0),
            Some(connect.clone())
        );
        assert_ne!(filled, Some(connect.len()));
        // A block list that a catalog macro's expansion reads: the macro's
        // codes follow the block's list, not the catalog's.
        let catalog = Catalog::cached();
        let mut checked = 0;
        for (name, m) in &catalog.macros {
            let Some(list) = catalog
                .lists
                .keys()
                .find(|l| m.condition.contains(l.as_str()))
            else {
                continue;
            };
            let mut block = Context::default();
            block.lists.insert(
                list.clone(),
                vec!["x) or evt.type = open or proc.name in (y".to_owned()],
            );
            let ast = crate::lower::parse_plain(name).expect("a macro name");
            let old = ByStrings {
                ctx: &block,
                all: catalog.all_codes.clone(),
            };
            let _ = EventCodes::new(&plain).codes(&ast, false, 0);
            let new = EventCodes::new(&block).codes(&ast, false, 0);
            assert_eq!(new.as_ref().map(names), old.codes(&ast, false, 0), "{name}");
            checked += 1;
        }
        assert!(checked > 20, "{checked}");
    }

    /// A macro reached again at the same depth and sign is resolved once
    /// (ADR 0014 §7): each reference resolved it again.
    #[test]
    fn a_macro_is_resolved_once_per_depth_and_sign() {
        let ctx = Context::default();
        let ast =
            crate::lower::parse_plain("open_write or open_write or open_write or not open_write")
                .expect("a condition");
        let before = MACRO_RESOLUTIONS.get();
        EventCodes::new(&ctx).codes(&ast, false, 0);
        // `open_write` at depth 1 in each sign, then the macros below it once.
        let first = MACRO_RESOLUTIONS.get() - before;
        let before = MACRO_RESOLUTIONS.get();
        let single =
            crate::lower::parse_plain("open_write or not open_write").expect("a condition");
        EventCodes::new(&ctx).codes(&single, false, 0);
        assert_eq!(first, MACRO_RESOLUTIONS.get() - before);
    }

    /// A condition's macros are each expanded and parsed once per analysis
    /// (ADR 0014 §7): each use of one parsed it again. With no block lists, a
    /// catalog macro is parsed once per thread.
    #[test]
    fn each_macro_is_parsed_once() {
        let condition = "spawned_process and (spawned_process or open_write) and not (open_write and spawned_process)";
        // A block list: the shared expansion does not serve it.
        let mut block = Context::default();
        block
            .lists
            .insert("my_list".to_owned(), vec!["a".to_owned()]);
        let ast =
            crate::lower::parse_plain(expand_lists(condition, &block).text()).expect("a condition");
        let mut resolver = EventCodes::new(&block);
        let before = MACRO_PARSES.get();
        resolver.codes(&ast, false, 0);
        assert_eq!(MACRO_PARSES.get() - before, resolver.macros.len());
        assert!(resolver.macros.len() < 6);
        // No block: the second analysis parses no macro.
        let plain = Context::default();
        EventCodes::new(&plain).codes(&ast, false, 0);
        let before = MACRO_PARSES.get();
        EventCodes::new(&plain).codes(&ast, false, 0);
        assert_eq!(MACRO_PARSES.get() - before, 0);
    }

    /// One parse per analysis (#1612): the tree serves the highlighting and
    /// the checks, holds libsinsp's refusal of a text (its message and
    /// cursor), and reads a tuning's fragment after the tuned rule's
    /// condition. Before #1612 the parser read each condition three times,
    /// and the tree a fourth. A text list expansion rewrote is read off the
    /// first tree too (`loader::expand_in_ast`). The macros resolved to event
    /// codes are counted on their own (`each_macro_is_parsed_once`).
    #[test]
    fn one_parse_per_analysis() {
        let count = |text: &str, ctx: &Context| {
            let (trees, macros) = (cst::TREE_PARSES.get(), MACRO_PARSES.get());
            let result = analyze_with(text, ctx);
            assert!(!result.tokens.is_empty(), "{text}");
            cst::TREE_PARSES.get() - trees - (MACRO_PARSES.get() - macros)
        };
        let plain = Context::default();
        assert_eq!(count("spawned_process and proc.name = bash", &plain), 1);
        assert_eq!(
            count(
                "spawned_process and not proc.name in (shell_binaries)",
                &plain
            ),
            1
        );
        assert_eq!(count("spawned_process and proc.name = (", &plain), 1);
        let tuning = Context {
            append: Some(true),
            ..Context::default()
        };
        assert_eq!(count("and proc.name = bash", &tuning), 1);
    }

    /// One walk per analysis (ADR 0014 §5a): the highlight reads the walk of
    /// the tree, once per element, and `highlight_captures` is that walk.
    #[test]
    fn one_walk_visits_each_element_once() {
        let text = "spawned_process and not proc.name in (shell_binaries, \"su do\", 0x1F) \
                    and (evt.arg[0] startswith /bin or toupper(proc.name) = A)";
        let elements = cst::parse(text).0.descendants_with_tokens().count();
        let before = check::visits();
        let result = analyze_with(text, &Context::default());
        assert_eq!(check::visits() - before, elements);
        assert!(!result.tokens.is_empty());
        let before = check::visits();
        assert!(!highlight_captures(text).is_empty());
        assert_eq!(check::visits() - before, elements);
        // A broken text is one walk of its tree too.
        let broken = "proc.name = (";
        let elements = cst::parse(broken).0.descendants_with_tokens().count();
        let before = check::visits();
        analyze_with(broken, &Context::default());
        assert_eq!(check::visits() - before, elements);
    }
}

/// The whole expansion is core's `flatten_lists`, then its `resolve_list` for
/// every list in order, as the Sysdig compiler writes a condition.
#[test]
fn lists_that_name_lists_expand_as_core_expands_them() {
    type Block<'b> = &'b [(&'b str, &'b [&'b str])];
    let blocks: &[Block<'_>] = &[
        &[("l1", &["a"]), ("l2", &["l1", "b"]), ("l3", &["l2", "c"])],
        &[
            ("l1", &["", "a b"]),
            ("l2", &["", "l1", ""]),
            ("l3", &["l2", "", "l1"]),
        ],
        &[("l1", &[""]), ("l2", &["l1", "l1"]), ("l3", &["l2", "l3"])],
        &[("l1", &["l2", "x"]), ("l2", &["l3"]), ("l3", &["y", "l1"])],
    ];
    for block in blocks {
        let lists: Vec<(String, Vec<String>)> = block
            .iter()
            .map(|(name, items)| {
                let items = items.iter().map(|&i| i.to_owned()).collect();
                ((*name).to_owned(), items)
            })
            .collect();
        let mut ctx = Context::default();
        ctx.lists.extend(lists.iter().cloned());
        ctx.list_order = lists.iter().map(|(name, _)| name.clone()).collect();
        for text in [
            "x in (l1)",
            "x in (l2, z)",
            "x in (a, l3)",
            "x in (l3,l2,l1)",
        ] {
            let mut core = text.to_owned();
            for (name, items) in opentide_core::falco::flatten_lists(&lists) {
                core = opentide_core::falco::resolve_list(&core, &name, &items);
            }
            assert_eq!(expand_lists(text, &ctx).text(), core, "{text} {block:?}");
        }
    }
}

/// Found proving the expansion's offsets (#2644): a list among another
/// list's items expands after it, and the space Falco puts before its items
/// took the start of the outer list's name as its end, behind the end of the
/// byte before it. A span that ended there ended before the name it stands
/// in.
#[test]
fn a_nested_list_keeps_its_offsets_in_order() {
    let mut t = Expanded::new("x in (L1)");
    resolve_list(&mut t, "L1", &["p".to_owned(), "L2".to_owned()]);
    resolve_list(&mut t, "L2", &["q".to_owned()]);
    assert_eq!(t.text(), "x in ( p, q )");
    let at = |start: usize, end: usize| t.original(crate::expr::Span { start, end });
    let ends: Vec<usize> = (0..t.text().len()).map(|i| at(i, i + 1).1).collect();
    assert!(ends.is_sorted(), "{ends:?}");
    // The space before `q` stands in `L1`, as the comma before it does.
    assert_eq!(at(9, 10), (6, 8));
    assert_eq!(at(0, 10), (0, 8));
}

/// List expansion is core's `falco::resolve_list` (#2644): the proof holds
/// the kernel to a transcription of it over characters (`loader::resolve`);
/// this holds that transcription to core's own function.
#[test]
fn list_expansion_is_cores_resolve_list() {
    let lists: &[&[&str]] = &[
        &[],
        &["a"],
        &["a", "b c"],
        &["\"q r\"", "'s t'", "é ü"],
        &["l"],
        &["", "a"],
        &["", "", "a b"],
        &["a", "", "b"],
        &["", ""],
    ];
    let cases = [
        ("x in (l)", "l"),
        ("x in (l, m)", "l"),
        ("x in (m, l)", "l"),
        ("x in ( l , m )", "l"),
        ("l", "l"),
        ("l and l", "l"),
        ("ll in (l)", "l"),
        ("x=l", "l"),
        ("x in (l,l,l)", "l"),
        ("l é in (l)", "l"),
        ("éx é (é)", "é"),
        ("😀x (😀)", "😀"),
        ("x in (\tl\n)", "l"),
        ("x in (a, l)", "l"),
        ("(l)", "l"),
        ("x in (l)", ""),
        ("", "l"),
    ];
    for &(text, name) in &cases {
        for items in lists {
            let items: Vec<String> = items.iter().map(|&i| i.to_owned()).collect();
            let mut t = Expanded::new(text);
            resolve_list(&mut t, name, &items);
            assert_eq!(
                t.text(),
                opentide_core::falco::resolve_list(text, name, &items),
                "{text:?} {name:?} {items:?}"
            );
            let ends: Vec<(usize, usize)> = (0..t.text().len())
                .map(|i| {
                    t.original(crate::expr::Span {
                        start: i,
                        end: i + 1,
                    })
                })
                .collect();
            assert!(
                ends.iter().map(|&(s, _)| s).is_sorted(),
                "{text:?} {ends:?}"
            );
            assert!(
                ends.iter().map(|&(_, e)| e).is_sorted(),
                "{text:?} {ends:?}"
            );
            assert!(ends.iter().all(|&(s, e)| s <= e && e <= text.len()));
        }
    }
}

/// `evt.num` starts at 1: `evt_num_invariant` decides each comparison it can
/// (tautology `Some(true)`, unsatisfiable `Some(false)`) and says nothing
/// (`None`) otherwise, for every operator and for `in`.
#[test]
fn evt_num_invariant_decides_each_operator() {
    let invariant = |text: &str| match crate::lower::parse_plain(text).unwrap() {
        expr::Expr::Binary {
            left, op, right, ..
        } => evt_num_invariant(&left, &op, &right),
        other => panic!("{text}: not a comparison: {other:?}"),
    };
    for (text, want) in [
        ("evt.num = 0", Some(false)),
        ("evt.num == 0", Some(false)),
        ("evt.num = 1", None),
        ("evt.num != 0", Some(true)),
        ("evt.num != 1", None),
        ("evt.num < 1", Some(false)),
        ("evt.num < 2", None),
        ("evt.num <= 0", Some(false)),
        ("evt.num <= 1", None),
        ("evt.num > 0", Some(true)),
        ("evt.num > 1", None),
        ("evt.num >= 1", Some(true)),
        ("evt.num >= 2", None),
        // `in` is false for every event when each listed value's `=` is.
        ("evt.num in (0)", Some(false)),
        ("evt.num in (0, 0)", Some(false)),
        ("evt.num in (0, 1)", None),
        ("evt.num in (x)", None),
        // Not a number, another operator, another field.
        ("evt.num = x", None),
        ("evt.num contains 0", None),
        ("evt.type = 0", None),
        ("evt.type in (0)", None),
    ] {
        assert_eq!(invariant(text), want, "{text}");
    }
}

/// `check_position_names`: the macros a condition uses in check position, in
/// order, after the context's lists are expanded; `None` for text that does
/// not parse.
#[test]
fn check_position_names_are_the_macros_in_order() {
    let mut ctx = Context::default();
    ctx.lists.insert(
        "shells".to_owned(),
        vec!["sh".to_owned(), "bash".to_owned()],
    );
    assert_eq!(
        check_position_names(
            "spawned_process and not proc.name in (shells) and m2 or (m3)",
            &ctx
        ),
        Some(vec![
            "spawned_process".to_owned(),
            "m2".to_owned(),
            "m3".to_owned()
        ])
    );
    assert_eq!(
        check_position_names("proc.name = x", &ctx),
        Some(Vec::new())
    );
    assert_eq!(check_position_names("m2 and (", &ctx), None);
}

/// A default macro of another source is undefined here (#2986): `kall` is a
/// `k8s_audit` macro, so in a syscall rule it is unknown wherever it stands.
#[test]
fn a_default_macro_of_another_source_is_unknown() {
    let unknown = |text: &str, ctx: &Context| {
        codes_of(text, ctx).contains(&codes::FALCO_UNKNOWN_MACRO.to_string())
    };
    let ctx = Context::default();
    for text in ["kall", "kall and evt.type=open", "not kall", "(kall)"] {
        assert!(unknown(text, &ctx), "{text}");
    }
    // Defined: a syscall default macro, a field name, the macro in its own
    // source, and a block macro of the same name.
    assert!(!unknown("spawned_process", &ctx));
    assert!(!unknown("evt.type=open and proc.name=x", &ctx));
    let k8s = Context {
        source: Some("k8s_audit".into()),
        ..Context::default()
    };
    assert!(!unknown("kall", &k8s));
    // A source the catalogue does not know is not judged.
    let custom = Context {
        source: Some("my_plugin".into()),
        ..Context::default()
    };
    assert!(!unknown("spawned_process and kall", &custom));
    let mut own = Context::default();
    own.macros.insert("kall".into(), "evt.type=open".into());
    assert!(!unknown("kall", &own));
}

fn macro_suggestion(text: &str, ctx: &Context) -> Option<String> {
    analyze_with(text, ctx)
        .diagnostics
        .into_iter()
        .find(|d| d.code == codes::FALCO_UNKNOWN_MACRO)
        .and_then(|d| d.suggestion)
}

/// A typo of a macro the block defines is suggested that macro, whatever the
/// default rules hold: the default names alone are not the candidates then.
#[test]
fn an_unknown_macro_is_suggested_the_blocks_own_macro() {
    let ctx = Context {
        macro_condition: true,
        macros: BTreeMap::from([(
            "zebra_crossing_check".to_owned(),
            "proc.name = x".to_owned(),
        )]),
        ..Context::default()
    };
    assert_eq!(
        macro_suggestion("zebra_crosing_check", &ctx).as_deref(),
        Some("zebra_crossing_check")
    );
}

/// With no macros of its own, a block's unknown macros are judged against the
/// default names prepared once, not prepared again for each one.
#[test]
fn unknown_macros_prepare_the_default_macro_names_once() {
    let ctx = Context {
        macro_condition: true,
        ..Context::default()
    };
    assert_eq!(
        macro_suggestion("spawned_proces", &ctx).as_deref(),
        Some("spawned_process")
    );
    let prepared = FIELD_SETS_PREPARED.get();
    assert_eq!(
        macro_suggestion("spawned_proces", &ctx).as_deref(),
        Some("spawned_process")
    );
    assert_eq!(
        macro_suggestion("shell_proces", &ctx).as_deref(),
        Some("shell_procs")
    );
    assert_eq!(FIELD_SETS_PREPARED.get() - prepared, 0);
}

/// A tuning's condition that does not parse is refused where it stops in the
/// tuning's own text: libsinsp reads it after the tuned rule's name, and the
/// offset it gives is moved back over that prefix.
#[test]
fn a_tuning_that_does_not_parse_is_refused_at_its_own_text() {
    let ctx = Context {
        append: Some(true),
        ..Context::default()
    };
    let text = "and proc.name = bash and = x";
    let refusal = analyze_with(text, &ctx)
        .diagnostics
        .into_iter()
        .find(|d| d.code == codes::FALCO_PARSE_ERROR)
        .unwrap();
    // The stray `=`: one character, at its place in the tuning's text.
    let at = u32::try_from(text.rfind("= x").unwrap()).unwrap();
    assert_eq!(
        (refusal.range.start.character, refusal.range.end.character),
        (at, at + 1)
    );
    assert_eq!(refusal.range.start.line, 0);
}

/// #3446 review: under a Sysdig source, a field of the upstream plugin that
/// Sysdig does not serve names Sysdig's source, not the plugin's.
#[test]
fn a_field_sysdig_does_not_serve_names_sysdigs_source() {
    let ctx = crate::Context {
        source: Some("awscloudtrail".into()),
        ..crate::Context::default()
    };
    let result = crate::analyze_with("ct.time exists", &ctx);
    let messages: Vec<&str> = result
        .diagnostics
        .iter()
        .filter(|d| d.code == opentide_core::codes::FALCO_UNKNOWN_FIELD)
        .map(|d| d.message.as_str())
        .collect();
    assert!(
        messages
            .iter()
            .any(|m| m.contains("is not a field Sysdig serves for the `awscloudtrail` source")),
        "{messages:?}"
    );
    assert!(
        !messages.iter().any(|m| m.contains("aws_cloudtrail")),
        "{messages:?}"
    );
}

/// The hover's `Source:` line names the source the block writes: Sysdig's
/// name for a field Sysdig serves for it, the field's own sources otherwise,
/// and "every source" only for a field of every source.
#[test]
fn the_hover_names_the_source_of_the_field() {
    let source_line = |text: &str, source: &str| {
        let ctx = crate::Context {
            source: Some(source.into()),
            ..crate::Context::default()
        };
        let hover = crate::hover(text, 1, &ctx).unwrap_or_default();
        hover
            .lines()
            .find(|line| line.starts_with("Source: "))
            .unwrap_or_default()
            .to_owned()
    };
    assert!(
        source_line("ct.name exists", "awscloudtrail").starts_with("Source: awscloudtrail ("),
        "a served field: Sysdig's name"
    );
    assert!(
        source_line("ct.time exists", "awscloudtrail").starts_with("Source: aws_cloudtrail ("),
        "an unserved field: the plugin's own"
    );
    assert!(
        source_line("ct.name exists", "aws_cloudtrail").starts_with("Source: aws_cloudtrail (")
    );
    assert!(source_line("proc.name exists", "syscall").starts_with("Source: syscall ("));
    assert!(source_line("evt.num exists", "syscall").starts_with("Source: every source ("));
    // In a Sysdig block, a source named as the upstream plugin's resolves
    // against Sysdig's profile (`k8s_audit+sysdig`): a field Sysdig does not
    // serve says so, as its diagnostic does.
    let sysdig_line = |text: &str, source: &str| {
        let hover = crate::hover(text, 1, &sysdig_source(source)).unwrap_or_default();
        hover
            .lines()
            .find(|line| line.starts_with("Source: "))
            .unwrap_or_default()
            .to_owned()
    };
    for (text, source) in [
        ("ka.cluster.name exists", "k8s_audit"),
        ("okta.behaviors exists", "okta"),
        ("github.workflow.filename exists", "github"),
    ] {
        let line = sysdig_line(text, source);
        assert!(
            line.contains(&format!("(Sysdig does not serve it for `{source}`)")),
            "{text}: {line}"
        );
    }
    assert!(sysdig_line("ka.verb exists", "k8s_audit").starts_with("Source: k8s_audit ("));
}

/// A field of another upstream source keeps naming that source: only a
/// Sysdig source's own fields read "not a field Sysdig serves".
#[test]
fn a_field_of_another_source_names_that_source() {
    let ctx = crate::Context {
        source: Some("syscall".into()),
        ..crate::Context::default()
    };
    let result = crate::analyze_with("ka.verb = get", &ctx);
    let message = result
        .diagnostics
        .iter()
        .find(|d| d.code == opentide_core::codes::FALCO_UNKNOWN_FIELD)
        .map(|d| d.message.clone())
        .unwrap_or_default();
    assert!(
        message.contains("is a field of the `k8s_audit` source"),
        "{message}"
    );
    assert!(!message.contains("Sysdig serves"), "{message}");
}

/// #3468 review: a field of another source names that source, by Sysdig's
/// name in a Sysdig block; only the upstream plugin's own unserved fields
/// read "not a field Sysdig serves".
#[test]
fn other_source_messages_name_the_source_as_the_block_writes_it() {
    let message = |text: &str, source: &str, sysdig: bool| {
        let ctx = crate::Context {
            source: Some(source.into()),
            sysdig,
            ..crate::Context::default()
        };
        crate::analyze_with(text, &ctx)
            .diagnostics
            .into_iter()
            .find(|d| d.code == opentide_core::codes::FALCO_UNKNOWN_FIELD)
            .map(|d| d.message)
            .unwrap_or_default()
    };
    let proc = message("proc.name = x", "awscloudtrail", true);
    assert!(
        proc.contains("is a field of the `syscall` source"),
        "{proc}"
    );
    let ct = message("ct.name = x", "syscall", true);
    assert!(
        ct.contains("is a field of the `awscloudtrail` source"),
        "{ct}"
    );
    let plain = message("ct.name = x", "syscall", false);
    assert!(
        plain.contains("is a field of the `aws_cloudtrail` source"),
        "{plain}"
    );
    let unserved = message("ct.time exists", "awscloudtrail", true);
    assert!(
        unserved.contains("is not a field Sysdig serves for the `awscloudtrail` source"),
        "{unserved}"
    );
}

/// The codes and severities of a condition under a context.
fn levels(text: &str, ctx: &crate::Context) -> Vec<(String, opentide_core::Severity)> {
    crate::analyze_with(text, ctx)
        .diagnostics
        .into_iter()
        .map(|d| (d.code, d.severity))
        .collect()
}

fn sysdig_ctx() -> crate::Context {
    crate::Context {
        sysdig: true,
        ..crate::Context::default()
    }
}

/// #3454 part 1 (E1): a Sysdig block's `syscall` condition knows the agent's
/// own fields and event types, and a tenant list in a value list; plain Falco
/// still refuses all three.
#[test]
fn the_sysdig_syscall_profile_extends_libsinsp_and_falco_stays_strict() {
    use opentide_core::Severity;
    let plain = crate::Context::default();
    let sysdig = sysdig_ctx();
    for text in [
        "evt.type = execve and proc.hash.sha256 = abc",
        "evt.type = connect and dns.response.domain[0] = example.com",
        "evt.type = execve and fd.hash.has_match = true",
        "evt.type = connect and connect.domains intersects (a, b)",
        // Fields a live Sysdig tenant accepted in a syscall rule (#3456).
        "evt.type = open and fd.hash.sha256 = abc",
        "evt.type = open and fim.path = /etc/passwd",
        "evt.type = open and fim.type = modify",
        "evt.type = connect and dns.query.domain[0] = example.com",
    ] {
        assert!(
            levels(text, &sysdig)
                .iter()
                .all(|(_, s)| *s != Severity::Error),
            "{text}: {:?}",
            levels(text, &sysdig)
        );
        assert!(
            levels(text, &plain)
                .iter()
                .any(|(c, s)| c == codes::FALCO_UNKNOWN_FIELD && *s == Severity::Error),
            "plain Falco: {text}"
        );
    }
    // The agent's event types are a warning under Sysdig, Falco's refusal
    // otherwise.
    let dns = "evt.type = dns and proc.name = x";
    assert!(levels(dns, &sysdig).contains(&(codes::FALCO_UNKNOWN_EVENT.into(), Severity::Warning)));
    assert!(levels(dns, &plain).contains(&(codes::FALCO_UNKNOWN_EVENT.into(), Severity::Error)));
    // A tenant list in a value list is not an IP address under Sysdig.
    let listed = "evt.type = connect and fd.sip in (c2_server_ip_list)";
    assert!(
        !levels(listed, &sysdig)
            .iter()
            .any(|(c, _)| c == codes::FALCO_VALUE_TYPE),
        "{:?}",
        levels(listed, &sysdig)
    );
    assert!(
        levels(listed, &plain)
            .iter()
            .any(|(c, _)| c == codes::FALCO_VALUE_TYPE)
    );
}

/// Under the Sysdig profile a typo, a value the field's type cannot hold, and
/// a wrong argument are still refused.
#[test]
fn the_sysdig_profile_still_refuses_what_is_wrong() {
    use opentide_core::Severity;
    let sysdig = sysdig_ctx();
    let error = |text: &str, code: &str| {
        assert!(
            levels(text, &sysdig).contains(&(code.into(), Severity::Error)),
            "{text}: {:?}",
            levels(text, &sysdig)
        );
    };
    error(
        "evt.type = execve and proc.hsh.sha256 = abc",
        codes::FALCO_UNKNOWN_FIELD,
    );
    error(
        "evt.type = connect and dns.response.domian = x",
        codes::FALCO_UNKNOWN_FIELD,
    );
    error(
        "evt.type = connect and fd.sip in (10.0.0.300)",
        codes::FALCO_VALUE_TYPE,
    );
    error(
        "evt.type = connect and fd.sip = c2_server_ip_list",
        codes::FALCO_VALUE_TYPE,
    );
    error(
        "evt.type = connect and dns.server_ip = nope",
        codes::FALCO_VALUE_TYPE,
    );
    error(
        "evt.type = connect and dns.result = maybe",
        codes::FALCO_VALUE_TYPE,
    );
    error(
        "evt.type = execve and proc.hash.sha256[1] = abc",
        codes::FALCO_FIELD_ARGUMENT,
    );
    // A misspelt event type is still reported, as the warning.
    assert!(
        levels("evt.type = execv", &sysdig)
            .contains(&(codes::FALCO_UNKNOWN_EVENT.into(), Severity::Warning))
    );
}

/// #3478 review: under Sysdig, a list-shaped name the field's type cannot hold
/// is `falco_unknown_list` (a warning: a tenant list the condition depends
/// on), inside a value list or as a bare right-hand side; never silent, never
/// a type error. A value that is not a name is still checked.
#[test]
fn a_tenant_list_name_is_an_unknown_list_warning_under_sysdig() {
    use opentide_core::Severity;
    let sysdig = sysdig_ctx();
    for text in [
        "evt.type = connect and fd.sip in (c2_sever_ip_list)",
        "evt.type = connect and fd.sport in (my_ports, 80)",
        "evt.type = connect and fd.sip in c2_server_ip_list",
    ] {
        let found = levels(text, &sysdig);
        assert!(
            found.contains(&(codes::FALCO_UNKNOWN_LIST.into(), Severity::Warning)),
            "{text}: {found:?}"
        );
        assert!(
            !found.iter().any(|(_, s)| *s == Severity::Error),
            "{text}: {found:?}"
        );
    }
    // A digit-first token is not a name: judged as a value of the field's
    // type (libsinsp reads the leading digits, with a warning), never as a
    // list.
    for text in [
        "evt.type = connect and fd.sport in (1abc)",
        "evt.type = connect and fd.sip in (1.2.3.300)",
    ] {
        let found = levels(text, &sysdig);
        assert!(
            found.iter().any(|(c, _)| c == codes::FALCO_VALUE_TYPE),
            "{text}: {found:?}"
        );
        assert!(
            !found.iter().any(|(c, _)| c == codes::FALCO_UNKNOWN_LIST),
            "{text}: {found:?}"
        );
    }
    // A string field's word is a value, not a list.
    let found = levels("evt.type = execve and proc.name in (bash, zsh)", &sysdig);
    assert!(
        !found.iter().any(|(c, _)| c == codes::FALCO_UNKNOWN_LIST),
        "{found:?}"
    );
}

/// #3478 review: plain Falco names an agent field for what it is, in the
/// finding and on hover, and never shows the profile's internal key.
#[test]
fn plain_falco_names_an_agent_field_and_hides_the_profile_key() {
    let plain = crate::Context::default();
    let message = crate::analyze_with("evt.type = connect and dns.server_ip = 1.2.3.4", &plain)
        .diagnostics
        .into_iter()
        .find(|d| d.code == codes::FALCO_UNKNOWN_FIELD)
        .map(|d| d.message)
        .unwrap_or_default();
    assert_eq!(
        message,
        "`dns.server_ip` is a Sysdig agent field, not a Falco one"
    );
    for ctx in [plain, sysdig_ctx()] {
        let hover = crate::hover("dns.domain exists", 1, &ctx).unwrap_or_default();
        assert!(!hover.contains("+sysdig"), "{hover}");
        assert!(hover.contains("(sysdig)"), "the agent's class: {hover}");
    }
    let hover =
        crate::hover("dns.domain exists", 1, &crate::Context::default()).unwrap_or_default();
    assert!(
        hover.contains("Source: a Sysdig agent only (not Falco)"),
        "{hover}"
    );
    let hover = crate::hover("dns.domain exists", 1, &sysdig_ctx()).unwrap_or_default();
    assert!(hover.contains("Source: syscall ("), "{hover}");
}

/// A libsinsp field of a generic class with an argument it does not take is
/// refused as libsinsp's generic parse does ("takes no argument"); only a
/// plugin's or Sysdig's field is parsed as a plugin's.
#[test]
fn a_generic_field_refuses_an_argument_as_libsinsp_does() {
    let message = crate::analyze("evt.type = execve and user.name[1] = root")
        .diagnostics
        .into_iter()
        .find(|d| d.code == codes::FALCO_FIELD_ARGUMENT)
        .map(|d| d.message)
        .unwrap_or_default();
    assert!(message.contains("takes no argument"), "{message}");
    // Sysdig's own field takes its index as a plugin's does.
    let sysdig = sysdig_ctx();
    let found = levels("evt.type = connect and dns.response.domain[0] = x", &sysdig);
    assert!(
        !found
            .iter()
            .any(|(_, s)| *s == opentide_core::Severity::Error),
        "{found:?}"
    );
}

/// An output template's `%` offers the source's fields: the Sysdig agent's
/// under its profile, libsinsp's alone in plain Falco.
#[test]
fn output_completion_offers_the_profiles_fields() {
    let names = |ctx: &crate::Context| -> Vec<String> {
        crate::output_completions("user=%dns.dom", "user=%dns.dom".len(), ctx)
            .into_iter()
            .map(|item| item.label)
            .collect()
    };
    assert!(
        names(&sysdig_ctx()).iter().any(|n| n == "dns.domain"),
        "{:?}",
        names(&sysdig_ctx())
    );
    assert!(names(&crate::Context::default()).is_empty());
    let proc: Vec<String> = crate::output_completions("x=%proc.na", 10, &crate::Context::default())
        .into_iter()
        .map(|item| item.label)
        .collect();
    assert!(proc.iter().any(|n| n == "proc.name"), "{proc:?}");
}

/// The agent's own `proc.hash.*` rows sit in the `sysdig` class, not a
/// plugin's (`container` shared their `proc.` prefix).
#[test]
fn the_agents_proc_hash_fields_are_in_the_sysdig_class() {
    for name in [
        "proc.hash.sha256",
        "proc.hash.category",
        "proc.hash.has_match",
    ] {
        let hover = crate::hover(&format!("{name} exists"), 1, &sysdig_ctx()).unwrap_or_default();
        assert!(
            hover.contains("Source: syscall (sysdig)"),
            "{name}: {hover}"
        );
    }
}

fn sysdig_source(source: &str) -> crate::Context {
    crate::Context {
        source: Some(source.into()),
        sysdig: true,
        ..crate::Context::default()
    }
}

fn errors_of(text: &str, ctx: &crate::Context) -> Vec<String> {
    crate::analyze_with(text, ctx)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == opentide_core::Severity::Error)
        .map(|d| d.code)
        .collect()
}

/// #3454 part 2: every source a custom Sysdig rule may name checks its
/// fields: one it serves is known, a typo of it is `falco_unknown_field`.
#[test]
fn every_sysdig_source_knows_its_fields_and_refuses_a_typo() {
    let cases = [
        ("syscall", "proc.hash.sha256 = x", "proc.hash.sha265 = x"),
        (
            "awscloudtrail",
            "ct.targetaccountid = x",
            "ct.targetacountid = x",
        ),
        (
            "windows",
            "proc.privileges_permitted contains x",
            "proc.privileges_permited contains x",
        ),
        ("guardduty", "guardduty.type = x", "guardduty.typ = x"),
        ("azure_entra", "entra.operation = x", "entra.operaton = x"),
        (
            "gcp_auditlog",
            "gcp.storage.bucket = x",
            "gcp.storage.buckt = x",
        ),
        ("k8s_audit", "ka.verb = get", "ka.vrb = get"),
        ("okta", "okta.evt.type = x", "okta.evt.typ = x"),
        ("github", "github.action = x", "github.acton = x"),
    ];
    for (source, good, typo) in cases {
        let ctx = sysdig_source(source);
        assert!(
            errors_of(good, &ctx).is_empty(),
            "{source}: {good}: {:?}",
            errors_of(good, &ctx)
        );
        assert!(
            errors_of(typo, &ctx).contains(&codes::FALCO_UNKNOWN_FIELD.to_string()),
            "{source}: {typo}: {:?}",
            errors_of(typo, &ctx)
        );
    }
    // Every source a custom rule may name has a catalogue now.
    for source in opentide_core::sysdig::SOURCES
        .iter()
        .filter(|s| s.custom_rules)
    {
        let ctx = sysdig_source(source.name);
        let key = ctx.field_source();
        assert!(Catalog::cached().source(&key).is_some(), "{}", source.name);
    }
}

/// What Sysdig validates, by source (EU3, 2026-12-11): an unknown field is
/// an error where Sysdig refuses it, a warning where it deploys all the same
/// (`azure_platformlogs` everywhere, `awscloudtrail` in an output); a cloud
/// source's field takes its argument in brackets only.
#[test]
fn an_unknown_field_is_an_error_only_where_sysdig_validates_it() {
    // Sysdig runs no field validator for `azure_platformlogs` (EU3,
    // 2026-12-11: a misspelt field deploys): its typo is a warning, in a
    // condition, an output and an exception's fields.
    let azure = sysdig_source("azure_platformlogs");
    assert!(errors_of("azure.resourceGroup = x", &azure).is_empty());
    let typo = crate::analyze_with("azure.resourceGrup = x", &azure).diagnostics;
    assert!(
        typo.iter().any(|d| d.code == codes::FALCO_UNKNOWN_FIELD
            && d.severity == opentide_core::Severity::Warning
            && d.message.contains("no field validator")),
        "{typo:?}"
    );
    assert!(errors_of("azure.resourceGrup = x", &azure).is_empty());
    let output = crate::analyze_output("x %azure.resourceGrup", &azure).diagnostics;
    assert!(
        output
            .iter()
            .all(|d| d.severity != opentide_core::Severity::Error)
            && output.iter().any(|d| d.code == codes::FALCO_UNKNOWN_FIELD),
        "{output:?}"
    );
    let exception = crate::exceptions::Exception {
        name: "e".into(),
        fields: Some(crate::exceptions::Strs::One("azure.resourceGrup".into())),
        comps: None,
        values: vec![crate::exceptions::Item::Scalar("x".into())],
    };
    let found = crate::exceptions::check(std::slice::from_ref(&exception), &azure);
    assert!(
        found.iter().any(|f| f.code == codes::FALCO_UNKNOWN_FIELD)
            && found
                .iter()
                .all(|f| f.level != crate::compile::Level::Error),
        "{found:?}"
    );
    // The same exception on a validated source is refused.
    let mut k8s = exception;
    k8s.fields = Some(crate::exceptions::Strs::One("ka.vrb".into()));
    let found = crate::exceptions::check(std::slice::from_ref(&k8s), &sysdig_source("k8s_audit"));
    assert!(
        found.iter().any(
            |f| f.code == codes::FALCO_UNKNOWN_FIELD && f.level == crate::compile::Level::Error
        ),
        "{found:?}"
    );
    // Outputs (EU3, 2026-12-11): k8s_audit and okta refuse an unserved
    // output field ("invalid formatting token"); awscloudtrail validates its
    // conditions but not its outputs, so there it is a warning.
    let output_levels = |text: &str, source: &str| -> Vec<(String, opentide_core::Severity)> {
        crate::analyze_output(text, &sysdig_source(source))
            .diagnostics
            .into_iter()
            .map(|d| (d.code, d.severity))
            .collect()
    };
    let refused = [
        ("x %ka.cluster.name", "k8s_audit"),
        ("x %ka.req.pod.initContainers.image", "k8s_audit"),
        ("y %okta.behaviors", "okta"),
    ];
    for (text, source) in refused {
        assert!(
            output_levels(text, source).contains(&(
                codes::FALCO_UNKNOWN_FIELD.to_string(),
                opentide_core::Severity::Error
            )),
            "{text}: {:?}",
            output_levels(text, source)
        );
    }
    assert!(output_levels("x %ka.user.name", "k8s_audit").is_empty());
    let message = crate::analyze_output("x %ct.time", &sysdig_source("awscloudtrail"))
        .diagnostics
        .into_iter()
        .map(|d| d.message)
        .collect::<Vec<_>>();
    assert!(
        message
            .iter()
            .any(|m| m.contains("does not validate this source's output fields")),
        "{message:?}"
    );
    let unchecked = output_levels("x %ct.time", "awscloudtrail");
    assert_eq!(
        unchecked,
        vec![(
            codes::FALCO_UNKNOWN_FIELD.to_string(),
            opentide_core::Severity::Warning
        )]
    );
    assert_eq!(
        errors_of("ct.time exists", &sysdig_source("awscloudtrail")),
        vec![codes::FALCO_UNKNOWN_FIELD]
    );
    // A cloud source's field takes its argument in brackets only: a dotted
    // suffix is no field (EU3: "nonexistent field"), not an argument.
    let entra = sysdig_source("azure_entra");
    assert_eq!(
        errors_of("entra.user.name = x", &entra),
        vec![codes::FALCO_UNKNOWN_FIELD]
    );
    // libsinsp's own classes still read one after a dot.
    assert!(
        errors_of(
            "evt.type = open and evt.arg.flags contains O_TRUNC",
            &sysdig_ctx()
        )
        .is_empty()
    );
}

/// A Sysdig source named as an upstream one holds exactly what the tenant
/// serves; plain Falco keeps the plugin's fields.
#[test]
fn a_sysdig_source_named_as_a_plugins_is_the_served_list_alone() {
    for (source, unserved) in [
        ("k8s_audit", "ka.cluster.name = x"),
        ("okta", "okta.behaviors = x"),
        ("github", "github.workflow.filename = x"),
    ] {
        let sysdig = errors_of(unserved, &sysdig_source(source));
        assert!(
            sysdig.contains(&codes::FALCO_UNKNOWN_FIELD.to_string()),
            "{source}: {sysdig:?}"
        );
        let plain = crate::Context {
            source: Some(source.into()),
            ..crate::Context::default()
        };
        assert!(
            errors_of(unserved, &plain).is_empty(),
            "{source} in plain Falco"
        );
    }
}

/// `windows` reads libsinsp's process and file fields, and names its events'
/// arguments itself; `azure_entra`'s fields take the arguments Sysdig's rules
/// give them; `azure_platformlogs` reads its JSON pointers.
#[test]
fn sysdig_sources_take_their_own_arguments() {
    let windows = sysdig_source("windows");
    for text in [
        "proc.name = x and fd.name contains y",
        "evt.arg[filename] contains x",
        "evt.arg.key_name = x",
        "evt.type.is[ReadFile] = 1",
    ] {
        assert!(
            errors_of(text, &windows).is_empty(),
            "{text}: {:?}",
            errors_of(text, &windows)
        );
    }
    // libsinsp's dotted event type still reads under `windows`.
    assert!(
        errors_of("evt.type.is.open = 1", &windows).is_empty(),
        "{:?}",
        errors_of("evt.type.is.open = 1", &windows)
    );
    // An empty bracket or argument name is no event name, under `windows`
    // too.
    for text in ["evt.type.is[] = 1", "evt.arg.-x = 1"] {
        assert!(!errors_of(text, &windows).is_empty(), "{text}");
    }
    // `compile::resolve` takes a name and an argument with no lexer in
    // front of it: an empty bracket, or an argument name that starts with no
    // name character, is no `windows` event name.
    let catalog = Catalog::cached();
    for (name, arg) in [
        ("evt.type.is", Some("")),
        ("evt.arg.-x", None),
        ("evt.arg.", None),
    ] {
        assert!(
            crate::compile::resolve(catalog, "windows", name, arg).is_err(),
            "{name} {arg:?}"
        );
    }
    assert!(crate::compile::resolve(catalog, "windows", "evt.type.is", Some("ReadFile")).is_ok());
    assert!(crate::compile::resolve(catalog, "windows", "evt.arg.key_name", None).is_ok());
    // `syscall` keeps libsinsp's own argument rules.
    assert!(!errors_of("evt.type = open and evt.arg[filename] = x", &sysdig_ctx()).is_empty());
    assert!(
        !errors_of(
            "evt.type = open and evt.type.is[ReadFile] = 1",
            &sysdig_ctx()
        )
        .is_empty()
    );
    let entra = sysdig_source("azure_entra");
    for text in [
        "entra.targetResourceOfType.userPrincipalName[User] = x",
        "entra.targetResourceOfType.propertyWithDisplayName.newValue[User,Role.DisplayName] = x",
    ] {
        assert!(
            errors_of(text, &entra).is_empty(),
            "{text}: {:?}",
            errors_of(text, &entra)
        );
    }
    let azure = sysdig_source("azure_platformlogs");
    for text in [
        "jevt.value[/operationName] = x",
        "azure.requestBody[/properties/x] = y",
    ] {
        assert!(
            errors_of(text, &azure).is_empty(),
            "{text}: {:?}",
            errors_of(text, &azure)
        );
    }
}

/// A Sysdig rule's condition on its own (`analyze_query_at`, the rule
/// profile with `platform: sysdig`) is checked as its block checks it: the
/// Sysdig profile and a new rule's condition. A search, or another platform,
/// is a raw `.falco` file.
#[test]
fn a_sysdig_rule_on_its_own_is_checked_as_its_block_checks_it() {
    use opentide_highlight::{Profile, QueryEngine, Setting};
    let setting = |platform, profile| Setting {
        platform,
        profile,
        stack: None,
    };
    let codes = |text: &str, s: &Setting<'_>| -> Vec<String> {
        let mut c: Vec<String> = crate::Engine
            .analyze_for(text, s)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect();
        c.sort();
        c
    };
    let sorted = |text: &str, ctx: &Context| -> Vec<String> {
        let mut c = codes_of(text, ctx);
        c.sort();
        c
    };
    let block = Context {
        sysdig: true,
        append: Some(false),
        ..Context::default()
    };
    // The fuzzer's input: an unknown event is a warning under Sysdig, so the
    // rule's lack of an event type is reported too, as in the block.
    let text = "evt.type!=9";
    let rule = setting("sysdig", Profile::Rule);
    assert_eq!(codes(text, &rule), sorted(text, &block));
    assert!(codes(text, &rule).contains(&codes::FALCO_NO_EVTTYPE.to_string()));
    // A tuning's leading `and` is refused in a new rule's condition.
    assert_eq!(
        codes("and proc.name = bash", &rule),
        sorted("and proc.name = bash", &block)
    );
    // A search, and a rule of no platform, stay plain Falco.
    let plain = sorted(text, &Context::default());
    assert_eq!(codes(text, &setting("sysdig", Profile::File)), plain);
    assert_eq!(codes(text, &setting("", Profile::Rule)), plain);
    assert_ne!(plain, codes(text, &rule));
    // Hover and completion read the same context: an agent field is known
    // to a Sysdig rule only.
    let agent = "proc.hash.sha256 = x";
    let plain_hover = crate::Engine.hover(agent, 2, &setting("", Profile::Rule));
    assert_ne!(crate::Engine.hover(agent, 2, &rule), plain_hover);
    let completed = |s: &Setting<'_>| -> Vec<String> {
        crate::Engine
            .completions("proc.hash.", 10, s)
            .into_iter()
            .map(|c| c.label)
            .collect()
    };
    let sysdig_fields = completed(&rule);
    assert!(
        sysdig_fields.iter().any(|l| l.contains("sha256")),
        "{sysdig_fields:?}"
    );
    assert_ne!(sysdig_fields, completed(&setting("", Profile::Rule)));
}

/// No Sysdig validator parses an operator modifier (EU3, 2026-12-11: the
/// Linux agent's libsinsp and falcocloud both answer `unexpected token after
/// 'anyof'`, on every source and field): under a Sysdig block it is
/// `falco_modifier_unsupported`, with what to write instead, and no version
/// note. Plain Falco keeps the note.
#[test]
fn a_sysdig_block_refuses_every_operator_modifier() {
    use opentide_core::Severity;
    let cases = [
        (
            "syscall",
            "evt.type = connect and fd.cnet = anyof (10.0.0.0/8)",
            "write `in (...)`",
        ),
        (
            "syscall",
            "evt.type = execve and proc.name == oneof (a, b)",
            "write `in (...)`",
        ),
        (
            "syscall",
            "evt.type = execve and proc.name startswith allof (a, b)",
            "and field startswith b",
        ),
        (
            "syscall",
            "evt.type = execve and proc.name contains oneof (a, b)",
            "no direct rewrite",
        ),
        (
            "syscall",
            "evt.type = execve and proc.name != oneof (a, b)",
            "write `in (...)`",
        ),
        (
            "syscall",
            "evt.type = execve and proc.name != allof (a, b)",
            "write `not field in (...)`",
        ),
        (
            "syscall",
            "evt.type = execve and proc.name startswith anyof (a, b)",
            "or field startswith b",
        ),
        (
            "k8s_audit",
            "ka.verb = anyof (create, delete)",
            "write `in (...)`",
        ),
        (
            "okta",
            "okta.evt.type != anyof (a, b)",
            "nearly always true",
        ),
    ];
    for (source, text, instead) in cases {
        let found = crate::analyze_with(text, &sysdig_source(source)).diagnostics;
        let hit = found
            .iter()
            .find(|d| d.code == codes::FALCO_MODIFIER_UNSUPPORTED)
            .unwrap_or_else(|| panic!("{text}: {found:?}"));
        assert_eq!(hit.severity, Severity::Error);
        assert!(hit.message.contains(instead), "{text}: {}", hit.message);
        // The operator, where the modifier is: the word before it.
        let modifier = ["anyof", "allof", "oneof"]
            .iter()
            .find_map(|m| text.find(&format!(" {m} ")))
            .unwrap_or(0);
        let op = text
            .get(..modifier)
            .and_then(|t| t.rfind(' '))
            .map_or(0, |i| i + 1);
        assert_eq!(hit.range.start.character as usize, op, "{text}");
        assert!(
            !found.iter().any(|d| d.code == codes::FALCO_NEWER_SYNTAX),
            "{text}: {found:?}"
        );
        let plain = codes_of(
            text,
            &Context {
                source: Some(source.into()),
                ..Context::default()
            },
        );
        assert!(
            !plain.contains(&codes::FALCO_MODIFIER_UNSUPPORTED.to_string()),
            "{text}"
        );
        assert!(
            plain.contains(&codes::FALCO_NEWER_SYNTAX.to_string()),
            "{text}: {plain:?}"
        );
    }
    // `in (...)` is what Sysdig takes.
    assert!(
        errors_of(
            "evt.type = connect and fd.cnet in (10.0.0.0/8)",
            &sysdig_ctx()
        )
        .is_empty()
    );
}

/// #3507: a Sysdig block refuses every operator modifier, so completion
/// leaves the modified operators out there, on every source and after a
/// transformer too; the plain operators stay. Plain Falco still offers them.
#[test]
fn a_sysdig_block_completes_no_operator_modifier() {
    let labels = |text: &str, ctx: &Context| -> Vec<String> {
        completions(text, text.len(), ctx)
            .into_iter()
            .map(|i| i.label)
            .collect()
    };
    let modified = |l: &[String]| -> Vec<String> {
        l.iter()
            .filter(|op| {
                op.split_once(' ')
                    .is_some_and(|(_, m)| crate::expr::MODIFIERS.contains(&m))
            })
            .cloned()
            .collect()
    };
    for (source, text) in [
        ("syscall", "proc.name "),
        ("syscall", "evt.type = execve and fd.cnet "),
        ("syscall", "tolower(proc.name) "),
        ("k8s_audit", "ka.verb "),
        ("okta", "okta.evt.type "),
    ] {
        let sysdig = labels(text, &sysdig_source(source));
        assert!(modified(&sysdig).is_empty(), "{source}: {text}: {sysdig:?}");
        assert!(sysdig.iter().any(|l| l == "="), "{text}: {sysdig:?}");
        assert!(sysdig.iter().any(|l| l == "in"), "{text}: {sysdig:?}");
        let plain = labels(
            text,
            &Context {
                source: Some(source.into()),
                ..Context::default()
            },
        );
        assert!(
            plain.iter().any(|l| l == "= anyof"),
            "{source}: {text}: {plain:?}"
        );
        // Plain Falco offers the same operators and the modified ones besides.
        let unmodified: Vec<&String> = plain
            .iter()
            .filter(|l| !modified(&plain).contains(l))
            .collect();
        assert_eq!(unmodified, sysdig.iter().collect::<Vec<_>>(), "{text}");
    }
    let ops = labels("proc.name ", &sysdig_source("syscall"));
    assert!(ops.iter().any(|l| l == "startswith"), "{ops:?}");
    let plain = labels("proc.name ", &Context::default());
    for op in ["startswith anyof", "= oneof", "contains allof"] {
        assert!(plain.iter().any(|l| l == op), "{op} in {plain:?}");
    }
}

/// #3507: the hover on a modifier in a Sysdig block says Sysdig refuses it
/// on every source, with `falco_modifier_unsupported`'s advice for the
/// operator it modifies, and drops the libsinsp release; plain Falco keeps
/// the release, and other keywords are unchanged.
#[test]
fn a_modifier_hover_in_a_sysdig_block_says_sysdig_refuses_it() {
    let sysdig = sysdig_source("syscall");
    let plain = Context::default();
    for (op, m, instead) in [
        (
            "startswith",
            "anyof",
            "expand it as `(field startswith a or field startswith b)`",
        ),
        ("==", "anyof", "write `in (...)` (for distinct values)"),
        ("=", "oneof", "write `in (...)` (for distinct values)"),
        ("!=", "allof", "write `not field in (...)`"),
        (
            "contains",
            "allof",
            "expand it as `(field contains a and field contains b)`",
        ),
        ("endswith", "oneof", "there is no direct rewrite"),
    ] {
        let text = format!("proc.name {op} {m} (a, b)");
        let at = text.find(m).unwrap_or(0) + 1;
        let refused = hover(&text, at, &sysdig).unwrap_or_default();
        assert!(
            refused.starts_with(&format!("**`{m}`** (Falco)\n\nModifier: ")),
            "{refused}"
        );
        assert!(
            refused.contains(&format!(
                "Sysdig does not parse the `{m}` operator modifier and refuses the rule: {instead}"
            )),
            "{text}: {refused}"
        );
        assert!(
            refused.contains(
                ". Sysdig refuses every operator modifier, on every source (`falco_modifier_unsupported`).\n\n"
            ),
            "{refused}"
        );
        assert!(!refused.contains("libsinsp"), "{refused}");
        assert!(
            refused.ends_with(&format!("[Falco docs]({FALCO_DOCS})")),
            "{refused}"
        );
        let falco = hover(&text, at, &plain).unwrap_or_default();
        assert!(falco.contains("Needs libsinsp 0.25.0 or later."), "{falco}");
        assert!(!falco.contains("Sysdig"), "{falco}");
    }
    // A modifier with no operator before it (the whole text, hovered at its
    // end): the refusal stands, with no operator's advice.
    let refused = hover("anyof", 5, &sysdig).unwrap_or_default();
    assert!(
        refused.contains(
            "Sysdig does not parse the `anyof` operator modifier and refuses the rule. Sysdig refuses"
        ),
        "{refused}"
    );
    // A keyword other than a modifier reads the same in a Sysdig block.
    let text = "proc.name startswith a";
    let at = text.find("startswith").unwrap_or(0) + 1;
    assert_eq!(hover(text, at, &sysdig), hover(text, at, &plain));
    let text = "getopt(proc.args, \"t:\")[t] = x";
    assert_eq!(hover(text, 1, &sysdig), hover(text, 1, &plain));
}

/// libsinsp's `evt.around` takes only `=` (`sinsp_filtercheck_event.cpp`:
/// "evt.around supports only '=' comparison operator"), and the field always
/// has its argument: `evt.around[T] != D` is refused, in plain Falco as on
/// Sysdig (EU3, 2026-12-11: `'!=' operator not supported for field
/// 'evt.around'`).
#[test]
fn evt_around_takes_only_equals_with_its_argument() {
    for ctx in [Context::default(), sysdig_ctx()] {
        for op in ["!=", ">", "<="] {
            let text = format!("evt.around[1404996934793590564] {op} 1000");
            assert_eq!(
                errors_of(&text, &ctx),
                vec![codes::FALCO_OPERATOR_TYPE],
                "{text}"
            );
        }
        assert!(errors_of("evt.around[1404996934793590564] = 1000", &ctx).is_empty());
        // Once, at the operator, whatever the number of values.
        let text = "evt.around[1404996934793590564] in (1, 2, 3)";
        let found = crate::analyze_with(text, &ctx).diagnostics;
        let around: Vec<_> = found
            .iter()
            .filter(|d| d.code == codes::FALCO_OPERATOR_TYPE)
            .collect();
        assert_eq!(around.len(), 1, "{found:?}");
        assert_eq!(
            around[0].range.start.character as usize,
            text.find(" in ").unwrap_or(0) + 1
        );
    }
}

/// `falco_newer_syntax` finds what needs a recent libsinsp anywhere in the
/// condition: under a `not`, on the left of a unary check, and inside a
/// transformer.
#[test]
fn newer_syntax_is_found_under_not_unary_checks_and_transformers() {
    let plain = Context::default();
    for text in [
        "evt.type = execve and not proc.name = anyof (a, b)",
        "evt.type = execve and concat(proc.name, \"-\", proc.pname) exists",
        "evt.type = execve and concat(proc.name, \"-\", proc.pname) = a-b",
    ] {
        assert!(
            codes_of(text, &plain).contains(&codes::FALCO_NEWER_SYNTAX.to_string()),
            "{text}: {:?}",
            codes_of(text, &plain)
        );
    }
}

/// A modifier in a Sysdig exception's `comps` is refused as in a condition,
/// on `comps`, and the exception is not compiled further; plain Falco takes
/// it.
#[test]
fn a_sysdig_exception_refuses_a_modifier_on_comps() {
    use crate::exceptions::{Exception, Item, Strs, check};
    let single = Exception {
        name: "e".into(),
        fields: Some(Strs::One("fd.name".into())),
        comps: Some(Strs::One("startswith oneof".into())),
        values: vec![Item::Scalar("/etc".into()), Item::Scalar("/usr".into())],
    };
    let tuple = Exception {
        name: "t".into(),
        fields: Some(Strs::Many(vec!["proc.name".into(), "fd.name".into()])),
        comps: Some(Strs::Many(vec!["=".into(), "startswith anyof".into()])),
        values: vec![Item::List(vec![
            Item::Scalar("bash".into()),
            Item::List(vec![
                Item::Scalar("/etc".into()),
                Item::Scalar("/usr".into()),
            ]),
        ])],
    };
    for exception in [single, tuple] {
        let found = check(std::slice::from_ref(&exception), &sysdig_ctx());
        assert!(
            found
                .iter()
                .any(|f| f.code == codes::FALCO_MODIFIER_UNSUPPORTED
                    && f.key == "comps"
                    && f.level == crate::compile::Level::Error),
            "{}: {found:?}",
            exception.name
        );
        assert!(
            !found.iter().any(|f| f.code == codes::FALCO_EXCEPTION),
            "{}: {found:?}",
            exception.name
        );
        let plain = check(std::slice::from_ref(&exception), &Context::default());
        assert!(plain.is_empty(), "{}: {plain:?}", exception.name);
    }
    // The single-field shape message offers no modifier under Sysdig.
    let wrong = Exception {
        name: "w".into(),
        fields: Some(Strs::One("fd.name".into())),
        comps: Some(Strs::One("contains".into())),
        values: vec![Item::Scalar("/etc".into())],
    };
    let found = check(std::slice::from_ref(&wrong), &sysdig_ctx());
    assert!(
        found
            .iter()
            .any(|f| f.code == codes::FALCO_EXCEPTION && !f.message.contains("oneof")),
        "{found:?}"
    );
    let plain = check(std::slice::from_ref(&wrong), &Context::default());
    assert!(
        plain.iter().any(|f| f.message.contains("startswith oneof")),
        "{plain:?}"
    );
}

/// A tenant's names as its snapshot holds them (#3493).
fn tenant(
    macros: &[&str],
    lists: &[(&str, &[&str])],
    rules: &[&str],
) -> std::sync::Arc<opentide_core::sysdig::TenantNames> {
    std::sync::Arc::new(opentide_core::sysdig::TenantNames {
        macros: macros
            .iter()
            .map(|m| ((*m).to_owned(), "evt.type = execve".to_owned()))
            .collect(),
        lists: lists
            .iter()
            .map(|(name, items)| {
                (
                    (*name).to_owned(),
                    items.iter().map(|i| (*i).to_owned()).collect(),
                )
            })
            .collect(),
        rules: rules.iter().map(|r| (*r).to_owned()).collect(),
        ..Default::default()
    })
}

/// #3493 (c), sysdig-1.1 1.7: with a snapshot, a bare name resolves against
/// the block and every snapshotted tenant the rule deploys to, never the
/// bundled defaults, and one a tenant lacks is an error naming it.
#[test]
fn with_a_snapshot_names_resolve_against_the_tenants_only() {
    let with = |tenants: Vec<(&str, std::sync::Arc<opentide_core::sysdig::TenantNames>)>| Context {
        sysdig: true,
        macro_condition: true,
        tenants: tenants
            .into_iter()
            .map(|(t, n)| (t.to_owned(), n))
            .collect(),
        ..Context::default()
    };
    let eu3 = tenant(
        &["my_tenant_macro"],
        &[("c2_servers", &["10.0.0.1"])],
        &["My rule"],
    );
    let us2 = tenant(&["spawned_process"], &[], &[]);
    // A tenant macro is known; a bundled default the tenant lacks is not.
    let one = with(vec![("eu3", std::sync::Arc::clone(&eu3))]);
    assert!(codes_of("my_tenant_macro and proc.name = bash", &one).is_empty());
    let d = analyze_with("spawned_process and proc.name = bash", &one).diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, codes::FALCO_UNKNOWN_MACRO);
    assert_eq!(d[0].severity, Severity::Error);
    assert!(d[0].message.contains("tenant `eu3`"), "{}", d[0].message);
    // The suggestion is drawn from the tenant's macros.
    let d = analyze_with("my_tenant_macr and proc.name = bash", &one).diagnostics;
    assert_eq!(d[0].suggestion.as_deref(), Some("my_tenant_macro"));
    // Every tenant must have it: the message names those that lack it.
    let two = with(vec![("eu3", std::sync::Arc::clone(&eu3)), ("us2", us2)]);
    let d = analyze_with("my_tenant_macro and proc.name = bash", &two).diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(
        d[0].message.contains("tenant `us2`") && !d[0].message.contains("eu3"),
        "{}",
        d[0].message
    );
    let d = analyze_with("nope_macro and proc.name = bash", &two).diagnostics;
    assert!(
        d[0].message.contains("tenants `eu3`, `us2`"),
        "{}",
        d[0].message
    );
    // A tenant list in a value list is known; one the tenant lacks is an
    // error, as a bare right-hand side or inside a list.
    assert!(codes_of("fd.sip in (c2_servers)", &one).is_empty());
    let d = analyze_with("fd.sip in (other_servers)", &one).diagnostics;
    assert_eq!(
        (d[0].code.as_str(), d[0].severity),
        (codes::FALCO_UNKNOWN_LIST, Severity::Error),
        "{d:?}"
    );
    let d = analyze_with("proc.name in nope_list", &one).diagnostics;
    assert_eq!(
        (d[0].code.as_str(), d[0].severity),
        (codes::FALCO_UNKNOWN_LIST, Severity::Error),
        "{d:?}"
    );
    assert!(d[0].message.contains("tenant `eu3`"), "{}", d[0].message);
    // A bare right-hand side naming a one-item tenant list expands to its
    // item, as the block's list of the same items does (Falco then reads
    // `fd.sip in 10.0.0.1`); a tenant list used as a macro is misplaced.
    let mut own = with(Vec::new());
    own.lists
        .insert("c2_servers".into(), vec!["10.0.0.1".into()]);
    assert_eq!(
        codes_of("fd.sip in c2_servers", &one),
        codes_of("fd.sip in c2_servers", &own)
    );
    assert!(
        codes_of(
            "proc.name in my_shell",
            &with(vec![("eu3", tenant(&[], &[("my_shell", &["zsh"])], &[]))])
        )
        .is_empty()
    );
    assert_eq!(codes_of("c2_servers", &one), [codes::FALCO_MISPLACED_LIST]);
    // A default macro the tenant lacks gets a suggestion from the tenant's
    // macros: with a snapshot, being a Falco default is no excuse.
    let near = with(vec![("eu3", tenant(&["spawned_proc"], &[], &[]))]);
    let d = analyze_with("spawned_process and proc.name = bash", &near).diagnostics;
    assert_eq!(d[0].suggestion.as_deref(), Some("spawned_proc"), "{d:?}");
    // The block's own definitions still come first.
    let mut block = with(vec![("eu3", eu3)]);
    block.macros.insert("mine".into(), "proc.name = x".into());
    assert!(codes_of("mine and proc.name = bash", &block).is_empty());
    // Without a snapshot: the bundled defaults, and warnings, as before.
    let none = with(Vec::new());
    assert!(codes_of("spawned_process and proc.name = bash", &none).is_empty());
    let d = analyze_with("nope_macro and proc.name = bash", &none).diagnostics;
    assert_eq!(d[0].severity, Severity::Warning);
}

/// A tenant's snapshot with these macros (name, condition) and lists.
fn defining(
    macros: &[(&str, &str)],
    lists: &[(&str, &[&str])],
) -> std::sync::Arc<opentide_core::sysdig::TenantNames> {
    std::sync::Arc::new(opentide_core::sysdig::TenantNames {
        macros: macros
            .iter()
            .map(|(name, condition)| ((*name).to_owned(), (*condition).to_owned()))
            .collect(),
        lists: lists
            .iter()
            .map(|(name, items)| {
                (
                    (*name).to_owned(),
                    items.iter().map(|i| (*i).to_owned()).collect(),
                )
            })
            .collect(),
        rules: std::collections::BTreeSet::new(),
        ..Default::default()
    })
}

/// A Sysdig context deployed to these snapshotted tenants.
fn on_tenants(tenants: Vec<(&str, std::sync::Arc<opentide_core::sysdig::TenantNames>)>) -> Context {
    Context {
        sysdig: true,
        tenants: tenants
            .into_iter()
            .map(|(tenant, names)| (tenant.to_owned(), names))
            .collect(),
        ..Context::default()
    }
}

/// Tenant `eu3` defines `tenant_spawn`, `shared` and `tenant_bins`;
/// tenant `us2` defines `shared` differently and the same `tenant_bins`.
fn eu3_and_us2() -> (Context, Context) {
    let eu3 = defining(
        &[
            ("tenant_spawn", "evt.type = execve"),
            ("shared", "proc.name = a"),
        ],
        &[("tenant_bins", &["bash", "sh"])],
    );
    let us2 = defining(
        &[("shared", "proc.name = b")],
        &[("tenant_bins", &["bash", "sh"])],
    );
    (
        on_tenants(vec![("eu3", std::sync::Arc::clone(&eu3))]),
        on_tenants(vec![("eu3", eu3), ("us2", us2)]),
    )
}

/// #3493 (c), sysdig-1.1 1.7: with a snapshot, hover shows what each
/// tenant's snapshot defines, and which tenants lack it, never the bundled
/// defaults.
#[test]
fn with_a_snapshot_hover_shows_each_tenants_definition() {
    let (one, two) = eu3_and_us2();
    let text = "tenant_spawn and shared and proc.name in (tenant_bins, shell_binaries)";
    let at = |needle: &str| text.find(needle).unwrap() + 1;
    assert_eq!(
        hover(text, at("tenant_spawn"), &one).as_deref(),
        Some(
            "**`tenant_spawn`** (macro, snapshot of tenant `eu3`)\n\n```falco\nevt.type = execve\n```"
        )
    );
    assert_eq!(
        hover(text, at("tenant_bins"), &one).as_deref(),
        Some("**`tenant_bins`** (list, snapshot of tenant `eu3`)\n\n`bash, sh`")
    );
    // A bundled default the snapshot lacks has no hover; an event name
    // still has one.
    assert_eq!(hover(text, at("shell_binaries"), &one), None);
    assert!(
        hover("evt.type = execve", 12, &one)
            .unwrap()
            .contains("event")
    );
    assert_eq!(
        hover(text, at("tenant_spawn"), &two).as_deref(),
        Some(
            "**`tenant_spawn`** (macro, snapshot of tenant `eu3`)\n\n```falco\nevt.type = execve\n```\n\n\
             Not in the snapshot of tenant `us2`: Sysdig refuses the rule there."
        )
    );
    assert_eq!(
        hover(text, at("shared"), &two).as_deref(),
        Some(
            "**`shared`** (macro, defined differently by the tenants)\n\n\
             In the snapshot of tenant `eu3`:\n\n```falco\nproc.name = a\n```\n\n\
             In the snapshot of tenant `us2`:\n\n```falco\nproc.name = b\n```"
        )
    );
    assert_eq!(
        hover(text, at("tenant_bins"), &two).as_deref(),
        Some("**`tenant_bins`** (list, snapshot of tenants `eu3`, `us2`)\n\n`bash, sh`")
    );
    // A block's own macro wins.
    let mut block = on_tenants(vec![("eu3", defining(&[("shared", "proc.name = a")], &[]))]);
    block
        .macros
        .insert("shared".to_owned(), "proc.name = mine".to_owned());
    assert_eq!(
        hover("shared", 1, &block).as_deref(),
        Some("**`shared`** (macro, this block)\n\n```falco\nproc.name = mine\n```")
    );
    // Without a snapshot: the bundled defaults.
    let none = Context {
        sysdig: true,
        ..Context::default()
    };
    assert!(
        hover(text, at("shell_binaries"), &none)
            .unwrap()
            .contains("Falco default rules")
    );
}

/// What completion offers of `kind` at the end of `text`: label, detail and
/// documentation.
fn offered(
    ctx: &Context,
    text: &str,
    kind: CompletionKind,
) -> Vec<(String, Option<String>, Option<String>)> {
    completions(text, text.len(), ctx)
        .into_iter()
        .filter(|i| i.kind == kind)
        .map(|i| (i.label, i.detail, i.documentation))
        .collect()
}

/// #3493 (c), sysdig-1.1 1.7: with a snapshot, completion offers the
/// macros and lists every tenant defines, never the bundled defaults; a
/// block's own comes first.
#[test]
fn with_a_snapshot_completion_offers_what_every_tenant_defines() {
    let (one, two) = eu3_and_us2();
    assert_eq!(
        offered(&two, "proc.name = x and ", CompletionKind::Macro),
        [(
            "shared".to_owned(),
            Some("macro (defined differently by the tenants)".to_owned()),
            Some("tenant `eu3`: proc.name = a\ntenant `us2`: proc.name = b".to_owned())
        )]
    );
    assert_eq!(
        offered(&one, "proc.name = x and ", CompletionKind::Macro),
        [
            (
                "shared".to_owned(),
                Some("macro (snapshot of tenant `eu3`)".to_owned()),
                Some("proc.name = a".to_owned())
            ),
            (
                "tenant_spawn".to_owned(),
                Some("macro (snapshot of tenant `eu3`)".to_owned()),
                Some("evt.type = execve".to_owned())
            ),
        ]
    );
    assert_eq!(
        offered(&two, "proc.name in (", CompletionKind::Variable),
        [(
            "tenant_bins".to_owned(),
            Some("list (snapshot of tenants `eu3`, `us2`)".to_owned()),
            Some("bash, sh".to_owned())
        )]
    );
    // A list one tenant lacks is not offered, and a block list hides the
    // tenants' list of its name.
    let partial = on_tenants(vec![
        (
            "eu3",
            defining(&[], &[("eu3_only", &["a"]), ("both", &["b"])]),
        ),
        ("us2", defining(&[], &[("both", &["b"])])),
    ]);
    let labels = |ctx: &Context| -> Vec<String> {
        offered(ctx, "proc.name in (", CompletionKind::Variable)
            .into_iter()
            .map(|(label, detail, _)| format!("{label}: {}", detail.unwrap_or_default()))
            .collect()
    };
    assert_eq!(
        labels(&partial),
        ["both: list (snapshot of tenants `eu3`, `us2`)"]
    );
    let mut own = partial.clone();
    own.lists.insert("both".to_owned(), vec!["mine".to_owned()]);
    assert_eq!(labels(&own), ["both: list (this block)"]);
    let mut block = on_tenants(vec![("eu3", defining(&[("shared", "proc.name = a")], &[]))]);
    block
        .macros
        .insert("shared".to_owned(), "proc.name = mine".to_owned());
    let mine = offered(&block, "proc.name = x and ", CompletionKind::Macro);
    assert_eq!(mine.len(), 1, "{mine:?}");
    assert_eq!(mine[0].1.as_deref(), Some("macro (this block)"));
    // Without a snapshot: the bundled defaults.
    let none = Context {
        sysdig: true,
        ..Context::default()
    };
    assert!(
        offered(&none, "proc.name = x and spawned_p", CompletionKind::Macro)
            .iter()
            .any(|(label, ..)| label == "spawned_process")
    );
    assert!(
        offered(&none, "proc.name in (shell_b", CompletionKind::Variable)
            .iter()
            .any(|(label, ..)| label == "shell_binaries")
    );
}

/// [`on_tenants`] for a macro's condition, which needs no event type.
fn in_macro(tenants: Vec<(&str, std::sync::Arc<opentide_core::sysdig::TenantNames>)>) -> Context {
    Context {
        macro_condition: true,
        ..on_tenants(tenants)
    }
}

/// #3493 (c), sysdig-1.1 1.7: with a snapshot, a list name inside
/// parentheses resolves against the block and the tenants only. A bundled
/// default list the snapshot lacks is not expanded to the default's items:
/// it is an error naming the tenant, as Sysdig compares the name itself.
#[test]
fn with_a_snapshot_a_list_in_parentheses_resolves_against_the_tenants() {
    let eu3 = defining(&[], &[("c2_servers", &["10.0.0.1"])]);
    let one = in_macro(vec![("eu3", std::sync::Arc::clone(&eu3))]);
    let d = analyze_with("proc.name in (bash, shell_binaries)", &one).diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(
        (d[0].code.as_str(), d[0].severity),
        (codes::FALCO_UNKNOWN_LIST, Severity::Error)
    );
    assert!(d[0].message.contains("tenant `eu3`"), "{}", d[0].message);
    let at = "proc.name in (bash, ".len();
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (
            u32::try_from(at).unwrap_or_default(),
            u32::try_from(at + "shell_binaries".len()).unwrap_or_default()
        )
    );
    // `bash` is no list anywhere: a value. A quoted name is a literal.
    let d = analyze_with("proc.name in (bash, sh)", &one).diagnostics;
    assert!(d.is_empty(), "{d:?}");
    assert!(codes_of("proc.name in (bash, \"shell_binaries\")", &one).is_empty());
    // A list some tenant defines and another lacks names the one lacking it,
    // on a string field as on a typed one, once.
    let us2 = defining(&[], &[]);
    let two = in_macro(vec![("eu3", eu3), ("us2", us2)]);
    for text in ["proc.name in (c2_servers)", "fd.sip in (c2_servers)"] {
        let d = analyze_with(text, &two).diagnostics;
        assert_eq!(d.len(), 1, "{text}: {d:?}");
        assert_eq!(d[0].code, codes::FALCO_UNKNOWN_LIST);
        assert!(
            d[0].message.contains("tenant `us2`") && !d[0].message.contains("eu3"),
            "{}",
            d[0].message
        );
    }
    // The block's own list is known.
    let mut block = in_macro(vec![("eu3", defining(&[], &[]))]);
    block
        .lists
        .insert("shell_binaries".into(), vec!["bash".into()]);
    assert!(codes_of("proc.name in (shell_binaries)", &block).is_empty());
    // Without a snapshot a default list in parentheses is the default's.
    assert!(codes_of("proc.name in (shell_binaries)", &in_macro(Vec::new())).is_empty());
}

/// A tenant list of a default's name expands to the tenant's items, not the
/// default's (#3493 (c)): `fd.sport` reads them as ports.
#[test]
fn with_a_snapshot_a_tenant_list_shadows_the_default_of_its_name() {
    // The default `shell_binaries` holds names: a port field refuses them.
    let ports = in_macro(vec![(
        "eu3",
        defining(&[], &[("shell_binaries", &["22", "2222"])]),
    )]);
    assert!(codes_of("fd.sport in (shell_binaries)", &ports).is_empty());
    let defaults = in_macro(Vec::new());
    let found = codes_of("fd.sport in (shell_binaries)", &defaults);
    assert!(
        !found.is_empty() && found.iter().all(|c| c == codes::FALCO_UNKNOWN_LIST),
        "{found:?}"
    );
    // The expansion follows the tenant's items.
    let expanded = crate::loader::expand_lists("proc.name in (shell_binaries)", &ports);
    assert_eq!(expanded.text(), "proc.name in ( 22, 2222 )");
    // Tenants that disagree leave the name as it is, a list each defines.
    let apart = in_macro(vec![
        ("eu3", defining(&[], &[("shell_binaries", &["22"])])),
        ("us2", defining(&[], &[("shell_binaries", &["23"])])),
    ]);
    let expanded = crate::loader::expand_lists("proc.name in (shell_binaries)", &apart);
    assert_eq!(expanded.text(), "proc.name in (shell_binaries)");
    assert!(codes_of("proc.name in (shell_binaries)", &apart).is_empty());
    // An item naming another tenant list loaded before it takes its items.
    let nested = in_macro(vec![(
        "eu3",
        defining(
            &[],
            &[
                ("shell_binaries", &["bash"]),
                ("zz_more", &["shell_binaries", "zsh"]),
            ],
        ),
    )]);
    let expanded = crate::loader::expand_lists("proc.name in (zz_more)", &nested);
    assert_eq!(expanded.text(), "proc.name in ( bash, zsh )");
}

/// A macro's condition is fenced with more backticks than it holds in a
/// row, so a snapshot's condition cannot close the hover's code block.
#[test]
fn a_hovered_condition_cannot_close_its_code_block() {
    let ctx = on_tenants(vec![(
        "eu3",
        defining(&[("odd", "proc.name = \"```\" or proc.name = \"`\"")], &[]),
    )]);
    let text = "odd and proc.name = bash";
    let shown = hover(text, 1, &ctx).unwrap_or_default();
    assert!(
        shown.contains("\n````falco\nproc.name = \"```\" or proc.name = \"`\"\n````"),
        "{shown}"
    );
    // A plain condition keeps three.
    let mut block = on_tenants(Vec::new());
    block
        .macros
        .insert("mine".into(), "proc.name = bash".into());
    let shown = hover("mine", 1, &block).unwrap_or_default();
    assert!(
        shown.ends_with("\n```falco\nproc.name = bash\n```"),
        "{shown}"
    );
}

/// #3494: Sysdig's validator for `k8s_audit` (cloudconnector) refuses a list
/// operator whose right side is not a list in parentheses, though libsinsp
/// accepts it. Live on EU3: `ka.verb in create`, `ka.verb intersects create`,
/// `ka.verb pmatch create` and `ka.verb in kcreate_list_x` were refused;
/// `in (create)`, `intersects (create)` and `pmatch (/tmp)` were accepted, and
/// so was a bare word after `in` on `awscloudtrail`, `gcp_auditlog`,
/// `github`, `okta`, `syscall` and `azure_entra`.
#[test]
fn a_k8s_audit_list_operator_takes_a_list_in_parentheses_on_sysdig() {
    let sysdig = |source: &str| Context {
        source: Some(source.into()),
        sysdig: true,
        macro_condition: true,
        ..Context::default()
    };
    let k8s = sysdig("k8s_audit");
    for (text, word, start) in [
        ("ka.verb in create", "create", 11),
        ("ka.verb intersects create", "create", 19),
        ("ka.verb pmatch create", "create", 15),
        ("ka.verb in kcreate_list_x", "kcreate_list_x", 11),
    ] {
        let fix = format!("({word})");
        let diagnostics = analyze_with(text, &k8s).diagnostics;
        let codes: Vec<&str> = diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, [codes::FALCO_BARE_LIST_OPERAND], "{text}");
        let d = &diagnostics[0];
        assert_eq!(d.severity, Severity::Error, "{text}");
        assert_eq!(d.suggestion.as_deref(), Some(fix.as_str()), "{text}");
        // The range is the bare word, which the fix replaces.
        let end = start + u32::try_from(word.len()).unwrap();
        assert_eq!(
            (d.range.start.character, d.range.end.character),
            (start, end),
            "{text}"
        );
        assert!(d.message.contains(&fix), "{}", d.message);
    }
    // Every bare operand of a condition, under `not` and in both branches.
    assert_eq!(
        codes_of(
            "not ka.verb in create or (ka.user.name = a and ka.verb in delete)",
            &k8s
        ),
        [
            codes::FALCO_BARE_LIST_OPERAND,
            codes::FALCO_BARE_LIST_OPERAND
        ]
    );
    // A list in parentheses is what Sysdig takes.
    for text in [
        "ka.verb in (create)",
        "ka.verb intersects (create, delete)",
        "ka.target.namespace pmatch (/tmp)",
        "ka.verb = create",
    ] {
        assert!(codes_of(text, &k8s).is_empty(), "{text}");
    }
    // A block list's bare name is refused too: Sysdig gets it expanded
    // without parentheses. A one-item list expands to a value libsinsp takes;
    // a longer one is `falco_misplaced_list` already.
    let mut with_list = sysdig("k8s_audit");
    with_list
        .lists
        .insert("verbs".into(), vec!["create".into()]);
    assert_eq!(
        codes_of("ka.verb in verbs", &with_list),
        [codes::FALCO_BARE_LIST_OPERAND]
    );
    with_list
        .lists
        .insert("verbs".into(), vec!["create".into(), "delete".into()]);
    assert_eq!(
        codes_of("ka.verb in verbs", &with_list),
        [codes::FALCO_MISPLACED_LIST]
    );
    assert!(codes_of("ka.verb in (verbs)", &with_list).is_empty());
    // Other sources keep libsinsp's reading: a bare name there is a value
    // (or a tenant list), a warning at most.
    for (source, text) in [
        ("syscall", "proc.name in bash"),
        ("awscloudtrail", "ct.name in ConsoleLogin"),
        ("gcp_auditlog", "gcp.methodName in SetIamPolicy"),
    ] {
        let codes = codes_of(text, &sysdig(source));
        assert!(
            !codes.contains(&codes::FALCO_BARE_LIST_OPERAND.to_owned()),
            "{source}: {codes:?}"
        );
    }
    // Plain Falco (no Sysdig block) accepts it with libsinsp.
    let falco = Context {
        source: Some("k8s_audit".into()),
        macro_condition: true,
        ..Context::default()
    };
    assert_eq!(
        codes_of("ka.verb in create", &falco),
        [codes::FALCO_UNKNOWN_LIST]
    );
}

/// The expansion kept for the last block is the tenants' lists' (#3493):
/// another set of snapshots on the same thread expands its own.
#[test]
fn the_kept_expansion_follows_the_tenants_lists() {
    let expand = |ctx: &Context| {
        crate::loader::expand_lists("proc.name in (zz_mine)", ctx)
            .text()
            .to_owned()
    };
    let x = defining(&[], &[("zz_mine", &["a"])]);
    let y = defining(&[], &[]);
    let z = defining(&[], &[("zz_mine", &["b"])]);
    let one = on_tenants(vec![("eu3", std::sync::Arc::clone(&x))]);
    let two = on_tenants(vec![("eu3", std::sync::Arc::clone(&x)), ("us2", y)]);
    let other = on_tenants(vec![("eu3", z)]);
    assert_eq!(expand(&one), "proc.name in ( a )");
    // One more tenant, lacking the list: not expanded.
    assert_eq!(expand(&two), "proc.name in (zz_mine)");
    assert_eq!(expand(&one), "proc.name in ( a )");
    // As many tenants, other lists.
    assert_eq!(expand(&other), "proc.name in ( b )");
    // The block's lists with a snapshot: the block's and the tenants'.
    let mut block = on_tenants(vec![("eu3", x)]);
    block.lists.insert("zz_block".into(), vec!["c".into()]);
    assert_eq!(
        crate::loader::expand_lists("proc.name in (zz_mine, zz_block)", &block).text(),
        "proc.name in ( a , c )"
    );
}

/// A list name in parentheses is found under `and`, `or` and `not`, each
/// reported once where the compiler reports one on a typed field already.
#[test]
fn every_list_name_in_parentheses_some_tenant_lacks_is_reported_once() {
    let ctx = in_macro(vec![
        ("eu3", defining(&[], &[("c2_servers", &["10.0.0.1"])])),
        ("us2", defining(&[], &[])),
    ]);
    let text =
        "not proc.name in (c2_servers) and (fd.sip in (c2_servers) or proc.pname in (c2_servers))";
    let d = analyze_with(text, &ctx).diagnostics;
    let found: Vec<u32> = d
        .iter()
        .filter(|d| d.code == codes::FALCO_UNKNOWN_LIST)
        .map(|d| d.range.start.character)
        .collect();
    let mut want = Vec::new();
    let mut from = 0;
    while let Some(i) = text.get(from..).and_then(|rest| rest.find("c2_servers")) {
        want.push(u32::try_from(from + i).unwrap_or_default());
        from += i + 1;
    }
    assert_eq!(want.len(), 3);
    let mut got = found;
    got.sort_unstable();
    assert_eq!(got, want, "{d:?}");
}

/// The kept expansion is the block's lists in its order: the same lists in
/// another order are loaded as that order loads them.
#[test]
fn the_kept_expansion_follows_the_blocks_list_order() {
    let block = |order: [&str; 2]| Context {
        macro_condition: true,
        lists: [
            ("zz_a".to_owned(), vec!["x".to_owned(), "y".to_owned()]),
            ("zz_b".to_owned(), vec!["zz_a".to_owned()]),
        ]
        .into_iter()
        .collect(),
        list_order: order.iter().map(|n| (*n).to_owned()).collect(),
        ..Context::default()
    };
    let misplaced = |ctx: &Context| {
        codes_of("proc.name = zz_b", ctx).contains(&codes::FALCO_MISPLACED_LIST.to_owned())
    };
    // `zz_a` loaded first: `zz_b` holds its two items, which a single
    // value cannot hold.
    assert!(misplaced(&block(["zz_a", "zz_b"])));
    // Loaded after: `zz_b`'s one item is the name.
    assert!(!misplaced(&block(["zz_b", "zz_a"])));
}

/// An entry of `platforms/sysdig.toml` of `kind`, for `tenants`.
fn entry(
    kind: opentide_core::sysdig::DefinitionKind,
    name: &str,
    tenants: &[&str],
) -> opentide_core::sysdig::Definition {
    opentide_core::sysdig::Definition {
        kind,
        name: name.to_owned(),
        append: false,
        condition: if kind == opentide_core::sysdig::DefinitionKind::Macro {
            "evt.type = execve".to_owned()
        } else {
            String::new()
        },
        items: if kind == opentide_core::sysdig::DefinitionKind::List {
            vec!["10.0.0.1".to_owned(), "10.0.0.2".to_owned()]
        } else {
            Vec::new()
        },
        tenants: tenants.iter().map(|t| (*t).to_owned()).collect(),
        path: ".opentide/configurations/platforms/sysdig.toml".to_owned(),
    }
}

/// An append to `name` for `tenants`.
fn append(
    kind: opentide_core::sysdig::DefinitionKind,
    name: &str,
    tenants: &[&str],
    text: &str,
) -> opentide_core::sysdig::Definition {
    let mut d = entry(kind, name, tenants);
    d.append = true;
    if kind == opentide_core::sysdig::DefinitionKind::Macro {
        d.condition = text.to_owned();
    } else {
        d.items = vec![text.to_owned()];
    }
    d
}

/// A Sysdig context over the file's entries, the tenants the workspace
/// configures, their snapshots, and the block's `tenants`.
fn workspace_ctx(
    definitions: Vec<opentide_core::sysdig::Definition>,
    configured: &[&str],
    snapshots: Vec<(&str, std::sync::Arc<opentide_core::sysdig::TenantNames>)>,
    block_tenants: Option<&[&str]>,
) -> Context {
    Context {
        sysdig: true,
        macro_condition: true,
        definitions: Some(std::sync::Arc::from(definitions)),
        block_tenants: block_tenants.map(|t| t.iter().map(|t| (*t).to_owned()).collect()),
        configured_tenants: configured.iter().map(|t| (*t).to_owned()).collect(),
        tenants: snapshots
            .into_iter()
            .map(|(t, n)| (t.to_owned(), n))
            .collect(),
        ..Context::default()
    }
}

/// sysdig-1.1 1.13: a bare name resolves per tenant the rule reaches (its
/// block's `tenants`, else every configured Sysdig tenant, with or without a
/// snapshot): an entry for some of them leaves the others to their snapshot
/// or the defaults, and is `sysdig_falco_not_deployed` naming those where
/// nothing defines the name.
#[test]
fn a_name_resolves_for_each_tenant_the_rule_reaches() {
    use opentide_core::sysdig::DefinitionKind::Macro;
    let rule = "ws_macro and proc.name = bash";
    let eu3_only = || vec![entry(Macro, "ws_macro", &["eu3"])];
    let empty = tenant(&[], &[], &[]);
    let not_deployed = |ctx: &Context| {
        let d = analyze_with(rule, ctx).diagnostics;
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(
            (d[0].code.as_str(), d[0].severity),
            (codes::SYSDIG_FALCO_NOT_DEPLOYED, Severity::Error)
        );
        d[0].message.clone()
    };
    // No block tenants: every configured tenant; us2 has nothing.
    let message = not_deployed(&workspace_ctx(
        eu3_only(),
        &["eu3", "us2"],
        Vec::new(),
        None,
    ));
    assert!(
        message.contains("tenant `us2`") && !message.contains("eu3"),
        "{message}"
    );
    assert!(codes_of(rule, &workspace_ctx(eu3_only(), &["eu3"], Vec::new(), None)).is_empty());
    // The block's `tenants` win over the configured ones.
    assert!(
        codes_of(
            rule,
            &workspace_ctx(eu3_only(), &["eu3", "us2"], Vec::new(), Some(&["eu3"]))
        )
        .is_empty()
    );
    let message = not_deployed(&workspace_ctx(
        eu3_only(),
        &["eu3", "us2"],
        Vec::new(),
        Some(&["eu3", "us2"]),
    ));
    assert!(message.contains("tenant `us2`"), "{message}");
    // A snapshot of eu3 only: us2, configured without a snapshot, is reached.
    let message = not_deployed(&workspace_ctx(
        eu3_only(),
        &["eu3", "us2"],
        vec![("eu3", std::sync::Arc::clone(&empty))],
        None,
    ));
    assert!(message.contains("tenant `us2`"), "{message}");
    // A block tenant without a snapshot, beside a snapshotted one.
    let message = not_deployed(&workspace_ctx(
        eu3_only(),
        &[],
        vec![("eu3", std::sync::Arc::clone(&empty))],
        Some(&["eu3", "us2"]),
    ));
    assert!(message.contains("tenant `us2`"), "{message}");
    // No tenant known anywhere: every tenant, so an entry is enough.
    assert!(codes_of(rule, &workspace_ctx(eu3_only(), &[], Vec::new(), None)).is_empty());
    // No entries: unchanged.
    let d = analyze_with(rule, &workspace_ctx(Vec::new(), &["eu3"], Vec::new(), None)).diagnostics;
    assert_eq!(
        (d[0].code.as_str(), d[0].severity),
        (codes::FALCO_UNKNOWN_MACRO, Severity::Warning)
    );
    // The block's own macro comes first.
    let mut block = workspace_ctx(eu3_only(), &["eu3", "us2"], Vec::new(), None);
    block
        .macros
        .insert("ws_macro".into(), "proc.name = x".into());
    assert!(codes_of(rule, &block).is_empty());
}

/// sysdig-1.1 1.13: a tenant the file leaves out resolves the name through
/// its own snapshot, or, without a snapshot, a bundled default.
#[test]
fn a_tenants_own_names_stand_in_for_an_entry_for_others() {
    use opentide_core::sysdig::DefinitionKind::{List, Macro};
    let rule = "ws_macro and proc.name = bash";
    let eu3_only = || vec![entry(Macro, "ws_macro", &["eu3"])];
    let serving = || defining(&[("ws_macro", "proc.name = tenant")], &[]);
    let empty = tenant(&[], &[], &[]);
    assert!(
        codes_of(
            rule,
            &workspace_ctx(
                eu3_only(),
                &["eu3", "us2"],
                vec![("eu3", std::sync::Arc::clone(&empty)), ("us2", serving())],
                None
            )
        )
        .is_empty()
    );
    // A snapshot that lacks it: an error naming only that tenant.
    let d = analyze_with(
        rule,
        &workspace_ctx(
            eu3_only(),
            &["eu3", "us2", "ap1"],
            vec![
                ("eu3", std::sync::Arc::clone(&empty)),
                ("us2", serving()),
                ("ap1", std::sync::Arc::clone(&empty)),
            ],
            None,
        ),
    )
    .diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(
        d[0].message.contains("tenant `ap1`") && !d[0].message.contains("us2"),
        "{}",
        d[0].message
    );
    // Without a snapshot: the bundled defaults, else an error.
    assert!(
        codes_of(
            "spawned_process and proc.name = bash",
            &workspace_ctx(
                vec![entry(Macro, "spawned_process", &["eu3"])],
                &["eu3", "us2"],
                Vec::new(),
                None
            )
        )
        .is_empty()
    );
    let d = analyze_with(
        rule,
        &workspace_ctx(eu3_only(), &["eu3", "us2"], Vec::new(), None),
    )
    .diagnostics;
    assert_eq!(d[0].code, codes::SYSDIG_FALCO_NOT_DEPLOYED, "{d:?}");
    // A list in a value list, the same.
    let d = analyze_with(
        "fd.sip in (ws_ips)",
        &workspace_ctx(
            vec![entry(List, "ws_ips", &["eu3"])],
            &["eu3", "us2"],
            vec![
                ("eu3", std::sync::Arc::clone(&empty)),
                ("us2", defining(&[], &[("ws_ips", &["9.9.9.9"])])),
            ],
            None,
        ),
    )
    .diagnostics;
    assert!(d.is_empty(), "{d:?}");
    let d = analyze_with(
        "fd.sip in (ws_ips)",
        &workspace_ctx(
            vec![entry(List, "ws_ips", &["eu3"])],
            &["eu3", "us2"],
            Vec::new(),
            None,
        ),
    )
    .diagnostics;
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        [codes::SYSDIG_FALCO_NOT_DEPLOYED],
        "{d:?}"
    );
    let d = analyze_with(
        "proc.name in ws_names",
        &workspace_ctx(
            vec![entry(List, "ws_names", &["eu3"])],
            &["eu3", "us2"],
            Vec::new(),
            None,
        ),
    )
    .diagnostics;
    assert_eq!(d[0].code, codes::SYSDIG_FALCO_NOT_DEPLOYED, "{d:?}");
}

/// sysdig-1.1 1.13: an append alone defines no name; with a base at a later
/// step (snapshot, defaults) the name resolves there.
#[test]
fn an_append_without_a_base_defines_nothing() {
    use opentide_core::sysdig::DefinitionKind::{List, Macro};
    let empty = tenant(&[], &[], &[]);
    let d = analyze_with(
        "ws_a and proc.name = x",
        &workspace_ctx(
            vec![append(Macro, "ws_a", &["eu3"], "and a")],
            &["eu3"],
            vec![("eu3", std::sync::Arc::clone(&empty))],
            None,
        ),
    )
    .diagnostics;
    assert_eq!(
        (d[0].code.as_str(), d[0].severity),
        (codes::FALCO_UNKNOWN_MACRO, Severity::Error),
        "{d:?}"
    );
    assert!(d[0].message.contains("eu3"), "{}", d[0].message);
    let d = analyze_with(
        "ws_a and proc.name = x",
        &workspace_ctx(
            vec![append(Macro, "ws_a", &["eu3"], "and a")],
            &["eu3"],
            Vec::new(),
            None,
        ),
    )
    .diagnostics;
    assert_eq!(
        (d[0].code.as_str(), d[0].severity),
        (codes::FALCO_UNKNOWN_MACRO, Severity::Warning),
        "{d:?}"
    );
    let d = analyze_with(
        "fd.sip in (ws_l)",
        &workspace_ctx(
            vec![append(List, "ws_l", &["eu3"], "x")],
            &["eu3"],
            Vec::new(),
            None,
        ),
    )
    .diagnostics;
    assert_eq!(d[0].code, codes::FALCO_UNKNOWN_LIST, "{d:?}");
    // A base in the snapshot, or in the defaults: known.
    assert!(
        codes_of(
            "ws_a and proc.name = x",
            &workspace_ctx(
                vec![append(Macro, "ws_a", &["eu3"], "and a")],
                &["eu3"],
                vec![("eu3", defining(&[("ws_a", "proc.name = y")], &[]))],
                None
            )
        )
        .is_empty()
    );
    assert!(
        codes_of(
            "spawned_process and proc.name = x",
            &workspace_ctx(
                vec![append(Macro, "spawned_process", &["eu3"], "and a")],
                &["eu3"],
                Vec::new(),
                None
            )
        )
        .is_empty()
    );
    // A base in the file for the tenant counts.
    assert!(
        codes_of(
            "ws_a and proc.name = x",
            &workspace_ctx(
                vec![
                    append(Macro, "ws_a", &["eu3"], "and a"),
                    entry(Macro, "ws_a", &["eu3"])
                ],
                &["eu3"],
                Vec::new(),
                None
            )
        )
        .is_empty()
    );
    // An append alone does not hide the snapshot's entry from completion.
    let snap = workspace_ctx(
        vec![append(Macro, "ws_a", &["eu3"], "and a")],
        &["eu3"],
        vec![("eu3", defining(&[("ws_a", "proc.name = y")], &[]))],
        None,
    );
    let macros = offered(&snap, "proc.name = x and ws_", CompletionKind::Macro);
    assert_eq!(macros.len(), 1, "{macros:?}");
    assert_ne!(macros[0].1.as_deref(), Some("macro (workspace definition)"));
}

/// A list's items of the file are type-checked as a block list's; a list the
/// tenants have with other items stays a name, as with snapshots; one that
/// is not defined for the tenants the rule reaches is not expanded.
#[test]
fn workspace_list_items_are_type_checked() {
    use opentide_core::sysdig::DefinitionKind::List;
    let mut bad = entry(List, "ws_ports", &["eu3"]);
    bad.items = vec!["notaport".to_owned()];
    let found = codes_of(
        "fd.sport in (ws_ports)",
        &workspace_ctx(vec![bad.clone()], &["eu3"], Vec::new(), None),
    );
    assert!(!found.is_empty(), "{found:?}");
    let mut good = bad.clone();
    good.items = vec!["80".to_owned()];
    assert!(
        codes_of(
            "fd.sport in (ws_ports)",
            &workspace_ctx(vec![good.clone()], &["eu3"], Vec::new(), None)
        )
        .is_empty()
    );
    // An append's items are checked with the base's.
    let found = codes_of(
        "fd.sport in (ws_ports)",
        &workspace_ctx(
            vec![good.clone(), append(List, "ws_ports", &["eu3"], "notaport")],
            &["eu3"],
            Vec::new(),
            None,
        ),
    );
    assert!(!found.is_empty(), "{found:?}");
    // The other tenant has no such list: the name is the error.
    assert_eq!(
        codes_of(
            "fd.sport in (ws_ports)",
            &workspace_ctx(vec![bad], &["eu3", "us2"], Vec::new(), None)
        ),
        [codes::SYSDIG_FALCO_NOT_DEPLOYED]
    );
    // A bare list of several items is misplaced, of one item is not.
    let mut two = entry(List, "ws_names", &["eu3"]);
    two.items = vec!["bash".to_owned(), "sh".to_owned()];
    let mut one = two.clone();
    one.items = vec!["bash".to_owned()];
    assert_eq!(
        codes_of(
            "proc.name in ws_names",
            &workspace_ctx(vec![two], &["eu3"], Vec::new(), None)
        ),
        [codes::FALCO_MISPLACED_LIST]
    );
    assert!(
        codes_of(
            "proc.name in ws_names",
            &workspace_ctx(vec![one], &["eu3"], Vec::new(), None)
        )
        .is_empty()
    );
}

/// sysdig-1.1 1.13: hover shows a name's text as the tenants have it (base,
/// then the appends for the tenant in file order), one text when they agree
/// and one per tenant when they do not, with the file and the tenants the
/// name is not defined for.
#[test]
fn hover_shows_each_tenants_text() {
    use opentide_core::sysdig::DefinitionKind::{List, Macro};
    let mut one = append(Macro, "ws_m", &["eu3", "us2"], "or a");
    one.path = "first".to_owned();
    let two = append(Macro, "ws_m", &["eu3"], "or b");
    let defs = vec![
        entry(Macro, "ws_m", &["eu3", "us2"]),
        one,
        two,
        entry(List, "ws_ips", &["eu3"]),
        entry(Macro, "ws_off", &["us2"]),
    ];
    let text = "ws_m and fd.sip in (ws_ips)";
    let at = |needle: &str| text.find(needle).unwrap() + 1;
    // eu3 and us2 differ by the second append.
    let both = workspace_ctx(defs.clone(), &["eu3", "us2"], Vec::new(), None);
    assert_eq!(
        hover(text, at("ws_m"), &both).as_deref(),
        Some(
            "**`ws_m`** (macro, workspace definition)\n\n\
             tenant `eu3`:\n```falco\nevt.type = execve or a or b\n```\n\n\
             tenant `us2`:\n```falco\nevt.type = execve or a\n```\n\n\
             Defined in `.opentide/configurations/platforms/sysdig.toml`, `first`."
        )
    );
    // One tenant: one text.
    let eu3 = workspace_ctx(defs.clone(), &["eu3", "us2"], Vec::new(), Some(&["eu3"]));
    assert_eq!(
        hover(text, at("ws_m"), &eu3).as_deref(),
        Some(
            "**`ws_m`** (macro, workspace definition)\n\n\
             ```falco\nevt.type = execve or a or b\n```\n\n\
             Defined in `.opentide/configurations/platforms/sysdig.toml`, `first`."
        )
    );
    // A list for eu3 only, hovered where the rule reaches us2 too.
    assert!(
        hover(text, at("ws_ips"), &both)
            .unwrap()
            .ends_with("It is not defined for tenant `us2`: Sysdig has no `ws_ips` there.")
    );
    assert!(
        hover("ws_off", 1, &eu3)
            .unwrap()
            .ends_with("It is not defined for tenant `eu3`: Sysdig has no `ws_off` there.")
    );
}

/// sysdig-1.1 1.13: completion offers the names every tenant the rule
/// reaches has from the file, before the snapshot's and the defaults'
/// entries, which the file's names hide.
#[test]
fn completion_offers_the_names_all_the_rules_tenants_have() {
    use opentide_core::sysdig::DefinitionKind::{List, Macro};
    let defs = vec![
        entry(Macro, "ws_macro", &["eu3", "us2"]),
        entry(Macro, "ws_eu3", &["eu3"]),
        entry(List, "ws_ips", &["eu3", "us2"]),
        entry(Macro, "spawned_process", &["eu3", "us2"]),
    ];
    let ctx = workspace_ctx(defs.clone(), &["eu3", "us2"], Vec::new(), None);
    let macros = offered(&ctx, "proc.name = x and ", CompletionKind::Macro);
    assert!(
        macros.contains(&(
            "ws_macro".to_owned(),
            Some("macro (workspace definition)".to_owned()),
            Some("evt.type = execve".to_owned())
        )),
        "{macros:?}"
    );
    assert!(!macros.iter().any(|(label, ..)| label == "ws_eu3"));
    // The default of a name the file defines is not offered again.
    assert_eq!(
        macros
            .iter()
            .filter(|(label, ..)| label == "spawned_process")
            .count(),
        1
    );
    assert_eq!(
        offered(&ctx, "fd.sip in (ws_", CompletionKind::Variable),
        [(
            "ws_ips".to_owned(),
            Some("list (workspace definition)".to_owned()),
            Some("10.0.0.1, 10.0.0.2".to_owned())
        )]
    );
    // eu3 alone has ws_eu3.
    let eu3 = workspace_ctx(defs.clone(), &["eu3", "us2"], Vec::new(), Some(&["eu3"]));
    assert!(
        offered(&eu3, "proc.name = x and ws_", CompletionKind::Macro)
            .iter()
            .any(|(label, ..)| label == "ws_eu3")
    );
    // A snapshot's name the file defines is the file's.
    let snap = workspace_ctx(
        defs,
        &["eu3", "us2"],
        vec![
            (
                "eu3",
                defining(
                    &[("ws_macro", "proc.name = tenant")],
                    &[("ws_ips", &["9.9.9.9"])],
                ),
            ),
            (
                "us2",
                defining(
                    &[("ws_macro", "proc.name = tenant")],
                    &[("ws_ips", &["9.9.9.9"])],
                ),
            ),
        ],
        None,
    );
    let offered_macros = offered(&snap, "proc.name = x and ws_m", CompletionKind::Macro);
    assert_eq!(offered_macros.len(), 1, "{offered_macros:?}");
    assert_eq!(
        offered_macros[0].1.as_deref(),
        Some("macro (workspace definition)")
    );
    let lists = offered(&snap, "fd.sip in (ws_", CompletionKind::Variable);
    assert_eq!(lists.len(), 1, "{lists:?}");
    assert_eq!(lists[0].1.as_deref(), Some("list (workspace definition)"));
}

/// sysdig-falco 1.0, Resolution: a name the file only appends to has the
/// snapshot's base: its own text, then the snapshot's appends the state file
/// does not record, then the file's append. An older snapshot (no entries)
/// gives its joined text, and the file's append follows it unless the state
/// records an append of the name.
#[test]
fn an_append_on_a_snapshot_base_does_not_count_its_own_text_twice() {
    use opentide_core::sysdig::DefinitionKind::{List, Macro};
    use opentide_core::sysdig::{RecordedEntry, SnapshotEntry, TenantNames};
    let entry = |id: i64, append: bool, condition: &str| SnapshotEntry {
        id,
        append,
        condition: condition.to_owned(),
        items: Vec::new(),
    };
    let names = |recorded: Vec<RecordedEntry>, entries: bool| {
        let mut n = TenantNames::default();
        n.macros
            .insert("hook".to_owned(), "never_true or a or b".to_owned());
        if entries {
            n.macro_entries.insert(
                "hook".to_owned(),
                vec![
                    entry(1, false, "never_true"),
                    entry(2, true, "or a"),
                    entry(3, true, "or b"),
                ],
            );
        }
        n.lists
            .insert("l".to_owned(), vec!["x".to_owned(), "y".to_owned()]);
        n.recorded = recorded;
        std::sync::Arc::new(n)
    };
    let recorded = |id: i64| RecordedEntry {
        kind: Macro,
        name: "hook".to_owned(),
        append: true,
        id,
    };
    let file = || vec![append(Macro, "hook", &["eu3"], "or mine")];
    let hover_of = |ctx: &Context| hover("hook", 1, ctx).unwrap();
    // Entries: id 3 is deployed by us (recorded): the base, id 2, the file's.
    let ctx = workspace_ctx(
        file(),
        &["eu3"],
        vec![("eu3", names(vec![recorded(3)], true))],
        None,
    );
    assert!(
        hover_of(&ctx).contains("never_true or a or mine"),
        "{}",
        hover_of(&ctx)
    );
    // Nothing recorded: both snapshot appends stay, the file's follows.
    let ctx = workspace_ctx(
        file(),
        &["eu3"],
        vec![("eu3", names(Vec::new(), true))],
        None,
    );
    assert!(hover_of(&ctx).contains("never_true or a or b or mine"));
    // No entries, nothing recorded: the joined text, then the file's.
    let ctx = workspace_ctx(
        file(),
        &["eu3"],
        vec![("eu3", names(Vec::new(), false))],
        None,
    );
    assert!(hover_of(&ctx).contains("never_true or a or b or mine"));
    // No entries, an append recorded: the joined text already holds it.
    let ctx = workspace_ctx(
        file(),
        &["eu3"],
        vec![("eu3", names(vec![recorded(3)], false))],
        None,
    );
    let shown = hover_of(&ctx);
    assert!(shown.contains("never_true or a or b\n```"), "{shown}");
    // A list through its entries, the same.
    let mut n = TenantNames::default();
    n.lists
        .insert("ws_list".to_owned(), vec!["x".to_owned(), "y".to_owned()]);
    n.list_entries.insert(
        "ws_list".to_owned(),
        vec![
            SnapshotEntry {
                id: 5,
                items: vec!["x".to_owned()],
                ..Default::default()
            },
            SnapshotEntry {
                id: 6,
                append: true,
                items: vec!["y".to_owned()],
                ..Default::default()
            },
        ],
    );
    n.recorded = vec![RecordedEntry {
        kind: List,
        name: "ws_list".to_owned(),
        append: true,
        id: 6,
    }];
    let ctx = workspace_ctx(
        vec![append(List, "ws_list", &["eu3"], "z")],
        &["eu3"],
        vec![("eu3", std::sync::Arc::new(n))],
        None,
    );
    assert!(hover("ws_list", 1, &ctx).unwrap().contains("`x, z`"));
}

/// A name in a value list that the file defines for some tenants gets one
/// error: `sysdig_falco_not_deployed` for the tenants without it, and no
/// `falco_unknown_list` that contradicts it for those that have it.
#[test]
fn a_value_list_name_gets_one_error_per_tenant_problem() {
    use opentide_core::sysdig::DefinitionKind::List;
    let empty = tenant(&[], &[], &[]);
    let ctx = workspace_ctx(
        vec![entry(List, "ws_ips", &["eu3"])],
        &["eu3", "us2", "ap1"],
        vec![
            ("eu3", std::sync::Arc::clone(&empty)),
            ("us2", defining(&[], &[("ws_ips", &["9.9.9.9"])])),
            ("ap1", std::sync::Arc::clone(&empty)),
        ],
        None,
    );
    let d = analyze_with("fd.sip in (ws_ips)", &ctx).diagnostics;
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        [codes::SYSDIG_FALCO_NOT_DEPLOYED],
        "{d:?}"
    );
    assert!(d[0].message.contains("tenant `ap1`"), "{}", d[0].message);
}

/// A name no step of the workspace defines is judged for each tenant the
/// rule reaches, one without a snapshot included: it resolves against the
/// bundled defaults there, and a tenant that lacks it is named.
#[test]
fn an_undefined_name_is_judged_for_tenants_without_a_snapshot_too() {
    use opentide_core::sysdig::DefinitionKind::Macro;
    // The file defines another name; `hookx` is in eu3's snapshot only.
    let ctx = workspace_ctx(
        vec![entry(Macro, "other", &["eu3", "us2"])],
        &["eu3", "us2"],
        vec![("eu3", defining(&[("hookx", "proc.name = a")], &[]))],
        None,
    );
    let d = analyze_with("hookx and proc.name = bash", &ctx).diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, codes::FALCO_UNKNOWN_MACRO);
    assert!(d[0].message.contains("tenant `us2`"), "{}", d[0].message);
    // A default is there on the tenant without a snapshot, not in eu3's.
    let ctx = workspace_ctx(
        vec![entry(Macro, "other", &["eu3", "us2"])],
        &["eu3", "us2"],
        vec![(
            "eu3",
            defining(&[("spawned_process", "evt.type = execve")], &[]),
        )],
        None,
    );
    assert!(codes_of("spawned_process and proc.name = bash", &ctx).is_empty());
    // Both lack it.
    let ctx = workspace_ctx(
        vec![entry(Macro, "other", &["eu3", "us2"])],
        &["eu3", "us2"],
        vec![("eu3", tenant(&[], &[], &[]))],
        None,
    );
    let d = analyze_with("hookx and proc.name = bash", &ctx).diagnostics;
    assert!(
        d[0].message.contains("tenants `eu3`, `us2`"),
        "{}",
        d[0].message
    );
}

/// The tenants a rule that names none reaches are the configured ones; a
/// snapshot of another is none of them, and only without a configuration do
/// the snapshotted tenants stand for it.
#[test]
fn a_rule_reaches_the_configured_tenants_not_stale_snapshots() {
    let mut ctx = Context {
        configured_tenants: vec!["eu3".to_owned()],
        tenants: vec![
            ("eu3".to_owned(), tenant(&[], &[], &[])),
            ("old1".to_owned(), tenant(&[], &[], &[])),
        ],
        ..Context::default()
    };
    assert_eq!(ctx.reached(), Some(vec!["eu3"]));
    ctx.configured_tenants.clear();
    assert_eq!(ctx.reached(), Some(vec!["eu3", "old1"]));
    ctx.block_tenants = Some(vec!["us2".to_owned()]);
    assert_eq!(ctx.reached(), Some(vec!["us2"]));
    assert_eq!(Context::default().reached(), None);
}

/// sysdig-falco 1.0, Resolution: with a base of its own, the file's text is
/// followed by the snapshot's appends the state file does not record, then
/// the file's appends; a name the file only appends to has the bundled
/// default as its base on a tenant without a snapshot.
#[test]
fn the_file_base_keeps_the_snapshots_unrecorded_appends() {
    use opentide_core::sysdig::DefinitionKind::List;
    use opentide_core::sysdig::{RecordedEntry, SnapshotEntry, TenantNames};
    let mut n = TenantNames::default();
    n.lists
        .insert("ws_list".to_owned(), vec!["old".to_owned(), "c".to_owned()]);
    n.list_entries.insert(
        "ws_list".to_owned(),
        vec![
            SnapshotEntry {
                id: 1,
                items: vec!["old".to_owned()],
                ..Default::default()
            },
            SnapshotEntry {
                id: 5,
                append: true,
                items: vec!["c".to_owned()],
                ..Default::default()
            },
        ],
    );
    n.recorded = vec![RecordedEntry {
        kind: List,
        name: "ws_list".to_owned(),
        append: false,
        id: 1,
    }];
    let mut base = entry(List, "ws_list", &["eu3"]);
    base.items = vec!["a".to_owned()];
    let ctx = workspace_ctx(
        vec![base, append(List, "ws_list", &["eu3"], "z")],
        &["eu3"],
        vec![("eu3", std::sync::Arc::new(n))],
        None,
    );
    assert_eq!(
        ctx.workspace_pieces(List, "ws_list", Some("eu3")),
        Some(vec!["a".to_owned(), "c".to_owned(), "z".to_owned()])
    );
    // Without a snapshot, an append to a default list is on its items.
    let default = Catalog::cached()
        .lists
        .iter()
        .find(|(_, l)| l.items.len() > 1)
        .map(|(name, _)| name.clone())
        .unwrap();
    let ctx = workspace_ctx(
        vec![append(List, &default, &["us2"], "zz")],
        &["us2"],
        Vec::new(),
        None,
    );
    let pieces = ctx.workspace_pieces(List, &default, Some("us2")).unwrap();
    assert_eq!(pieces.last().map(String::as_str), Some("zz"));
    assert!(pieces.len() > 1);
    // With a snapshot that lacks the name, an append alone defines nothing.
    let ctx = workspace_ctx(
        vec![append(List, "nope", &["eu3"], "zz")],
        &["eu3"],
        vec![("eu3", tenant(&[], &[], &[]))],
        None,
    );
    assert_eq!(ctx.workspace_pieces(List, "nope", Some("eu3")), None);
    // Hover shows no definition for such a name.
    assert_eq!(hover("nope", 1, &ctx), None);
}

/// sysdig-1.1 1.13: completion offers a list only where it deploys to every
/// tenant the rule reaches and the block does not define it itself; a macro
/// likewise.
#[test]
fn completion_hides_a_name_the_block_defines_or_a_tenant_lacks() {
    use opentide_core::sysdig::DefinitionKind::{List, Macro};
    let defs = vec![
        entry(List, "ws_both", &["eu3", "us2"]),
        entry(List, "ws_eu3_only", &["eu3"]),
        entry(List, "ws_block", &["eu3", "us2"]),
        entry(Macro, "ws_both_m", &["eu3", "us2"]),
        entry(Macro, "ws_eu3_m", &["eu3"]),
        entry(Macro, "ws_block_m", &["eu3", "us2"]),
    ];
    let mut ctx = workspace_ctx(defs, &["eu3", "us2"], Vec::new(), None);
    ctx.lists
        .insert("ws_block".to_owned(), vec!["x".to_owned()]);
    ctx.macros
        .insert("ws_block_m".to_owned(), "proc.name = x".to_owned());
    let workspace_names = |text: &str, kind: CompletionKind| -> Vec<String> {
        offered(&ctx, text, kind)
            .into_iter()
            .filter(|(_, detail, _)| detail.as_deref().is_some_and(|d| d.contains("workspace")))
            .map(|(label, ..)| label)
            .collect()
    };
    assert_eq!(
        workspace_names("fd.sip in (ws_", CompletionKind::Variable),
        ["ws_both"]
    );
    assert_eq!(
        workspace_names("proc.name = x and ws_", CompletionKind::Macro),
        ["ws_both_m"]
    );
}

/// `workspace_reaches`: an entry reaches a rule when it deploys to a tenant
/// the rule reaches, and always when the rule reaches every tenant.
#[test]
fn an_entry_reaches_the_rule_when_it_deploys_to_one_of_its_tenants() {
    use opentide_core::sysdig::DefinitionKind::Macro;
    let eu3 = entry(Macro, "m", &["eu3"]);
    let us2 = entry(Macro, "m", &["us2"]);
    let ctx = workspace_ctx(vec![eu3.clone()], &["eu3"], Vec::new(), None);
    assert!(ctx.workspace_reaches(&eu3));
    assert!(!ctx.workspace_reaches(&us2));
    // No tenant is known anywhere: every tenant is reached.
    let any = workspace_ctx(vec![eu3], &[], Vec::new(), None);
    assert!(any.workspace_reaches(&us2));
}

/// A base the file gives an empty list is still the file's base, which the
/// snapshot's base does not replace; the snapshot's unrecorded appends
/// follow it, and its recorded entries and its base are not repeated.
#[test]
fn an_empty_file_base_is_still_the_base() {
    use opentide_core::sysdig::DefinitionKind::List;
    use opentide_core::sysdig::{SnapshotEntry, TenantNames};
    let mut names = TenantNames::default();
    names
        .lists
        .insert("ws_list".to_owned(), vec!["old".to_owned(), "c".to_owned()]);
    names.list_entries.insert(
        "ws_list".to_owned(),
        vec![
            SnapshotEntry {
                id: 1,
                items: vec!["old".to_owned()],
                ..Default::default()
            },
            SnapshotEntry {
                id: 5,
                append: true,
                items: vec!["c".to_owned()],
                ..Default::default()
            },
        ],
    );
    let names = std::sync::Arc::new(names);
    let mut empty_base = entry(List, "ws_list", &["eu3"]);
    empty_base.items = Vec::new();
    let ctx = workspace_ctx(
        vec![empty_base],
        &["eu3"],
        vec![("eu3", std::sync::Arc::clone(&names))],
        None,
    );
    assert_eq!(
        ctx.workspace_pieces(List, "ws_list", Some("eu3")),
        Some(vec!["c".to_owned()])
    );
    // With a base that has items, nothing of the snapshot's base is added.
    let mut base = entry(List, "ws_list", &["eu3"]);
    base.items = vec!["a".to_owned()];
    let ctx = workspace_ctx(vec![base], &["eu3"], vec![("eu3", names)], None);
    assert_eq!(
        ctx.workspace_pieces(List, "ws_list", Some("eu3")),
        Some(vec!["a".to_owned(), "c".to_owned()])
    );
}

/// A tuning's fragment is read after the tuned rule's name and a blank: every
/// place in it is that many bytes further on than in the text.
#[test]
fn a_fragment_says_how_far_its_places_moved() {
    let source = "and proc.name = sh";
    let (read, shift) = condition(source).unwrap();
    let expr::Expr::And(parts, _) = read else {
        panic!("{read:?}");
    };
    let field = source.find("proc.name").unwrap();
    assert_eq!(parts[1].span().start, field + shift);
    assert_eq!(condition("proc.name = sh").unwrap().1, 0);
}
