//! The Sysdig compiler on blocks the compile corpus does not hold: the
//! failures a block's definitions give, the expansion's corners and the
//! tuning's body. The corpus's bodies are compared with opentide 0.23.0 by
//! `tests/payload_corpus.rs`.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::preview;
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Json, Owned, Rule, sysdig};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8005-000000000901";

fn workspace(block: &str) -> Workspace {
    workspace_with("", block)
}

/// A workspace whose rule has the top-level keys `top` besides the block.
fn workspace_with(top: &str, block: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write(
        "/ws/objects/rules/r.yaml",
        format!(
            "name: Rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n\
             description: \"a\\tb \\n c\"\n{top}configurations:\n  sysdig:\n{block}"
        ),
    );
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// The dry run's body of the block, or its error's code and reason.
fn body(block: &str) -> Result<String, (String, String)> {
    body_with("", block)
}

/// The dry run's body of the block in a rule with the top-level keys `top`.
fn body_with(top: &str, block: &str) -> Result<String, (String, String)> {
    let workspace = workspace_with(top, block);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    sysdig::compile_body(&cx, &rule, None)
        .map(|body| body.to_compact())
        .map_err(|error| (error.code.as_str().to_owned(), error.reason))
}

fn details(block: &str) -> Json {
    let text = body(block).unwrap();
    let parsed: serde_json::Value = serde_json::from_str(&text).unwrap();
    let mut json = Json::Null;
    if let Some(details) = parsed.get("details") {
        json = Json::Str(details.to_string());
    }
    json
}

#[test]
fn a_macro_sees_only_earlier_macros() {
    let (code, reason) = body(
        "    status: STAGING\n    condition: m1\n    macros:\n    - name: m1\n      \
         condition: m2 and proc.name = x\n    - name: m2\n      condition: evt.type = open\n",
    )
    .unwrap_err();
    assert_eq!(code, "compile_failed");
    assert_eq!(
        reason,
        "Sysdig cannot compile this rule: macro \"m1\" uses the block macro \"m2\", which is \
         itself or defined after it: Falco refuses it as an undefined macro"
    );
}

/// A block whose rule uses `m{macros}`, where `m1` is a check and each next
/// macro is `(m{N-1} or m{N-1})`.
fn doubling_chain(macros: usize) -> String {
    let mut block = String::from("    status: STAGING\n    condition: m");
    block.push_str(&macros.to_string());
    block.push_str("\n    macros:\n    - name: m1\n      condition: evt.type = open\n");
    for n in 2..=macros {
        let before = n - 1;
        block.push_str(&format!(
            "    - name: m{n}\n      condition: (m{before} or m{before})\n"
        ));
    }
    block
}

/// #2955: macros that each use the one before twice are refused past a cap,
/// not expanded to 2^30 copies; a chain under the cap still expands in full.
#[test]
fn a_macro_chain_that_doubles_is_refused_past_the_cap() {
    let (code, reason) = body(&doubling_chain(30)).unwrap_err();
    assert_eq!(code, "compile_failed");
    assert!(
        reason.starts_with("Sysdig cannot compile this rule: macro \"m")
            && reason.contains("expands to more than 1048576 bytes"),
        "{reason}"
    );
    // Seven doublings: 2^6 copies of the check.
    let text = body(&doubling_chain(7)).unwrap();
    assert_eq!(text.matches("evt.type = open").count(), 64, "{text}");
}

/// The rule's own condition counts too: a macro that fits, used often enough.
#[test]
fn a_condition_that_uses_a_large_macro_often_is_refused_too() {
    let block = doubling_chain(12);
    assert!(body(&block).is_ok());
    let many = vec!["m12"; 60].join(" or ");
    let (_, reason) =
        body(&block.replace("condition: m12\n", &format!("condition: {many}\n"))).unwrap_err();
    assert!(
        reason.contains("the rule's condition expands to more than 1048576 bytes"),
        "{reason}"
    );
}

/// A block whose macro `big` is `len` bytes, used twice by the rule's condition.
fn big_macro_used_twice(len: usize) -> String {
    format!(
        "    status: STAGING\n    condition: big or big\n    macros:\n    - name: big\n      \
         condition: {}\n",
        "a".repeat(len)
    )
}

/// The cap is on the bytes written in, each use costing the macro's length
/// and its two parentheses: two uses of a macro of 524286 bytes come to
/// exactly 1048576, which fits; one byte more is refused.
#[test]
fn the_cap_counts_each_use_at_the_macros_length_plus_its_parentheses() {
    let text = body(&big_macro_used_twice(524_286)).unwrap();
    let used = format!("({})", "a".repeat(524_286));
    assert_eq!(text.matches(&used).count(), 2);
    let (code, reason) = body(&big_macro_used_twice(524_287)).unwrap_err();
    assert_eq!(code, "compile_failed");
    assert!(
        reason.contains("the rule's condition expands to more than 1048576 bytes"),
        "{reason}"
    );
}

#[test]
fn a_macro_cannot_use_itself() {
    let (code, reason) = body(
        "    status: STAGING\n    condition: m1\n    macros:\n    - name: m1\n      \
         condition: m1 and proc.name = x\n",
    )
    .unwrap_err();
    assert_eq!(code, "compile_failed");
    assert_eq!(
        reason,
        "Sysdig cannot compile this rule: macro \"m1\" uses the block macro \"m1\", which is \
         itself or defined after it: Falco refuses it as an undefined macro"
    );
}

#[test]
fn a_tuple_exception_without_comps_compares_with_equals() {
    // No comps: every field compares with `=`, which takes one value, so a
    // block list as a whole tuple item is refused, not expanded.
    let (_, reason) = body(
        "    status: STAGING\n    condition: proc.name = x\n    exceptions:\n    - name: t\n      \
         fields: [proc.name]\n      values:\n      - [shells]\n    lists:\n    - name: shells\n      \
         items: [bash, sh]\n",
    )
    .unwrap_err();
    assert_eq!(
        reason,
        "Sysdig cannot compile this rule: exception \"t\": the block list \"shells\" appears in a \
         value where Falco's expansion would not produce a value list"
    );
}

#[test]
fn items_reach_falco_as_the_file_writes_them() {
    let out = details(
        "    status: STAGING\n    condition: proc.name in (l)\n    lists:\n    - name: l\n      \
         items: [1.0e+16, 1.0e-5, 0.5, 0x1F]\n",
    );
    let Json::Str(text) = out else { panic!() };
    assert!(
        text.contains("\"condition\":\"proc.name in ( 1.0e+16, 1.0e-5, 0.5, 0x1F )\""),
        "{text}"
    );
}

/// The model's check and the deploy body read each item of
/// `ITEM_TEXT_CASES` as the same text: a list item in the condition and an
/// exception value in the body.
#[test]
fn the_check_and_the_body_agree_on_each_items_text() {
    use opentide_schema::objects::platform::sysdig::ITEM_TEXT_CASES;
    for (written, text) in ITEM_TEXT_CASES {
        let out = details(&format!(
            "    status: STAGING\n    condition: proc.name in (l)\n    lists:\n    - name: l\n      \
             items: [{written}]\n    exceptions:\n    - name: e\n      fields: proc.name\n      \
             values: [{written}]\n"
        ));
        let Json::Str(details) = out else { panic!() };
        let parsed: serde_json::Value = serde_json::from_str(&details).unwrap();
        let condition = parsed["condition"]["condition"].as_str().unwrap();
        // The expansion quotes an item with a space in it, as Falco's does.
        let item = if text.contains(' ') {
            format!("{text:?}")
        } else {
            (*text).to_owned()
        };
        assert_eq!(condition, format!("proc.name in ( {item} )"), "{written}");
        assert_eq!(
            parsed["exceptions"][0]["values"],
            serde_json::json!([text]),
            "{written}"
        );
        let document = opentide_schema::node::load(&format!("[{written}]")).unwrap();
        let root = document.root_node().unwrap();
        let opentide_schema::tree::Value::Seq(items) = root.value() else {
            panic!("{written}")
        };
        assert_eq!(
            opentide_schema::objects::platform::sysdig::item_text(items.first().unwrap()),
            *text,
            "{written}"
        );
    }
}

#[test]
fn a_null_value_is_refused_before_falco_gets_it() {
    for (place, block) in [
        (
            "exception \"e\"",
            "    exceptions:\n    - name: e\n      fields: proc.name\n      values: [sh, null]\n",
        ),
        (
            "exception \"e\"",
            "    exceptions:\n    - name: e\n      fields: [proc.name, proc.pname]\n      \
             values: [[sh, ~]]\n",
        ),
        (
            "list \"l\"",
            "    lists:\n    - name: l\n      items: [a, null]\n",
        ),
    ] {
        let (code, reason) = body(&format!(
            "    status: STAGING\n    condition: proc.name = x\n{block}"
        ))
        .unwrap_err();
        assert_eq!(code, "compile_invalid_rule", "{block}");
        assert_eq!(
            reason,
            format!(
                "{place}: a value is null, and Falco reads each value as text: write the text it \
                 should match (quote it, \"null\", to match that word)"
            ),
            "{block}"
        );
    }
}

#[test]
fn a_low_severity_is_a_notice() {
    let text = body_with(
        "response:\n  alert_severity: Low\n",
        "    status: STAGING\n    condition: proc.name = x\n",
    )
    .unwrap();
    assert!(text.contains("\"priority\":\"notice\""), "{text}");
}

#[test]
fn a_list_inside_a_value_is_refused() {
    let lists = "    lists:\n    - name: shells\n      items: [bash, sh]\n";
    let (_, reason) = body(&format!(
        "    status: STAGING\n    condition: proc.name = x\n    exceptions:\n    - name: e\n      \
         fields: proc.name\n      values: [\"a,shells\"]\n{lists}"
    ))
    .unwrap_err();
    assert_eq!(
        reason,
        "Sysdig cannot compile this rule: exception \"e\": the block list \"shells\" appears in a \
         value where Falco's expansion would not produce a value list"
    );
    // A list as all of a tuple item, under a comparison that takes one value.
    let (_, reason) = body(&format!(
        "    status: STAGING\n    condition: proc.name = x\n    exceptions:\n    - name: t\n      \
         fields: [proc.name]\n      comps: [\"=\"]\n      values:\n      - [shells]\n{lists}"
    ))
    .unwrap_err();
    assert!(
        reason.contains("exception \"t\": the block list \"shells\""),
        "{reason}"
    );
    // Inside a nested value list, and inside a tuple item.
    for values in ["      - [[\"x shells\"]]\n", "      - [\"(shells)\"]\n"] {
        let (_, reason) = body(&format!(
            "    status: STAGING\n    condition: proc.name = x\n    exceptions:\n    - name: n\n      \
             fields: [proc.name]\n      comps: [in]\n      values:\n{values}{lists}"
        ))
        .unwrap_err();
        assert!(reason.contains("the block list \"shells\""), "{reason}");
    }
}

#[test]
fn an_unknown_status_fails_with_its_name() {
    let (code, reason) = body("    status: NOPE\n    condition: proc.name = x\n").unwrap_err();
    assert_eq!(code, "compile_failed");
    assert!(
        reason.starts_with(
            "Sysdig cannot compile this rule: Status \"NOPE\" is not defined in deployment \
             configuration. Available statuses: DESIGN, "
        ),
        "{reason}"
    );
}

#[test]
fn a_priority_falco_does_not_know_fails() {
    let (_, reason) =
        body("    status: STAGING\n    condition: proc.name = x\n    priority: urgent\n")
            .unwrap_err();
    assert_eq!(
        reason,
        "Sysdig cannot compile this rule: unknown priority \"URGENT\" (expected EMERGENCY, \
         ALERT, CRITICAL, ERROR, WARNING, NOTICE, INFORMATIONAL or DEBUG)"
    );
}

#[test]
fn a_new_rule_derives_its_fields() {
    let text =
        body("    status: PRODUCTION\n    condition: proc.name = x\n    output: \"\"\n").unwrap();
    assert_eq!(
        text,
        "{\"name\":\"Rule\",\"description\":\"a b c\",\"tags\":[\"maturity_stable\",\"opentide_uuid:00000000-0000-4000-8005-000000000901\"],\
         \"details\":{\"ruleType\":\"FALCO\",\"append\":false,\"source\":\"syscall\",\
         \"condition\":{\"condition\":\"proc.name = x\",\"components\":[]},\
         \"output\":\"Rule | evt_type=%evt.type user=%user.name user_uid=%user.uid \
         process=%proc.name proc_exepath=%proc.exepath parent=%proc.pname \
         command=%proc.cmdline terminal=%proc.tty container_id=%container.id \
         container_name=%container.name image=%container.image.repository\",\
         \"priority\":\"warning\"}}"
    );
    // A strategy neither released nor previewed is a sandbox rule; a source
    // without default fields gets the name alone.
    let text = body("    status: DESIGN\n    source: github\n    condition: x.y = 1\n").unwrap();
    assert!(
        text.contains(
            "\"tags\":[\"maturity_sandbox\",\"opentide_uuid:00000000-0000-4000-8005-000000000901\"]"
        ),
        "{text}"
    );
    assert!(text.contains("\"output\":\"Rule\""), "{text}");
}

#[test]
fn a_tuning_without_a_condition_sends_its_exceptions() {
    let text = body(
        "    status: STAGING\n    append_to_rule: Tuned\n    exceptions:\n    - name: e\n      \
         fields: [proc.name, proc.pname]\n      values:\n      - [a, b]\n      - plain\n",
    )
    .unwrap();
    assert_eq!(
        text,
        "{\"name\":\"Tuned\",\"description\":\"\",\"tags\":[],\"details\":{\"ruleType\":\
         \"FALCO\",\"append\":true,\"exceptions\":[{\"name\":\"e\",\"fields\":[\"proc.name\",\
         \"proc.pname\"],\"values\":[[\"a\",\"b\"],\"plain\"]}]}}"
    );
}

#[test]
fn definitions_of_the_same_name_keep_the_last() {
    let out = details(
        "    status: STAGING\n    condition: m and proc.name in (l)\n    macros:\n    - name: m\n      \
         condition: a.b = 1\n    - name: m\n      condition: a.b = 2\n    lists:\n    - name: l\n      \
         items: [x]\n    - name: l\n      items: [y, 1, 2.5, true]\n    exceptions:\n    - name: e\n      \
         fields: [a.b]\n      comps: [in]\n      values:\n      - [l]\n      - [[l, z]]\n",
    );
    let Json::Str(text) = out else { panic!() };
    assert!(
        text.contains("\"condition\":\"(a.b = 2) and proc.name in ( y, 1, 2.5, true )\""),
        "{text}"
    );
    assert!(
        text.contains(
            "\"values\":[[[\"y\",\"1\",\"2.5\",\"true\"]],[[\"y\",\"1\",\"2.5\",\"true\",\"z\"]]]"
        ),
        "{text}"
    );
}

#[test]
fn a_rule_without_a_block_fails() {
    let workspace = workspace("    status: STAGING\n    condition: x.y = 1\n");
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let mut bare = rule.clone();
    bare.data = Json::Null;
    let error = sysdig::compile_body(&cx, &bare, None).unwrap_err();
    assert!(error.reason.contains("has no sysdig block"), "{error}");
    // A failing block's preview is a failure entry that names Sysdig.
    let mut unknown = rule;
    if let Json::Object(data) = &mut unknown.data
        && let Some(Json::Object(configurations)) = data.get_mut("configurations")
        && let Some(Json::Object(block)) = configurations.get_mut("sysdig")
    {
        block.insert("status".into(), "NOPE".into());
    }
    let entry = preview::preview(&cx, &PlatformKey::new("sysdig"), &unknown);
    assert_eq!(entry.get("status").and_then(Json::as_str), Some("failed"));
    assert!(
        entry
            .get("error")
            .and_then(Json::as_str)
            .is_some_and(|error| error.starts_with("Sysdig cannot compile this rule: ")),
        "{}",
        entry.to_compact()
    );
    assert!(sysdig::strategy(&cx, &unknown).is_err());
    for (strategy, tag) in [
        (StatusStrategy::Release, "maturity_stable"),
        (StatusStrategy::Universal, "maturity_stable"),
        (StatusStrategy::Preview, "maturity_incubating"),
        (StatusStrategy::Disablement, sysdig::SANDBOX_TAG),
        (StatusStrategy::Inert, sysdig::SANDBOX_TAG),
    ] {
        assert_eq!(sysdig::maturity_tag(strategy), tag);
    }
}

/// A dry run's entry lists the Sysdig policy ids the block names, beside its
/// body (sysdig-1.1): a deploy takes them instead of the tenant's. A block
/// that names none lists none.
#[test]
fn the_preview_lists_the_blocks_own_policies() {
    let entry = |block: &str| {
        let workspace = workspace(block);
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let index = workspace.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", UUID).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        preview::preview(&cx, &PlatformKey::new("sysdig"), &rule)
    };
    let named =
        entry("    status: STAGING\n    condition: proc.name = x\n    policies: [101, 102]\n");
    assert_eq!(
        named.get("policies").map(Json::to_compact).as_deref(),
        Some("[101,102]")
    );
    let unnamed = entry("    status: STAGING\n    condition: proc.name = x\n");
    assert!(
        unnamed.get("policies").is_none(),
        "{}",
        unnamed.to_compact()
    );
}

/// A block's ids are read as written (`block_policies`), and a dry run lists
/// them; `policies: []` is refused (`sysdig_policy_required`, sysdig-1.1).
#[test]
fn the_blocks_policy_ids_are_read_as_written() {
    let policies = |block: &str| {
        let workspace = workspace(block);
        let index = workspace.index().clone();
        let object = index.get("rule", UUID).unwrap();
        sysdig::block_policies(&Rule::new(object.root().unwrap(), None)).unwrap()
    };
    let base = "    status: STAGING\n    condition: proc.name = x\n";
    assert_eq!(policies(base), None);
    assert_eq!(
        policies(&format!("{base}    policies: [101, 102]\n")),
        Some(vec![101, 102])
    );

    let workspace = workspace(&format!("{base}    policies: [101]\n"));
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let entry = preview::preview(
        &cx,
        &PlatformKey::new("sysdig"),
        &Rule::new(object.root().unwrap(), None),
    );
    assert_eq!(
        entry.get("policies").map(Json::to_compact).as_deref(),
        Some("[101]")
    );
}

/// The block is read by the model `opentide validate` checks it with
/// (`SysdigConfig`, #1951): a block whose shape the model refuses fails with
/// `compile_failed` at the field, in the model's words, with a hint to run
/// `validate`.
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    for (extra, field, reason) in [
        ("    tags: soc\n", "tags", "expected a list"),
        ("    surprisé: 😀\n", "surprisé", "unknown field"),
        ("    output: [é]\n", "output", "expected a string"),
        (
            "    minimum_engine_version: 1.5\n",
            "minimum_engine_version",
            "expected an integer",
        ),
    ] {
        let workspace = workspace(&format!(
            "    status: STAGING\n    condition: proc.name = x\n{extra}"
        ));
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let index = workspace.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", UUID).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        let error = sysdig::compile_body(&cx, &rule, None).unwrap_err();
        let at: Vec<&str> = ["configurations", "sysdig"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(
            error.code,
            opentide_compile::CompileCode::Failed,
            "{field}: {error}"
        );
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.sysdig.{field}: {reason}")),
            "{field}: {error}"
        );
        assert!(
            error
                .hint
                .as_deref()
                .is_some_and(|hint| hint.contains("opentide validate")),
            "{field}: {error}"
        );
    }
}

/// A value only a check of the model refuses is not the block's shape: the
/// compile reads it as it always has, and `validate` reports it. A negative
/// `minimum_engine_version` is sent as written.
#[test]
fn a_value_only_a_check_refuses_still_compiles() {
    let out = details(
        "    status: STAGING\n    condition: proc.name = x\n    minimum_engine_version: -1\n",
    );
    let Json::Str(text) = out else { panic!() };
    assert!(text.contains("\"minimumEngineVersion\":-1"), "{text}");
}

/// A workspace whose rule holds `block` and whose Sysdig configuration has
/// the tenant `lab` and `modifiers` (TOML: `[[modifiers]]` tables).
fn workspace_with_modifiers(block: &str, modifiers: &str) -> Workspace {
    workspace_on(MemoryFs::new(), block, modifiers)
}

/// The same, over the files `fs` holds.
fn workspace_on(fs: MemoryFs, block: &str, modifiers: &str) -> Workspace {
    let fs = Arc::new(fs);
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write(
        "/ws/objects/rules/r.yaml",
        format!(
            "name: Rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n\
             description: d\nconfigurations:\n  sysdig:\n{block}"
        ),
    );
    fs.write(
        "/ws/.opentide/configurations/platforms/sysdig.toml",
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n\
             strategies = [\"PREVIEW\"]\n[tenants.setup]\nurl = \"https://lab.invalid\"\n\
             api_token = \"$SYSDIG_SECURE_API_TOKEN\"\npolicies = [{{ id = 7 }}]\n\n\
             {modifiers}"
        ),
    );
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// The dry run's entries of the rule for `tenants`, and the same rule's
/// entry for no tenant (its modifiers do not apply).
fn entries(block: &str, modifiers: &str, tenants: &[&str]) -> (Json, Json) {
    entries_of(&workspace_with_modifiers(block, modifiers), tenants)
}

/// [`entries`] of the rule in `workspace`.
fn entries_of(workspace: &Workspace, tenants: &[&str]) -> (Json, Json) {
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let key = PlatformKey::new("sysdig");
    let tenants: Vec<String> = tenants.iter().map(|name| (*name).to_owned()).collect();
    (
        preview::preview_on(&cx, &key, &rule, &tenants),
        preview::preview(&cx, &key, &rule),
    )
}

/// A `[[modifiers]]` table for the tenant `lab` that sets `fields` (TOML
/// lines).
fn modifier(fields: &str) -> String {
    format!(
        "[[modifiers]]\nname = \"lab\"\n[modifiers.conditions]\ntenants = [\"lab\"]\n\
         [modifiers.set]\n{fields}\n"
    )
}

/// The block every modifier test starts from: a macro, a list and an
/// exception, each of ASCII text, and a list item Falco reads as written.
const MODIFIED_BLOCK: &str = "    status: STAGING\n    condition: m and proc.name in (l)\n    \
     macros:\n    - name: m\n      condition: proc.pname = base\n    lists:\n    - name: l\n      \
     items: [bash, 1.50]\n    exceptions:\n    - name: e\n      fields: proc.name\n      \
     comps: =\n      values: [sh]\n";

/// The `details` object of a dry run's entry, as compact text.
fn sent_details(entry: &Json) -> String {
    entry
        .get("api_request")
        .and_then(|request| request.get("details"))
        .unwrap_or_else(|| panic!("no details: {}", entry.to_compact()))
        .to_compact()
}

/// A tenant's `[[modifiers]]` on `macros` change the condition the dry run
/// shows, as they change the one a deploy sends (#2196): the compile reads
/// the key from the rule's node, which a modifier did not reach. The
/// modifier's non-ASCII text is in it; a run for no tenant is unchanged.
#[test]
fn a_modifier_on_macros_changes_the_condition() {
    let modifiers =
        modifier("macros = [{ name = \"m\", condition = \"proc.pname = \\\"é😀\\\"\" }]");
    let (entry, offline) = entries(MODIFIED_BLOCK, &modifiers, &["lab"]);
    let details = sent_details(&entry);
    assert!(details.contains("proc.pname = \\\"é😀\\\""), "{details}");
    assert!(!details.contains("base"), "{details}");
    assert_eq!(entry.get("tenant").and_then(Json::as_str), Some("lab"));
    let unchanged = sent_details(&offline);
    assert!(unchanged.contains("proc.pname = base"), "{unchanged}");
    assert!(!unchanged.contains("é😀"), "{unchanged}");
}

/// A modifier on `lists` changes the items the condition expands to, and
/// leaves the scalars of the keys it did not touch as the file writes them.
#[test]
fn a_modifier_on_lists_changes_the_expanded_items() {
    let modifiers = modifier("lists = [{ name = \"l\", items = [\"é😀\", \"ünï\"] }]");
    let (entry, offline) = entries(MODIFIED_BLOCK, &modifiers, &["lab"]);
    let details = sent_details(&entry);
    assert!(details.contains("proc.name in ( é😀, ünï )"), "{details}");
    assert!(!details.contains("bash"), "{details}");
    let unchanged = sent_details(&offline);
    assert!(
        unchanged.contains("proc.name in ( bash, 1.50 )"),
        "{unchanged}"
    );
}

/// A modifier on `exceptions` changes the exceptions sent.
#[test]
fn a_modifier_on_exceptions_changes_the_exceptions_sent() {
    let modifiers = modifier(
        "exceptions = [{ name = \"e\", fields = \"proc.name\", comps = \"=\", values = \
         [\"é😀\"] }]",
    );
    let (entry, offline) = entries(MODIFIED_BLOCK, &modifiers, &["lab"]);
    let details = sent_details(&entry);
    assert!(details.contains("\"values\":[\"é😀\"]"), "{details}");
    assert!(!details.contains("\"sh\""), "{details}");
    let unchanged = sent_details(&offline);
    assert!(unchanged.contains("\"values\":[\"sh\"]"), "{unchanged}");
}

/// A modifier on one of the three keys leaves the other two as the file
/// writes them: `1.50` stays `1.50` in the list beside a modified macro and
/// exception.
#[test]
fn a_modifier_leaves_the_untouched_keys_text_as_written() {
    let modifiers = modifier(
        "macros = [{ name = \"m\", condition = \"proc.pname = é\" }]\nexceptions = \
         [{ name = \"e\", fields = \"proc.name\", values = [\"ü\"] }]",
    );
    let (entry, _) = entries(MODIFIED_BLOCK, &modifiers, &["lab"]);
    let details = sent_details(&entry);
    assert!(details.contains("proc.name in ( bash, 1.50 )"), "{details}");
    assert!(details.contains("proc.pname = é"), "{details}");
}

/// The event sources `doctor --live` asks each tenant a policy of: those of
/// the rules whose block names no `policies`, is no tuning and has a status
/// a deploy puts in policies.
#[test]
fn the_sources_that_join_a_tenants_policies_by_type() {
    let sources = |block: &str| -> Vec<String> {
        let workspace = workspace(block);
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let index = workspace.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", UUID).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        sysdig::policy_sources(&cx, &[rule])
    };
    let block = |extra: &str| format!("    status: STAGING\n    condition: proc.name = x\n{extra}");
    assert_eq!(sources(&block("")), ["syscall"]);
    assert_eq!(
        sources(&block("    source: awscloudtrail\n")),
        ["awscloudtrail"]
    );
    // The block names its own policies: nothing is asked of the tenant's.
    assert!(sources(&block("    policies: [7]\n")).is_empty());
    // A tuning joins none, and an inert, disabled or deleted rule is never put
    // in a policy.
    assert!(
        sources("    status: STAGING\n    append_to_rule: R\n    condition: and proc.name = x\n")
            .is_empty()
    );
    for status in ["DESIGN", "DISABLED", "REMOVED"] {
        let inert = format!("    status: {status}\n    condition: proc.name = x\n");
        assert!(sources(&inert).is_empty(), "{status}");
    }
    // Two rules of one source ask once.
    let workspace = workspace(&block(""));
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let root = index.get("rule", UUID).unwrap().root().unwrap();
    let twice = [Rule::new(root, None), Rule::new(root, None)];
    assert_eq!(sysdig::policy_sources(&cx, &twice), ["syscall"]);
}

/// #3548: the policies a rule binds to on a tenant, as a dry run says them:
/// the block's own, else the tenant's listed ones of the type its source
/// joins (all of them without a snapshot to say the types), none for a
/// tuning or a rule to disable.
#[test]
fn the_policies_a_rule_binds_to_on_a_tenant() {
    use std::collections::BTreeMap;
    let tenant = opentide_compile::config::Tenant {
        name: "lab".to_owned(),
        setup: Json::parse(r#"{"policies": [{"id": 1}, {"id": 2}, {"id": 3}]}"#).unwrap(),
        ..Default::default()
    };
    let bound = |block: &str, typed: bool| -> (Vec<i64>, Vec<i64>) {
        let workspace = workspace(block);
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let owned = if typed {
            let types: BTreeMap<i64, String> = [(1, "falco"), (2, "awscloudtrail"), (3, "falco")]
                .into_iter()
                .map(|(id, kind)| (id, kind.to_owned()))
                .collect();
            owned.with_sysdig_policy_types([("lab".to_owned(), types)].into_iter().collect())
        } else {
            owned
        };
        let index = workspace.index().clone();
        let cx = owned.context(&index);
        let rule = Rule::new(index.get("rule", UUID).unwrap().root().unwrap(), None);
        let bound = sysdig::bound_policies(&cx, &rule, &tenant).unwrap();
        (bound.named, bound.unresolved)
    };
    let block = |extra: &str| format!("    status: STAGING\n    condition: proc.name = x\n{extra}");
    assert_eq!(
        bound(&block("    policies: [9, 4]\n"), true),
        (vec![9, 4], vec![])
    );
    assert_eq!(
        bound(&block("    policies: [9, 4]\n"), false),
        (vec![9, 4], vec![])
    );
    assert_eq!(bound(&block(""), true), (vec![1, 3], vec![]));
    assert_eq!(
        bound(&block("    source: awscloudtrail\n"), true),
        (vec![2], vec![]),
        "the tenant's type of each listed policy picks the ones its source joins"
    );
    // No snapshot to say the types: the tenant's listed ones are not named.
    assert_eq!(bound(&block(""), false), (vec![], vec![1, 2, 3]));
    // A tuning joins none; a rule to disable still names what it would leave.
    assert_eq!(
        bound(
            "    status: STAGING\n    append_to_rule: R\n    condition: and proc.name = x\n",
            true
        ),
        (vec![], vec![])
    );
    assert_eq!(
        bound("    status: DISABLED\n    condition: proc.name = x\n", true),
        (vec![1, 3], vec![])
    );
}

/// The name a rule has on Sysdig: its block's, else the rule's own, or that
/// of the rule its block tunes.
#[test]
fn the_deployed_name_is_the_blocks_the_rules_or_the_tuned_rules() {
    let named = |block: &str| {
        let workspace = workspace(block);
        let index = workspace.index().clone();
        let object = index.get("rule", UUID).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        sysdig::deployed_name(&rule).unwrap()
    };
    let own = "    status: STAGING\n    condition: proc.name = x\n";
    assert_eq!(named(own), ("Rule".to_owned(), false));
    assert_eq!(
        named(&format!("{own}    name: Blocks\n")),
        ("Blocks".to_owned(), false)
    );
    assert_eq!(
        named("    status: STAGING\n    append_to_rule: Tuned\n    condition: and proc.name = x\n"),
        ("Tuned".to_owned(), true)
    );
}

/// One entry of a block's `exclusions`, for the tenant `lab` or all.
fn exclusion(name: &str, scope: &str, filter: &str) -> String {
    format!("    - name: {name}\n      reason: r\n      owner: o\n{scope}      match: [{filter}]\n")
}

/// #4464: each entry that applies on the tenant is one exception after the
/// block's own, which stay as they are; a tenant it does not name, and a rule
/// whose entries are past, are sent the block's alone.
#[test]
fn exclusions_are_exceptions_after_the_blocks_own() {
    let lab = "      tenants: [lab]\n      expires: 2027-12-31\n";
    let past = "      expires: 2020-01-01\n";
    let block = format!(
        "{MODIFIED_BLOCK}    exclusions:\n{}{}{}",
        exclusion("z-everywhere", "", "{field: fd.sport, is: [443, 8443]}"),
        exclusion("build-agent", lab, "{field: container.name, is: CI-1}"),
        exclusion("past", past, "{field: container.name, is: old}"),
    );
    let (on_lab, offline) = entries(&block, "", &["lab"]);
    let own = "\"exceptions\":[{\"name\":\"e\",\"fields\":\"proc.name\",\"comps\":\"=\",\
               \"values\":[\"sh\"]}";
    let everywhere = "{\"name\":\"opentide_z_everywhere\",\"fields\":[\"fd.sport\"],\
                      \"comps\":[\"=\"],\"values\":[[\"443\"],[\"8443\"]]}";
    let build = "{\"name\":\"opentide_build_agent\",\"fields\":[\"container.name\"],\
                 \"comps\":[\"glob\"],\"values\":[[\"[cC][iI]-1\"]]}";
    let details = sent_details(&on_lab);
    assert!(
        details.contains(&format!("{own},{build},{everywhere}]")),
        "{details}"
    );
    let details = sent_details(&offline);
    assert!(
        details.contains(&format!("{own},{everywhere}]")),
        "{details}"
    );
    let none = format!(
        "{MODIFIED_BLOCK}    exclusions:\n{}",
        exclusion("past", past, "{field: container.name, is: old}")
    );
    let (expired, _) = entries(&none, "", &["lab"]);
    let (without, _) = entries(MODIFIED_BLOCK, "", &["lab"]);
    assert_eq!(sent_details(&expired), sent_details(&without));
}

/// A tuning takes entries as a rule does, also one with no condition.
/// The source of a Falco default rule is known, so its text compares by
/// `glob`; another rule's is not, so it takes `contains` alone.
#[test]
fn a_tuning_takes_exclusions() {
    let tuning = |tuned: &str, filter: &str| {
        body(&format!(
            "    status: STAGING\n    append_to_rule: {tuned}\n    \
             exceptions:\n    - name: e\n      fields: [proc.name]\n      values: [[x]]\n    \
             exclusions:\n{}",
            exclusion("a", "", filter)
        ))
    };
    let is = "{field: proc.name, is: nc}";
    let sent = tuning("Terminal shell in container", is).unwrap();
    assert!(
        sent.contains(
            "\"values\":[[\"x\"]]},{\"name\":\"opentide_a\",\"fields\":[\"proc.name\"],\
             \"comps\":[\"glob\"],\"values\":[[\"[nN][cC]\"]]}]"
        ),
        "{sent}"
    );
    let sent = tuning("Managed by Sysdig", "{field: proc.name, contains: nc}").unwrap();
    assert!(sent.contains("\"comps\":[\"icontains\"]"), "{sent}");
    let (_, why) = tuning("Managed by Sysdig", is).unwrap_err();
    assert!(why.contains("exclusion_operator_unsupported"), "{why}");
    assert!(why.contains("`contains` compiles"), "{why}");
}

/// #5070: a tuning's entries compile by the source each tenant's snapshot
/// gives the rule, which a deploy reads with the configuration; a run for no
/// tenant takes what one of them takes.
#[test]
fn a_tunings_exclusions_are_by_each_tenants_snapshot() {
    let sent = |filter: &str, tenants: &[(&str, &str)]| {
        let fs = MemoryFs::new();
        for (tenant, source) in tenants {
            let folder = format!("/ws/.opentide/catalogs/sysdig/{tenant}");
            fs.write(format!("{folder}/meta.json"), "{}");
            fs.write(
                format!("{folder}/rules.json"),
                format!(r#"[{{"ids": [1], "name": "Mine", "source": "{source}", "tunings": []}}]"#),
            );
        }
        let block = format!(
            "    status: STAGING\n    append_to_rule: Mine\n    exclusions:\n{}",
            exclusion("a", "", filter)
        );
        let workspace = workspace_on(fs, &block, "");
        let (lab, offline) = entries_of(&workspace, &["lab"]);
        (lab.to_compact(), offline.to_compact())
    };
    let glob = "\"comps\":[\"glob\"],\"values\":[[\"[nN][cC]\"]]";
    let is = "{field: proc.name, is: nc}";
    let (lab, offline) = sent(is, &[("lab", "syscall")]);
    assert!(lab.contains(glob), "{lab}");
    assert!(offline.contains(glob), "{offline}");
    // Another tenant's snapshot says nothing of `lab`.
    let refused = "exclusion_operator_unsupported";
    let (lab, offline) = sent(is, &[("a", "windows"), ("b", "syscall")]);
    assert!(lab.contains(refused), "{lab}");
    assert!(offline.contains(glob), "{offline}");
    let (lab, offline) = sent(is, &[("lab", "windows")]);
    assert!(lab.contains("on a windows rule"), "{lab}");
    assert!(offline.contains("on a windows rule"), "{offline}");
    let contains = "{field: proc.name, contains: nc}";
    assert!(
        sent(contains, &[("lab", "syscall")])
            .0
            .contains("*[nN][cC]*")
    );
    assert!(
        sent(contains, &[("lab", "windows")])
            .0
            .contains("icontains")
    );
}

/// A Falco list's name in a value would become its items, inside quotes too:
/// `glob` spells no name, and `icontains` is in capitals and quotes, which
/// leaves only a list of the block named in capitals.
#[test]
fn an_exclusion_that_names_a_list_keeps_its_text() {
    let on = |source: &str, list: &str, filter: &str| {
        body(&format!(
            "    status: STAGING\n    source: {source}\n    condition: evt.type = open\n    \
             lists:\n    - name: {list}\n      items: [a]\n    exclusions:\n{}",
            exclusion("a", "", filter)
        ))
    };
    let named = "{field: proc.cmdline, contains: run mine now}";
    let (_, why) = on("windows", "MINE", named).unwrap_err();
    assert!(why.contains("list name `MINE`"), "{why}");
    let sent = on("windows", "mine", named).unwrap();
    assert!(
        sent.contains(r#""values":[["\"RUN MINE NOW\""]]"#),
        "{sent}"
    );
    let whole = on("windows", "MINE", "{field: proc.cmdline, contains: mine}").unwrap();
    assert!(whole.contains(r#""values":[["\"MINE\""]]"#), "{whole}");
    let sent = on("syscall", "MINE", named).unwrap();
    assert!(sent.contains("[mM][iI][nN][eE]"), "{sent}");
}
