//! The redaction and the view.

use super::*;
use opentide_schema::tree::{Builder, Scalar};

const SECRET: &str = "S3CRET-trigger-value";

fn env(pairs: &[(&str, &str)]) -> Env {
    Env::from_pairs(pairs.iter().copied())
}

/// Each input that leaked a credential from an earlier redactor (`TRIGGERS`).
fn triggers() -> Vec<(&'static str, String)> {
    vec![
        (
            "inline array of tables",
            format!(
                "tenants = [ {{ name = \"p\", setup = {{ client_secret = \"{SECRET}\" }} }} ]\n"
            ),
        ),
        (
            "inline array of tables over lines",
            format!(
                "tenants = [\n  {{ name = \"p\", setup = {{ client_secret = \"{SECRET}\" }} }},\n]\n"
            ),
        ),
        (
            "single-quoted header",
            format!("[[tenants]]\nname = \"p\"\n[tenants.'setup']\nregion = \"{SECRET}\"\n"),
        ),
        (
            "double-quoted key with a space",
            format!("[[tenants]]\n[tenants.setup]\n\"client id\" = \"{SECRET}\"\n"),
        ),
        (
            "single-quoted key with a space",
            format!("[[tenants]]\n[tenants.setup]\n'client id' = \"{SECRET}\"\n"),
        ),
        (
            "array item holding ]",
            format!(
                "[[tenants]]\n[tenants.setup]\nkeys = [\n  \"a]\",\n  \"{SECRET}\",\n]\nname = \"x\"\n"
            ),
        ),
        (
            "escaped quotes in a multi-line string",
            format!("[[tenants]]\n[tenants.setup]\ncert = \"\"\"\nab\\\"\"\"\n{SECRET}\n\"\"\"\n"),
        ),
        (
            "line separator in a value",
            format!("[[tenants]]\n[tenants.setup]\ntoken = \"a\u{2028}{SECRET}\"\n"),
        ),
        (
            "next line in a value",
            format!("[[tenants]]\n[tenants.setup]\ntoken = \"a\u{85}{SECRET}\"\n"),
        ),
        (
            "secret-named table",
            format!("[platform.credentials]\nvalue = \"{SECRET}\"\n"),
        ),
        ("auth table", format!("[auth]\nvalue = \"{SECRET}\"\n")),
        (
            "secret-named inline table",
            format!("api_key = {{ value = \"{SECRET}\" }}\n"),
        ),
        (
            "secret-named array of arrays",
            format!("nested = [[{{ token = \"{SECRET}\" }}]]\n"),
        ),
        (
            "password holding @",
            format!("url = \"https://user:pa@ss@{SECRET}@proxy.example/path\"\n"),
        ),
    ]
}

#[test]
fn no_trigger_shows_its_secret_raw() {
    for (name, text) in triggers() {
        let redacted = redact_toml(&text, &env(&[])).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert!(!redacted.contains(SECRET), "{name}: {redacted}");
        assert!(redacted.contains(HIDDEN), "{name}: {redacted}");
    }
}

#[test]
fn no_trigger_shows_its_secret_read() {
    for (name, text) in triggers() {
        let document = config_toml::parse(&text).unwrap();
        // The file's own tree, as the platform's merged document.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&path).unwrap();
        std::fs::write(path.join("acme.toml"), &text).unwrap();
        let mut builder = Builder::new();
        builder
            .map()
            .scalar(Scalar::Str("platforms"))
            .map()
            .scalar(Scalar::Str("acme"))
            .graft(document.node())
            .end()
            .end();
        let merged = builder.finish().unwrap();
        let view = load(Some(dir.path()), merged.node(), &[], &[], &env(&[]));
        let item = view.file("platforms/acme.toml").unwrap();
        assert!(item.raw.is_some() && item.raw_problem.is_none(), "{name}");
        assert!(!format!("{view:?}").contains(SECRET), "{name}");
        assert!(
            item.settings
                .iter()
                .any(|setting| setting.secret || setting.shown.contains(HIDDEN)),
            "{name}"
        );
    }
}

#[test]
fn redaction_covers_every_way_toml_writes_a_value() {
    let text = "[[tenants]]\nsetup.api_key = \"a1\"\nsetup.token = \"\"\"\na2\n\"\"\"\n\
                setup.keys = [\n  \"a3\",\n]\nsetup.password = 'a4'\n\
                [[tenants]]\nsetup = { api_key = \"a5\" }\nurl = \"https://user:a6@host\"\n";
    let redacted = redact_toml(text, &env(&[])).unwrap();
    for secret in ["a1", "a2", "a3", "a4", "a5", "a6"] {
        assert!(!redacted.contains(secret), "{secret}: {redacted}");
    }
    assert_eq!(redacted.matches(HIDDEN).count(), 6, "{redacted}");
}

#[test]
fn a_url_hides_its_user_up_to_the_last_at() {
    let text = format!("url = \"https://user:pa@ss@{SECRET}@proxy.example/path\"\n");
    assert_eq!(
        hide_userinfo(&format!("https://user:pa@ss@{SECRET}@proxy.example/path")),
        format!("https://{HIDDEN}@proxy.example/path")
    );
    let redacted = redact_toml(&text, &env(&[])).unwrap();
    assert!(redacted.contains(&format!("\"https://{HIDDEN}@proxy.example/path\"")));
}

#[test]
fn a_secret_table_keeps_its_switches() {
    let redacted = redact_toml(
        &format!("[auth]\nenabled = true\nvalue = \"{SECRET}\"\n"),
        &env(&[]),
    )
    .unwrap();
    assert!(redacted.contains("enabled = true") && !redacted.contains(SECRET));
}

#[test]
fn invalid_toml_has_no_raw_view() {
    let invalid = format!("[[tenants]]\n[tenants.setup]\nclient_secret: \"{SECRET}\"\n");
    let refused = redact_toml(&invalid, &env(&[])).unwrap_err();
    assert!(
        refused.0.starts_with("not valid TOML: line 3, column "),
        "{refused:?}"
    );
    assert!(!refused.0.contains(SECRET) && !refused.0.contains("client_secret"));
}

#[test]
fn a_secret_quoted_in_a_comment_withholds_the_raw_view() {
    let text = format!(
        "# the old token was {SECRET}\n[[tenants]]\n[tenants.setup]\ntoken = \"{SECRET}\"\n"
    );
    assert_eq!(
        redact_toml(&text, &env(&[])),
        Err(UnsafeRawView(UNSAFE_RAW.to_owned()))
    );
    // A variable reference is no secret: it is shown, with whether it is set.
    let redacted = redact_toml(
        "[auth]\ntoken = \"$OT_TEST_TOKEN\"\n",
        &env(&[("OT_TEST_TOKEN", SECRET)]),
    )
    .unwrap();
    assert_eq!(redacted, "[auth]\ntoken = \"${OT_TEST_TOKEN}\"  # set\n");
}

/// A redactor that misses a value: the proof withholds the raw view.
#[test]
fn a_redaction_that_cannot_be_proven_is_not_shown() {
    let document = config_toml::parse(&format!(
        "[[tenants]]\n[tenants.setup]\ntoken = \"{SECRET}\"\n"
    ))
    .unwrap();
    assert!(!proven(
        document.node(),
        &format!("[[tenants]]\n[tenants.setup]\ntoken = \"{SECRET}\"\n")
    ));
    assert!(proven(
        document.node(),
        &format!("[[tenants]]\n[tenants.setup]\ntoken = \"{HIDDEN}\"\n")
    ));
}

#[test]
fn secret_names_and_comment_descriptions() {
    for secret in [
        &["tenants", "0", "setup", "region"][..],
        &["api_key"],
        &["proxy_password"],
        &["client-key"],
        &["key"],
        &["Session"],
    ] {
        assert!(is_secret(secret), "{secret:?}");
    }
    for plain in [&["keys_seen"][..], &["monkey"], &["name"], &["0"]] {
        assert!(!is_secret(plain), "{plain:?}");
    }
    let described = comment_descriptions(Some(
        "# What a rule file is named\n[filenames]\n# The stem\nstyle = \"x\"\n# example = 1\n\n# lone\n\nother = 2\n",
    ));
    assert_eq!(described["filenames"], "What a rule file is named");
    assert_eq!(described["filenames.style"], "The stem");
    // A blank line keeps the comment above it (`if line: comments = []`).
    assert_eq!(described["filenames.other"], "lone");
    assert!(!described.values().any(|text| text.contains("example")));
}

#[test]
fn floats_show_as_yaml_writes_them() {
    for (float, shown) in [(1.5, "1.5"), (2.0, "2.0"), (f64::INFINITY, ".inf")] {
        let mut builder = Builder::new();
        builder.scalar(Scalar::Float(float));
        assert_eq!(scalar_text(builder.finish().unwrap().node()), shown);
    }
}

fn yaml(text: &str) -> NodeRef {
    opentide_schema::node::load(text)
        .unwrap()
        .root_ref()
        .unwrap()
}

/// A platform card is enabled only by the boolean `true`, as `deploy` reads
/// `enabled`: the string "false" (or "0") is not on, though it is a
/// non-empty string. Only `[platform] enabled` counts, the one place
/// `deploy` reads: a `flat` platform's `enabled: true` outside that table
/// does not deploy, so the card is off. A tenant's name is read as the string
/// it is.
#[test]
fn a_platform_is_enabled_only_by_the_boolean_true() {
    let resolved = yaml(concat!(
        "deployment:\n",
        "  statuses:\n",
        "    - {name: STAGING, strategy: RELEASE}\n",
        "platforms:\n",
        "  on:\n",
        "    platform: {enabled: true}\n",
        "    tenants: [{name: lab, strategies: [RELEASE]}, {name: ''}]\n",
        "  off: {platform: {enabled: false}}\n",
        "  text: {platform: {enabled: 'false'}}\n",
        "  zero: {enabled: '0'}\n",
        "  flat: {enabled: true}\n",
    ));
    let rule = yaml("configurations:\n  on: {status: STAGING}\n");
    let rules = [("r".to_owned(), rule.node())];
    let cards = platform_cards(resolved.node(), &rules, &env(&[]));
    let enabled: Vec<(&str, bool)> = cards
        .iter()
        .map(|card| (card.platform.as_str(), card.enabled))
        .collect();
    assert_eq!(
        enabled,
        [
            ("flat", false),
            ("off", false),
            ("on", true),
            ("text", false),
            ("zero", false)
        ]
    );
    let on = cards.iter().find(|card| card.platform == "on").unwrap();
    let tenants: Vec<(&str, &[String])> = on
        .tenants
        .iter()
        .map(|tenant| (tenant.name.as_str(), tenant.rules.as_slice()))
        .collect();
    assert_eq!(
        tenants,
        [("lab", &["r".to_owned()][..]), ("tenant 2", &[][..])]
    );
}

/// A tenant's list of the rules that reach it reads a block's status as the
/// routing does (#3149): `status: 1` is the status `deployment.toml` names
/// `"1"`, so the rule is listed; `status: true` names no status (the routing
/// reports it missing), so it is not.
#[test]
fn a_numeric_status_reaches_the_tenant_its_strategy_names() {
    let resolved = yaml(concat!(
        "deployment:\n",
        "  statuses:\n",
        "    - {name: '1', strategy: RELEASE}\n",
        "    - {name: 'true', strategy: RELEASE}\n",
        "platforms:\n",
        "  on:\n",
        "    platform: {enabled: true}\n",
        "    tenants: [{name: lab, strategies: [RELEASE]}]\n",
    ));
    let number = yaml("configurations:\n  on: {status: 1}\n");
    let quoted = yaml("configurations:\n  on: {status: '1'}\n");
    let boolean = yaml("configurations:\n  on: {status: true}\n");
    let rules = [
        ("number".to_owned(), number.node()),
        ("quoted".to_owned(), quoted.node()),
        ("boolean".to_owned(), boolean.node()),
    ];
    let cards = platform_cards(resolved.node(), &rules, &env(&[]));
    let on = cards.iter().find(|card| card.platform == "on").unwrap();
    assert_eq!(on.tenants[0].rules, ["number", "quoted"]);
}

/// Every way the raw view writes a file, pinned byte for byte: comments and
/// layout kept (a comment's URL user hidden), non-ASCII keys and values, every
/// string form, escapes, multi-line strings and arrays, inline tables (nested,
/// dotted), arrays of tables, a secret array and number hidden whole, a
/// variable reference with whether it is set (on a top-level value only).
const PINNED_INPUT: &str = concat!(
    "# Proxy: https://admin:hunter2@proxy.example/ (é)\n",
    "title = \"Détection 😀\" # trailing, see ftp://bob:pw@files.example\n",
    "\"clé\" = 'literal é'\n",
    "\"日本\" = \"\\u00e9\\t😀\"\n",
    "url = \"https://user:pa@ss@host.example/é\"\n",
    "plain_url = 'https://host.example/path'\n",
    "escaped_url = \"https://u\\u0040x:p@host.example\"\n",
    "notes = \"\"\"\n",
    "line one, https://carol:pw@wiki.example\n",
    "  line two \\\"quoted\\\" \"\"\"\n",
    "raw = '''\n",
    "C:\\path\\é\n",
    "'''\n",
    "numbers = [ 1, 2.5, # one, https://dan:pw@x.example\n",
    "  3,\n",
    "]\n",
    "when = 1979-05-27T07:32:00Z\n",
    "\n",
    "[auth]\n",
    "enabled = true   # a switch stays\n",
    "token = \"$OT_PIN_SET\"   # from the environment\n",
    "password = '${OT_PIN_UNSET}'\n",
    "api_key = \"\"\"\n",
    "multi-sec\n",
    "line-sec é\"\"\"\n",
    "keys = [\"sec-a\", 'sec-b', # inside\n",
    "  \"sec-c\"]\n",
    "port = 8443\n",
    "since = 2024-01-01\n",
    "\n",
    "[[tenants]]\n",
    "name = \"Zürich\"\n",
    "setup.client_id = \"id-é\"\n",
    "setup.region = \"$OT_PIN_SET\"\n",
    "endpoints = [ { name = \"a\", secret = \"sec-s1\" }, { name = \"b\", token = \"${OT_PIN_SET}\" } ]\n",
    "\n",
    "[[tenants]]\n",
    "name = \"Αθήνα\"\n",
    "setup = { client_secret = \"sec-s2\", nested = { key = 'sec-k' }, dotted.cookie = \"sec-cookie\", flag = false }\n",
    "[ tenants . 'options' ]   # spaced header, https://eve:pw@h.example\n",
    "\"quoted name\" = \"value # not a comment\"\n",
);

/// What the raw view shows of [`PINNED_INPUT`], with `OT_PIN_SET` set.
const PINNED_OUTPUT: &str = concat!(
    "# Proxy: https://•••• hidden@proxy.example/ (é)\n",
    "title = \"Détection 😀\" # trailing, see ftp://•••• hidden@files.example\n",
    "\"clé\" = 'literal é'\n",
    "\"日本\" = \"\\u00e9\\t😀\"\n",
    "url = \"https://•••• hidden@host.example/é\"\n",
    "plain_url = 'https://host.example/path'\n",
    "escaped_url = \"https://•••• hidden@host.example\"\n",
    "notes = \"line one, https://•••• hidden@wiki.example\\n  line two \\\"quoted\\\" \"\n",
    "raw = '''\n",
    "C:\\path\\é\n",
    "'''\n",
    "numbers = [ 1, 2.5, # one, https://•••• hidden@x.example\n",
    "  3,\n",
    "]\n",
    "when = 1979-05-27T07:32:00Z\n",
    "\n",
    "[auth]\n",
    "enabled = true   # a switch stays\n",
    "token = \"${OT_PIN_SET}\"  # set   # from the environment\n",
    "password = \"${OT_PIN_UNSET}\"  # unset\n",
    "api_key = \"•••• hidden\"\n",
    "keys = \"•••• hidden\"\n",
    "port = \"•••• hidden\"\n",
    "since = \"•••• hidden\"\n",
    "\n",
    "[[tenants]]\n",
    "name = \"Zürich\"\n",
    "setup.client_id = \"•••• hidden\"\n",
    "setup.region = \"${OT_PIN_SET}\"  # set\n",
    "endpoints = [ { name = \"a\", secret = \"•••• hidden\" }, { name = \"b\", token = \"${OT_PIN_SET}\" } ]\n",
    "\n",
    "[[tenants]]\n",
    "name = \"Αθήνα\"\n",
    "setup = { client_secret = \"•••• hidden\", nested = { key = \"•••• hidden\" }, dotted.cookie = \"•••• hidden\", flag = false }\n",
    "[ tenants . 'options' ]   # spaced header, https://•••• hidden@h.example\n",
    "\"quoted name\" = \"value # not a comment\"\n",
);

/// The raw view of every form a value takes, byte for byte (#1956: the
/// redactor's rewrite keeps it).
#[test]
fn redaction_output_is_pinned() {
    let redacted = redact_toml(PINNED_INPUT, &env(&[("OT_PIN_SET", SECRET)])).unwrap();
    assert_eq!(redacted, PINNED_OUTPUT);
    // Line endings stay as written.
    let crlf = redact_toml(
        "[proxy]\r\ntoken = \"x-sec\" # c https://a:b@h\r\nname = \"plain\"\r\n",
        &env(&[]),
    )
    .unwrap();
    assert_eq!(
        crlf,
        "[proxy]\r\ntoken = \"•••• hidden\" # c https://•••• hidden@h\r\nname = \"plain\"\r\n"
    );
}

/// #1946: comments and quoted keys among multi-byte text are cut between
/// characters; a comment's URL user is still hidden.
#[test]
fn multi_byte_text_between_values_is_kept_and_its_comment_urls_hidden() {
    assert_eq!(
        between_values("é😀 # https://usé😀r@hôte.example 😀\n\"clé # 😀\" = ").unwrap(),
        format!("é😀 # https://{HIDDEN}@hôte.example 😀\n\"clé # 😀\" = ")
    );
    assert_eq!(between_values("'é😀' = ").unwrap(), "'é😀' = ");
    assert_eq!(between_values("😀\"é").unwrap(), "😀\"é");
    let text =
        "# é😀 https://usér@hôte.example\n[[tenants]]\nname = \"é😀\" # 😀\n\"clé é\" = 'x😀'\n";
    let redacted = redact_toml(text, &env(&[])).unwrap();
    assert_eq!(
        redacted,
        format!(
            "# é😀 https://{HIDDEN}@hôte.example\n[[tenants]]\nname = \"é😀\" # 😀\n\"clé é\" = 'x😀'\n"
        )
    );
}

/// The values of a file the tab shows as TOML writes them: a number as it
/// is, a list of scalars joined, an empty one as `[]`, a key that is a list
/// as nothing.
#[test]
fn a_value_is_shown_by_its_kind() {
    let document = yaml("{n: 3, f: false, none: [], some: [1, two], nested: [[1]]}");
    let shown: Vec<String> = ["n", "f", "none", "some", "nested"]
        .iter()
        .map(|key| format_value(at(document.node(), &[key]).unwrap()))
        .collect();
    assert_eq!(shown, ["3", "false", "[]", "1, two", ""]);
    // No path runs through a scalar, or through a list by a name.
    assert!(at(document.node(), &["n", "x"]).is_none());
    assert!(at(document.node(), &["some", "x"]).is_none());
}

/// A description the schema leaves empty gives way to its definition's; a
/// definition that only repeats itself is walked nine deep and no further.
#[test]
fn schema_descriptions_skip_empty_ones_and_end_on_a_recursive_definition() {
    let definitions = serde_json::json!({
        "Named": {"type": "string", "description": "From the\n  definition"},
        "Loop": {"properties": {"again": {"$ref": "#/$defs/Loop", "description": "Again"}}},
    });
    let definitions = definitions.as_object().unwrap();
    let described = |schema: serde_json::Value| {
        let mut found = BTreeMap::new();
        walk_schema(&schema, "", 0, definitions, &mut found);
        found
    };
    for empty in [
        serde_json::json!(null),
        serde_json::json!(false),
        serde_json::json!(""),
        serde_json::json!([]),
        serde_json::json!({}),
        serde_json::json!(0),
    ] {
        let found = described(serde_json::json!({"properties": {
            "0": true,
            "a": {"$ref": "#/$defs/Named", "description": empty},
        }}));
        assert_eq!(
            found,
            BTreeMap::from([("a".to_owned(), "From the definition".to_owned())]),
            "{empty}"
        );
    }
    for set in [
        serde_json::json!(true),
        serde_json::json!(1),
        serde_json::json!(["x"]),
        serde_json::json!({"x": 1}),
    ] {
        assert!(!is_falsy(&set), "{set}");
    }
    let found = described(serde_json::json!({"$ref": "#/$defs/Loop"}));
    let deepest = found.keys().map(String::len).max().unwrap();
    assert_eq!(found.len(), 9);
    assert_eq!(deepest, ["again"; 9].join(".").len());
}

#[test]
fn a_rewritten_string_escapes_its_control_characters() {
    let redacted = redact_toml(
        "url = \"https://u:p@h/\\b\\t\\n\\f\\r\\u0001\"\n",
        &env(&[]),
    )
    .unwrap();
    assert_eq!(
        redacted,
        format!("url = \"https://{HIDDEN}@h/\\b\\t\\n\\f\\r\\u0001\"\n")
    );
}

#[test]
fn a_quoted_key_ends_at_its_closing_quote_or_the_line() {
    for (text, length) in [
        (r#""a\"b" = 1"#, 6),
        (r"'a\' = 1", 4),
        ("\"ab\ncd\"", 3),
        ("\"ab", 3),
    ] {
        assert_eq!(quoted_key_end(text), length, "{text}");
    }
    // A key with an escaped quote and a `#` is one token: its URL user is
    // hidden, and what follows is not read as a comment.
    assert_eq!(
        between_values("\"a\\\"# https://u:pw@h\" = ").unwrap(),
        format!("\"a\\\"# https://{HIDDEN}@h\" = ")
    );
}

#[test]
fn a_raw_view_that_is_not_the_file_s_redaction_is_not_proven() {
    let document = config_toml::parse("name = \"a\"\n[auth]\ntoken = \"x-sec\"\n").unwrap();
    let hidden = format!("[auth]\ntoken = \"{HIDDEN}\"\n");
    for (redacted, expected) in [
        (format!("name = \"a\"\n{hidden}"), true),
        ("name = \n".to_owned(), false),
        ("[auth]\ntoken = 1\n".to_owned(), false),
        ("[auth]\ntoken = \"other\"\n".to_owned(), false),
        (format!("extra = 1\n{hidden}"), false),
        (format!("name = \"b\"\n{hidden}"), false),
    ] {
        assert_eq!(proven(document.node(), &redacted), expected, "{redacted}");
    }
}

/// A file past the text bound has no raw view and sets nothing; the message
/// says why. The sparse file allocates nothing: its length is read before a
/// byte is (#2713).
#[test]
fn a_file_that_cannot_be_read_says_why_it_has_no_raw_view() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::File::create(dir.path().join("lint.toml"))
        .and_then(|file| file.set_len(u64::from(u32::MAX)))
        .unwrap();
    let merged = yaml("{metadata: {required: [author]}}");
    let item = file(
        "lint.toml",
        Some(merged.node()),
        Some(dir.path()),
        Vec::new(),
        &env(&[]),
    );
    assert_eq!(item.raw, None);
    let problem = item.raw_problem.unwrap();
    assert!(
        problem.starts_with("the file could not be read: the text is too large"),
        "{problem}"
    );
    assert!(item.settings.iter().all(|setting| !setting.set_here));
}

/// A setting whose path runs through a value the workspace's file sets
/// whole is not set there.
#[test]
fn a_setting_under_a_value_the_file_sets_whole_is_not_set_here() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("lint.toml"), "metadata = 1\n").unwrap();
    let merged = yaml("{metadata: {required: [author]}}");
    let item = file(
        "lint.toml",
        Some(merged.node()),
        Some(dir.path()),
        Vec::new(),
        &env(&[]),
    );
    let settings: Vec<(&str, bool)> = item
        .settings
        .iter()
        .map(|setting| (setting.path.as_str(), setting.set_here))
        .collect();
    assert_eq!(settings, [("metadata.required", false)]);
}

/// The tenants a card lists and the rules that reach them: a strategy
/// written alone, a block switched off, one that names its tenants, and a
/// platform file that is no table.
#[test]
fn a_block_reaches_the_tenants_it_names_or_those_that_take_its_strategy() {
    let resolved = yaml(concat!(
        "deployment:\n",
        "  statuses:\n",
        "    - {name: STAGING, strategy: RELEASE}\n",
        "platforms:\n",
        "  broken: 3\n",
        "  on:\n",
        "    platform: {enabled: true}\n",
        "    tenants:\n",
        "      - {name: one, strategies: release}\n",
        "      - {name: none, strategies: 3}\n",
        "      - {name: hand, manual: true}\n",
    ));
    let plain = yaml("configurations:\n  on: {status: STAGING}\n");
    let off = yaml("configurations:\n  on: {status: STAGING, enabled: false}\n");
    let named = yaml("configurations:\n  on: {status: STAGING, tenants: [hand]}\n");
    let nested = yaml("configurations:\n  on: {status: STAGING, tenants: [[hand]]}\n");
    let rules = [
        ("plain".to_owned(), plain.node()),
        ("off".to_owned(), off.node()),
        ("named".to_owned(), named.node()),
        ("nested".to_owned(), nested.node()),
    ];
    let cards = platform_cards(resolved.node(), &rules, &env(&[]));
    let [card] = cards.as_slice() else {
        panic!("{cards:?}")
    };
    assert_eq!(card.platform, "on");
    let tenants: Vec<(&str, Vec<&str>, Vec<&str>)> = card
        .tenants
        .iter()
        .map(|tenant| {
            (
                tenant.name.as_str(),
                tenant.strategies.iter().map(String::as_str).collect(),
                tenant.rules.iter().map(String::as_str).collect(),
            )
        })
        .collect();
    assert_eq!(
        tenants,
        [
            ("one", vec!["RELEASE"], vec!["plain"]),
            ("none", vec![], vec![]),
            ("hand", vec![], vec!["named"]),
        ]
    );
    // With no platforms, and no statuses, there is no card and no strategy.
    assert!(platform_cards(yaml("{deployment: {}}").node(), &rules, &env(&[])).is_empty());
    assert!(status_strategies(None).is_empty());
}
