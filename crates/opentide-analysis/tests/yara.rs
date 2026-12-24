//! YARA in Tide objects: `yara.signature` under the HarfangLab and
//! Bitdefender profiles, HarfangLab's decomposed form checked as the rule
//! deploy assembles, the block's constraint codes, and the spec's fixtures
//! (`testdata/conformance/specifications-yara/`).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::cast_possible_truncation,
    reason = "a char is one or two UTF-16 units"
)]

use opentide_analysis::tide::{AnalyzeInput, analyze, block_diagnostics};
use opentide_core::Diagnostic;
use std::path::PathBuf;

const HEAD: &str = "name: Cmd String\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n";

/// What `opentide lint` reports of the object: the queries' analysis and
/// the blocks' own findings ([`block_diagnostics`]).
fn analyse(source: &str) -> Vec<Diagnostic> {
    let mut out = analyze(AnalyzeInput {
        path: "objects/rules/cmd-string.yaml",
        source,
        elastic_tenants: &[],
    })
    .diagnostics;
    out.extend(block_diagnostics(source, &[]));
    // No decoder or assembly needed a repair (a map of the wrong length, a
    // position out of order): zero in this process, whatever runs alongside.
    assert_eq!(opentide_analysis::tide::repairs(), 0, "a repair: {source}");
    out
}

/// The YARA and YARA-profile findings: `(code, field path, source text at
/// the range)`.
fn yara(source: &str) -> Vec<(String, String, String)> {
    let mut out: Vec<_> = analyse(source)
        .into_iter()
        .filter(|d| {
            d.code.starts_with("yara_")
                || d.code.starts_with("harfanglab_")
                || d.code.starts_with("bitdefender_yara")
        })
        .map(|d| {
            let line = source
                .lines()
                .nth(d.range.start.line as usize)
                .unwrap_or("");
            // LSP columns count UTF-16 units.
            let byte = |units: u32| {
                let mut n = 0;
                for (i, c) in line.char_indices() {
                    if n >= units {
                        return i;
                    }
                    n += c.len_utf16() as u32;
                }
                line.len()
            };
            let start = byte(d.range.start.character);
            let end = if d.range.end.line == d.range.start.line {
                byte(d.range.end.character)
            } else {
                line.len()
            };
            let at = line.get(start..end.max(start)).unwrap_or("").to_string();
            (d.code, d.field_path.unwrap_or_default().join("."), at)
        })
        .collect();
    out.sort();
    out
}

fn row(code: &str, path: &str, at: &str) -> (String, String, String) {
    (code.into(), path.into(), at.into())
}

fn decomposed(strings: &str, condition: &str, imports: &str) -> String {
    format!(
        "{HEAD}configurations:\n  harfanglab:\n    enabled: true\n    schema: platform::harfanglab::1.0\n    status: STAGING\n    yara:\n      meta:\n        context:\n          - file\n        os: Windows\n{imports}      strings: |\n{strings}      condition: |\n{condition}"
    )
}

/// #165: each finding lands in the field that wrote it. `condition: $b`
/// with only `$a` is the undefined `$b` alone: libyara stops there, so `$a`
/// is not also unreferenced. `condition: true` leaves `$a` unreferenced, in
/// `strings`.
#[test]
fn decomposed_strings_and_condition_report_in_their_own_fields() {
    let source = decomposed("        $a = \"cmd.exe\" ascii\n", "        $b\n", "");
    assert_eq!(
        yara(&source),
        [row(
            "yara_undefined_string",
            "configurations.harfanglab.yara.condition",
            "$b"
        )]
    );
    let source = decomposed("        $a = \"cmd.exe\" ascii\n", "        true\n", "");
    assert_eq!(
        yara(&source),
        [row(
            "yara_unreferenced_string",
            "configurations.harfanglab.yara.strings",
            "$a"
        )]
    );
}

/// #165: a module used without its import.
#[test]
fn decomposed_module_needs_an_import() {
    let source = decomposed(
        "        $a = \"cmd.exe\" ascii\n",
        "        $a and pe.imphash() == \"x\"\n",
        "",
    );
    assert_eq!(
        yara(&source),
        [row(
            "yara_module_not_imported",
            "configurations.harfanglab.yara.condition",
            "pe"
        )]
    );
    let imported = decomposed(
        "        $a = \"cmd.exe\" ascii\n",
        "        $a and pe.imphash() == \"x\"\n",
        "      imports:\n        - pe\n",
    );
    assert_eq!(yara(&imported), []);
}

/// #165: a flow sequence reads as deploy's YAML loader reads it: a comment
/// after `[` or a comma is no item, a plain item's lines fold, and an empty
/// item stays one. Each lands on its own item.
#[test]
fn decomposed_flow_imports_read_as_deploy_reads_them() {
    let source = decomposed(
        "        $a = \"cmd.exe\" ascii\n",
        "        $a\n",
        "      imports: [ # lead\n          pe, # a comment\n          foo\n          bar, '']\n",
    );
    // The flow items as a YAML loader gives them to deploy: a comment is no
    // item, `foo` and `bar` on two lines fold into one, `''` is empty.
    let assembled = opentide_analysis::tide::extract_injections(&source)
        .into_iter()
        .find(|q| !q.parts.is_empty())
        .expect("the decomposed rule");
    assert!(
        assembled
            .inner
            .starts_with("import \"pe\"\nimport \"foo bar\"\nimport \"\"\n"),
        "{}",
        assembled.inner
    );
    // The unknown modules are the model's `harfanglab_yara_import`, on the
    // block; the engine's `yara_unknown_module` gives way to it.
    assert_eq!(yara(&source), []);
    let block = opentide_core::node::load(&source).unwrap();
    let block = block
        .root_node()
        .and_then(|root| root.get("configurations"))
        .and_then(|c| c.get("harfanglab"))
        .unwrap();
    assert!(
        opentide_schema::objects::platform::harfanglab::yara::block_codes(block)
            .contains("harfanglab_yara_import")
    );
}

/// #165: the contexts deploy writes are the ones checked. A plain item over
/// two lines folds into one (`file memory`), and an empty item is kept
/// (`file.pe,`): neither is a context HarfangLab knows.
#[test]
fn decomposed_contexts_are_checked_as_deploy_writes_them() {
    let ctx = "        context:\n          - file\n          - memory\n";
    for new in [
        "        context: [file\n          memory]\n",
        "        context: [file, '']\n",
    ] {
        let source = DEPLOYED_RULE.replace(ctx, new);
        let found = yara(&source);
        assert!(
            found
                .iter()
                .any(|(code, path, _)| code == "harfanglab_yara_context"
                    && path.starts_with("configurations.harfanglab.yara.meta.context")),
            "{new:?}: {found:?}"
        );
    }
    let fine = DEPLOYED_RULE.replace(ctx, "        context: [file, # \"pe\"\n          memory]\n");
    assert_eq!(yara(&fine), []);
}

/// #4211: the contexts HarfangLab 6.3.25 documents (`process`, `thread`) and
/// `file.pdf` are clean in the decomposed form too.
#[test]
fn decomposed_contexts_take_harfanglab_s_documented_ones() {
    let ctx = "        context:\n          - file\n          - memory\n";
    for new in [
        "        context: [process, thread]\n",
        "        context: [file.pdf]\n",
    ] {
        let source = DEPLOYED_RULE.replace(ctx, new);
        assert_ne!(source, DEPLOYED_RULE);
        assert_eq!(yara(&source), [], "{new:?}");
    }
}

#[test]
fn decomposed_imports_and_headers_and_rule_names() {
    use opentide_schema::objects::platform::harfanglab::yara::{block_codes, rule_name_problem};
    let codes = |source: &str| {
        let document = opentide_core::node::load(source).unwrap();
        let block = document
            .root_node()
            .and_then(|root| root.get("configurations"))
            .and_then(|c| c.get("harfanglab"))
            .unwrap();
        block_codes(block)
    };
    let source = decomposed(
        "        $a = \"cmd.exe\" ascii\n",
        "        $a\n",
        "      imports:\n        - pe\n        - foo\n        - lnk\n",
    );
    // `foo` is the model's `harfanglab_yara_import`; the engine's
    // `yara_unknown_module` gives way to it, and its advisory on `lnk`
    // stays.
    assert_eq!(
        yara(&source),
        [row(
            "yara_module_unconfirmed",
            "configurations.harfanglab.yara.imports.2",
            "lnk"
        )]
    );
    assert!(codes(&source).contains("harfanglab_yara_import"));
    // A body that writes a header deploy writes: the model's code, and no
    // rule assembled for the engine.
    let header = decomposed(
        "        $a = \"cmd.exe\" ascii\n",
        "        condition:\n          $a\n",
        "",
    );
    assert_eq!(yara(&header), []);
    assert!(codes(&header).contains("harfanglab_yara_section_header"));
    // A rule name libyara refuses is the rule model's; the engine checks the
    // bodies under the name deploy writes.
    for name in ["Condition", "Détection"] {
        let source = decomposed("        $a = \"cmd.exe\" ascii\n", "        $a\n", "")
            .replace("name: Cmd String", &format!("name: {name}"));
        assert_eq!(yara(&source), [], "{name}");
        assert!(rule_name_problem(name, "0a1b2c3d").is_some(), "{name}");
    }
}

/// #165: the same bodies in a raw `.yar` file and in the decomposed block
/// give the same codes.
#[test]
fn raw_and_decomposed_agree() {
    for (strings, condition) in [
        ("$a = \"cmd.exe\" ascii", "$b"),
        ("$a = \"cmd.exe\" xor nocase", "$a"),
        ("$h = { 4D 5A [4-2] 90 }", "$h"),
        ("$a = \"x\"", "$a and filesize contains \"a\""),
        ("$a = \"cmd.exe\"\n$a = \"b.exe\"", "$a"),
    ] {
        let raw = format!(
            "import \"pe\"\nrule cmd_string {{\n  meta:\n    context = \"file.pe\"\n  strings:\n    {}\n  condition:\n    {condition}\n}}\n",
            strings.replace('\n', "\n    ")
        );
        let mut raw_codes: Vec<String> = opentide_yara::analyze_with(
            &raw,
            &opentide_yara::Context::for_profile(opentide_yara::Dialect::Harfanglab),
        )
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect();
        raw_codes.sort();
        let block = decomposed(
            &format!("        {}\n", strings.replace('\n', "\n        ")),
            &format!("        {condition}\n"),
            "      imports:\n        - pe\n",
        );
        let block_codes: Vec<String> = yara(&block).into_iter().map(|(c, _, _)| c).collect();
        assert_eq!(raw_codes, block_codes, "{strings} / {condition}");
        assert!(!raw_codes.is_empty(), "{strings} / {condition}");
    }
}

#[test]
fn signature_under_each_profile() {
    let sig = |platform: &str, text: &str| {
        format!(
            "{HEAD}configurations:\n  {platform}:\n    enabled: true\n    schema: platform::{platform}::1.0\n    status: STAGING\n    yara:\n      signature: |\n{}",
            text.lines()
                .map(|l| format!("        {l}\n"))
                .collect::<Vec<_>>()
                .concat()
        )
    };
    let text = "rule a {\n  strings:\n    $a = \"é-mutex\"\n  condition:\n    $a and $b\n}";
    assert_eq!(
        yara(&sig("harfanglab", text)),
        [
            row(
                "yara_meta_missing",
                "configurations.harfanglab.yara.signature",
                "a"
            ),
            row(
                "yara_undefined_string",
                "configurations.harfanglab.yara.signature",
                "$b"
            ),
        ]
    );
    assert_eq!(
        yara(&sig("bitdefender", text)),
        [
            row(
                "bitdefender_yara_ascii",
                "configurations.bitdefender.yara.signature",
                "é"
            ),
            row(
                "yara_undefined_string",
                "configurations.bitdefender.yara.signature",
                "$b"
            ),
        ]
    );
    // #4600: a HarfangLab 6.3.25 tenant refuses YARA-X's `with`, so a HarfangLab signature that
    // uses it is the error `yara_x_only_syntax`, as the profile's `yara_x_syntax: refused` has it.
    let with =
        "rule a {\n  meta:\n    context = \"file\"\n  condition:\n    with n = 1 : (n == 1)\n}";
    let found = analyse(&sig("harfanglab", with));
    let x_only: Vec<_> = found
        .iter()
        .filter(|d| d.code == "yara_x_only_syntax")
        .collect();
    assert_eq!(x_only.len(), 1, "{found:?}");
    assert_eq!(x_only[0].severity, opentide_core::Severity::Error);
    assert!(
        x_only[0].message.contains("`with`"),
        "{}",
        x_only[0].message
    );
    // A blank signature holds no rule to analyse: `yara_empty_signature` is
    // the block's, which the HarfangLab and Bitdefender rows that model
    // `signature` bring.
    let blank =
        format!("{HEAD}configurations:\n  bitdefender:\n    yara:\n      signature: \"\"\n");
    assert_eq!(yara(&blank), []);
}

fn fixture(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-yara")
        .join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

#[test]
fn spec_fixtures() {
    for valid in [
        "harfanglab-yara-signature.yaml",
        "harfanglab-yara.yaml",
        "rule-bitdefender-yara-1.0.yaml",
    ] {
        assert_eq!(yara(&fixture(valid)), [], "{valid}");
    }
    // `yara_signature_alias`, `harfanglab_yara_form` and
    // `harfanglab_rule_kind` (rule-yara-signature-alias.yaml,
    // rule-harfanglab-yara-both-forms.yaml,
    // rule-harfanglab-sigma-and-yara.yaml) are the block's, which the
    // HarfangLab and Bitdefender rows that model `signature` bring.
    let file = "rule-harfanglab-yara-include.yaml";
    let codes: Vec<String> = yara(&fixture(file))
        .into_iter()
        .map(|(c, _, _)| c)
        .collect();
    assert_eq!(codes, ["yara_include"], "{file}");
}

/// Hover and tokens stay on the text the author wrote: the generated rule
/// header and meta get no token.
#[test]
fn decomposed_tokens_stay_in_the_bodies() {
    let source = decomposed("        $a = \"cmd.exe\" ascii\n", "        $a\n", "");
    let result = analyze(AnalyzeInput {
        path: "objects/rules/cmd-string.yaml",
        source: &source,
        elastic_tenants: &[],
    });
    let strings_at = source.find("$a = ").unwrap();
    let condition_at = source.rfind("$a").unwrap();
    let token_at = |offset: usize| {
        result
            .tokens
            .iter()
            .find(|t| t.span.start == offset)
            .map(|t| t.capture.clone())
    };
    assert_eq!(token_at(strings_at).as_deref(), Some("variable"));
    assert_eq!(token_at(condition_at).as_deref(), Some("variable"));
    // Nothing coloured as YARA outside the two bodies' lines.
    let yara_key = source.find("    yara:").unwrap();
    let strings_key = source.find("strings: |").unwrap();
    assert!(
        !result
            .tokens
            .iter()
            .any(|t| t.span.start > yara_key && t.span.start < strings_key && t.capture == "type"),
        "{:?}",
        result.tokens
    );
}

/// The review of #165: the decomposed form is assembled exactly as
/// `compile_yara_deployment` (opentide 0.24)
/// writes it. The expected text is that function's output for this rule.
const DEPLOYED_RULE: &str = "name: Cmd String\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000018\n  schema: rule::1.0\n  version: 1\n  created: \"2026-01-01\"\n  modified: \"2026-01-02\"\n  tlp: clear\n  author: Jane \"J\" Doe\ndescription: |\n  Finds \"cmd.exe\".\nreferences:\n  public:\n    1: https://example.com/a\n    2: https://example.com/b\nstatus: STAGING\nseverity: High\nresponse:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    enabled: true\n    schema: platform::harfanglab::1.0\n    status: STAGING\n    action: \"Alert & Block\"\n    confidence: Strong\n    tags:\n      - attack.t1059\n      - cmd\n    yara:\n      meta:\n        context:\n          - file\n          - memory\n        os: Windows\n        arch:\n          - x86\n          - x64\n        classification: trojan\n      imports:\n        - pe\n      strings: |\n        $a = \"cmd.exe\" ascii\n      condition: |\n        $a and pe.is_dll()\n";

#[test]
fn decomposed_assembly_is_what_deploy_writes() {
    let injected = opentide_analysis::tide::extract_injections(DEPLOYED_RULE)
        .into_iter()
        .find(|q| q.language == opentide_core::LanguageId::Yara)
        .expect("a YARA injection");
    assert_eq!(
        &*injected.inner,
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"attack.t1059;cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}"
    );
    assert_eq!(yara(DEPLOYED_RULE), []);
}

/// #4600, harfanglab-1.0 1.33: a comma-joined `os` names the systems it joins, as HarfangLab
/// reads it, so the editor assembles what deploy writes: `file` as each system's file context,
/// the same as the list.
#[test]
fn a_comma_joined_os_is_assembled_as_the_list_of_its_systems() {
    let assembled = |os: &str| {
        let source = DEPLOYED_RULE.replace("        os: Windows\n", &format!("        os: {os}\n"));
        opentide_analysis::tide::extract_injections(&source)
            .into_iter()
            .find(|q| q.language == opentide_core::LanguageId::Yara)
            .expect("a YARA injection")
            .inner
    };
    let list = assembled("[Windows, Linux]");
    for os in ["'Windows,Linux'", "Windows,Linux", "['Windows,Linux']"] {
        assert_eq!(assembled(os), list, "{os}");
    }
    assert!(
        list.contains(
            "        context = \"file.pe,file.elf,memory\"\n        os = \"Windows,Linux\"\n"
        ),
        "{list}"
    );
}

/// #4222: several systems, a numeric score and no `strings` are assembled as deploy writes
/// them: `os` joined with commas, `file` as each system's file context, the number as it is,
/// and no `strings:` section.
#[test]
fn decomposed_structured_meta_is_what_deploy_writes() {
    let source = DEPLOYED_RULE
        .replace(
            "        os: Windows\n",
            "        os: [Windows, Linux]\n        score: 85\n",
        )
        .replace("      strings: |\n        $a = \"cmd.exe\" ascii\n", "")
        .replace("        $a and pe.is_dll()\n", "        pe.is_dll()\n");
    let injected = opentide_analysis::tide::extract_injections(&source)
        .into_iter()
        .find(|q| q.language == opentide_core::LanguageId::Yara)
        .expect("a YARA injection");
    assert!(
        injected.inner.contains(
            "        context = \"file.pe,file.elf,memory\"\n        os = \"Windows,Linux\"\n"
        ),
        "{}",
        injected.inner
    );
    assert!(
        injected.inner.contains("        score = 85\n"),
        "{}",
        injected.inner
    );
    assert!(
        injected
            .inner
            .ends_with("        confidence = \"strong\"\n    condition:\n        pe.is_dll()\n}"),
        "{}",
        injected.inner
    );
    assert_eq!(yara(&source), []);
    // A word keeps the table: `Critical` is 90 over the severity's 70.
    let word = DEPLOYED_RULE.replace(
        "        os: Windows\n",
        "        os: Windows\n        score: Critical\n",
    );
    let injected = opentide_analysis::tide::extract_injections(&word)
        .into_iter()
        .find(|q| q.language == opentide_core::LanguageId::Yara)
        .expect("a YARA injection");
    assert!(
        injected.inner.contains("        score = 90\n"),
        "{}",
        injected.inner
    );
}

/// #4222 review: a null `strings` is no section, as deploy writes it, and an aliased one is
/// the loader's text: neither is a YARA error.
#[test]
fn decomposed_null_or_aliased_strings_are_what_deploy_writes() {
    let without = DEPLOYED_RULE.replace("        $a and pe.is_dll()\n", "        pe.is_dll()\n");
    for null in ["null", "~", ""] {
        let source = without.replace(
            "      strings: |\n        $a = \"cmd.exe\" ascii\n",
            &format!("      strings: {null}\n"),
        );
        assert_ne!(source, without);
        let injected = opentide_analysis::tide::extract_injections(&source)
            .into_iter()
            .find(|q| q.language == opentide_core::LanguageId::Yara)
            .expect("a YARA injection");
        assert!(
            !injected.inner.contains("strings:"),
            "{null:?}: {}",
            injected.inner
        );
        assert_eq!(yara(&source), [], "{null:?}");
    }
    let aliased = DEPLOYED_RULE
        .replace(
            "description: |\n  Finds \"cmd.exe\".\n",
            "description: |\n  Finds \"cmd.exe\".\nx-strings: &s '$a = \"cmd.exe\" ascii'\n",
        )
        .replace(
            "      strings: |\n        $a = \"cmd.exe\" ascii\n",
            "      strings: *s\n",
        );
    let injected = opentide_analysis::tide::extract_injections(&aliased)
        .into_iter()
        .find(|q| q.language == opentide_core::LanguageId::Yara)
        .expect("a YARA injection");
    assert!(
        injected
            .inner
            .contains("    strings:\n        $a = \"cmd.exe\" ascii\n"),
        "{}",
        injected.inner
    );
    assert!(
        !yara(&aliased)
            .iter()
            .any(|(code, _, _)| code == "yara_undefined_string"),
        "{:?}",
        yara(&aliased)
    );
}

/// A rule cut short in generated text is still an error, in its field:
/// libyara refuses each of these.
#[test]
fn decomposed_errors_in_generated_text_are_kept() {
    for (strings, condition, field) in [
        ("        $a = \"x\"\n", "        $a and\n", "condition"),
        (
            "        $a = \"x\"\n        $b = \"y\"\n",
            "        ($a and $b\n",
            "condition",
        ),
        ("        $b = { 01 02\n", "        $b\n", "strings"),
    ] {
        let found = yara(&decomposed(strings, condition, ""));
        assert!(
            found.iter().any(|(code, path, _)| code.starts_with("yara_")
                && path == &format!("configurations.harfanglab.yara.{field}")),
            "{condition:?}: {found:?}"
        );
    }
    // An empty condition: the error points at the `condition` key.
    let source = format!(
        "{HEAD}configurations:\n  harfanglab:\n    yara:\n      meta:\n        context:\n          - file\n        os: Windows\n      strings: |\n        $a = \"x\"\n      condition: \"\"\n"
    );
    let found = yara(&source);
    assert!(
        found
            .iter()
            .any(|(code, path, _)| code == "yara_parse_error"
                && path == "configurations.harfanglab.yara.condition"),
        "{found:?}"
    );
}

/// A `"` in a tag is no error, since deploy escapes it (#4721). What a `meta`
/// value says is still checked, on the item that says it.
#[test]
fn decomposed_meta_is_checked_where_it_is_written() {
    let source = DEPLOYED_RULE.replace("      - cmd\n", "      - cm\"d\n");
    assert_eq!(yara(&source), []);
    // A context HarfangLab does not know, on that context.
    let source = DEPLOYED_RULE.replace("          - memory\n", "          - disk\n");
    assert_eq!(
        yara(&source),
        [row(
            "harfanglab_yara_context",
            "configurations.harfanglab.yara.meta.context.1",
            "disk"
        )]
    );
}

/// `rule` in a comment is not a section header.
#[test]
fn decomposed_comments_are_not_headers() {
    let source = decomposed(
        "        $a = \"cmd.exe\"\n",
        "        /* rule of thumb:\n           any string */\n        $a\n",
        "",
    );
    assert_eq!(yara(&source), []);
}

/// A derived rule name past 128 characters, and one named like an imported
/// module (libyara accepts it, YARA-X refuses it).
#[test]
fn decomposed_rule_names_libyara_and_yara_x_refuse() {
    let long = "a".repeat(129);
    let source = decomposed("        $a = \"cmd.exe\"\n", "        $a\n", "").replacen(
        "name: Cmd String",
        &format!("name: {long}"),
        1,
    );
    // `harfanglab_yara_rule_name` is the rule model's (`opentide validate`);
    // the engine checks the rule under the name deploy writes, and has no length limit.
    assert!(
        opentide_schema::objects::platform::harfanglab::yara::rule_name_problem(&long, "0a1b2c3d")
            .is_some()
    );
    assert!(
        !yara(&source)
            .iter()
            .any(|(code, _, _)| code.starts_with("harfanglab_"))
    );
    let source = decomposed(
        "        $a = \"cmd.exe\"\n",
        "        $a\n",
        "      imports:\n        - pe\n",
    )
    .replacen("name: Cmd String", "name: PE", 1);
    assert_eq!(
        yara(&source),
        [row("yara_rule_identifier_conflict", "name", "P")]
    );
}

/// `(name, text replaced in DEPLOYED_RULE, replacement, compile_yara_deployment's
/// output)`: YAML items and block scalars as a loader decodes them, rendered by
/// the deployer itself (opentide 0.24).
const DEPLOY_VARIANTS: &[(&str, &str, &str, &str)] = &[
    (
        "tags_escaped_quote",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [\"a\\\"b\", cmd]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a\\\"b;cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_backslash",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [\"c\\\\d\"]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"c\\\\d\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_comma_in_quotes",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: ['a,\"b']\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a,\\\"b\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_doubled_quote",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: ['it''s']\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"it's\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_quoted_comma",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: ['a,b', c]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a,b;c\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_hash_in_quotes",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags:\n      - \"x #y\"\n      - cmd # a comment\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"x #y;cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "description_keep",
        "description: |\n  Finds \"cmd.exe\".\n",
        "description: |+\n  Finds \"cmd.exe\".\n\n\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\\n\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"attack.t1059;cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "description_comment_dash",
        "description: |\n  Finds \"cmd.exe\".\n",
        "description: | # a-b note\n  Finds \"cmd.exe\".\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"attack.t1059;cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_comment_after_bracket",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [ # lead\n      a, # mid\n      b]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a;b\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_tab_comment",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [a\t# c\n      , b]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a;b\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_block_tab_comment",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags:\n      - a\t# c\n      - b\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a;b\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_multiline_plain",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [a\n      b, c]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a b;c\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_empty_flow",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: ['', a]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \";a\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_empty_block",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags:\n      - \"\"\n      - cmd\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \";cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_block_scalar",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags:\n      - |\n        ab\n      - cmd\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"ab\\n;cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "context_multiline",
        "        context:\n          - file\n          - memory\n",
        "        context: [file\n          memory]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"attack.t1059;cmd\"\n        context = \"file memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "context_empty",
        "        context:\n          - file\n          - memory\n",
        "        context: [file, '']\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"attack.t1059;cmd\"\n        context = \"file.pe,\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_comment_after_comma_quoted",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [a, # see \"x\"\n      b]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a;b\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_comment_after_quoted_item",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [\"a\", # c\n      \"b\"]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a;b\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "tags_tab_comment_before_close",
        "    tags:\n      - attack.t1059\n      - cmd\n",
        "    tags: [a\t# \"q\"\n      ]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"a\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
    (
        "context_comment_after_comma",
        "        context:\n          - file\n          - memory\n",
        "        context: [file, # \"pe\"\n          memory]\n",
        "import \"pe\"\n\nrule cmd_string {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"Cmd String\"\n        description = \"Finds \\\"cmd.exe\\\".\\n\"\n        author = \"Jane \\\"J\\\" Doe\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.com/a\\nhttps://example.com/b\"\n        tags = \"attack.t1059;cmd\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"strong\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a and pe.is_dll()\n}",
    ),
];

#[test]
fn decomposed_assembly_decodes_yaml_as_deploy_does() {
    for (name, old, new, expected) in DEPLOY_VARIANTS {
        assert!(DEPLOYED_RULE.contains(old), "{name}");
        let source = DEPLOYED_RULE.replace(old, new);
        let injected = opentide_analysis::tide::extract_injections(&source)
            .into_iter()
            .find(|q| q.language == opentide_core::LanguageId::Yara)
            .expect("a YARA injection");
        assert_eq!(&*injected.inner, *expected, "{name}");
    }
    // `"a\"b"` is escaped as deploy escapes it (#4721), so the rule parses.
    let source = DEPLOYED_RULE.replace(DEPLOY_VARIANTS[0].1, DEPLOY_VARIANTS[0].2);
    let found = yara(&source);
    assert!(
        !found.iter().any(|(code, _, _)| code == "yara_parse_error"),
        "{found:?}"
    );
}

/// The spec's HarfangLab fixture (`specifications/fixtures/platforms`).
const SPEC_FIXTURE: &str =
    include_str!("../../testdata/conformance/specifications-yara/harfanglab-yara.yaml");

/// `(name, old, new, what deploy writes)`: a `"` in each value the assembled
/// rule copies into its `meta` from the bytes the author wrote.
const QUOTE_VARIANTS: &[(&str, &str, &str, &str)] = &[
    (
        "references_quote",
        "status: STAGING\nseverity",
        "references:\n  public:\n    1: 'https://x.test/a\"b'\nstatus: STAGING\nseverity",
        "import \"pe\"\n\nrule harfanglab_yara_platform_block {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"HarfangLab YARA platform block\"\n        description = \"HarfangLab YARA scan rule.\\n\"\n        author = \"\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://x.test/a\\\"b\"\n        context = \"file.pe\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"moderate\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a\n}",
    ),
    (
        "tags_quote",
        "    action: \"Alert & Block\"\n",
        "    action: \"Alert & Block\"\n    tags: ['a\"b']\n",
        "import \"pe\"\n\nrule harfanglab_yara_platform_block {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"HarfangLab YARA platform block\"\n        description = \"HarfangLab YARA scan rule.\\n\"\n        author = \"\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        tags = \"a\\\"b\"\n        context = \"file.pe\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"moderate\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a\n}",
    ),
    (
        "arch_quote",
        "        arch:\n          - x86\n          - x64\n",
        "        arch: ['x\"64']\n",
        "import \"pe\"\n\nrule harfanglab_yara_platform_block {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"HarfangLab YARA platform block\"\n        description = \"HarfangLab YARA scan rule.\\n\"\n        author = \"\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        context = \"file.pe\"\n        os = \"Windows\"\n        arch = \"x\\\"64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"moderate\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a\n}",
    ),
    (
        "context_quote",
        "        context:\n          - file\n",
        "        context: ['fi\"le']\n",
        "import \"pe\"\n\nrule harfanglab_yara_platform_block {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"HarfangLab YARA platform block\"\n        description = \"HarfangLab YARA scan rule.\\n\"\n        author = \"\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        context = \"fi\\\"le\"\n        os = \"Windows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"moderate\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a\n}",
    ),
    (
        "os_quote",
        "        os: Windows\n",
        "        os: 'Win\"dows'\n",
        "import \"pe\"\n\nrule harfanglab_yara_platform_block {\n    meta:\n        id = \"00000000-0000-4000-8003-000000000018\"\n        title = \"HarfangLab YARA platform block\"\n        description = \"HarfangLab YARA scan rule.\\n\"\n        author = \"\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        context = \"file\"\n        os = \"Win\\\"dows\"\n        arch = \"x86,x64\"\n        classification = \"trojan\"\n        score = 70\n        confidence = \"moderate\"\n    strings:\n        $a = \"cmd.exe\" ascii\n    condition:\n        $a\n}",
    ),
];

/// #4721: a `"` in a meta value (`references`, `tags`, `arch`, `context`,
/// `os`) is escaped as deploy escapes it, so the rule parses.
#[test]
fn a_quote_in_a_meta_value_is_escaped() {
    for (name, old, new, expected) in QUOTE_VARIANTS {
        assert_eq!(SPEC_FIXTURE.matches(old).count(), 1, "{name}");
        let source = SPEC_FIXTURE.replace(old, new);
        let injected = opentide_analysis::tide::extract_injections(&source)
            .into_iter()
            .find(|q| q.language == opentide_core::LanguageId::Yara)
            .expect("a YARA injection");
        assert_eq!(&*injected.inner, *expected, "{name}");
        // The quote's escape is on the byte the author wrote.
        let quote = source.find(new).unwrap() + new.find("\"b").or(new.find('"')).unwrap();
        let escape = injected.inner.find("\\\"").unwrap();
        assert_eq!(injected.host_map[escape..escape + 2], [quote; 2], "{name}");
        assert!(
            !yara(&source)
                .iter()
                .any(|(code, _, _)| code == "yara_parse_error"),
            "{name}"
        );
    }
}

/// B4 (smoke test): the assembled rule's place in the file is its block's,
/// not the `metadata.uuid` its `id` meta line quotes: `validate query
/// --json` placed a decomposed HarfangLab rule at line 4, column 9.
#[test]
fn a_decomposed_rule_is_placed_in_its_block() {
    let source = decomposed("        $a = \"cmd.exe\"\n", "        $a\n", "");
    let injection = opentide_analysis::tide::extract_injections(&source)
        .into_iter()
        .find(|query| query.field_path.join(".") == "configurations.harfanglab.yara")
        .expect("the decomposed rule");
    let start = injection.host_span.start;
    let strings = source.find("$a = ").expect("the strings");
    let block = source.find("    yara:\n").expect("the yara key");
    assert!(
        start > block && start <= strings,
        "starts at byte {start}: {:?}",
        &source[start..]
    );
}

/// Deploy writes an empty body for a `condition` left out or `null` (#4757), so the rule is
/// assembled; the model reports the missing key, and the engine's error on the empty section
/// gives way. An empty string is a condition the model takes, so its error stays.
#[test]
fn a_condition_the_model_reports_missing_is_not_reported_twice() {
    let found = |rest: &str| {
        yara(&format!(
            "{HEAD}configurations:\n  harfanglab:\n    status: STAGING\n    yara:\n      meta: \
             {{context: [file], os: Windows}}\n{rest}"
        ))
    };
    for rest in [
        "",
        "      condition:\n",
        "      condition: ~\n",
        "      strings: '$a = \"x\"'\n",
    ] {
        assert_eq!(found(rest), [], "{rest:?}");
    }
    let empty = found("      condition: ''\n");
    assert_eq!(empty.len(), 1, "{empty:?}");
    assert_eq!(empty[0].0, "yara_parse_error");
    assert_eq!(empty[0].1, "configurations.harfanglab.yara.condition");
}
