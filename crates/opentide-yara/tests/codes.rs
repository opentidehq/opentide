//! Every yara-1.0 code, on the smallest signature that reports it, and the
//! spec's own examples clean. Each case asserts the exact set of codes, so a
//! check that starts firing elsewhere fails here too.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::cast_possible_truncation,
    reason = "positions and counts in test documents of a few lines"
)]

use opentide_core::Severity;
use opentide_yara::{Context, Dialect, WARNING_CODES, YaraXSyntax, always_warning, analyze_with};

fn codes(source: &str, ctx: &Context) -> Vec<(String, Severity)> {
    let mut out: Vec<_> = analyze_with(source, ctx)
        .diagnostics
        .into_iter()
        .map(|d| (d.code, d.severity))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// A raw context that refuses YARA-X-only syntax, as a platform profile does.
fn raw() -> Context {
    Context {
        yara_x_syntax: YaraXSyntax::Refused,
        ..Context::default()
    }
}

const E: Severity = Severity::Error;
const W: Severity = Severity::Warning;

/// `(source, expected codes)` for a raw `.yar` file under a context that
/// refuses YARA-X-only syntax (YARA-X 1.x, #1225).
const RAW: &[(&str, &[(&str, Severity)])] = &[
    // Clean.
    ("rule a { condition: true }", &[]),
    ("rule a { strings: $a = \"MZ\" condition: $a at 0 }", &[]),
    (
        "import \"pe\" rule a { condition: pe.number_of_sections > 2 and pe.exports(\"x\") and pe.imphash() == \"a\" }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: for any s in pe.sections : ( s.name == \".text\" ) }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: for any k, v in pe.version_info : ( k == \"x\" and v contains \"y\" ) }",
        &[],
    ),
    (
        "import \"math\" rule a { condition: math.entropy(0, filesize) > 7.0 }",
        &[],
    ),
    (
        "rule a { strings: $a = \"abcd\" $b = \"efgh\" condition: for any of ($a, $b) : ( # > 2 and @ < 100 ) }",
        &[],
    ),
    (
        "rule a { strings: $a1 = \"abcd\" $a2 = \"efgh\" condition: any of ($a*) and #a1 in (0..100) == 1 and @a1[1] < !a2[1] }",
        &[],
    ),
    ("rule a { strings: $_x = \"abcd\" condition: true }", &[]),
    (
        "private rule p { condition: true } rule a { condition: p and any of (p) }",
        &[],
    ),
    (
        "rule a { strings: $h = { 4D 5A [2-4] ( 90 | 91 ) ~00 ?0 } condition: $h }",
        &[],
    ),
    (
        "rule a { strings: $r = /ab[cd]+e/is wide condition: $r }",
        &[],
    ),
    (
        "rule a { strings: $a = \"abc\" xor(1-255) wide condition: $a }",
        &[],
    ),
    (
        "rule a { condition: uint16(0) == 0x5A4D and uint32be(4) & 0xFF != 0 and filesize < 1MB }",
        &[],
    ),
    // Errors.
    ("rule a { condition: true and }", &[("yara_parse_error", E)]),
    (
        "include \"x.yar\" rule a { condition: true }",
        &[("yara_include", E)],
    ),
    (
        "private rule a { condition: true }",
        &[("yara_empty_signature", E)],
    ),
    ("", &[("yara_empty_signature", E)]),
    (
        "rule a { condition: true } rule a { condition: false }",
        &[("yara_duplicate_rule", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" $a = \"efgh\" condition: $a }",
        &[("yara_duplicate_string", E)],
    ),
    (
        "rule a : t t { condition: true }",
        &[("yara_duplicate_tag", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: $a and $b }",
        &[("yara_undefined_string", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: #b > 1 or $a }",
        &[("yara_undefined_string", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: $a and any of ($c*) }",
        &[("yara_undefined_string", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: $ and $a }",
        &[("yara_undefined_string", E)],
    ),
    (
        "rule a { condition: any of them }",
        &[("yara_undefined_string", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" $b = \"efgh\" condition: $a }",
        &[("yara_unreferenced_string", E)],
    ),
    (
        "rule a { condition: b }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "rule a { condition: b } rule b { condition: true }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "rule a { condition: foo(1) }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "import \"pe\" rule pe { condition: true }",
        &[("yara_rule_identifier_conflict", E)],
    ),
    (
        "rule uint8 { condition: true }",
        &[("yara_rule_identifier_conflict", E)],
    ),
    (
        "import \"foo\" rule a { condition: true }",
        &[("yara_unknown_module", E)],
    ),
    // The modules are YARA-X's defaults less `vt` (#1225): `magic` is no
    // default, `vt` is excluded; `crx` and `zip` are known.
    (
        "import \"magic\" rule a { condition: true }",
        &[("yara_unknown_module", E)],
    ),
    (
        "import \"vt\" rule a { condition: true }",
        &[("yara_unknown_module", E)],
    ),
    (
        "import \"crx\" import \"zip\" rule a { condition: crx.is_crx or zip.is_zip }",
        &[],
    ),
    // Every YARA-X module boolean compares with `==` (YARA-X warns,
    // `bool_int_comparison`) and is refused in an ordering, as
    // `pe.is_signed` is (checked against the 1.23.0 wheel).
    (
        "import \"lnk\" rule a { condition: lnk.is_lnk == 1 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"lnk\" rule a { condition: lnk.is_lnk > 0 }",
        &[("yara_type", E)],
    ),
    // A `with` name bound to a module boolean stays one (#1225 review);
    // `with` itself is YARA-X-only syntax this context refuses.
    (
        "import \"lnk\" rule a { condition: with x = lnk.is_lnk : (x and not x) }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "import \"lnk\" rule a { condition: with x = lnk.is_lnk : (x > 0) }",
        &[("yara_type", E), ("yara_x_only_syntax", E)],
    ),
    (
        "import \"dex\" rule a { condition: with x = dex.contains_class(\"a\") : (x == 1) }",
        &[("yara_suspicious_expression", W), ("yara_x_only_syntax", E)],
    ),
    (
        "import \"pe\" rule a { condition: with x = pe.is_pe : (x) }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: pe.number_of_sections > 1 }",
        &[("yara_module_not_imported", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.nonexistent == 1 }",
        &[("yara_unknown_module_member", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.exports(1, 2) }",
        &[("yara_unknown_module_member", E)],
    ),
    (
        "import \"math\" rule a { condition: math.entropy(\"a\", \"b\") > 1 }",
        &[("yara_unknown_module_member", E)],
    ),
    (
        "rule a { condition: filesize contains \"a\" }",
        &[("yara_type", E)],
    ),
    ("rule a { condition: \"a\" + 1 > 2 }", &[("yara_type", E)]),
    (
        "rule a { condition: filesize matches \"x\" }",
        &[("yara_type", E), ("yara_type", E)],
    ),
    (
        "rule a { strings: $r = /a(b/ condition: $r }",
        &[("yara_regexp", E)],
    ),
    (
        "rule a { strings: $r = /[z-a]bc/ condition: $r }",
        &[("yara_regexp", E)],
    ),
    (
        "rule a { condition: \"x\" matches /a{3,1}/ }",
        &[("yara_regexp", E)],
    ),
    (
        "rule a { strings: $h = { 01 02 [4-2] 03 04 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    (
        // A branch that starts with a jump is a syntax error.
        "rule a { strings: $h = { 01 02 ( 03 | [-] 04 ) 05 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    (
        // A branch that starts with a jump is a syntax error.
        "rule a { strings: $h = { 01 02 ( 03 | [1-300] 04 ) 05 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    // YARA-X takes any jump inside an alternative: libyara refused an
    // unbounded or over-200 one (#1405 review).
    (
        "rule a { strings: $h = { 01 ( 02 [1-300] 03 | 04 ) 05 } condition: $h }",
        &[("yara_slow_pattern", W)],
    ),
    (
        "rule a { strings: $h = { 01 ( 02 [-] 03 | 04 ) 05 } condition: $h }",
        &[("yara_slow_pattern", W)],
    ),
    // YARA-X reads an index above `i64::MAX` as a negative `i64` (E007).
    (
        "rule a { strings: $a = \"abc\" condition: @a[0xFFFFFFFFFFFFFFFF] == 0 }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { strings: $h = { 01 0 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    (
        "rule a { strings: $a = \"abc\" base64 nocase condition: $a }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { strings: $a = \"abc\" xor nocase condition: $a }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" wide wide condition: $a }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { strings: $h = { 01 02 03 04 } xor condition: $h }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" xor(3-1) condition: $a }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" xor(300) condition: $a }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" base64(\"abc\") condition: $a }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { condition: filesize == 99999999999999999999 }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: 150% of them }",
        &[("yara_number_out_of_range", E)],
    ),
    // YARA-X-only syntax: the portability check's errors.
    (
        "rule a { strings: $a = \"abcd\" condition: for 50% of them : ( $ ) }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: with x = 1 : ( x == 1 ) }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: 1_000 == 1000 }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { meta: f = 1.5 condition: true }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { strings: $h = { 01 02 [0x2-0x4] 03 04 } condition: $h }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: 1 of (true, false) }",
        &[("yara_x_only_syntax", E), ("yara_x_only_syntax", E)],
    ),
    // What libyara compiled and YARA-X refuses: errors (#1225).
    (
        "rule a { strings: $r = /\\Release/ condition: $r }",
        &[("yara_regexp", E)],
    ),
    (
        "rule a { strings: $r = /abc{/ condition: $r }",
        &[("yara_regexp", E)],
    ),
    (
        "rule a { strings: $a = \"ab\" base64 condition: $a }",
        &[("yara_string_modifier", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: @a[-1] == 0 }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "global global rule a { condition: true } rule b { condition: true }",
        &[("yara_parse_error", E)],
    ),
    (
        "private rule base1 { condition: true } rule a { condition: any of (base*) }",
        &[("yara_parse_error", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" base64(\"!@#$%^&*(){}[].,|ABCDEFGHIJ\\x09LMNOPQRSTUVWXYZabcdefghijklmnopqrstu\") condition: $a }",
        &[("yara_parse_error", E)],
    ),
    // YARA-X's semantics where libyara's differed (each checked on the wheel).
    (
        "rule a { condition: uint64(0) == 1 and int64be(0) == 1 }",
        &[("yara_x_only_syntax", E), ("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: float32(0) > 1.5 }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: float64(0) contains \"a\" }",
        &[("yara_type", E), ("yara_x_only_syntax", E)],
    ),
    (
        "rule int64 { condition: true }",
        &[("yara_rule_identifier_conflict", E)],
    ),
    (
        "rule a { condition: \"x\" matches /(?i)abc/ }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: \"x\" matches /(|abc)/ }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { condition: \"x\" matches /(?=abc)/ }",
        &[("yara_regexp", E)],
    ),
    (
        "rule a { condition: for all x in (1.0, 2.0) : (x >= 1.0) }",
        &[],
    ),
    (
        "rule a { condition: for all x in (1, 2.0) : (x >= 1.0) }",
        &[("yara_type", E)],
    ),
    (
        "rule a { condition: for any i in (\"a\", 2) : (true) }",
        &[("yara_type", E)],
    ),
    ("rule a { condition: -9223372036854775808 \\ -1 == 0 }", &[]),
    ("rule a { condition: 1 \\ 0 == 0 and 1 % 0 == 0 }", &[]),
    (
        "rule a { condition: 4611686018427387904 * -2 == 0 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: 0xFFFFFFFFFFFFFFFF - 1 == 0xFFFFFFFFFFFFFFFE and -(0x8000000000000000) == -9223372036854775808 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: (4 \\ 2) * (0xFFFFFFFFFFFFFFFF \\ 2) == filesize }",
        &[],
    ),
    (
        "rule a { condition: 2 * 4611686018427387904 == 1 }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { condition: -(-9223372036854775808) == 1 }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { condition: 0xFFFFFFFFFFFFFFFF + 1 == 0 }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { condition: -(0xFFFFFFFFFFFFFFFF) == 1 }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { condition: 0xFFFFFFFFFFFFFFFF & 1 == 0 and uint8(0xFFFFFFFFFFFFFFFF) == 0 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: for any i in (0..0x8000000000000000) : (true) }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: $a at 0xFFFFFFFFFFFFFFFF }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: $a in (0..0xFFFFFFFFFFFFFFFF) }",
        &[("yara_number_out_of_range", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: 0% of them }",
        &[("yara_x_only_syntax", E)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: 101% of them }",
        &[("yara_number_out_of_range", E)],
    ),
    // A `with` declaration sees the ones before it.
    (
        "rule a { condition: with a = 1, b = a + 1 : (b == 2) }",
        &[("yara_x_only_syntax", E)],
    ),
    // Two alphabets: YARA-X's.
    (
        "rule a { strings: $a = \"abcd\" base64(\"!@#$%^&*(){}[].,|ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstu\") base64wide(\"!@#$%^&*(){}[].,|ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstv\") condition: $a }",
        &[("yara_x_only_syntax", E)],
    ),
    // Warnings.
    (
        "rule a { strings: $a = \"a\" condition: $a }",
        &[("yara_slow_pattern", W)],
    ),
    (
        "rule a { strings: $h = { ?? ?? ?? } condition: $h }",
        &[("yara_slow_pattern", W)],
    ),
    (
        "rule a { strings: $r = /a.b/ condition: $r }",
        &[("yara_slow_pattern", W)],
    ),
    (
        "rule a { condition: entrypoint == 0 }",
        &[
            ("yara_entrypoint_deprecated", W),
            ("yara_undefined_identifier", E),
        ],
    ),
    (
        "rule a { condition: \"abc\" and true }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: filesize }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: 2 of them }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { strings: $a = \"abcd\" condition: 0 of them }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { strings: $a = \"abcd\" $b = \"efgh\" condition: all of them at 0 }",
        &[("yara_suspicious_expression", W)],
    ), // Review of #165 (libyara 4.5.4 and YARA-X 1.23.0 checked on each).
    // YARA-X has no identifier length limit (libyara stopped at 128).
    (
        "rule aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa { condition: true }",
        &[],
    ),
    (
        "rule aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa { condition: true }",
        &[],
    ),
    (
        "rule r : aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa { condition: true }",
        &[],
    ),
    (
        "rule r { meta: aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa = 1 condition: true }",
        &[],
    ),
    // A module used above its import is undefined there.
    (
        "rule a { condition: pe.is_dll() }\nimport \"pe\"",
        &[("yara_module_not_imported", E)],
    ),
    (
        "import \"pe\"\nrule a { condition: pe.number_of_sections > 1 }",
        &[],
    ),
    // `.len()` is YARA-X's.
    (
        "import \"pe\"\nrule a { condition: pe.sections.len() > 1 }",
        &[("yara_x_only_syntax", E)],
    ),
    // Invariant and unsatisfiable conditions.
    (
        "rule a { condition: 1 == 1 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: filesize < 0 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: filesize >= 0 }",
        &[("yara_suspicious_expression", W)],
    ),
    ("rule a { condition: filesize > 0 }", &[]),
    // `filesize` on the right: the comparison is swapped, then decided.
    (
        "rule a { condition: 0 <= filesize }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: 0 > filesize }",
        &[("yara_suspicious_expression", W)],
    ),
    ("rule a { condition: 1 <= filesize }", &[]),
    // Folding `\\`, `%` and `~`: a constant comparison through each is invariant.
    (
        "rule a { condition: 7 \\ 2 == 3 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: 7 % 4 == 3 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: ~0 == -1 }",
        &[("yara_suspicious_expression", W)],
    ),
    // A negative number after an earlier `xor(a-b)` is a number, not a modifier.
    (
        "rule a { strings: $a = \"abcd\" xor(1-2) condition: $a and -99999999999999999999 }",
        &[("yara_number_out_of_range", E)],
    ),
    // A non-boolean condition, as YARA-X's non_bool_expr reads it: a
    // predicate YARA-X types as boolean is none; an integer member is.
    ("import \"pe\" rule a { condition: pe.is_dll() }", &[]),
    ("import \"pe\" rule a { condition: pe.is_32bit() }", &[]),
    ("import \"pe\" rule a { condition: pe.exports(\"x\") }", &[]),
    (
        "import \"pe\" rule a { condition: pe.number_of_sections }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"math\" rule a { condition: math.entropy(0, filesize) }",
        &[("yara_suspicious_expression", W)],
    ),
    // YARA-X reads a jump bound up to 2^32 - 1 (libyara refused 2^31 and up).
    (
        "rule a { strings: $h = { 4D 5A 90 00 [0-2147483647] 50 45 00 00 } condition: $h }",
        &[],
    ),
    (
        "rule a { strings: $h = { 4D 5A 90 00 [0-2147483648] 50 45 00 00 } condition: $h }",
        &[],
    ),
    (
        "rule a { strings: $h = { 4D 5A 90 00 [3000000000] 50 45 00 00 } condition: $h }",
        &[],
    ),
    // A bound past u32 is refused.
    (
        "rule a { strings: $h = { 01 [0-4294967296] 02 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    (
        "rule a { strings: $h = { 01 02 03 04 [4294967296] 05 06 07 08 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    // `[0-0]` skips no byte.
    (
        "rule a { strings: $h = { 01 02 03 04 [0-0] 05 06 07 08 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    // A rule named like an imported module.
    (
        "import \"pe\"\nrule pe { condition: true }",
        &[("yara_rule_identifier_conflict", E)],
    ),
    // An undefined string is the finding; libyara stops before unused ones.
    (
        "rule a { strings: $c = \"abcd\" condition: $ }",
        &[("yara_undefined_string", E)],
    ),
    (
        "rule a { strings: $d = \"abcd\" condition: any of ($c*) }",
        &[("yara_undefined_string", E)],
    ),
    (
        "rule a { strings: $h = { 01 02 03 04 [9223372036854775813] 05 06 07 08 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    (
        "rule a { strings: $h = { 01 02 03 04 [18446744073709551621] 05 06 07 08 } condition: $h }",
        &[("yara_hex_string", E)],
    ),
    // An integer compared with a boolean (YARA-X `bool_int_comparison`).
    (
        "import \"pe\" rule a { condition: pe.is_dll() == 1 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"pe\" rule a { condition: pe.exports(\"x\") == 0 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_signed == 1 }",
        &[("yara_suspicious_expression", W)],
    ),
    // Arithmetic or an ordering on what YARA-X types as a boolean.
    (
        "import \"pe\" rule a { condition: pe.is_dll() > 0 }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_dll() * 2 > 1 }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_dll() + 1 }",
        &[("yara_suspicious_expression", W), ("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_dll() & 1 }",
        &[("yara_suspicious_expression", W), ("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: -pe.is_dll() }",
        &[("yara_suspicious_expression", W), ("yara_type", E)],
    ),
    // A non-boolean operand of `and`, `or`, `not` or a `for` body (YARA-X
    // `non_bool_expr`).
    (
        "import \"pe\" rule a { condition: true and pe.number_of_sections }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"pe\" rule a { condition: not pe.number_of_sections }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "rule a { condition: true and 1 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_dll() or 0 }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"pe\" rule a { condition: for any s in pe.sections : ( s.virtual_size ) }",
        &[("yara_suspicious_expression", W)],
    ),
    // A function member of a struct array's element.
    (
        "import \"pe\" rule a { condition: pe.signatures[0].valid_on(0) }",
        &[],
    ),
    // `defined` takes any value: its operand is no boolean context.
    (
        "import \"pe\" rule a { condition: defined pe.number_of_sections }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: not defined pe.number_of_sections }",
        &[],
    ),
    ("rule a { condition: defined 1 }", &[]),
    ("rule a { condition: defined filesize and true }", &[]),
    (
        "import \"pe\" rule a { condition: defined pe.sections[0].name }",
        &[],
    ),
    // A field called, or a function named and not called: libyara's "is not a
    // function" and "wrong usage of identifier".
    (
        "import \"pe\" rule a { condition: pe.sections[0].name(0) }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.sections[0].name() == \"x\" }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "import \"pe\" rule a { condition: for any s in pe.sections : ( s.name(0) ) }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.number_of_sections(0) }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.signatures[0].valid_on }",
        &[("yara_undefined_identifier", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.imphash and true }",
        &[("yara_undefined_identifier", E)],
    ),
    // A YARA-X boolean where YARA-X needs a number: `!=`, a float, an offset,
    // an index, a range bound, a quantifier, a function argument.
    (
        "import \"pe\" rule a { condition: 1 != pe.is_dll() }",
        &[("yara_suspicious_expression", W), ("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_dll() != pe.is_32bit() }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_dll() == pe.is_32bit() }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: pe.is_dll() == 1.0 }",
        &[("yara_suspicious_expression", W), ("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { strings: $a = \"cmd.exe\" condition: $a at pe.is_dll() }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { strings: $a = \"cmd.exe\" condition: @a[pe.is_dll()] == 0 }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { strings: $a = \"cmd.exe\" condition: pe.is_dll() of ($a) }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: pe.sections[pe.is_dll()].virtual_size == 0 }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: for any i in (0..pe.is_dll()) : (i == 0) }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: uint8(pe.is_dll()) == 0 }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" import \"math\" rule a { condition: math.entropy(0, pe.is_dll()) > 1 }",
        &[("yara_type", E)],
    ),
    // yara-1.0's integer compared with a boolean, where YARA-X is silent too.
    (
        "import \"pe\" rule a { condition: pe.is_dll() == pe.number_of_sections }",
        &[("yara_suspicious_expression", W)],
    ),
    (
        "import \"pe\" rule a { strings: $a = \"cmd.exe\" condition: #a == pe.is_dll() }",
        &[("yara_suspicious_expression", W)],
    ),
    // A YARA-X overload takes a boolean there: `console.log`'s `b` and `sb`.
    (
        "import \"pe\" import \"console\" rule a { condition: console.log(pe.is_dll()) }",
        &[],
    ),
    (
        "import \"pe\" import \"console\" rule a { condition: console.log(\"x\", pe.is_dll()) }",
        &[],
    ),
    // An enumeration mixing YARA-X booleans and integers (E003); all booleans
    // bind a boolean, which is no non-boolean body.
    (
        "import \"pe\" rule a { condition: for 1 i in (pe.is_dll(), 2) : (true) }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: for any i in (1, pe.is_dll()) : (i == 1) }",
        &[("yara_type", E)],
    ),
    (
        "import \"pe\" rule a { condition: for any i in (pe.is_dll(), pe.is_32bit()) : (i) }",
        &[],
    ),
    // A loop variable an enclosing loop binds: YARA-X shadows it, and takes
    // one named twice over a dictionary.
    (
        "rule a { condition: for any i in (1,2) : (for any i in (3,4) : (i == 3)) }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: for any s in pe.sections : (for any s in pe.sections : (s.virtual_size > 0)) }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: for all i in (pe.is_dll(), pe.is_32bit()) : (for any i in (1, 2) : (i == 1)) }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: for any k, k in pe.version_info : (true) }",
        &[],
    ),
    (
        "import \"pe\" rule a { condition: for any k, v in pe.version_info : (k == v) }",
        &[],
    ),
    (
        "rule a { condition: for any i in (1,2) : (i == 1) and for any i in (3,4) : (i == 3) } rule b { condition: for any i in (1,2) : (i == 1) }",
        &[],
    ),
    // A jump's one error.
    (
        "rule a { strings: $h = { 01 02 ( 05 [9223372036854775813] 06 | 07 ) } condition: $h }",
        &[("yara_hex_string", E)],
    ),
];

#[test]
fn every_code_on_a_raw_signature() {
    let mut failures = Vec::new();
    for (source, expected) in RAW {
        let got = codes(source, &raw());
        let mut want: Vec<(String, Severity)> =
            expected.iter().map(|(c, s)| (c.to_string(), *s)).collect();
        want.sort_by(|a, b| a.0.cmp(&b.0));
        if got != want {
            failures.push(format!("{source}\n    want {want:?}\n    got  {got:?}"));
        }
    }
    assert!(
        failures.is_empty(),
        "{} case(s):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// A refused module's message says why (#1225).
#[test]
fn a_refused_module_says_why() {
    for (module, why) in [("magic", "magic-module"), ("vt", "VirusTotal")] {
        let source = format!("import \"{module}\" rule a {{ condition: true }}");
        let found = opentide_yara::analyze_with(&source, &raw()).diagnostics;
        let message = &found
            .iter()
            .find(|d| d.code == "yara_unknown_module")
            .unwrap_or_else(|| panic!("{module}: {found:?}"))
            .message;
        assert!(message.contains("does not support"), "{message}");
        assert!(message.contains(why), "{message}");
        assert!(!message.contains(", vt,"), "{message}");
    }
}

#[test]
fn profiles() {
    let hl = Context::for_profile(Dialect::Harfanglab);
    let bd = Context::for_profile(Dialect::Bitdefender);
    let ok = "rule a { meta: context = \"file\" condition: true }";
    assert_eq!(codes(ok, &hl), []);
    assert_eq!(codes(ok, &bd), []);
    assert_eq!(
        codes("rule a { condition: true }", &hl),
        [("yara_meta_missing".to_string(), W)]
    );
    assert_eq!(
        codes(
            "private rule p { condition: true } rule a { meta: context = \"file\" condition: p }",
            &hl
        ),
        []
    );
    assert_eq!(
        codes("rule a { meta: context = \"disk\" condition: true }", &hl),
        [("harfanglab_yara_context".to_string(), W)]
    );
    // Deploy joins the block's contexts with commas.
    assert_eq!(
        codes(
            "rule a { meta: context = \"file.pe,memory\" condition: true }",
            &hl
        ),
        []
    );
    assert_eq!(
        codes(
            "rule a { meta: context = \"file.pe,disk\" condition: true }",
            &hl
        ),
        [("harfanglab_yara_context".to_string(), W)]
    );
    // No blanks in the list.
    assert_eq!(
        codes(
            "rule a { meta: context = \"file.pe, memory\" condition: true }",
            &hl
        ),
        [("harfanglab_yara_context".to_string(), W)]
    );
    // Bitdefender's confirmed modules are yara-1.0's (`pe`, `elf`, `math`,
    // `hash`, `time`): another known module is the warning (#1252).
    for module in ["pe", "elf", "math", "hash", "time"] {
        assert_eq!(
            codes(
                &format!("import \"{module}\" rule a {{ condition: true }}"),
                &bd
            ),
            [],
            "{module}"
        );
    }
    let catalog = opentide_yara::catalog::Catalog::cached();
    let confirmed = &catalog.profiles["bitdefender"].confirmed_modules;
    let unconfirmed: Vec<&String> = catalog
        .known_modules
        .iter()
        .filter(|m| !confirmed.contains(m))
        .collect();
    assert_eq!(unconfirmed.len(), catalog.known_modules.len() - 5);
    for module in unconfirmed {
        assert_eq!(
            codes(
                &format!("import \"{module}\" rule a {{ condition: true }}"),
                &bd
            ),
            [("yara_module_unconfirmed".to_string(), W)],
            "{module}"
        );
    }
    assert_eq!(
        codes("rule a { meta: d = \"é\" condition: true }", &bd),
        [("bitdefender_yara_ascii".to_string(), E)]
    );
    let big = format!(
        "rule a {{ meta: d = \"{}\" condition: true }}",
        "x".repeat(30_000)
    );
    assert_eq!(codes(&big, &bd), [("bitdefender_yara_size".to_string(), E)]);
    assert_eq!(codes(&big, &raw()), []);
}

/// HarfangLab's `pe` module lacks `pe.is_signed` and 9 of `pe.signatures[i]`'s
/// members (HarfangLab 6.3.25's documentation, #4213): YARA 4.3's additions.
/// Each is an error under HarfangLab, and only there.
#[test]
fn harfanglab_pe_lacks_yara_4_3_s_signature_members() {
    let hl = Context::for_profile(Dialect::Harfanglab);
    let bd = Context::for_profile(Dialect::Bitdefender);
    let rule = |condition: &str| {
        format!("import \"pe\" rule a {{ meta: context = \"file\" condition: {condition} }}")
    };
    let absent = [("yara_unknown_module_member".to_string(), E)];
    for condition in [
        "pe.is_signed",
        "pe.signatures[0].verified",
        "pe.signatures[0].digest_alg == \"sha256\"",
        "pe.signatures[0].digest == \"x\"",
        "pe.signatures[0].file_digest == \"x\"",
        "pe.signatures[0].number_of_certificates > 1",
        "pe.signatures[0].certificates[0].issuer == \"x\"",
        "pe.signatures[0].signer_info",
        "pe.signatures[0].number_of_countersignatures > 0",
        "pe.signatures[0].countersignatures[0].sign_time > 0",
        "for any s in pe.signatures : ( s.verified )",
    ] {
        // One finding, at the first member the agents lack.
        assert_eq!(codes(&rule(condition), &hl), absent, "{condition}");
        assert_eq!(codes(&rule(condition), &bd), [], "{condition}");
        assert_eq!(codes(&rule(condition), &raw()), [], "{condition}");
    }
    // What YARA 4.2 has stays clean.
    for condition in [
        "pe.number_of_signatures > 0",
        "pe.signatures[0].thumbprint == \"x\"",
        "pe.signatures[0].issuer contains \"Microsoft\"",
        "pe.signatures[0].subject == \"x\"",
        "pe.signatures[0].version == 1",
        "pe.signatures[0].algorithm == \"x\"",
        "pe.signatures[0].algorithm_oid == \"x\"",
        "pe.signatures[0].serial == \"x\"",
        "pe.signatures[0].not_before < pe.signatures[0].not_after",
        "pe.signatures[0].valid_on(1)",
        "pe.is_dll()",
    ] {
        assert_eq!(codes(&rule(condition), &hl), [], "{condition}");
    }
    let message = analyze_with(&rule("pe.is_signed"), &hl)
        .diagnostics
        .into_iter()
        .map(|d| d.message)
        .collect::<Vec<_>>();
    assert_eq!(
        message,
        ["HarfangLab's `pe` module has no member `pe.is_signed`: its agents lack it"]
    );
    let message = analyze_with(
        &rule("pe.signatures[0].certificates[0].issuer == \"x\""),
        &hl,
    )
    .diagnostics
    .into_iter()
    .map(|d| d.message)
    .collect::<Vec<_>>();
    assert_eq!(
        message,
        [
            "HarfangLab's `pe` module has no member `pe.signatures[i].certificates`: its agents lack it"
        ]
    );
}

/// HarfangLab 6.3.25's YARA vocabulary: its documented default contexts and
/// the stock rules' `file.pdf` (#4211), and the modules its documentation
/// lists (#4221).
#[test]
fn harfanglab_documented_contexts_and_modules() {
    let hl = Context::for_profile(Dialect::Harfanglab);
    for context in [
        "process",
        "thread",
        "file.pdf",
        "process,thread",
        "file.pdf,memory",
    ] {
        assert_eq!(
            codes(
                &format!("rule a {{ meta: context = \"{context}\" condition: true }}"),
                &hl
            ),
            [],
            "{context}"
        );
    }
    assert_eq!(
        codes(
            "rule a { meta: context = \"process,threads\" condition: true }",
            &hl
        ),
        [("harfanglab_yara_context".to_string(), W)]
    );
    // yara-1.0's five and the three the documentation lists; every other
    // known module is the warning.
    let confirmed = [
        "pe", "elf", "math", "hash", "time", "dotnet", "string", "macho",
    ];
    let catalog = opentide_yara::catalog::Catalog::cached();
    assert_eq!(catalog.profiles["harfanglab"].confirmed_modules, confirmed);
    let mut unconfirmed = 0;
    for module in &catalog.known_modules {
        // `string` is confirmed, and YARA 4.3's: agents on 4.2 lack it (#4214).
        let engine = [("yara_engine_version".to_string(), W)];
        let expected: &[(String, Severity)] = if module == "string" {
            &engine
        } else if confirmed.contains(&module.as_str()) {
            &[]
        } else {
            unconfirmed += 1;
            &[("yara_module_unconfirmed".to_string(), W)]
        };
        assert_eq!(
            codes(
                &format!(
                    "import \"{module}\" rule a {{ meta: context = \"file\" condition: true }}"
                ),
                &hl
            ),
            expected,
            "{module}"
        );
    }
    assert_eq!(unconfirmed, catalog.known_modules.len() - confirmed.len());
}

/// HarfangLab's agents define the string external variable `filepath`, which
/// its stock rules use (#4212); no other profile, and no raw file, does.
#[test]
fn harfanglab_defines_filepath() {
    let hl = Context::for_profile(Dialect::Harfanglab);
    let bd = Context::for_profile(Dialect::Bitdefender);
    let rule =
        |condition: &str| format!("rule a {{ meta: context = \"file\" condition: {condition} }}");
    for condition in [
        "filepath contains \"\\\\Temp\\\\\"",
        "filepath iendswith \".exe\"",
        "filepath matches /\\.dll$/i",
        "filepath == \"C:\\\\x\"",
        "defined filepath",
    ] {
        assert_eq!(codes(&rule(condition), &hl), [], "{condition}");
    }
    // A string: neither an integer nor a boolean.
    assert_eq!(
        codes(&rule("filepath == 1"), &hl),
        [("yara_type".to_string(), E)]
    );
    assert_eq!(
        codes(&rule("filepath > 2"), &hl),
        [("yara_type".to_string(), E)]
    );
    // Only HarfangLab defines it, and only that name.
    let undefined = [("yara_undefined_identifier".to_string(), E)];
    assert_eq!(codes(&rule("filepath contains \"x\""), &bd), undefined);
    assert_eq!(codes(&rule("filepath contains \"x\""), &raw()), undefined);
    assert_eq!(codes(&rule("filename contains \"x\""), &hl), undefined);
    // A rule cannot take its name; elsewhere it can.
    let named = "rule filepath { meta: context = \"file\" condition: true }";
    assert_eq!(
        codes(named, &hl),
        [("yara_rule_identifier_conflict".to_string(), E)]
    );
    assert_eq!(codes(named, &bd), []);
    // A loop variable or an earlier rule of that name still wins, as
    // `yara_undefined_identifier`'s order has it.
    assert_eq!(
        codes(&rule("for any filepath in (1, 2) : ( filepath == 1 )"), &hl),
        []
    );
}

/// YARA-X is the language (#1225): its syntax is taken where the context
/// allows it, and what it refuses is an error with the code of the problem.
#[test]
fn yara_x_is_the_language() {
    let yx = Context::default();
    assert_eq!(
        codes("rule a { condition: with x = 1 : ( x == 1 ) }", &yx),
        []
    );
    assert_eq!(
        codes("rule a { strings: $r = /\\Release/ condition: $r }", &yx),
        [("yara_regexp".to_string(), E)]
    );
    let jump = "rule a { strings: $h = { 01 02 [0-4294967296] 03 04 } condition: $h }";
    assert_eq!(codes(jump, &yx), [("yara_hex_string".to_string(), E)]);
    assert_eq!(codes(jump, &raw()), [("yara_hex_string".to_string(), E)]);
    // A rule wildcard's syntax error names the fix.
    let wildcard = "rule base1 { condition: true } rule a { condition: any of (base*) }";
    let found = analyze_with(wildcard, &yx).diagnostics;
    assert!(
        found.len() == 1 && found[0].message.contains("list the rules"),
        "{found:?}"
    );
}

/// `WARNING_CODES` is the engine's severity, the one `opentide explain` reads:
/// each of its codes is a warning in every context and profile, and every
/// other code the table expects is an error somewhere.
#[test]
fn warning_codes_are_warnings_in_every_context() {
    let contexts = [
        raw(),
        Context::default(),
        Context::for_profile(Dialect::Harfanglab),
        Context::for_profile(Dialect::Bitdefender),
    ];
    let mut sources: Vec<&str> = RAW.iter().map(|(source, _)| *source).collect();
    // The profile-only warnings.
    sources.extend([
        "rule a { condition: true }",
        "rule a { meta: context = \"disk\" condition: true }",
        "import \"dotnet\" rule a { meta: context = \"file\" condition: true }",
    ]);
    let mut seen = std::collections::BTreeSet::new();
    for source in &sources {
        for ctx in &contexts {
            for (code, severity) in codes(source, ctx) {
                if always_warning(&code) {
                    assert_eq!(severity, W, "{code} in {source:?} under {ctx:?}");
                    seen.insert(code);
                }
            }
        }
    }
    let all: std::collections::BTreeSet<String> = WARNING_CODES
        .iter()
        .map(|code| (*code).to_owned())
        .collect();
    assert_eq!(seen, all, "a warning-only code no case reports");
    for (_, expected) in RAW {
        for (code, severity) in *expected {
            if *severity == E {
                assert!(!always_warning(code), "{code} is an error");
            }
        }
    }
    assert!(!always_warning("yara_unknown_module"));
}

/// yara-1.0's example, and the fixtures the spec ships for it.
#[test]
fn spec_examples_are_clean() {
    let example = r#"import "pe"

private rule MZ_Header {
  condition:
    uint16(0) == 0x5A4D
}

rule Loader_Stage1 : loader {
  meta:
    description = "Stage-1 loader with an encrypted config blob"
    context = "file,memory"
  strings:
    $cfg = { 43 46 47 21 [4-16] 00 01 }
    $mutex = "Global\\qx-7731" ascii wide
  condition:
    MZ_Header and pe.number_of_sections > 3 and all of them
}
"#;
    assert_eq!(codes(example, &raw()), []);
    assert_eq!(
        codes(example, &Context::for_profile(Dialect::Harfanglab)),
        []
    );
    assert_eq!(
        codes(example, &Context::for_profile(Dialect::Bitdefender)),
        []
    );
}

/// YARA-X takes an identifier of any length (libyara stopped at 128):
/// a loop variable, a bare name, a field, a rule name, a tag, a meta key.
#[test]
fn identifiers_have_no_length_limit() {
    let long = "a".repeat(129);
    for source in [
        format!("rule a {{ condition: for any {long} in (1..2) : ({long} > 0) }}"),
        format!("rule {long} {{ condition: true }} rule b {{ condition: {long} }}"),
        format!("rule a : {long} {{ condition: true }}"),
        format!("rule a {{ meta: {long} = 1 condition: true }}"),
        format!("rule a {{ strings: ${long} = \"cmd.exe\" condition: ${long} }}"),
    ] {
        assert_eq!(codes(&source, &raw()), [], "{source}");
    }
    let found = codes(
        &format!("import \"pe\" rule a {{ condition: pe.{long} }}"),
        &raw(),
    );
    assert_eq!(found, [("yara_unknown_module_member".to_string(), E)]);
}

/// A finding's range is the expression as written: from the module of a
/// method call (yara-x-parser spans `pe.is_dll()` from `is_dll`), and with
/// both parentheses of an operand it leaves out.
#[test]
fn ranges_cover_the_expression_as_written() {
    let ranges = |source: &str| -> Vec<(String, String)> {
        let line: Vec<&str> = source.lines().collect();
        analyze_with(source, &raw())
            .diagnostics
            .into_iter()
            .map(|d| {
                let text = line[d.range.start.line as usize];
                assert_eq!(d.range.start.line, d.range.end.line);
                (
                    d.code,
                    text[d.range.start.character as usize..d.range.end.character as usize]
                        .to_string(),
                )
            })
            .collect()
    };
    let head = "import \"pe\"\nimport \"math\"\n";
    assert_eq!(
        ranges(&format!("{head}rule a {{ condition: pe.is_dll() == 1 }}")),
        [(
            "yara_suspicious_expression".to_string(),
            "pe.is_dll() == 1".to_string()
        )]
    );
    assert_eq!(
        ranges(&format!(
            "{head}rule a {{ condition: math.entropy(0, filesize) }}"
        )),
        [(
            "yara_suspicious_expression".to_string(),
            "math.entropy(0, filesize)".to_string()
        )]
    );
    assert_eq!(
        ranges(&format!("{head}rule a {{ condition: (pe.is_dll()) == 1 }}")),
        [(
            "yara_suspicious_expression".to_string(),
            "(pe.is_dll()) == 1".to_string()
        )]
    );
    for (condition, want) in [
        ("(1) != (pe.is_dll())", "(1) != (pe.is_dll())"),
        ("(1) == (pe.is_dll())", "(1) == (pe.is_dll())"),
        ("(pe.exports(/a\\(/) == 1)", "pe.exports(/a\\(/) == 1"),
        (
            "( pe.exports(/\\)/) == 1 ) and true",
            "pe.exports(/\\)/) == 1",
        ),
        ("(pe.is_dll() /* ( */) == 1", "(pe.is_dll() /* ( */) == 1"),
    ] {
        let found = ranges(&format!("{head}rule a {{ condition: {condition} }}"));
        assert!(
            found
                .iter()
                .any(|(code, text)| code == "yara_suspicious_expression" && text == want),
            "{condition}: {found:?}"
        );
    }
    assert_eq!(
        ranges(&format!("{head}rule a {{ condition: pe.is_dll() > 0 }}")),
        [("yara_type".to_string(), "pe.is_dll()".to_string())]
    );
}

/// No finding's range cuts through a pair of parentheses the parser read
/// (in a string, a regexp or a comment a parenthesis is none), on every
/// case above.
#[test]
fn every_range_is_balanced() {
    let extra = [
        "import \"pe\" rule a { condition: (1) != (pe.is_dll()) }",
        "import \"pe\" rule a { condition: (pe.exports(/a\\(/) == 1) }",
        "import \"pe\" rule a { condition: ( pe.exports(/\\)/) == 1 ) and true }",
        "import \"pe\" rule a { condition: (pe.is_dll() /* ( */) == 1 }",
    ];
    let mut failures = Vec::new();
    for source in RAW.iter().map(|(s, _)| *s).chain(extra) {
        let starts: Vec<usize> = std::iter::once(0)
            .chain(source.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        let byte = |p: &opentide_core::Position| {
            let line = starts[p.line as usize];
            let text = &source[line..];
            let mut units = 0;
            for (i, c) in text.char_indices() {
                if units >= p.character {
                    return line + i;
                }
                units += c.len_utf16() as u32;
            }
            source.len()
        };
        let pairs = opentide_yara::paren_pairs(source);
        for d in analyze_with(source, &raw()).diagnostics {
            let (start, end) = (byte(&d.range.start), byte(&d.range.end));
            for &(open, close) in &pairs {
                if (start..end).contains(&open) != (start..end).contains(&close) {
                    failures.push(format!(
                        "{source}\n    {} at `{}` cuts `(` {open} / `)` {close}",
                        d.code,
                        &source[start..end]
                    ));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// YARA-X's own syntax, one case per construct the portability check lists.
const YARA_X_ONLY: [&str; 21] = [
    "rule a { condition: with x = 1 : ( x == 1 ) }",
    "rule a { condition: 1_000 == 1000 }",
    "rule a { condition: 1_0.5 > 1.0 }",
    "rule a { meta: f = 1.5 condition: true }",
    "rule a { meta: d = \"\"\"x\"\"\" condition: true }",
    // An escape makes the value bytes, not a string, in yara-x-parser's AST.
    "rule a { meta: d = \"\"\"x\\n\"\"\" condition: true }",
    "rule a { condition: \"\"\"x\"\"\" == \"x\" }",
    "rule a { strings: $h = { 01 02 [0x2-0x4] 03 04 } condition: $h }",
    "rule a { condition: 1 of (true, false) }",
    "rule a { strings: $a = \"abcd\" condition: 50% of them at 0 }",
    "rule a { strings: $a = \"abcd\" condition: for 50% of them : ( $ ) }",
    "rule a { strings: $a = /abc/si condition: $a }",
    "import \"pe\"\nrule a { condition: pe.sections.len() > 1 }",
    "rule a { condition: \"x\" matches /(?i)abc/ }",
    "rule a { condition: \"x\" matches /(|abc)/ }",
    // A repetition of a repetition (#4109), and a comparison compared with `==` (#4107).
    "rule a { strings: $a = /\\v\\/Names\\D\\D[\\w]{1,12}.doc+++m\\)/ ascii condition: $a }",
    "rule a { strings: $a = /ab{2}*c/ condition: $a }",
    "rule a { condition: (filesize \\ 2 + 1 * 3 - 4 % 5) & 0xF | 1 ^ 2 < 1 == 0 }",
    "rule a { condition: uint64(0) == 1 }",
    "rule a { condition: float32be(0) > 1.5 }",
    "rule a { strings: $a = \"abcd\" base64(\"!@#$%^&*(){}[].,|ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstu\") base64wide(\"!@#$%^&*(){}[].,|ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstv\") condition: $a }",
];

/// `yara_x_syntax: allowed` (a raw file, #1225): YARA-X syntax is the language.
#[test]
fn a_comparison_is_compared_with_equals_only() {
    // YARA-X takes `a < b == c` (a result against an integer or a result),
    // `!=` and the orderings take none, and no result is a float or a string.
    for (condition, codes_) in [
        ("2 < 1 == 0", &[][..]),
        ("0 == 2 < 1", &[]),
        ("2 < 1 == 2 < 1", &[]),
        ("\"a\" contains \"b\" == 1", &[]),
        ("2 < 1 != 0", &["yara_type"]),
        ("0 != 2 == 1", &[]),
        ("2 < 1 < 3", &["yara_type"]),
        ("2 < 1 == 0.0", &["yara_type"]),
        ("2 < 1 == \"a\"", &["yara_type"]),
    ] {
        let source = format!("rule a {{ condition: {condition} }}");
        let mut found: Vec<String> = analyze_with(&source, &Context::default())
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect();
        found.sort();
        assert_eq!(found, codes_, "{condition}");
    }
}

#[test]
fn yara_x_syntax_is_taken_when_allowed() {
    for source in YARA_X_ONLY {
        let found = analyze_with(source, &Context::default()).diagnostics;
        assert!(
            found.iter().all(|d| d.severity != Severity::Error),
            "{source}: {found:?}"
        );
    }
}

/// Both profiles start at `refused`: an error naming the construct and the profile.
#[test]
fn yara_x_syntax_is_refused_by_both_profiles() {
    for profile in [Dialect::Harfanglab, Dialect::Bitdefender] {
        for source in YARA_X_ONLY {
            let found = analyze_with(source, &Context::for_profile(profile)).diagnostics;
            let hit: Vec<_> = found
                .iter()
                .filter(|d| d.code == "yara_x_only_syntax")
                .collect();
            assert!(
                !hit.is_empty(),
                "{source} under {}: {found:?}",
                profile.key()
            );
            assert!(
                hit.iter()
                    .all(|d| d.severity == E && d.message.contains(profile.display())),
                "{source}: {hit:?}"
            );
            assert!(!always_warning("yara_x_only_syntax"));
        }
    }
}

/// A constant comparison is folded to its value, not only to "constant": each
/// operator of the folding (`~`, `\`, `%`, `&`, `|`, `^`) gives the value
/// YARA-X's, so the warning says whether the comparison is always true or
/// always false.
#[test]
fn constant_folding_gives_each_operators_value() {
    for (condition, always) in [
        ("~0 == -1", "true"),
        ("~0 == 0", "false"),
        ("7 \\ 2 == 3", "true"),
        ("7 \\ 2 == 4", "false"),
        ("7 % 4 == 3", "true"),
        ("7 % 4 == 7", "false"),
        ("6 & 3 == 2", "true"),
        ("6 & 3 == 7", "false"),
        ("6 | 3 == 7", "true"),
        ("6 | 3 == 2", "false"),
        ("6 ^ 3 == 5", "true"),
        ("6 ^ 3 == 7", "false"),
        ("0 <= filesize", "true"),
        ("0 > filesize", "false"),
    ] {
        let source = format!("rule a {{ condition: {condition} }}");
        let messages: Vec<String> = analyze_with(&source, &Context::default())
            .diagnostics
            .into_iter()
            .filter(|d| d.code == "yara_suspicious_expression")
            .map(|d| d.message)
            .collect();
        assert_eq!(messages.len(), 1, "{condition}: {messages:?}");
        assert!(
            messages[0].contains(&format!("always {always}")),
            "{condition}: {messages:?}"
        );
    }
}

/// A field two or more levels after an index is the member it names (#4283):
/// yara-x-parser nests the access that follows an index, which read as bare
/// identifiers, `yara_undefined_identifier`.
#[test]
fn fields_after_an_index_are_members_at_any_depth() {
    let rule = |condition: &str| format!("import \"pe\"\nrule a {{ condition: {condition} }}");
    for condition in [
        "pe.signatures[0].signer_info.program_name == \"x\"",
        "pe.signatures[0].signer_info.digest_alg == \"sha256\"",
        "pe.signatures[0].certificates[0].issuer == \"x\"",
        "pe.signatures[0].signer_info.chain[0].subject contains \"x\"",
        "for any s in pe.signatures : ( s.signer_info.program_name == \"x\" )",
    ] {
        assert_eq!(codes(&rule(condition), &raw()), [], "{condition}");
    }
    // A call there is on the value reached (#4320).
    for condition in [
        "pe.signatures[0].valid_on(1)",
        "for any s in pe.signatures : ( s.valid_on(1) )",
    ] {
        assert_eq!(codes(&rule(condition), &raw()), [], "{condition}");
    }
    assert_eq!(
        codes(&rule("pe.signatures[0].signer_info.foo()"), &raw()),
        [("yara_unknown_module_member".to_string(), E)]
    );
    // Still checked: the member exists, and has its type.
    assert_eq!(
        codes(&rule("pe.signatures[0].signer_info.no_such == 1"), &raw()),
        [("yara_unknown_module_member".to_string(), E)]
    );
    assert_eq!(
        codes(
            &rule("pe.signatures[0].signer_info.program_name == 1"),
            &raw()
        ),
        [("yara_type".to_string(), E)]
    );
}

/// The text each `yara_engine_version` warning of `source` covers, each
/// asserted a warning. The engine warnings alone.
fn engine_warnings(source: &str, ctx: &Context) -> Vec<String> {
    analyze_with(source, ctx)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == "yara_engine_version")
        .map(|d| {
            assert_eq!(d.severity, W);
            source
                .lines()
                .nth(d.range.start.line as usize)
                .map(|l| {
                    l.chars()
                        .skip(d.range.start.character as usize)
                        .take((d.range.end.character - d.range.start.character) as usize)
                        .collect()
                })
                .unwrap_or_default()
        })
        .collect()
}

/// A HarfangLab rule of `imports`, `strings` and `condition`.
fn engine_rule(imports: &str, strings: &str, condition: &str) -> String {
    format!("{imports} rule a {{ meta: context = \"file\" {strings} condition: {condition} }}")
}

/// HarfangLab's agents run YARA 4.5, 4.3 or 4.2 (#4214): what YARA added
/// after 4.2 is the warning `yara_engine_version` there, and nowhere else.
#[test]
fn harfanglab_flags_what_yara_added_after_4_2() {
    let hl = Context::for_profile(Dialect::Harfanglab);
    let bd = Context::for_profile(Dialect::Bitdefender);
    let flagged: &[(&str, &str, &str, &str)] = &[
        // YARA 4.3's syntax (docs/writingrules.rst, 4.2.0 against 4.3.0).
        ("", "strings: $h = { F4 23 ~00 62 }", "$h", "~00"),
        ("", "strings: $h = { F4 23 ~?0 62 }", "$h", "~?0"),
        (
            "",
            "strings: $a1 = \"ab\" $a2 = \"cd\"",
            "any of ($a*) at 0",
            "any of ($a*) at 0",
        ),
        (
            "",
            "strings: $a = \"ab\"",
            "any of them at 0",
            "any of them at 0",
        ),
        (
            "import \"pe\"",
            "",
            "for any s in (\"a\", \"b\") : ( pe.imphash() == s )",
            "\"a\", \"b\"",
        ),
        // YARA 4.3's module and members (docs/modules/*.rst `versionadded`).
        ("import \"string\"", "", "true", "import \"string\""),
        (
            "import \"math\"",
            "",
            "math.to_string(1) == \"1\"",
            "to_string",
        ),
        (
            "import \"pe\"",
            "",
            "pe.import_rva(\"a\", \"b\") > 0",
            "import_rva",
        ),
        (
            "import \"pe\"",
            "",
            "pe.delayed_import_rva(\"a\", 1) > 0",
            "delayed_import_rva",
        ),
        (
            "import \"pe\"",
            "",
            "for any i in pe.import_details : ( for any f in i.functions : ( f.rva > 0 ) )",
            "rva",
        ),
        // The whole structure is 4.3's (4.2.3 declares `delay_import_details`):
        // one warning, at it, however deep the use.
        (
            "import \"pe\"",
            "",
            "for any i in pe.delayed_import_details : ( for any f in i.functions : ( f.rva > 0 ) )",
            "delayed_import_details",
        ),
        (
            "import \"pe\"",
            "",
            "pe.delayed_import_details[0].library_name == \"a\"",
            "delayed_import_details",
        ),
        // Members the docs' `versionadded` notes miss (libyara's modules,
        // v4.2.3 against v4.3.0).
        ("import \"elf\"", "", "elf.telfhash() == \"t\"", "telfhash"),
        (
            "import \"elf\"",
            "",
            "elf.import_md5() == \"m\"",
            "import_md5",
        ),
        (
            "import \"dotnet\"",
            "",
            "dotnet.number_of_classes > 0",
            "number_of_classes",
        ),
        (
            "import \"dotnet\"",
            "",
            "dotnet.classes[0].methods[0].name == \"Main\"",
            "classes",
        ),
        // YARA 4.4's (v4.3.0 against v4.4.0).
        ("import \"pe\"", "", "pe.export_details[0].rva > 0", "rva"),
        // YARA 4.5's: a `$_` string the condition does not use.
        ("", "strings: $_x = \"abcd\"", "true", "$_x"),
    ];
    for (imports, strings, condition, at) in flagged {
        let source = engine_rule(imports, strings, condition);
        assert_eq!(engine_warnings(&source, &hl), [*at], "{source}");
        assert_eq!(
            engine_warnings(&source, &bd),
            Vec::<String>::new(),
            "{source}"
        );
        assert_eq!(
            engine_warnings(&source, &raw()),
            Vec::<String>::new(),
            "{source}"
        );
    }
}

/// `yara_engine_version` names the HarfangLab agents that do not load the rule.
#[test]
fn harfanglab_engine_warnings_name_the_agents() {
    let hl = Context::for_profile(Dialect::Harfanglab);
    let message: Vec<String> = analyze_with(
        &engine_rule("", "strings: $h = { 4D 5A 90 ~00 }", "$h"),
        &hl,
    )
    .diagnostics
    .into_iter()
    .map(|d| d.message)
    .collect();
    assert_eq!(
        message,
        [
            "The not operator `~` in a hex string needs YARA 4.3: HarfangLab agents older than 3.7 that run YARA 4.2 do not load the rule"
        ]
    );
    // YARA 4.4's: every agent older than 3.7 lacks it.
    let message: Vec<String> = analyze_with(
        &engine_rule("import \"pe\"", "", "pe.export_details[0].rva > 0"),
        &hl,
    )
    .diagnostics
    .into_iter()
    .filter(|d| d.code == "yara_engine_version")
    .map(|d| d.message)
    .collect();
    assert_eq!(
        message,
        [
            "`pe.export_details[i].rva` needs YARA 4.4: HarfangLab agents older than 3.7 run YARA 4.3 or 4.2 and do not load the rule"
        ]
    );
}

/// What YARA 4.2 already has is no `yara_engine_version` on HarfangLab (#4214).
#[test]
fn harfanglab_takes_what_yara_4_2_has() {
    let hl = Context::for_profile(Dialect::Harfanglab);
    let clean: &[(&str, &str, &str)] = &[
        ("", "strings: $h = { F4 23 ?? 62 [2-4] ( 90 | 91 ) }", "$h"),
        ("", "strings: $a = \"ab\"", "$a at 0"),
        (
            "",
            "strings: $a1 = \"ab\" $a2 = \"cd\"",
            "any of ($a*) in (0..10)",
        ),
        ("", "strings: $a1 = \"ab\" $a2 = \"cd\"", "none of them"),
        ("", "", "for any i in (1, 2, 3) : ( i == 2 )"),
        (
            "import \"pe\"",
            "",
            "pe.imports(\"a\", \"b\") and pe.number_of_delayed_imports > 0",
        ),
        (
            "import \"pe\"",
            "",
            "for any i in pe.import_details : ( i.library_name == \"x\" )",
        ),
        (
            "import \"math\"",
            "",
            "math.abs(-1) == 1 and math.count(0, 0, 4) < 2",
        ),
        ("", "strings: $_x = \"abcd\"", "$_x"),
        ("", "strings: $_x = \"abcd\" $b = \"efgh\"", "any of them"),
        // What 4.2.3's modules already declare.
        (
            "import \"pe\"",
            "",
            "pe.export_details[0].name == \"a\" and pe.export_details[0].offset > 0",
        ),
        ("import \"elf\"", "", "elf.number_of_sections > 0"),
        ("import \"dotnet\"", "", "dotnet.number_of_resources > 0"),
    ];
    for (imports, strings, condition) in clean {
        let source = engine_rule(imports, strings, condition);
        assert_eq!(codes(&source, &hl), [], "{source}");
    }
}

/// A shift of 64 or more gives 0 in both directions, also for a negative
/// number; a shift of 63 does not yet (#4760). YARA-X 1.23.0 and libyara
/// match every one of these conditions.
#[test]
fn a_shift_of_64_or_more_gives_zero_also_for_a_negative_number() {
    const MIN: &str = "-9223372036854775807 - 1";
    // `(value, shift, value << shift, value >> shift)`
    let rows = [
        (-1, 63, MIN, "-1"),
        (-1, 64, "0", "0"),
        (-1, 65, "0", "0"),
        (-8, 63, "0", "-1"),
        (-8, 64, "0", "0"),
        (-8, 65, "0", "0"),
        (1, 63, MIN, "0"),
        (1, 64, "0", "0"),
        (1, 65, "0", "0"),
    ];
    for (value, by, left, right) in rows {
        for (op, expected) in [("<<", left), (">>", right)] {
            let source = format!("rule a {{ condition: ({value} {op} {by}) == {expected} }}");
            let found: Vec<String> = analyze_with(&source, &raw())
                .diagnostics
                .into_iter()
                .map(|d| d.message)
                .collect();
            assert_eq!(
                found,
                ["this comparison is always true: it does not depend on the scanned data"],
                "{source}"
            );
        }
    }
}

/// libyara splits a hex string at a jump whose upper bound is above 200, not
/// whose span is, and then wants an atom on both sides (#4761). The verdicts
/// are libyara's own (its warning "may slow down scanning").
#[test]
fn a_hex_jump_splits_the_string_by_its_upper_bound() {
    for (jump, warns) in [
        ("[200]", false),
        ("[2-200]", false),
        ("[201]", true),
        ("[100-201]", true),
        ("[150-300]", true),
        ("[0-300]", true),
        ("[300]", true),
        ("[300-]", true),
    ] {
        let source =
            format!("rule a {{ strings: $a = {{ 41 42 43 44 {jump} 00 00 }} condition: $a }}");
        let expected: &[(&str, Severity)] = if warns {
            &[("yara_slow_pattern", W)]
        } else {
            &[]
        };
        let expected: Vec<(String, Severity)> = expected
            .iter()
            .map(|&(code, severity)| (code.to_owned(), severity))
            .collect();
        assert_eq!(codes(&source, &raw()), expected, "{source}");
    }
}

/// One condition per rule of YARA-X 1.23.0's constant typing, each with the
/// wheel's verdict: whether it matches an empty scan (`Some`), or is refused
/// (`None`). `scripts/engine/oracles/yara/constants.py` compares thousands
/// more.
#[test]
fn constants_fold_as_yara_x_types_them() {
    const TRUE: Option<bool> = Some(true);
    const FALSE: Option<bool> = Some(false);
    let rows = [
        // Only the result of `+`, `-` and `*` has to fit its type.
        ("9223372036854775807 + 1 + -1 > 0", TRUE),
        ("9223372036854775807 * 2 * 0 == 0", TRUE),
        ("(18446744073709551615 + 1 + -1) & 1 == 1", TRUE),
        ("(9223372036854775807 + 1) - 1 > 0", None),
        // An unsigned operand makes the result unsigned: never negative.
        ("(9223372036854775807 - 0xFFFFFFFFFFFFFFFF) == 0", None),
        ("(0xFFFFFFFFFFFFFFFF & 1) - 2 < 0", None),
        ("(0xFFFFFFFFFFFFFFFF \\ 0xFFFFFFFFFFFFFFFF) - 2 < 0", None),
        ("(0xFFFFFFFFFFFFFFFF % 2) - 2 < 0", None),
        ("~0xFFFFFFFFFFFFFFFF - 1 < 0", None),
        ("(0xFFFFFFFFFFFFFFFF >> 63) - 2 < 0", None),
        // A negation is signed.
        ("-(1 % 0xFFFFFFFFFFFFFFFF) - 1 == -2", TRUE),
        // `>>` of an unsigned number shifts in zeros.
        ("(0xFFFFFFFFFFFFFFFF >> 1) == 9223372036854775807", TRUE),
        // `\\` and `%` read a negative operand as unsigned.
        (
            "(-1 \\ (0xFFFFFFFFFFFFFFFF & 2)) == 9223372036854775807",
            TRUE,
        ),
        ("(-1 % (0xFFFFFFFFFFFFFFFF & 2)) == 1", TRUE),
        // The shift is -48 read as unsigned: at least 64, not negative.
        (
            "(8 >> ((1 \\ 0xFFFFFFFFFFFFFFFF) ^ (0x10 - 64))) == 0",
            TRUE,
        ),
        ("(0xFFFFFFFFFFFFFFFF & 0) == 0", TRUE),
        ("(0xFFFFFFFFFFFFFFFF & 0) != 0", FALSE),
        // A negative shift is refused whatever is shifted.
        ("uint8(0) >> -1 == 0", None),
    ];
    for (condition, verdict) in rows {
        let source = format!("rule a {{ condition: {condition} }}");
        let found = analyze_with(&source, &raw()).diagnostics;
        let refused = found.iter().any(|d| d.severity == E);
        assert_eq!(refused, verdict.is_none(), "{condition}: {found:?}");
        if let Some(always) = verdict {
            let word = if always {
                "always true"
            } else {
                "always false"
            };
            assert!(
                found.len() == 1 && found[0].message.contains(word),
                "{condition}: {found:?}"
            );
        }
    }
}

/// An offset and a quantifier are at most `i64::MAX`, however they are
/// computed.
#[test]
fn an_unsigned_constant_above_i64_is_no_offset_or_quantifier() {
    for condition in [
        "$a at (0xFFFFFFFFFFFFFFFF | 0)",
        "$a in (0 .. (0xFFFFFFFFFFFFFFFF | 0))",
        "(0xFFFFFFFFFFFFFFFF | 0) of them",
        "18446744073709551615 of them",
    ] {
        let source = format!("rule a {{ strings: $a = \"abcd\" condition: {condition} }}");
        assert_eq!(
            codes(&source, &raw()),
            [("yara_number_out_of_range".to_owned(), E)],
            "{condition}"
        );
    }
}
