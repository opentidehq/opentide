//! The tree (highlighting, fields, hover) against libsinsp's parser tests:
//! inputs libsinsp accepts parse without an error.

use serde_json::Value;
use std::path::PathBuf;

#[test]
fn the_tree_accepts_what_libsinsp_accepts() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/libsinsp/parser.json");
    let doc: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let mut errors = Vec::new();
    let mut accepted = 0;
    for fx in doc["fixtures"].as_array().unwrap() {
        if fx["verdict"] != "accept" {
            continue;
        }
        accepted += 1;
        let input = fx["input"].as_str().unwrap();
        if opentide_falco::tree_has_error(input) {
            errors.push(input.to_string());
        }
    }
    assert!(accepted >= 370, "{accepted}");
    assert!(
        errors.is_empty(),
        "tree errors on libsinsp-accepted inputs: {errors:?}"
    );
}

/// A modifier is `oneof`, `anyof` or `allof`, a blank before and after it, and
/// a list or a list's name that is no boolean keyword after that. Any other
/// word after a value is a stray token, as libsinsp reads it (#1612).
#[test]
fn a_modifier_is_one_libsinsp_reads() {
    for (text, refused) in [
        ("proc.name = anyof (a, b)", false),
        ("proc.name = allof names", false),
        ("proc.name contains oneof (a)", false),
        ("proc.name = v alue", true),
        ("proc.name = oneo (a)", true),
        ("proc.name = anyofs (a)", true),
        ("proc.name = anyof(a)", true),
        ("proc.name =anyof (a)", true),
        ("proc.name = anyof not", true),
        ("proc.name = anyof or_list", true),
        ("proc.name = anyof and b", false),
    ] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
}

/// A field's argument is lexed where the last token ended: a blank after `[`
/// or before `]` is libsinsp's error (#1612).
#[test]
fn a_field_argument_has_no_blank_inside_its_brackets() {
    for (text, refused) in [
        ("evt.arg[0] = a", false),
        (r#"evt.arg["a b"] = a"#, false),
        ("evt.arg [0] = a", true),
        ("evt.arg[ 0] = a", true),
        ("evt.arg[0 ] = a", true),
        (r#"evt.arg[ "a"] = a"#, true),
        (r#"evt.arg["a" ] = a"#, true),
        ("evt.arg[ ] = a", true),
        ("getopt(proc.args, \"nt:\")[t ] = value", true),
    ] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
}

/// A quoted string whose escapes libsinsp's `unescape_str` cannot read is an
/// error, wherever a quoted string stands (#1612), but for one place:
/// libsinsp's `try_parse_list_expr` catches the failure of a list's first
/// item, after `lex_quoted_str` moved past the string, so a `)` touching it
/// closes an empty list. A blank or a `,` after it is still an error.
#[test]
fn a_quoted_string_with_an_escape_libsinsp_refuses_is_an_error() {
    for (text, refused) in [
        (r#"test.str = "a\"b""#, false),
        (r"test.str = 'a\'b'", false),
        (r#"test.str = "a\n\x41\\ ""#, false),
        (r#"test.str = 'mixed \"'"#, true),
        (r#"test.str = "mixed \'""#, true),
        (r#"test.str = "bad \(""#, true),
        (r#"test.str = "bad \x4""#, true),
        (r#"test.str = "bad \xzz""#, true),
        (r#"test.str["a\q"] = b"#, true),
        (r#"test.str in ("a", "b\q")"#, true),
        (r#"tolower("a\q") = b"#, true),
        (r#"test.str = tolower(("a\q"))"#, true),
        (r"test.str in ('a\q')", false),
        (r#"proc.name in ('a\"b')"#, false),
        (r#"proc.name in ("a\'b")"#, false),
        (r#"proc.name in ( "a\x4")"#, false),
        (r#"proc.name = anyof ("a\q")"#, false),
        (r#"proc.name in ("a\q" )"#, true),
        (r#"proc.name in ("a\q", c)"#, true),
        (r#"proc.name in (c, "a\q")"#, true),
        (r#"proc.name in ("a\q",)"#, true),
        (r#"test.str = join(",", ("a\q"))"#, true),
    ] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
}

/// A number operator takes one number or a transformer, and nothing that
/// touches it (#1612).
#[test]
fn a_number_operator_takes_one_number() {
    for (text, refused) in [
        ("test.num < 5", false),
        ("test.num >= -1.5e+3", false),
        ("test.num <= 0x1F", false),
        ("test.num > len(a.b)", false),
        ("test.num < +", true),
        ("test.num < 0x", true),
        ("test.num <= 0aB00AB", true),
        ("test.num < 5abc", true),
        ("test.num < 1e5", true),
        (r#"test.num < "5""#, true),
        ("test.num < abc", true),
    ] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
}

/// A word operator needs a blank after it (`lex_operator_list`); a symbol
/// does not (#1612).
#[test]
fn a_word_operator_needs_a_blank_after_it() {
    for (text, refused) in [
        ("a.b contains x", false),
        ("a.b contains\tx", false),
        ("a.b =x", false),
        ("a.b contains'x'", true),
        ("a.b icontains'bla'", true),
        ("evt.arg[0] contains/bin", true),
        ("a.b startswith(x)", true),
        ("a.b contains", true),
    ] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
}

/// `not` is a keyword with a blank or a `(` right after it; elsewhere it is a
/// macro's name, as libsinsp reads it (#1612).
#[test]
fn a_not_with_nothing_after_it_is_a_macro() {
    for (text, refused) in [
        ("a and not", false),
        ("not", false),
        ("a or not not", false),
        ("(a and not)", false),
        ("a and not b", false),
        ("a and not(b)", false),
        ("a and not\n", true),
        ("a and not.", true),
        ("a and notb", false),
    ] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
}

/// `exists` and the list operators are matched as prefixes of the word that
/// follows a field, as libsinsp lexes them, and `<` and `>` take a transformer
/// that touches them (#1612).
#[test]
fn an_operator_is_a_prefix_of_the_word_libsinsp_lexes() {
    for (text, refused) in [
        ("test.op existsand macro", false),
        ("a.a inv", false),
        ("a.a intersectsx", false),
        ("a.a pmatchx", false),
        ("some.field inval(test.field)", false),
        ("some.field <b64(test.field)", false),
        ("some.field >val(test.field)", false),
        ("a.a existsx", true),
        ("a.a inv.w", true),
        ("a.a x inv", true),
    ] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
}

/// `and` or `or` first is a tuning's fragment only with a blank or a `(` after
/// it (`check.rs`'s `leading_bool_op`); alone, it is a macro's name, as
/// libsinsp's `parse_check` reads it (#1612).
#[test]
fn an_and_alone_is_a_macro() {
    for (text, refused) in [("and", false), ("or", false), ("andx", false)] {
        assert_eq!(
            opentide_falco::debug_lower(text, true).is_err(),
            refused,
            "libsinsp: {text:?}"
        );
        assert_eq!(opentide_falco::tree_has_error(text), refused, "{text:?}");
    }
    assert!(opentide_falco::debug_parse("and").contains("macro_reference"));
    assert!(opentide_falco::debug_parse("and a").contains("append_fragment"));
}
