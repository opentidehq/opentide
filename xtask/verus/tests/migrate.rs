//! `cargo xtask verus-migrate` on small sources (#4116): what moves out of
//! `verus!`, what stays, and that what moves is plain Rust.

#![expect(
    clippy::string_slice,
    clippy::unwrap_used,
    reason = "a test: a panic is a failed test"
)]

use std::collections::BTreeSet;
use xtask_verus::migrate::{
    Migrated, Unit, Visible, migrate_files, migrate_scoped, migrate_source, with_hygiene,
};

const PRELUDE: &str = "use vstd::prelude::*;\n\n";

fn run(block: &str) -> Migrated {
    migrate_source(&format!("{PRELUDE}verus! {{\n\n{block}\n}} // verus!\n"))
        .unwrap_or_else(|error| panic!("{error:#}"))
}

/// The migrated text without the prelude.
fn out(block: &str) -> String {
    let migrated = run(block);
    migrated.text.strip_prefix(PRELUDE).unwrap().to_string()
}

/// What the file holds outside its `verus!` blocks must be plain Rust.
fn assert_plain_outside(text: &str) {
    let outside = text
        .split("verus! {")
        .enumerate()
        .map(|(at, part)| {
            if at == 0 {
                part.to_string()
            } else {
                part.split_once("} // verus!")
                    .map_or(String::new(), |(_, rest)| rest.to_string())
            }
        })
        .collect::<String>();
    syn::parse_file(&outside).unwrap_or_else(|error| panic!("{error}: {outside}"));
}

#[test]
fn a_named_result_and_a_one_clause_contract_are_one_attribute() {
    let text = out(
        "/// The byte.\npub fn byte(k: u8) -> (r: u8)\n    ensures\n        r == k,\n{\n    k\n}\n",
    );
    assert_eq!(
        text,
        "/// The byte.\n#[verus_spec(r => ensures r == k)]\npub fn byte(k: u8) -> u8 {\n    k\n}\n"
    );
}

#[test]
fn a_long_contract_keeps_its_lines() {
    let clause = "r == aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa + bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb + ccccccccccc";
    let text = out(&format!(
        "pub fn f(a: u8) -> (r: u8)\n    requires\n        a < 10,\n    ensures\n        {clause},\n{{\n    a\n}}\n"
    ));
    assert_eq!(
        text,
        format!(
            "#[verus_spec(r =>\n    requires\n        a < 10,\n    ensures\n        {clause},\n)]\npub fn f(a: u8) -> u8 {{\n    a\n}}\n"
        )
    );
}

#[test]
fn no_contract_is_verus_verify() {
    let text = out("fn helper(x: u8) -> u8 {\n    x\n}\n");
    assert_eq!(
        text,
        "#[verus_verify]\nfn helper(x: u8) -> u8 {\n    x\n}\n"
    );
}

#[test]
fn a_result_name_without_a_contract_is_dropped() {
    let text = out("fn helper(x: u8) -> (r: u8) {\n    x\n}\n");
    assert_eq!(
        text,
        "#[verus_verify]\nfn helper(x: u8) -> u8 {\n    x\n}\n"
    );
}

#[test]
fn a_loop_contract_is_an_attribute_on_the_loop() {
    let migrated = run(
        "pub fn count(n: usize) -> (r: usize)\n    ensures\n        r == n,\n{\n    let mut i = 0;\n    while i < n\n        invariant\n            i <= n,\n        decreases n - i,\n    {\n        i += 1;\n    }\n    i\n}\n",
    );
    assert!(migrated.loops);
    assert!(migrated.text.contains(
        "    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n, decreases n - i))]\n    while i < n {\n        i += 1;\n    }\n"
    ), "{}", migrated.text);
    assert_plain_outside(&migrated.text);
}

#[test]
fn a_long_loop_contract_keeps_its_lines() {
    let text = out(
        "fn f(n: usize, v: &Vec<u8>) {\n    let mut i = 0;\n    while i < n\n        invariant\n            i <= n,\n            n == v@.len() + 1000000000000000000000,\n            forall|k: int| 0 <= k < i ==> v@[k] == v@[k] + 100000000000000000000000000000000000,\n        decreases n - i,\n    {\n        i += 1;\n    }\n}\n",
    );
    assert!(
        text.contains(
            "    #[cfg_attr(verus_keep_ghost, verus_spec(\n        invariant\n            i <= n,\n"
        ),
        "{text}"
    );
    assert!(
        text.contains("        decreases n - i,\n    ))]\n    while i < n {\n"),
        "{text}"
    );
}

#[test]
fn a_short_loop_contract_is_one_line() {
    let text = out(
        "fn f(n: usize) {\n    let mut i = 0;\n    while i < n\n        invariant i <= n,\n        decreases n - i,\n    {\n        i += 1;\n    }\n}\n",
    );
    assert!(text.contains(
        "    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n, decreases n - i))]\n    while i < n {\n"
    ), "{text}");
}

#[test]
fn a_for_loop_and_a_loop_keep_their_heads() {
    let text = out(
        "fn f(v: &Vec<u8>) {\n    for x in it: v.iter()\n        invariant\n            true,\n    {\n        let _ = x;\n    }\n    loop\n        invariant\n            true,\n        decreases 1int,\n    {\n        break;\n    }\n}\n",
    );
    assert!(text.contains("verus_spec(it =>"), "{text}");
    assert!(text.contains("    for x in v.iter() {\n"), "{text}");
    assert!(text.contains("    loop {\n"), "{text}");
    assert_plain_outside(&text);
}

#[test]
fn ghost_statements_go_in_proof_macros() {
    let text = out(concat!(
        "fn f(a: u8) -> (r: u8)\n    ensures\n        r == a,\n{\n",
        "    let ghost g = a as int;\n",
        "    assert(g == a as int);\n",
        "    proof {\n        assert(true);\n    }\n",
        "    assert(forall|i: int| i == i) by {\n        assert(true);\n    }\n",
        "    a\n}\n"
    ));
    assert!(
        text.contains("    proof_decl! { let ghost g = a as int; }\n"),
        "{text}"
    );
    assert!(
        text.contains("    proof! { assert(g == a as int); }\n"),
        "{text}"
    );
    assert!(
        text.contains("    proof! {\n        assert(true);\n    }\n"),
        "{text}"
    );
    assert!(
        text.contains("    proof! {\n        assert(forall|i: int| i == i) by {\n            assert(true);\n        }\n    }\n"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn types_and_consts_are_verus_verify() {
    let text = out(concat!(
        "/// A mark.\npub const MARK: u8 = 7;\n\n",
        "/// A kind.\n#[derive(Debug, Clone, Copy)]\npub enum Kind {\n    A,\n    B,\n}\n\n",
        "struct Pair {\n    a: u8,\n    b: u8,\n}\n",
    ));
    assert_eq!(
        text,
        concat!(
            "/// A mark.\n#[verus_verify]\npub const MARK: u8 = 7;\n\n",
            "/// A kind.\n#[verus_verify]\n#[derive(Debug, Clone, Copy)]\npub enum Kind {\n    A,\n    B,\n}\n\n",
            "#[verus_verify]\nstruct Pair {\n    a: u8,\n    b: u8,\n}\n",
        )
    );
}

#[test]
fn an_impl_is_split_into_its_code_and_its_specs() {
    let text = out(concat!(
        "struct S {\n    n: u8,\n}\n\n",
        "impl S {\n",
        "    /// The value.\n    pub closed spec fn value(&self) -> int {\n        self.n as int\n    }\n\n",
        "    /// Reads it.\n    pub fn get(&self) -> (r: u8)\n        ensures\n            r as int == self.value(),\n    {\n        self.n\n    }\n}\n",
    ));
    assert_eq!(
        text,
        concat!(
            "#[verus_verify]\nstruct S {\n    n: u8,\n}\n\n",
            "#[verus_verify]\nimpl S {\n",
            "    /// Reads it.\n    #[verus_spec(r => ensures r as int == self.value())]\n    pub fn get(&self) -> u8 {\n        self.n\n    }\n}\n\n",
            "// The contract: what the code above is proved against. Ghost only, erased from a normal build.\n",
            "verus! {\n\n",
            "impl S {\n",
            "    /// The value.\n    pub closed spec fn value(&self) -> int {\n        self.n as int\n    }\n}\n\n",
            "} // verus!\n"
        )
    );
}

#[test]
fn verifier_attributes_become_verus_verify_arguments() {
    let text = out(concat!(
        "/// Trusted.\n#[verifier::external_body]\npub fn read(x: u8) -> (r: u8)\n    ensures\n        r == x,\n{\n    x\n}\n\n",
        "#[verifier::spinoff_prover]\n#[verifier::rlimit(20)]\nfn slow(x: u8) -> u8 {\n    x\n}\n",
    ));
    assert!(text.contains("/// Trusted.\n#[verus_verify(external_body)]\n#[verus_spec(r => ensures r == x)]\npub fn read(x: u8) -> u8 {"), "{text}");
    assert!(
        text.contains("#[verus_verify(spinoff_prover, rlimit(20))]\nfn slow(x: u8) -> u8 {"),
        "{text}"
    );
    assert!(!text.contains("verifier::"), "{text}");
}

#[test]
fn ghost_items_stay_in_one_contract_block_in_order() {
    let migrated = run(concat!(
        "/// Spec one.\npub open spec fn one() -> int {\n    1\n}\n\n",
        "fn code() -> u8 {\n    1\n}\n\n",
        "// A note on the lemma.\nproof fn lemma() {\n}\n\n",
        "use vstd::seq::Seq;\n",
    ));
    let text = migrated.text;
    assert_eq!(text.matches("verus! {").count(), 1, "{text}");
    let spec = text.find("pub open spec fn one").unwrap();
    let note = text.find("// A note on the lemma.").unwrap();
    let uses = text.find("use vstd::seq::Seq;").unwrap();
    assert!(text.find("fn code").unwrap() < text.find("verus! {").unwrap());
    assert!(spec < note && note < uses, "{text}");
    assert_plain_outside(&text);
}

#[test]
fn what_the_tool_cannot_write_stays_and_is_reported() {
    let migrated = run(concat!(
        "fn ghost_arg(x: u8, g: Tracked<int>) -> u8 {\n    x\n}\n\n",
        "fn view(v: &Vec<u8>) -> usize {\n    let n = v@.len();\n    v.len()\n}\n\n",
        "fn quantified(v: &Vec<u8>) {\n    let k = forall|i: int| i == i;\n}\n\n",
        "#[verus::internal(spec)]\nfn odd(x: u8) -> u8 {\n    x\n}\n\n",
        "struct WithGhost(u8, Ghost<int>);\n\n",
        "impl core::fmt::Display for WithGhost {\n    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n        Ok(())\n    }\n}\n\n",
        "fn fine() -> u8 {\n    1\n}\n",
    ));
    let why: Vec<(&str, &str)> = migrated
        .findings
        .iter()
        .map(|f| (f.what.as_str(), f.why.as_str()))
        .collect();
    assert!(
        why.iter()
            .any(|(w, y)| *w == "fn ghost_arg" && y.contains("Ghost")),
        "{why:?}"
    );
    assert!(
        why.iter()
            .any(|(w, y)| *w == "fn view" && y.contains("view")),
        "{why:?}"
    );
    assert!(
        why.iter()
            .any(|(w, y)| *w == "fn quantified" && y.contains("quantifier")),
        "{why:?}"
    );
    assert!(
        why.iter()
            .any(|(w, y)| *w == "fn odd" && y.contains("internal")),
        "{why:?}"
    );
    assert!(why.iter().any(|(w, _)| *w == "struct WithGhost"), "{why:?}");
    assert!(migrated.findings.iter().all(|f| !f.by_design), "{why:?}");
    let text = &migrated.text;
    // What stays is untouched, in the contract block; what moved is outside it.
    let block = text.find("verus! {").unwrap();
    assert!(text[block..].contains("fn ghost_arg(x: u8, g: Tracked<int>) -> u8 {"));
    assert!(text[block..].contains("let n = v@.len();"));
    assert!(text[..block].contains("#[verus_verify]\nfn fine() -> u8 {"));
    // `fine`, and the `Display` impl: a trait impl moves like any other.
    assert_eq!(migrated.moved, 2);
    assert_plain_outside(text);
}

#[test]
fn a_verifier_attribute_without_a_verify_argument_is_a_cfg_attr() {
    let text = out("#[verifier::loop_isolation(false)]\nfn f(x: u8) -> u8 {\n    x\n}\n");
    assert_eq!(
        text,
        "#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]\n#[verus_verify]\nfn f(x: u8) -> u8 {\n    x\n}\n"
    );
}

#[test]
fn comments_survive() {
    let text = out(concat!(
        "// Why this is here.\n",
        "/// Doc.\n",
        "fn f(a: u8) -> (r: u8)\n    ensures\n        // The contract's note.\n        r == a,\n{\n",
        "    // A step.\n    let b = a; // trailing\n    b\n}\n",
    ));
    assert!(
        text.starts_with("// Why this is here.\n/// Doc.\n#[verus_spec(r =>\n"),
        "{text}"
    );
    assert!(
        text.contains("        // The contract's note.\n        r == a,\n)]\n"),
        "{text}"
    );
    assert!(
        text.contains("    // A step.\n    let b = a; // trailing\n"),
        "{text}"
    );
}

#[test]
fn a_second_run_changes_nothing() {
    let first = run(concat!(
        "pub open spec fn s() -> int {\n    1\n}\n\n",
        "fn f(n: usize) -> (r: usize)\n    ensures\n        r == n,\n{\n    let mut i = 0;\n    while i < n\n        invariant\n            i <= n,\n        decreases n - i,\n    {\n        i += 1;\n    }\n    i\n}\n",
    ));
    let second = migrate_source(&first.text).unwrap();
    assert_eq!(second.text, first.text);
    assert_eq!(second.moved, 0);
}

#[test]
fn a_file_without_verus_is_untouched() {
    let text = "fn f() -> u8 {\n    1\n}\n";
    let migrated = migrate_source(text).unwrap();
    assert_eq!(migrated.text, text);
    assert_eq!(migrated.moved, 0);
}

#[test]
fn only_ghost_items_leave_the_block_where_it_is() {
    let text = format!(
        "{PRELUDE}verus! {{\n\npub open spec fn s() -> int {{\n    1\n}}\n\n}} // verus!\n"
    );
    let migrated = migrate_source(&text).unwrap();
    assert_eq!(migrated.text, text);
}

#[test]
fn two_blocks_share_one_contract_at_the_last() {
    let text = format!(
        "{PRELUDE}verus! {{\n\nspec fn a() -> int {{\n    1\n}}\n\nfn x() -> u8 {{\n    1\n}}\n\n}} // verus!\n\nfn plain() {{}}\n\nverus! {{\n\nspec fn b() -> int {{\n    2\n}}\n\nfn y() -> u8 {{\n    2\n}}\n\n}} // verus!\n"
    );
    let migrated = migrate_source(&text).unwrap();
    assert_eq!(
        migrated.text.matches("verus! {").count(),
        1,
        "{}",
        migrated.text
    );
    let contract = migrated.text.find("verus! {").unwrap();
    assert!(migrated.text[contract..].contains("spec fn a"));
    assert!(migrated.text[contract..].contains("spec fn b"));
    assert!(migrated.text[..contract].contains("fn plain() {}"));
    assert!(migrated.text[..contract].contains("fn x() -> u8"));
    assert!(migrated.text[..contract].contains("fn y() -> u8"));
}

#[test]
fn the_crate_root_gets_the_loop_attribute_once() {
    let root = "//! A crate.\n\n#![expect(missing_docs, reason = \"x\")]\n\nmod a;\n";
    let with = with_hygiene(root).unwrap();
    assert_eq!(
        with,
        "//! A crate.\n\n#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]\n#![expect(missing_docs, reason = \"x\")]\n\nmod a;\n"
    );
    assert_eq!(with_hygiene(&with), None);
    assert_eq!(
        with_hygiene("//! A crate.\n\nmod a;\n").unwrap(),
        "//! A crate.\n\n#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]\n\nmod a;\n"
    );
}

#[test]
fn an_indented_block_moves_inside_its_module() {
    let text = "mod m {\n    verus! {\n\n        fn f() -> u8 { 1 }\n\n        spec fn s() -> int { 1 }\n    }\n}\n";
    let migrated = migrate_source(text).unwrap();
    assert_eq!(
        migrated.text,
        "mod m {\n        #[verus_verify]\n        fn f() -> u8 { 1 }\n\n    // The contract: what the code above is proved against. Ghost only, erased from a normal build.\n    verus! {\n\n        spec fn s() -> int { 1 }\n\n    } // verus!\n}\n"
    );
    assert_plain_outside(&migrated.text);
    // Run again, nothing changes.
    let again = migrate_source(&migrated.text).unwrap();
    assert_eq!(again.text, migrated.text);
}

#[test]
fn blocks_of_two_modules_keep_their_ghost_items_in_their_own_module() {
    let text = "verus! {\nfn a() -> u8 { 1 }\nspec fn sa() -> int { 1 }\n}\nmod m {\n    verus! {\n        fn b() -> u8 { 2 }\n        spec fn sb() -> int { 2 }\n    }\n}\n";
    let migrated = migrate_source(text).unwrap();
    let outer = migrated.text.find("spec fn sa").unwrap();
    let inner = migrated.text.find("spec fn sb").unwrap();
    let module = migrated.text.find("mod m {").unwrap();
    assert!(outer < module && module < inner, "{}", migrated.text);
}

#[test]
fn verifier_attributes_external_derive_and_recursive_types() {
    let text = out(concat!(
        "#[verifier::external_derive]\n#[derive(Clone)]\nenum E {\n    A,\n}\n\n",
        "#[verifier::reject_recursive_types(T)]\nstruct S<T> {\n    t: T,\n}\n\n",
    ));
    assert!(
        text.contains("#[verus_verify(external_derive)]\n#[derive(Clone)]\nenum E"),
        "{text}"
    );
    assert!(
        text.contains("#[verus_verify(reject_recursive_types(T))]\nstruct S<T>"),
        "{text}"
    );
}

/// `verus_verify` refuses `external_body` or `external` beside `external_derive`, `rlimit`,
/// `spinoff_prover` or `ext_equal`: each of those is an attribute of its own.
#[test]
fn what_verus_verify_refuses_beside_an_external_attribute_is_written_apart() {
    for (external, apart) in [
        ("external_body", "external_derive"),
        ("external_body", "rlimit(20)"),
        ("external_body", "spinoff_prover"),
        ("external_body", "ext_equal"),
        ("external", "external_derive"),
    ] {
        let text = out(&format!(
            "#[verifier::{external}]\n#[verifier::{apart}]\n#[derive(Clone)]\nstruct Opaque(u8);\n"
        ));
        assert_eq!(
            text,
            format!(
                "#[verus_verify({external})]\n#[cfg_attr(verus_keep_ghost, verifier::{apart})]\n#[derive(Clone)]\nstruct Opaque(u8);\n"
            )
        );
    }
    // Written before the external attribute, on a function, beside a modifier that stays.
    let text = out(
        "#[verifier::rlimit(2)]\n#[verifier::external_body]\n#[verifier::accept_recursive_types(T)]\nfn f<T>() {}\n",
    );
    assert_eq!(
        text,
        "#[cfg_attr(verus_keep_ghost, verifier::rlimit(2))]\n#[verus_verify(external_body, accept_recursive_types(T))]\nfn f<T>() {}\n"
    );
}

/// The `hide`s that start a body are headers: together, in one `verus_exec_expr!`, first.
#[test]
fn the_hides_that_start_a_body_stay_together_in_one_exec_expr() {
    let text = out("fn g(x: u8) -> u8 {\n    // Folded.\n    hide(f);\n    hide(h);\n    x\n}\n");
    assert_eq!(
        text,
        "#[verus_verify]\nfn g(x: u8) -> u8 {\n    // Folded.\n    verus_exec_expr! { {\n        hide(f);\n        hide(h);\n    } };\n    x\n}\n"
    );
    let text = out("fn g(x: u8) -> u8 {\n    hide(f);\n    x\n}\n");
    assert_eq!(
        text,
        "#[verus_verify]\nfn g(x: u8) -> u8 {\n    verus_exec_expr! { { hide(f); } };\n    x\n}\n"
    );
}

/// A `hide` after another statement is no header, and a comment between two would be lost.
#[test]
fn a_hide_that_does_not_start_the_body_keeps_its_function() {
    for (body, why) in [
        (
            "    let y = 0;\n    hide(f);\n",
            "a `hide` statement that does not start the body, which `proof!` cannot hold",
        ),
        (
            "    hide(f);\n    // Why.\n    hide(h);\n",
            "a comment between two `hide` statements",
        ),
    ] {
        let migrated = run(&format!("fn g() {{\n{body}}}\n"));
        assert_eq!(migrated.moved, 0, "{body}");
        let found: Vec<&str> = migrated.findings.iter().map(|f| f.why.as_str()).collect();
        assert_eq!(found, [why], "{body}");
    }
}

#[test]
fn a_closure_contract_on_an_argument_is_an_attribute_on_the_closure() {
    // A long one, on a closure that starts its line.
    let text = out(concat!(
        "fn order(ts: &mut Vec<(u32, u32, usize)>) {\n",
        "    ts.sort_by_key(\n",
        "        |t: &(u32, u32, usize)| -> (k: (usize, u32, u32))\n",
        "            ensures\n",
        "                k == (t.2, t.0, t.1),\n",
        "            { (t.2, t.0, t.1) },\n",
        "    );\n",
        "}\n",
    ));
    assert_eq!(
        text,
        concat!(
            "#[verus_verify]\n",
            "fn order(ts: &mut Vec<(u32, u32, usize)>) {\n",
            "    ts.sort_by_key(\n",
            "        #[cfg_attr(verus_keep_ghost, verus_spec(k => ensures k == (t.2, t.0, t.1)))]\n",
            "        |t: &(u32, u32, usize)| -> (usize, u32, u32) { (t.2, t.0, t.1) },\n",
            "    );\n",
            "}\n",
        )
    );
    // A short one inside its line; a result with no name stays in the signature.
    let text = out("fn f() {\n    g(|x: u8| -> (r: u8) ensures r == x { x });\n}\n");
    assert_eq!(
        text,
        "#[verus_verify]\nfn f() {\n    g(#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == x))] |x: u8| -> u8 { x });\n}\n"
    );
    let text = out("fn f() {\n    s.g(1, |x: u8| -> u8 requires x > 0 { x });\n}\n");
    assert_eq!(
        text,
        "#[verus_verify]\nfn f() {\n    s.g(1, #[cfg_attr(verus_keep_ghost, verus_spec(requires x > 0))] |x: u8| -> u8 { x });\n}\n"
    );
    assert!(run("fn f() {\n    g(|x: u8| -> u8 ensures true { x });\n}\n").loops);
}

#[test]
fn a_closure_contract_bound_by_let_keeps_its_function() {
    let migrated = run("fn f() {\n    let key = |x: u8| -> (r: u8) ensures r == x { x };\n}\n");
    assert_eq!(migrated.moved, 0);
    let found: Vec<&str> = migrated.findings.iter().map(|f| f.why.as_str()).collect();
    assert_eq!(
        found,
        [
            "a closure with a contract that is not a call's argument (an attribute there needs a nightly feature): pass it inline, or name it as a `fn` (line 6)"
        ]
    );
}

/// `-> Ghost<T>` alone stays the return type: each `Ghost(..)` the body builds is in
/// `verus_exec_expr!`, the ghost parameter goes to `with`, and a call to a trait method,
/// which stays in `verus!`, is in Verus syntax.
#[test]
fn a_ghost_result_alone_and_a_trait_call_are_exec_exprs() {
    let migrated = run(concat!(
        "pub trait T {\n",
        "    fn read(&self, at: usize, Tracked(log): Tracked<&mut Seq<usize>>) -> u8;\n",
        "}\n\n",
        "pub fn walk_logged<O: T>(o: &O, n: usize, Tracked(log): Tracked<&mut Seq<usize>>) -> (walked: Ghost<int>)\n",
        "    ensures\n        walked@ == 0,\n{\n",
        "    let read = o.read(n, Tracked(&mut *log));\n",
        "    if read == 0 {\n        return Ghost(0);\n    }\n",
        "    T::read(o, n, Tracked(&mut *log));\n",
        "    Ghost(0)\n}\n",
    ));
    assert_eq!(
        migrated.text.strip_prefix(PRELUDE).unwrap(),
        concat!(
            "#[verus_spec(walked => with Tracked(log): Tracked<&mut Seq<usize>> ensures walked@ == 0)]\n",
            "pub fn walk_logged<O: T>(o: &O, n: usize) -> Ghost<int> {\n",
            "    let read = verus_exec_expr!(o.read(n, Tracked(&mut *log)));\n",
            "    if read == 0 {\n        return verus_exec_expr!(Ghost(0));\n    }\n",
            "    verus_exec_expr!(T::read(o, n, Tracked(&mut *log)));\n",
            "    verus_exec_expr!(Ghost(0))\n}\n\n",
            "// The contract: what the code above is proved against. Ghost only, erased from a normal build.\n",
            "verus! {\n\n",
            "pub trait T {\n    fn read(&self, at: usize, Tracked(log): Tracked<&mut Seq<usize>>) -> u8;\n}\n\n",
            "} // verus!\n",
        )
    );
    assert_eq!(migrated.moved, 1);
}

/// A call with a ghost argument to a name no trait declares so is not written.
#[test]
fn a_call_with_a_ghost_argument_to_no_known_function_keeps_its_caller() {
    for declared in [
        "",
        "pub trait T {\n    fn read(&self, Tracked(l): Tracked<u8>);\n}\n\n",
    ] {
        let migrated = run(&format!(
            "{declared}fn f<O: T>(o: &O) {{\n    o.read(1, Tracked(2));\n}}\n"
        ));
        assert_eq!(migrated.moved, 0, "{declared}");
    }
}

#[test]
fn broadcast_use_in_a_body_is_a_proof_statement() {
    let text =
        out("fn f(x: u8) -> u8 {\n    broadcast use vstd::seq::group_seq_axioms;\n    x\n}\n");
    assert!(
        text.contains("proof! { broadcast use vstd::seq::group_seq_axioms; }"),
        "{text}"
    );
}

#[test]
fn an_associated_const_moves_with_its_impl() {
    let text = out(
        "struct S(u8);\n\nimpl S {\n    const CAP: usize = 512;\n\n    spec fn s(&self) -> int { 1 }\n}\n",
    );
    assert!(
        text.contains("#[verus_verify]\nimpl S {\n    const CAP: usize = 512;\n}"),
        "{text}"
    );
    assert!(
        text[text.find("verus! {").unwrap()..].contains("spec fn s"),
        "{text}"
    );
}

#[test]
fn a_ghost_field_is_cfg_and_its_literal_goes_in_proof_with() {
    let text = out(concat!(
        "struct Members {\n    n: u8,\n    /// The pushes (ghost).\n    #[cfg_attr(not(verus_keep_ghost), expect(dead_code, reason = \"ghost\"))]\n    entries: Ghost<Seq<u8>>,\n}\n\n",
        "impl Members {\n    spec fn wf(&self) -> bool { true }\n\n",
        "    fn new() -> (r: Members)\n        ensures r.wf(),\n    {\n        Members { n: 0, entries: Ghost(Seq::empty()) }\n    }\n\n",
        "    fn push(&mut self, v: u8) {\n        self.n = v;\n        self.entries = Ghost(self.entries@.push(v));\n    }\n}\n",
    ));
    assert!(
        text.contains("/// The pushes (ghost).\n    #[cfg(verus_keep_ghost_body)]\n    entries: Ghost<Seq<u8>>,"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { entries: Ghost(Seq::empty()) }\n        Members { n: 0 }"),
        "{text}"
    );
    assert!(
        text.contains("proof! { self.entries = Ghost(self.entries@.push(v)); }"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn ghost_parameters_become_a_with_clause_and_their_calls_proof_with() {
    let text = out(concat!(
        "fn scan(x: u8, Ghost(t): Ghost<Seq<u8>>, y: u8, Ghost(k): Ghost<int>) -> (r: u8)\n    requires t.len() == 0,\n    ensures r == x,\n{\n    x\n}\n\n",
        "fn call(x: u8) -> u8 {\n    let ghost t = Seq::<u8>::empty();\n    let a = scan(x, Ghost(t), 1, Ghost(0));\n    scan(a, Ghost(t), 3, Ghost(2))\n}\n",
    ));
    assert!(
        text.contains("#[verus_spec(r =>\n    with\n        Ghost(t): Ghost<Seq<u8>>,\n        Ghost(k): Ghost<int>\n    requires t.len() == 0,\n    ensures r == x,\n)]\nfn scan(x: u8, y: u8) -> u8 {"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { Ghost(t), Ghost(0) }\n    let a = scan(x, 1);"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn a_caller_that_stays_keeps_the_function_it_passes_ghosts_to() {
    let migrated = run(concat!(
        "fn scan(x: u8, Ghost(t): Ghost<Seq<u8>>) -> u8 {\n    x\n}\n\n",
        "#[verus::internal(spec)]\nfn caller(x: u8) -> u8 {\n    scan(x, Ghost(Seq::empty()))\n}\n",
    ));
    let text = &migrated.text;
    let block = text.find("verus! {").unwrap();
    assert!(
        text[block..].contains("fn scan(x: u8, Ghost(t): Ghost<Seq<u8>>) -> u8 {"),
        "{text}"
    );
    assert!(
        text[block..].contains("scan(x, Ghost(Seq::empty()))"),
        "{text}"
    );
    assert_eq!(migrated.moved, 0);
}

#[test]
fn a_call_in_the_world_keeps_the_function_it_passes_ghosts_to() {
    let own = format!(
        "{PRELUDE}verus! {{\n\nfn scan(x: u8, Ghost(t): Ghost<Seq<u8>>) -> u8 {{\n    x\n}}\n\n}}\n"
    );
    let world = format!(
        "{PRELUDE}verus! {{\n\nfn other(x: u8) -> u8 {{\n    scan(x, Ghost(Seq::empty()))\n}}\n\n}}\n"
    );
    let alone = migrate_files(&[&own], &[]).unwrap();
    assert_eq!(alone[0].moved, 1);
    let with_world = migrate_files(&[&own], &[&world]).unwrap();
    assert_eq!(with_world[0].moved, 0);
    assert!(
        with_world[0]
            .text
            .contains("fn scan(x: u8, Ghost(t): Ghost<Seq<u8>>) -> u8 {")
    );
}

#[test]
fn a_ghost_counter_parameter_is_a_tracked_reference_in_the_with_clause() {
    let text = out(concat!(
        "fn count(x: u8, reads: &mut Ghost<int>) -> (r: u8)\n    ensures\n        final(reads)@ == old(reads)@ + 1,\n{\n    *reads = Ghost(reads@ + 1);\n    x\n}\n\n",
        "fn twice(x: u8, reads: &mut Ghost<int>) -> (r: u8)\n    ensures\n        final(reads)@ == old(reads)@ + 2,\n{\n    let a = count(x, reads);\n    count(a, reads)\n}\n\n",
        "fn top(x: u8) -> u8 {\n    let mut reads: Ghost<int> = Ghost(0);\n    let r = twice(x, &mut reads);\n    reads = Ghost(reads@ + 1);\n    r\n}\n",
    ));
    assert!(
        text.contains("#[verus_spec(r =>\n    with\n        Tracked(reads): Tracked<&mut Ghost<int>>\n    ensures\n        final(reads)@ == old(reads)@ + 1,\n)]\nfn count(x: u8) -> u8 {"),
        "{text}"
    );
    assert!(
        text.contains("proof! { *reads = Ghost(reads@ + 1); }\n    x"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { Tracked(reads) }\n    let a = count(x);"),
        "{text}"
    );
    assert!(
        text.contains("proof_decl! { let tracked mut reads: Ghost<int> = Ghost(0); }"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { Tracked(&mut reads) }\n    let r = twice(x);"),
        "{text}"
    );
    assert!(
        text.contains("proof! { reads = Ghost(reads@ + 1); }"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn a_ghost_result_is_an_output_of_the_with_clause() {
    let text = out(concat!(
        "fn word(b: &[u8], i: usize) -> (r: (usize, Ghost<int>))\n    ensures\n        r.0 <= b@.len(),\n        r.1@ <= 1,\n{\n    if i > 3 {\n        return (i, Ghost(1));\n    }\n    (i + 1, Ghost(0))\n}\n\n",
        "fn caller(b: &[u8]) -> usize {\n    let (end, Ghost(cost)) = word(b, 0);\n    let (end2, _) = word(b, end);\n    end2\n}\n",
    ));
    assert!(
        text.contains("#[verus_spec(r =>\n    with\n        -> r_ghost: Ghost<int>\n    ensures\n        r <= b@.len(),\n        r_ghost@ <= 1,\n)]\nfn word(b: &[u8], i: usize) -> usize {"),
        "{text}"
    );
    assert!(
        text.contains("return { proof_with! { |= Ghost(1) } i };"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { |= Ghost(0) }\n    i + 1\n}"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { => Ghost(cost) }\n    let end = word(b, 0);"),
        "{text}"
    );
    assert!(text.contains("    let end2 = word(b, end);"), "{text}");
    assert_plain_outside(&text);
}

#[test]
fn a_ghost_result_with_several_values_keeps_the_exec_ones() {
    let text = out(
        "fn phrase(b: &[u8]) -> (r: (bool, usize, Ghost<int>))\n    ensures\n        r.0 == (r.1 == 0),\n        r.2@ == 1,\n{\n    (true, 0, Ghost(1))\n}\n",
    );
    assert!(
        text.contains("fn phrase(b: &[u8]) -> (bool, usize) {"),
        "{text}"
    );
    assert!(
        text.contains("r.0 == (r.1 == 0),\n        r_ghost@ == 1,"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { |= Ghost(1) }\n    (true, 0)\n}"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn a_trait_impl_moves_whole_or_stays_whole() {
    let text = out(concat!(
        "struct V { m: u32 }\n\n",
        "impl PartialOrd for V {\n    fn partial_cmp(&self, other: &Self) -> (r: Option<Ordering>)\n        ensures\n            r == Some(Ordering::Less),\n    {\n        None\n    }\n}\n\n",
        "impl Spec for V {\n    open spec fn s(&self) -> bool { true }\n    fn e(&self) -> u8 { 0 }\n}\n",
    ));
    assert!(
        text.contains("#[verus_verify]\nimpl PartialOrd for V {\n    #[verus_spec(r => ensures r == Some(Ordering::Less))]\n    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {"),
        "{text}"
    );
    let block = text.find("verus! {").unwrap();
    assert!(text[block..].contains("impl Spec for V {"), "{text}");
    assert!(text[block..].contains("fn e(&self) -> u8 { 0 }"), "{text}");
    assert_plain_outside(&text);
}

#[test]
fn the_exec_part_of_a_ghost_result_is_its_field_zero() {
    let text = out(concat!(
        "fn word(i: usize) -> (r: (usize, Ghost<int>))\n    ensures\n        r.0 == i,\n{\n    let reads: Ghost<int> = Ghost(0);\n    (i, reads)\n}\n\n",
        "fn plain(i: usize) -> usize {\n    word(i).0\n}\n",
    ));
    assert!(
        text.contains("proof_with! { |= reads }\n    i\n}"),
        "{text}"
    );
    assert!(
        text.contains("fn plain(i: usize) -> usize {\n    word(i)\n}"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn a_ghost_parameter_bound_by_name_keeps_its_name_and_type() {
    let text = out(concat!(
        "fn seek(x: u8, g: Ghost<int>) -> (r: u8)\n    requires\n        g@ > 0,\n{\n    x\n}\n\n",
        "fn call(x: u8) -> u8 {\n    seek(x, Ghost(3))\n}\n",
    ));
    assert!(
        text.contains("#[verus_spec(r => with Tracked(g): Tracked<Ghost<int>> requires g@ > 0)]\nfn seek(x: u8) -> u8 {"),
        "{text}"
    );
    assert!(
        text.contains("proof_with! { Tracked(Ghost(3)) }\n    seek(x)"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn a_name_is_read_in_the_crates_that_see_it_only() {
    let callee = format!(
        "{PRELUDE}verus! {{\n\nfn scan(x: u8, reads: &mut Ghost<int>) -> u8 {{\n    x\n}}\n\n}}\n"
    );
    // A sibling crate has a `scan` of its own, called with a ghost argument
    // from code that stays: it is not this crate's.
    let sibling = format!(
        "{PRELUDE}verus! {{\n\nfn other(x: u8, reads: &mut Ghost<int>) -> u8 {{\n    scan(x, reads)\n}}\n\n}}\n"
    );
    let texts = [Unit {
        krate: "a",
        text: &callee,
    }];
    let world = [Unit {
        krate: "b",
        text: &sibling,
    }];
    let mut visible = Visible::new();
    visible.insert("a".into(), BTreeSet::new());
    visible.insert("b".into(), BTreeSet::new());
    assert_eq!(
        migrate_scoped(&texts, &world, &visible).unwrap()[0].moved,
        1
    );
    visible.insert("b".into(), BTreeSet::from(["a".to_string()]));
    assert_eq!(
        migrate_scoped(&texts, &world, &visible).unwrap()[0].moved,
        0
    );
}

#[test]
fn the_expect_a_ghost_counter_needed_goes_with_it() {
    let text = out(concat!(
        "#[cfg_attr(\n    not(verus_keep_ghost),\n    expect(unused_variables, reason = \"ghost: only the proof reads the count\")\n)]\n",
        "fn count(x: u8, reads: &mut Ghost<int>) -> u8 {\n    x\n}\n",
    ));
    assert!(!text.contains("unused_variables"), "{text}");
}

#[test]
fn a_call_to_a_function_with_ghost_parameters_that_stays_keeps_its_caller() {
    let own = format!(
        "{PRELUDE}verus! {{\n\nfn caller(x: u8, reads: &mut Ghost<int>) -> u8 {{\n    callee(x, reads)\n}}\n\n}}\n"
    );
    let world = format!(
        "{PRELUDE}verus! {{\n\nfn callee(x: u8, reads: &mut Ghost<int>) -> u8 {{\n    x\n}}\n\n}}\n"
    );
    let alone = migrate_files(&[&own], &[]).unwrap();
    // Nothing says `callee` takes a ghost: the call would leave `reads`, which a normal
    // build does not have.
    assert_eq!(whys(&alone[0]), [("fn caller", READS_LEFT)]);
    let with_world = migrate_files(&[&own], &[&world]).unwrap();
    assert_eq!(with_world[0].moved, 0);
    assert_eq!(
        whys(&with_world[0]),
        [(
            "fn caller",
            "ghost parameters, and a caller that stays in `verus!` (or elsewhere) passes them"
        )]
    );
    assert!(
        with_world[0]
            .text
            .contains("fn caller(x: u8, reads: &mut Ghost<int>) -> u8 {"),
        "{}",
        with_world[0].text
    );
}

#[test]
fn invariant_except_break_follows_invariant_in_a_loop_attribute() {
    let text = out(
        "fn f(n: usize) -> usize {\n    let mut i = 0;\n    while i < n\n        invariant_except_break\n            i <= n,\n        invariant\n            i < 100,\n            n < 200,\n        decreases n - i,\n    {\n        i += 1;\n    }\n    i\n}\n",
    );
    assert!(
        text.contains("invariant\n            i < 100,\n            n < 200,\n        invariant_except_break\n            i <= n,\n        decreases n - i,"),
        "{text}"
    );
    assert_plain_outside(&text);
}

#[test]
fn an_enum_read_with_arrow_accessors_stays() {
    let text = out(
        "pub enum Plan {\n    Whole,\n    Cut { kept: usize },\n}\n\n\
        pub fn f(p: Plan) -> (r: usize)\n    ensures p is Cut ==> r == p->Cut_kept,\n{\n    0\n}\n",
    );
    assert!(text.contains("pub enum Plan"), "{text}");
    assert!(
        !text.contains("#[verus_verify]\npub enum Plan"),
        "an enum read with `->` stays in verus!: {text}"
    );
}

#[test]
fn the_semicolon_expect_for_a_proof_block_goes_with_the_move() {
    let text = out(concat!(
        "#[expect(\n    clippy::semicolon_if_nothing_returned,\n    reason = \"Verus expands a proof block to a statement\"\n)]\n",
        "fn f(x: u8) {\n    proof {\n        assert(true);\n    }\n}\n",
    ));
    assert!(!text.contains("semicolon_if_nothing_returned"), "{text}");
    let kept = out(concat!(
        "#[expect(clippy::semicolon_if_nothing_returned, reason = \"another reason\")]\n",
        "fn f(x: u8) {\n    x;\n}\n",
    ));
    assert!(kept.contains("semicolon_if_nothing_returned"), "{kept}");
}

#[test]
fn a_call_with_ghost_arguments_inside_an_expression_stays() {
    // An attribute on an expression is `stmt_expr_attributes`, which a normal
    // build does not have, and a call that may not run (after a `&&`) cannot
    // go into a `let` before the statement: the caller stays, and with it the
    // callee.
    let text = out(concat!(
        "fn scan(x: u8, Ghost(t): Ghost<Seq<u8>>) -> u8 {\n    x\n}\n\n",
        "fn call(x: u8) -> u8 {\n    let ghost t = Seq::<u8>::empty();\n    if x > 0 && scan(x, Ghost(t)) == 1 {\n        return 1;\n    }\n    x\n}\n",
    ));
    assert!(!text.contains("verus_spec(with"), "{text}");
    assert!(
        text.contains("if x > 0 && scan(x, Ghost(t)) == 1 {"),
        "{text}"
    );
}

#[test]
fn a_struct_of_spec_types_stays_in_verus() {
    // A spec-only record (`int` and `Seq` fields, read by spec functions): a
    // normal build has no such types, so it cannot leave `verus!`.
    let text = out(concat!(
        "struct Step {\n    j: int,\n    stack: Seq<u8>,\n}\n\n",
        "spec fn at(s: Step) -> int {\n    s.j\n}\n",
    ));
    let block = text.find("verus! {").unwrap();
    assert!(text[block..].contains("struct Step {"), "{text}");
    assert!(!text[..block].contains("struct Step"), "{text}");
}

#[test]
fn a_ghost_field_borrowed_by_code_that_stays_keeps_its_struct() {
    // `bad` stays (a ghost argument after a `&&`), and borrows the
    // ghost field `reads` for a callee: a normal build compiles `bad`, so the
    // field cannot be gated out of `S`.
    let text = out(concat!(
        "struct S {\n    n: u8,\n    reads: Ghost<int>,\n}\n\n",
        "fn take(r: &mut Ghost<int>) -> u8 {\n    1\n}\n\n",
        "fn probe(x: u8, Ghost(t): Ghost<int>) -> u8 {\n    x\n}\n\n",
        "fn bad(s: &mut S) -> u8 {\n    if s.n > 0 && probe(1, Ghost(0)) == 1 {\n        return 1;\n    }\n    take(&mut s.reads)\n}\n",
    ));
    let block = text.find("verus! {").unwrap();
    assert!(text[block..].contains("struct S {"), "{text}");
    assert!(!text.contains("verus_keep_ghost_body"), "{text}");
}

#[test]
fn a_ghost_field_assigned_outside_a_proof_by_code_that_stays_keeps_its_struct() {
    let text = out(concat!(
        "struct S {\n    n: u8,\n    reads: Ghost<int>,\n}\n\n",
        "fn probe(x: u8, Ghost(t): Ghost<int>) -> u8 {\n    x\n}\n\n",
        "fn bad(s: &mut S) -> u8 {\n    if s.n > 0 && probe(1, Ghost(0)) == 1 {\n        return 1;\n    }\n    s.reads = Ghost(1);\n    s.n\n}\n",
    ));
    let block = text.find("verus! {").unwrap();
    assert!(text[block..].contains("struct S {"), "{text}");
}

#[test]
fn a_ghost_field_named_only_in_a_proof_or_a_contract_does_not_keep_its_struct() {
    let text = out(concat!(
        "struct S {\n    n: u8,\n    reads: Ghost<int>,\n}\n\n",
        "fn probe(x: u8, Ghost(t): Ghost<int>) -> u8 {\n    x\n}\n\n",
        "fn bad(s: &mut S) -> (r: u8)\n    ensures s.reads@ == 1,\n{\n    if s.n > 0 && probe(1, Ghost(0)) == 1 {\n        return 1;\n    }\n    proof {\n        assert(s.reads@ >= 0);\n    }\n    s.n\n}\n",
    ));
    let block = text.find("verus! {").unwrap();
    assert!(!text[block..].contains("struct S {"), "{text}");
}

#[test]
fn a_ghost_result_that_is_not_a_name_is_bound_before_its_exit() {
    let text = out(
        "fn cut(i: usize, p: usize) -> (r: (usize, Ghost<int>))\n    ensures r.1@ == (i - p) as int,\n{\n    if i == 0 {\n        return (0, Ghost((i - p) as int));\n    }\n    (i, Ghost((i - p) as int))\n}\n",
    );
    assert!(
        text.contains(
            "return { proof_decl! { let ghost ghost_out = (i - p) as int; } proof_with! { |= Ghost(ghost_out) } 0 };"
        ),
        "{text}"
    );
    assert!(
        text.contains(
            "proof_decl! { let ghost ghost_out = (i - p) as int; }\n    proof_with! { |= Ghost(ghost_out) }\n    i\n}"
        ),
        "{text}"
    );
}

#[test]
fn another_crates_field_of_the_same_name_does_not_keep_a_private_ghost_field() {
    let own = format!(
        "{PRELUDE}verus! {{\n\npub struct Memo {{\n    n: usize,\n    reads: Ghost<int>,\n}}\n\nimpl Memo {{\n    pub fn new() -> (r: Self) {{\n        Memo {{ n: 0, reads: Ghost(0) }}\n    }}\n}}\n\n}}\n"
    );
    // Another crate names a `reads` and builds a `Memo`: its own, whose field
    // is not this one's, since this one's are private.
    let other = format!(
        "{PRELUDE}verus! {{\n\nfn f(m: &mut Other) -> usize {{\n    m.reads = Ghost(1);\n    m.n\n}}\n\nfn g() -> Memo {{\n    Memo {{ n: 0, reads: Ghost(0) }}\n}}\n\n}}\n"
    );
    let texts = [Unit {
        krate: "a",
        text: &own,
    }];
    let world = [Unit {
        krate: "b",
        text: &other,
    }];
    let mut visible = Visible::new();
    visible.insert("a".into(), BTreeSet::new());
    visible.insert("b".into(), BTreeSet::from(["a".to_string()]));
    let moved = migrate_scoped(&texts, &world, &visible).unwrap();
    assert!(
        moved[0].text.contains("#[verus_verify]\npub struct Memo"),
        "{}",
        moved[0].text
    );
    // With the fields public the other crate's literal builds this one.
    let public = own.replace(
        "    n: usize,\n    reads:",
        "    pub n: usize,\n    pub reads:",
    );
    let texts = [Unit {
        krate: "a",
        text: &public,
    }];
    let kept = migrate_scoped(&texts, &world, &visible).unwrap();
    assert!(kept[0].text.contains("pub struct Memo"), "{}", kept[0].text);
    assert!(
        !kept[0].text.contains("#[verus_verify]\npub struct Memo"),
        "{}",
        kept[0].text
    );
}

#[test]
fn a_semicolon_expect_among_other_lints_loses_only_that_lint() {
    let text = out(concat!(
        "#[expect(\n    clippy::too_many_lines,\n    clippy::semicolon_if_nothing_returned,\n    reason = \"the proof blocks are most of it\"\n)]\n",
        "fn f(x: u8) -> u8 {\n    proof {\n        assert(x == x);\n    }\n    x\n}\n",
    ));
    assert!(text.contains("clippy::too_many_lines"), "{text}");
    assert!(!text.contains("semicolon_if_nothing_returned"), "{text}");
}

const COUNT: &str = "fn count(x: u8, reads: &mut Ghost<int>) -> u8 {\n    x\n}\n\n";

#[test]
fn a_call_with_ghost_arguments_that_a_statement_evaluates_first_is_taken_out_into_a_let() {
    let text = out(&format!(
        "{COUNT}fn caller(x: u8) -> u8 {{\n    let mut reads: Ghost<int> = Ghost(0);\n    let y = match count(x, &mut reads) {{\n        0 => 1,\n        _ => 2,\n    }};\n    let mut z = 0;\n    z = count(y, &mut reads);\n    if z == count(x, &mut reads) {{\n        z = 1;\n    }}\n    let w = x + count(z, &mut reads);\n    z + w\n}}\n"
    ));
    for want in [
        "proof_with! { Tracked(&mut reads) }\n    let call_1 = count(x);\n    let y = match call_1 {",
        "let call_2 = count(y);\n    z = call_2;",
        "let call_3 = count(x);\n    if z == call_3 {",
        "let call_4 = count(z);\n    let w = x + call_4;",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    assert_plain_outside(&text);
}

#[test]
fn a_call_with_ghost_arguments_that_may_not_run_or_follows_an_effect_stays_put() {
    // Only the second operand of `&&` runs when the first holds; a call
    // before it in the same statement has an effect it must follow.
    for body in [
        "if x > 0 && count(x, &mut reads) > 0 {\n        1\n    } else {\n        0\n    }",
        "let n = other(x) + count(x, &mut reads);\n    n",
    ] {
        let text = out(&format!(
            "{COUNT}fn other(x: u8) -> u8 {{\n    x\n}}\n\nfn caller(x: u8) -> u8 {{\n    let mut reads: Ghost<int> = Ghost(0);\n    {body}\n}}\n"
        ));
        assert!(
            text.contains("fn caller(x: u8) -> u8 {\n    let mut reads: Ghost<int> = Ghost(0);"),
            "{text}"
        );
        assert!(!text.contains("call_1"), "{text}");
    }
}

#[test]
fn an_impl_of_ghost_items_with_attributes_stays_by_design() {
    let migrated = run(concat!(
        "pub struct Index<'a> {\n    text: &'a str,\n}\n\n",
        "#[expect(clippy::elidable_lifetime_names, reason = \"Verus names it\")]\n",
        "impl<'a> Index<'a> {\n    #[verifier::type_invariant]\n    spec fn wf(self) -> bool {\n        true\n    }\n\n",
        "    pub closed spec fn text(&self) -> Seq<char> {\n        self.text@\n    }\n}\n",
    ));
    let finding = migrated
        .findings
        .iter()
        .find(|f| f.what.starts_with("impl"))
        .unwrap();
    assert!(finding.by_design, "{finding:?}");
    assert_eq!(finding.why, "an impl of ghost items alone");
}

#[test]
fn an_impl_with_attributes_and_an_exec_fn_stays_and_is_reported() {
    let migrated = run(concat!(
        "pub struct Index<'a> {\n    text: &'a str,\n}\n\n",
        "#[expect(clippy::elidable_lifetime_names, reason = \"Verus names it\")]\n",
        "impl<'a> Index<'a> {\n    spec fn wf(self) -> bool {\n        true\n    }\n\n",
        "    pub fn len(&self) -> usize {\n        self.text.len()\n    }\n}\n",
    ));
    let finding = migrated
        .findings
        .iter()
        .find(|f| f.what.starts_with("impl"))
        .unwrap();
    assert!(!finding.by_design, "{finding:?}");
    assert_eq!(finding.why, "an impl with attributes");
}

/// A free fn written `exec` moves as a plain one does, without the keyword.
#[test]
fn a_free_fn_written_exec_moves() {
    let migrated = run("pub exec fn len(x: u8) -> u8 {\n    x\n}\n");
    assert_eq!(migrated.moved, 1, "{:?}", migrated.findings);
    assert!(
        migrated.text.contains("pub fn len(x: u8) -> u8 {"),
        "{}",
        migrated.text
    );
    assert!(!migrated.text.contains("exec fn"), "{}", migrated.text);
}

/// A method written `exec` in a plain impl moves as a plain one does.
#[test]
fn a_method_written_exec_in_a_plain_impl_moves() {
    let migrated = run(concat!(
        "pub struct S {\n    n: u8,\n}\n\n",
        "impl S {\n    pub exec fn n(&self) -> u8 {\n        self.n\n    }\n}\n",
    ));
    assert!(migrated.findings.is_empty(), "{:?}", migrated.findings);
    assert!(
        migrated.text.contains("pub fn n(&self) -> u8 {"),
        "{}",
        migrated.text
    );
    assert!(!migrated.text.contains("exec fn"), "{}", migrated.text);
}

/// A fn written `exec` runs as a plain one does: an impl of them is not ghost.
#[test]
fn an_impl_with_attributes_of_explicit_exec_fns_is_reported() {
    let migrated = run(concat!(
        "pub struct Index<'a> {\n    text: &'a str,\n}\n\n",
        "#[expect(clippy::elidable_lifetime_names, reason = \"Verus names it\")]\n",
        "impl<'a> Index<'a> {\n    pub exec fn len(&self) -> usize {\n        self.text.len()\n    }\n}\n",
    ));
    let finding = migrated
        .findings
        .iter()
        .find(|f| f.what.starts_with("impl"))
        .unwrap();
    assert!(!finding.by_design, "{finding:?}");
    assert_eq!(finding.why, "an impl with attributes");
}

#[test]
fn a_block_with_attributes_of_ghost_items_alone_stays_by_design() {
    let text = format!(
        "{PRELUDE}pub struct S;\n\n#[cfg(verus_keep_ghost)]\nverus! {{\n\n#[verifier::external_type_specification]\n#[verifier::external_body]\npub struct ExS(S);\n\npub open spec fn f() -> bool {{\n    true\n}}\n\n}} // verus!\n"
    );
    let migrated = migrate_source(&text).unwrap();
    assert_eq!(migrated.findings.len(), 1, "{:?}", migrated.findings);
    assert!(migrated.findings[0].by_design, "{:?}", migrated.findings);
    let text = format!(
        "{PRELUDE}#[cfg(verus_keep_ghost)]\nverus! {{\n\nfn g() -> u8 {{\n    1\n}}\n\n}} // verus!\n"
    );
    let migrated = migrate_source(&text).unwrap();
    assert!(
        migrated.findings.iter().any(|f| !f.by_design),
        "{:?}",
        migrated.findings
    );
}

/// An `unsafe`, an `extern` and an `async` fn each stay, each on its own; a tracked parameter
/// and a tracked result each stay, each on its own.
#[test]
fn each_fn_qualifier_and_each_tracked_place_keeps_a_fn_in_verus() {
    for (block, why) in [
        (
            "pub unsafe fn f() {}\n",
            "an `unsafe`, `async` or `extern` fn",
        ),
        (
            "pub extern \"C\" fn f() {}\n",
            "an `unsafe`, `async` or `extern` fn",
        ),
        (
            "pub async fn f() {}\n",
            "an `unsafe`, `async` or `extern` fn",
        ),
        (
            "pub fn f(tracked x: u8) {}\n",
            "a tracked parameter or result",
        ),
        (
            "pub fn f() -> (tracked r: u8) {\n    0\n}\n",
            "a tracked parameter or result",
        ),
    ] {
        let migrated = run(block);
        assert_eq!(migrated.moved, 0, "{block}");
        assert!(
            migrated.findings.iter().any(|f| f.why == why),
            "{block}: {:?}",
            migrated.findings
        );
    }
}

/// A scratch crate under the system's temporary directory, removed when dropped.
struct Scratch(std::path::PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("verus-migrate-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"scratch\"\n").unwrap();
        Self(dir)
    }

    fn write(&self, file: &str, text: &str) -> std::path::PathBuf {
        let path = self.0.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, text).unwrap();
        path
    }

    fn read(&self, file: &str) -> String {
        std::fs::read_to_string(self.0.join(file)).unwrap()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `run` on files: a dry run writes nothing, the crate root not either; a run writes the
/// migrated files and the hygiene attribute once in the crate root of the files whose loops
/// moved; and it answers whether every item moved.
#[test]
fn run_writes_the_files_and_the_crate_root_unless_it_is_a_dry_run() {
    let scratch = Scratch::new("run");
    let looping = format!(
        "{PRELUDE}verus! {{\n\npub fn count(n: usize) -> usize {{\n    let mut i = 0;\n    while i < n\n        invariant\n            i <= n,\n        decreases n - i,\n    {{\n        i += 1;\n    }}\n    i\n}}\n\n}} // verus!\n"
    );
    let staying = format!("{PRELUDE}verus! {{\n\npub unsafe fn g() {{}}\n\n}} // verus!\n");
    let root = "pub mod a;\npub mod b;\npub mod c;\n";
    scratch.write("src/lib.rs", root);
    let files = vec![
        scratch.write("src/a.rs", &looping),
        scratch.write("src/b.rs", &looping),
        scratch.write("src/c.rs", &staying),
    ];
    let args = |dry_run: bool| xtask_verus::migrate::MigrateArgs {
        files: files.clone(),
        world: Vec::new(),
        dep: Vec::new(),
        dry_run,
        verbose: false,
    };

    // `g` stays: not every item moved.
    assert!(!xtask_verus::migrate::run(&args(true)).unwrap());
    assert_eq!(scratch.read("src/lib.rs"), root);
    assert_eq!(scratch.read("src/a.rs"), looping);
    assert_eq!(scratch.read("src/c.rs"), staying);

    assert!(!xtask_verus::migrate::run(&args(false)).unwrap());
    let lib = scratch.read("src/lib.rs");
    assert_eq!(
        lib,
        format!("#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]\n\n{root}")
    );
    for file in ["src/a.rs", "src/b.rs"] {
        let text = scratch.read(file);
        assert!(
            text.contains("verus_spec(invariant i <= n"),
            "{file}: {text}"
        );
    }
    assert_eq!(scratch.read("src/c.rs"), staying);

    // Every item of the loop's file moves: `run` says so.
    let scratch = Scratch::new("all");
    scratch.write("src/lib.rs", "pub mod a;\n");
    let only = scratch.write("src/a.rs", &looping);
    let all = xtask_verus::migrate::MigrateArgs {
        files: vec![only],
        world: Vec::new(),
        dep: Vec::new(),
        dry_run: true,
        verbose: false,
    };
    assert!(xtask_verus::migrate::run(&all).unwrap());
}

/// The attribute that goes with the move leaves nothing behind: on its own lines the lines go,
/// newline included; before the item on its line, it goes with the blank after it.
#[test]
fn a_removed_attribute_leaves_no_blank_and_no_space() {
    let body = "fn f(x: u8) {\n    proof {\n        assert(true);\n    }\n}\n";
    let moved = "#[verus_verify]\nfn f(x: u8) {\n    proof! {\n        assert(true);\n    }\n}\n";
    let attribute = "#[expect(clippy::semicolon_if_nothing_returned, reason = \"a proof block\")]";
    assert_eq!(
        out(&format!("{attribute}\n{body}fn g() {{}}\n")),
        format!("{moved}#[verus_verify]\nfn g() {{}}\n")
    );
    assert_eq!(out(&format!("{attribute} {body}")), moved);
    // Spaces after the attribute: its line still goes, spaces and all.
    assert_eq!(
        out(&format!("{attribute}   \n{body}fn g() {{}}\n")),
        format!("{moved}#[verus_verify]\nfn g() {{}}\n")
    );
}

/// A trait impl's method with a ghost parameter or a `with` result stays for Verus's sake,
/// not the tool's: by design, and listed.
#[test]
fn a_trait_method_with_ghost_parts_stays_for_verus() {
    for signature in [
        "fn f(&self, x: u8, Ghost(k): Ghost<int>) -> u8",
        "fn f(&self, x: u8, Tracked(log): Tracked<&mut Seq<u8>>) -> u8",
        "fn f(&self, x: u8) -> (u8, Ghost<int>)",
    ] {
        let migrated = run(&format!(
            "struct V;\n\nimpl T for V {{\n    {signature} {{\n        x\n    }}\n}}\n"
        ));
        let found: Vec<(&str, &str, bool, bool)> = migrated
            .findings
            .iter()
            .map(|f| (f.what.as_str(), f.why.as_str(), f.by_design, f.upstream))
            .collect();
        assert_eq!(
            found,
            [(
                "fn V::f",
                "a trait method with ghost parameters or a ghost result: Verus refuses `with` on trait methods",
                true,
                true
            )],
            "{signature}"
        );
    }
}

/// An inherent or free fn with a ghost parameter has a `with` form: it moves.
#[test]
fn an_inherent_or_free_fn_with_a_ghost_parameter_does_not_stay_for_verus() {
    let migrated = run(concat!(
        "struct V;\n\n",
        "impl V {\n    fn f(&self, x: u8, Ghost(k): Ghost<int>) -> u8 {\n        x\n    }\n}\n\n",
        "fn g(x: u8, Ghost(k): Ghost<int>) -> u8 {\n    x\n}\n",
    ));
    assert_eq!(migrated.moved, 3);
    assert!(
        migrated.findings.iter().all(|f| !f.upstream),
        "{:?}",
        migrated.findings
    );
    assert!(!migrated.text.contains("verus! {"), "{}", migrated.text);
}

/// An outer doc comment inside a contract keeps the fn in `verus!`, as an inner one does.
#[test]
fn an_outer_doc_comment_inside_a_contract_keeps_the_fn() {
    let migrated = run(
        "pub fn f(x: u8) -> (r: u8)\n    requires\n        /// the bound\n        x < 10,\n    ensures\n        r == x,\n{\n    x\n}\n",
    );
    assert_eq!(migrated.moved, 0, "{:?}", migrated.findings);
    assert!(
        migrated
            .findings
            .iter()
            .any(|f| f.why == "a doc comment inside the contract"),
        "{:?}",
        migrated.findings
    );
}

/// `--dep` decides which crates read a name: a crate that sees the callee's crate keeps its
/// ghost-counter fn in `verus!`, one that sees no crate (an empty list) does not.
#[test]
fn run_reads_a_name_in_the_crates_its_dep_list_names() {
    let scratch = Scratch::new("dep");
    scratch.write("a/Cargo.toml", "[package]\nname = \"a\"\n");
    scratch.write("b/Cargo.toml", "[package]\nname = \"b\"\n");
    let callee = scratch.write(
        "a/src/lib.rs",
        &format!(
            "{PRELUDE}verus! {{\n\nfn scan(x: u8, reads: &mut Ghost<int>) -> u8 {{\n    x\n}}\n\n}}\n"
        ),
    );
    let world_file = scratch.write(
        "b/src/lib.rs",
        &format!(
            "{PRELUDE}verus! {{\n\nfn other(x: u8, reads: &mut Ghost<int>) -> u8 {{\n    scan(x, reads)\n}}\n\n}}\n"
        ),
    );
    let args = |b_sees: &str| xtask_verus::migrate::MigrateArgs {
        files: vec![callee.clone()],
        world: vec![world_file.clone()],
        dep: vec!["a=".to_string(), format!("b={b_sees}")],
        dry_run: true,
        verbose: false,
    };
    assert!(!xtask_verus::migrate::run(&args("a")).unwrap());
    assert!(xtask_verus::migrate::run(&args("")).unwrap());
}

#[test]
fn an_item_the_tool_does_not_write_stays_by_design_and_says_what_it_is() {
    let migrated = run(concat!(
        "trait Shape {\n    fn area(&self) -> u8;\n}\n\n",
        "type Byte = u8;\n\n",
        "macro_rules! m {\n    () => {};\n}\n\n",
        "broadcast use vstd::seq::group_seq_axioms;\n\n",
        "union U {\n    a: u8,\n    b: u16,\n}\n\n",
        "spec const LIMIT: u8 = 1;\n\n",
        "fn fine() -> u8 {\n    1\n}\n",
    ));
    let why: Vec<(&str, &str, bool)> = migrated
        .findings
        .iter()
        .map(|f| (f.what.as_str(), f.why.as_str(), f.by_design))
        .collect();
    assert_eq!(
        why,
        [
            (
                "trait Shape",
                "a trait stays whole (its specs are ghost)",
                true
            ),
            ("type Byte", "a type alias stays with its users", true),
            ("a macro", "a macro stays", true),
            ("a broadcast use", "ghost", true),
            ("union U", "a union is not written yet", true),
            ("const LIMIT", "a spec const", true),
        ]
    );
    assert_eq!(migrated.moved, 1);
}

#[test]
fn a_proof_block_that_is_not_a_statement_keeps_its_function() {
    let migrated =
        run("fn f(x: u8) -> u8 {\n    let _ = proof {\n        assert(true);\n    };\n    x\n}\n");
    assert_eq!(migrated.moved, 0);
    assert!(
        migrated
            .findings
            .iter()
            .any(|f| f.what == "fn f" && f.why.contains("a `proof` block that is not a statement")),
        "{:?}",
        migrated
            .findings
            .iter()
            .map(|f| (&f.what, &f.why))
            .collect::<Vec<_>>()
    );
}

/// Functions with ghost parameters a caller's statement can call, and a function with a ghost
/// result.
const CALLEES: &str = concat!(
    "fn count(x: u8, reads: &mut Ghost<int>) -> u8 {\n    x\n}\n\n",
    "fn bump(v: &mut u8, reads: &mut Ghost<int>) -> u8 {\n    *v\n}\n\n",
    "struct S {\n    a: u8,\n}\n\n",
    "impl S {\n    fn step(&mut self, reads: &mut Ghost<int>) -> u8 {\n        self.a\n    }\n}\n\n",
    "fn other(x: u8, y: u8) -> u8 {\n    x\n}\n\n",
    "fn word(x: u8) -> (r: (u8, Ghost<int>))\n    ensures r.0 == x,\n{\n    (x, Ghost(0))\n}\n\n",
);

/// The migration of [`CALLEES`] and a caller whose body ends in `body`.
fn caller(body: &str) -> Migrated {
    run(&format!(
        "{CALLEES}fn caller(x: u8, s: &mut S) -> u8 {{\n    let mut reads: Ghost<int> = Ghost(0);\n    let mut v: u8 = 0;\n    {body}\n}}\n"
    ))
}

#[test]
fn a_call_with_ghost_arguments_that_may_change_what_its_statement_read_first_stays_put() {
    // `v` (or `s`) is read before the call, and the call may change it: taken out into a `let`
    // before the statement, it would change it first. An operand that writes (`&mut`, `+=`)
    // is an effect of its own the call must follow.
    for body in [
        "let w = v + bump(&mut v, &mut reads);\n    w",
        "let w = (v) + bump(&mut v, &mut reads);\n    w",
        "let w = s.a + s.step(&mut reads);\n    w",
        "let w = (&mut v, count(x, &mut reads));\n    w.1",
        "let w = (v += 1, count(x, &mut reads));\n    w.1",
        "let w = (*&mut v, count(x, &mut reads));\n    w.1",
        // `r` and `s` are passed by name, and the call may write through them.
        "let r = &mut v;\n    let w = *r + bump(r, &mut reads);\n    w",
        "let w = s.a + S::step(s, &mut reads);\n    w",
        "let w = (s.a, S::step(s, &mut reads));\n    w.1",
        // `?` may return before the call runs.
        "let w = (x?, count(x, &mut reads));\n    w.1",
        "let w = x?[count(x, &mut reads) as usize];\n    w",
    ] {
        let migrated = caller(body);
        let text = &migrated.text;
        assert!(!text.contains("call_1"), "{body}\n{text}");
        let block = text.find("verus! {").unwrap();
        assert!(text[block..].contains(body), "{body}\n{text}");
        assert_eq!(migrated.moved, 5, "{body}\n{text}");
    }
}

#[test]
fn a_call_with_ghost_arguments_after_reads_it_cannot_change_is_taken_out_into_a_let() {
    for (body, want) in [
        (
            "let w = x + bump(&mut v, &mut reads);\n    w",
            "let call_1 = bump(&mut v);\n    let w = x + call_1;",
        ),
        (
            "let w = x + s.step(&mut reads);\n    w",
            "let call_1 = s.step();\n    let w = x + call_1;",
        ),
        (
            "let w = other(x, count(x, &mut reads));\n    w",
            "let call_1 = count(x);\n    let w = other(x, call_1);",
        ),
        (
            "let w = count(x, &mut reads) as u16;\n    w as u8",
            "let call_1 = count(x);\n    let w = call_1 as u16;",
        ),
        (
            "let w = (&v, count(x, &mut reads));\n    w.1",
            "let call_1 = count(x);\n    let w = (&v, call_1);",
        ),
        (
            "let w = (v + 1, count(x, &mut reads));\n    w.1",
            "let call_1 = count(x);\n    let w = (v + 1, call_1);",
        ),
        (
            "let w = x.clamp(x, count(x, &mut reads));\n    w",
            "let call_1 = count(x);\n    let w = x.clamp(x, call_1);",
        ),
        (
            "let w = T { a: x, b: count(x, &mut reads) };\n    w.b",
            "let call_1 = count(x);\n    let w = T { a: x, b: call_1 };",
        ),
        (
            "let w = !count(x, &mut reads);\n    w",
            "let call_1 = count(x);\n    let w = !call_1;",
        ),
        (
            "let w = x + (count(x, &mut reads));\n    w",
            "let call_1 = count(x);\n    let w = x + (call_1);",
        ),
        (
            "let w = count(x, &mut reads).pow;\n    w",
            "let call_1 = count(x);\n    let w = call_1.pow;",
        ),
        (
            "let w = count(x, &mut reads)? + 1;\n    w",
            "let call_1 = count(x);\n    let w = call_1? + 1;",
        ),
        (
            "let w = t[count(x, &mut reads) as usize];\n    w",
            "let call_1 = count(x);\n    let w = t[call_1 as usize];",
        ),
        (
            "return count(x, &mut reads);",
            "let call_1 = count(x);\n    return call_1;",
        ),
        // Reads the call cannot change: a field and a `*` of names it is not passed, and
        // operators, parentheses and casts over variables.
        (
            "let w = (s.a, count(x, &mut reads));\n    w.1",
            "let call_1 = count(x);\n    let w = (s.a, call_1);",
        ),
        (
            "let r = &v;\n    let w = *r + count(x, &mut reads);\n    w",
            "let r = &v;\n    proof_with! { Tracked(&mut reads) }\n    let call_1 = count(x);\n    let w = *r + call_1;",
        ),
        (
            "let w = (!v, count(x, &mut reads));\n    w.1",
            "let call_1 = count(x);\n    let w = (!v, call_1);",
        ),
        (
            "let w = ((v), count(x, &mut reads));\n    w.1",
            "let call_1 = count(x);\n    let w = ((v), call_1);",
        ),
        (
            "let w = (v as u16, count(x, &mut reads));\n    w.1",
            "let call_1 = count(x);\n    let w = (v as u16, call_1);",
        ),
    ] {
        let migrated = caller(body);
        let text = &migrated.text;
        // A `let` before the statement's own keeps its place above the `proof_with!`.
        let want = if want.starts_with("let r = ") {
            want.to_string()
        } else {
            format!("proof_with! {{ Tracked(&mut reads) }}\n    {want}")
        };
        assert!(text.contains(&want), "{body}\n{text}");
        assert_eq!(migrated.moved, 7, "{body}\n{text}");
        assert_plain_outside(text);
    }
}

#[test]
fn what_stays_of_a_call_with_ghost_arguments_is_rewritten_too() {
    // The argument that stays reads the exec part of a ghost result: `.0` goes.
    let migrated = caller("let a = count(word(x).0, &mut reads);\n    a");
    assert!(
        migrated
            .text
            .contains("proof_with! { Tracked(&mut reads) }\n    let a = count(word(x));\n"),
        "{}",
        migrated.text
    );
    assert_eq!(migrated.moved, 7);
}

#[test]
fn a_ghost_result_bound_by_another_wrapper_keeps_its_caller() {
    let bound = caller("let (a, Ghost(g)) = word(x);\n    a");
    assert!(
        bound
            .text
            .contains("proof_with! { => Ghost(g) }\n    let a = word(x);\n"),
        "{}",
        bound.text
    );
    assert_eq!(bound.moved, 7);
    let tracked = caller("let (a, Tracked(g)) = word(x);\n    a");
    assert_eq!(tracked.moved, 5, "{}", tracked.text);
    assert!(
        tracked
            .text
            .contains("    let (a, Tracked(g)) = word(x);\n"),
        "{}",
        tracked.text
    );
}

#[test]
fn hasnt_in_exec_code_keeps_its_function() {
    let migrated = run("fn h(s: Set<u8>) -> bool {\n    s hasnt 1\n}\n");
    assert_eq!(migrated.moved, 0, "{}", migrated.text);
    let whys: Vec<&str> = migrated.findings.iter().map(|f| f.why.as_str()).collect();
    assert_eq!(whys, ["`hasnt` in exec code (line 6)"], "{}", migrated.text);
}

#[test]
fn an_assignment_to_a_ghost_field_goes_in_a_proof() {
    // The field is ghost in every struct: whatever is assigned.
    let text = out(
        "struct T {\n    n: u8,\n    g: Ghost<int>,\n}\n\nfn set(t: &mut T, h: Ghost<int>) {\n    t.g = h;\n}\n",
    );
    assert!(
        text.ends_with(
            "#[verus_spec(with Tracked(h): Tracked<Ghost<int>>)]\nfn set(t: &mut T) {\n    proof! { t.g = h; }\n}\n"
        ),
        "{text}"
    );
    // An exec field of another struct has the name: only a `Ghost(..)` says which.
    let text = out(concat!(
        "struct T {\n    n: u8,\n    g: Ghost<int>,\n}\n\n",
        "struct U {\n    g: u8,\n}\n\n",
        "fn set(t: &mut T) {\n    t.g = Ghost(1);\n}\n",
    ));
    assert!(
        text.ends_with("#[verus_verify]\nfn set(t: &mut T) {\n    proof! { t.g = Ghost(1); }\n}\n"),
        "{text}"
    );
}

#[test]
fn a_ghost_result_s_own_value_is_not_read_as_exec_code() {
    // `hasnt` in exec code keeps its function: in the ghost value, it is spec code.
    let migrated = run(
        "fn three(s: Set<u8>, x: u8) -> (r: (u8, u8, Ghost<bool>))\n    ensures r.0 == x,\n{\n    (x, x, Ghost(s hasnt 1))\n}\n",
    );
    assert!(migrated.findings.is_empty(), "{}", migrated.text);
    assert!(
        migrated.text.contains(
            "    proof_decl! { let ghost ghost_out = s hasnt 1; }\n    proof_with! { |= Ghost(ghost_out) }\n    (x, x)\n}\n"
        ),
        "{}",
        migrated.text
    );
}

#[test]
fn a_ghost_result_of_five_values_keeps_the_four_exec_ones() {
    let text = out(
        "fn five(x: u8) -> (r: (u8, u8, u8, u8, Ghost<int>))\n    ensures r.0 == x,\n{\n    (x, x, 2, x, Ghost(0))\n}\n",
    );
    assert!(
        text.contains(
            "fn five(x: u8) -> (u8, u8, u8, u8) {\n    proof_with! { |= Ghost(0) }\n    (x, x, 2, x)\n}\n"
        ),
        "{text}"
    );
}

#[test]
fn a_ghost_field_s_cfg_goes_before_its_attributes_unless_one_is_the_dead_code_allow() {
    for attribute in [
        "#[allow(dead_code)]",
        "#[cfg_attr(verus_keep_ghost, allow(unused))]",
    ] {
        let text = out(&format!(
            "struct A {{\n    n: u8,\n    {attribute}\n    g: Ghost<int>,\n}}\n"
        ));
        assert!(
            text.contains(&format!(
                "    n: u8,\n    #[cfg(verus_keep_ghost_body)]\n    {attribute}\n    g: Ghost<int>,\n"
            )),
            "{text}"
        );
    }
}

#[test]
fn an_associated_const_with_a_default_stays() {
    // A doc comment is no verifier attribute: the const moves with it.
    let text =
        out("struct K {\n    n: u8,\n}\n\nimpl K {\n    /// One.\n    const C: u8 = 1;\n}\n");
    assert!(
        text.contains("#[verus_verify]\nimpl K {\n    /// One.\n    const C: u8 = 1;\n}\n"),
        "{text}"
    );
    for item in [
        "default const D: u8 = 1;",
        "const E: u8\n        ensures E == 1,\n    { 1 }",
    ] {
        let migrated = run(&format!(
            "struct K {{\n    n: u8,\n}}\n\nimpl K {{\n    {item}\n}}\n"
        ));
        let whys: Vec<&str> = migrated.findings.iter().map(|f| f.why.as_str()).collect();
        assert_eq!(
            whys,
            ["an associated const with an `ensures` or no value"],
            "{item}: {}",
            migrated.text
        );
    }
}

#[test]
fn an_associated_const_with_no_value_keeps_its_impl() {
    // The parser reads it as verbatim tokens, not as a const: `assoc_const`
    // relies on every const it sees having a value or an `ensures`.
    let migrated = run("struct K {\n    n: u8,\n}\n\nimpl K {\n    const X: u8;\n}\n");
    assert!(
        !migrated.text.contains("#[verus_verify]\nimpl K"),
        "{}",
        migrated.text
    );
    assert!(!migrated.findings.is_empty(), "{}", migrated.text);
}

#[test]
fn a_spec_const_in_an_impl_keeps_the_impl() {
    // A spec const is ghost code: its impl stays, and says why.
    for item in ["spec const S: u8 = 1;", "pub open spec const S: u8 = 1;"] {
        let migrated = run(&format!(
            "struct K {{\n    n: u8,\n}}\n\nimpl K {{\n    {item}\n}}\n"
        ));
        assert!(
            !migrated.text.contains("#[verus_verify]\nimpl K"),
            "{item}: {}",
            migrated.text
        );
        let whys: Vec<&str> = migrated.findings.iter().map(|f| f.why.as_str()).collect();
        assert_eq!(whys, ["a spec const"], "{item}");
    }
}

#[test]
fn a_ghost_result_s_name_is_rewritten_only_where_it_stands_alone() {
    // `xr` and `s.res` are other names, which end or start like the result's.
    for (name, other) in [("r", "xr.0"), ("res", "s.res.1")] {
        let text = out(&format!(
            "fn wr(x: u8, xr: (u8, u8), s: (u8, u8)) -> ({name}: (u8, Ghost<int>))\n    ensures\n        {name}.0 == x,\n        {other} == x,\n        {name}.1@ == 0,\n{{\n    (x, Ghost(0))\n}}\n"
        ));
        assert!(
            text.contains(&format!(
                "    ensures\n        {name} == x,\n        {other} == x,\n        {name}_ghost@ == 0,\n"
            )),
            "{text}"
        );
    }
}

#[test]
fn only_verus_blocks_are_migrated() {
    let text = "use vstd::prelude::*;\n\nother! {\n    fn f() {}\n}\n\nverus! {\n\nfn g(x: u8) -> u8 {\n    x\n}\n\n} // verus!\n";
    let migrated = migrate_source(text).unwrap();
    assert_eq!(
        migrated.text,
        "use vstd::prelude::*;\n\nother! {\n    fn f() {}\n}\n\n#[verus_verify]\nfn g(x: u8) -> u8 {\n    x\n}\n"
    );
    assert_eq!(migrated.moved, 1);
}

/// Each finding's item and reason.
fn whys(migrated: &Migrated) -> Vec<(&str, &str)> {
    migrated
        .findings
        .iter()
        .map(|f| (f.what.as_str(), f.why.as_str()))
        .collect()
}

/// The findings of the items the tool could not write.
fn refused(migrated: &Migrated) -> Vec<(&str, &str)> {
    migrated
        .findings
        .iter()
        .filter(|f| !f.by_design)
        .map(|f| (f.what.as_str(), f.why.as_str()))
        .collect()
}

/// The text `block` is read as, which a block that stays whole keeps.
fn unchanged(block: &str) -> String {
    format!("{PRELUDE}verus! {{\n\n{block}\n}} // verus!\n")
}

const READS_LEFT: &str =
    "`reads`, a ghost value, used in exec code: a normal build would not have it";

#[test]
fn a_closure_s_result_type_stays_on_the_closure() {
    // Without it a normal build would read `1` as an `i32`, and sort by another key.
    let text = out(concat!(
        "fn f(v: &mut Vec<(u32, u32)>) {\n",
        "    v.sort_by_key(|x: &(u32, u32)| -> (k: u64) requires x.0 < 64 ensures k == 1u64 << x.0 { 1 << x.0 });\n",
        "}\n",
    ));
    assert_eq!(
        text,
        concat!(
            "#[verus_verify]\n",
            "fn f(v: &mut Vec<(u32, u32)>) {\n",
            "    v.sort_by_key(#[cfg_attr(verus_keep_ghost, verus_spec(k => requires x.0 < 64 ensures k == 1u64 << x.0))] |x: &(u32, u32)| -> u64 { 1 << x.0 });\n",
            "}\n",
        )
    );
}

#[test]
fn a_closure_contract_the_attribute_cannot_say_keeps_its_function() {
    let long =
        "ensures r == x && r == x && r == x && r == x && r == x && r == x && r == x && r == x";
    let untyped = "a closure with a contract and no result type: write `-> T`, which Verus needs on the attribute form";
    for (closure, why) in [
        ("g(|x: u8| ensures true { x });".to_string(), untyped),
        ("g(|b: &u32| requires *b < 3 { });".to_string(), untyped),
        (
            "g(|&x| -> u8 ensures true { x });".to_string(),
            "a closure with a contract and a parameter pattern without a type",
        ),
        (
            "g(|x: u8| -> tracked u8 ensures true { x });".to_string(),
            "a closure with a `tracked` result",
        ),
        (
            "g(|x: u8| -> (r: /* one */ u8) ensures r == x { x });".to_string(),
            "a comment in a closure's named result",
        ),
        (
            "g(|x: u8| -> (r: u8) /* one */ ensures r == x { x });".to_string(),
            "a comment between a closure and its contract",
        ),
        (
            format!("g(1, |x: u8| -> (r: u8) {long} {{ x }});"),
            "a closure with a long contract that does not start a line",
        ),
    ] {
        let block = format!("fn f() {{\n    {closure}\n}}\n");
        let migrated = run(&block);
        assert_eq!(migrated.moved, 0, "{closure}");
        assert_eq!(migrated.text, unchanged(&block), "{closure}");
        assert_eq!(whys(&migrated), [("fn f", why)], "{closure}");
    }
}

#[test]
fn a_ghost_value_that_exec_code_reads_keeps_its_function() {
    for (block, name) in [
        (
            "fn pre(x: u32) -> Ghost<u32> {\n    let y = Ghost(x);\n    y\n}\n",
            "y",
        ),
        (
            "fn pre(x: u32) -> u32 {\n    let y: Ghost<u32> = make(x);\n    take(y)\n}\n",
            "y",
        ),
        ("fn pre(g: Ghost<u32>) -> Ghost<u32> {\n    g\n}\n", "g"),
    ] {
        let migrated = run(block);
        assert_eq!(migrated.text, unchanged(block), "{block}");
        let why =
            format!("`{name}`, a ghost value, used in exec code: a normal build would not have it");
        assert_eq!(whys(&migrated), [("fn pre", why.as_str())], "{block}");
    }
}

const COUNT_TRAIT: &str = concat!(
    "pub trait Count {\n",
    "    fn bump(&self, reads: &mut Ghost<int>);\n",
    "    fn take(&self, t: &mut Tracked<int>);\n",
    "    fn mark(&self, Ghost(n): Ghost<int>);\n",
    "}\n\n",
);

#[test]
fn a_trait_call_that_passes_a_ghost_as_a_name_keeps_its_caller() {
    for (function, name) in [
        (
            "fn f<C: Count>(c: &C, reads: u8) {\n    c.bump(reads);\n}\n",
            "bump",
        ),
        (
            "fn f<C: Count>(c: &C, t: u8) {\n    let u = c.take(t);\n}\n",
            "take",
        ),
        (
            "fn f<C: Count>(c: &C, t: u8) {\n    Count::take(c, t);\n}\n",
            "take",
        ),
    ] {
        let migrated = run(&format!("{COUNT_TRAIT}{function}"));
        assert_eq!(migrated.moved, 0, "{function}");
        let why = format!(
            "a call to `{name}`, a trait method with ghost parameters, that passes one without `Ghost(..)` or `Tracked(..)` (line 12)"
        );
        assert_eq!(refused(&migrated), [("fn f", why.as_str())], "{function}");
    }
    // Marked, it is written in Verus syntax.
    let text = out(&format!(
        "{COUNT_TRAIT}fn f<C: Count>(c: &C) {{\n    c.mark(Ghost(0));\n}}\n"
    ));
    assert!(
        text.contains("    verus_exec_expr!(c.mark(Ghost(0)));\n"),
        "{text}"
    );
}

#[test]
fn a_trait_named_call_without_ghost_arguments_is_left_as_it_is() {
    // Another parameter count: not the trait's method.
    let text = out(&format!(
        "{COUNT_TRAIT}fn f(v: &V) {{\n    v.bump();\n    bump(v);\n}}\n"
    ));
    assert!(
        text.starts_with("#[verus_verify]\nfn f(v: &V) {\n    v.bump();\n    bump(v);\n}\n"),
        "{text}"
    );
}

/// Were the inner call not noticed, `g` would move and leave the outer one calling it with
/// arguments it no longer takes. The first pass keeps `f` for it, so `g` stays too, and the
/// last says `f` calls a function that stays.
#[test]
fn a_ghost_call_inside_a_trait_call_keeps_both() {
    let block = concat!(
        "pub trait T {\n    fn read(&self, at: u8, Tracked(l): Tracked<u8>);\n}\n\n",
        "fn g(Ghost(n): Ghost<int>) -> u8 {\n    0\n}\n\n",
        "fn f<O: T>(o: &O) {\n    o.read(g(Ghost(1)), Tracked(2));\n}\n",
    );
    let migrated = run(block);
    assert_eq!(migrated.text, unchanged(block));
    assert_eq!(
        refused(&migrated),
        [
            (
                "fn g",
                "ghost parameters, and a caller that stays in `verus!` (or elsewhere) passes them"
            ),
            (
                "fn f",
                "a call to `g`, which takes ghost parameters and stays in `verus!` (line 14)"
            ),
        ]
    );
}

const READ_TRAIT: &str = "pub trait Objects {\n    fn read(&self, at: usize, Tracked(log): Tracked<&mut Seq<usize>>);\n}\n\n";
const READ_IMPL: &str = "impl Objects for E {\n    fn read(&self, at: usize, Tracked(log): Tracked<&mut Seq<usize>>) {}\n}\n\n";
const INHERENT: &str = "impl D {\n    fn read(&self, at: usize, Ghost(n): Ghost<int>) {}\n}\n\n";
const CALLER: &str =
    "fn caller(o: &E, Tracked(log): Tracked<&mut Seq<usize>>) {\n    o.read(1, Tracked(log));\n}\n";
const COLLIDES: &str = "its name and parameter count are also a trait method's with ghost parts: a call by name cannot tell them apart";
const AMBIGUOUS: &str = "a call to `read`, which a trait method and another function with ghost parts both are: a call by name cannot tell them apart";

#[test]
fn a_name_a_trait_method_shares_keeps_the_function_and_its_callers() {
    for (traits, line) in [
        (READ_TRAIT.to_string(), 14),
        (READ_IMPL.to_string(), 14),
        (format!("{READ_TRAIT}{READ_IMPL}"), 18),
        (format!("mod m {{\n{READ_TRAIT}}}\n\n"), 17),
    ] {
        let migrated = run(&format!("{traits}{INHERENT}{CALLER}"));
        assert_eq!(migrated.moved, 0, "{traits}");
        assert_eq!(
            refused(&migrated),
            [
                ("fn D::read", COLLIDES),
                ("fn caller", format!("{AMBIGUOUS} (line {line})").as_str())
            ],
            "{traits}"
        );
    }
    // A trait method with a ghost result alone shares its name too.
    let migrated = run(concat!(
        "pub trait T {\n    fn get(&self) -> (u8, Ghost<int>);\n}\n\n",
        "impl D {\n    fn get(&self) -> (u8, Ghost<int>) {\n        (0, Ghost(0))\n    }\n}\n",
    ));
    assert_eq!(refused(&migrated), [("fn D::get", COLLIDES)]);
    // With no such function, a call to it is plain Rust as it stands.
    let text = out(
        "pub trait T {\n    fn get(&self) -> (u8, Ghost<int>);\n}\n\nfn f<O: T>(o: &O) {\n    let r = o.get();\n}\n",
    );
    assert!(text.contains("    let r = o.get();\n"), "{text}");
    // Another parameter count is another function.
    let migrated = run(&format!(
        "{READ_TRAIT}impl D {{\n    fn read(&self, Ghost(n): Ghost<int>) {{}}\n}}\n"
    ));
    assert_eq!(migrated.moved, 1, "{}", migrated.text);
}

#[test]
fn a_trait_of_another_file_is_read_too() {
    let (declared, inherent, caller) = (
        unchanged(READ_TRAIT),
        unchanged(INHERENT),
        unchanged(CALLER),
    );
    // Of the run, and of the world.
    for migrated in [
        migrate_files(&[&inherent, &caller, &declared], &[]).unwrap(),
        migrate_files(&[&inherent, &caller], &[&declared]).unwrap(),
    ] {
        assert_eq!(refused(&migrated[0]), [("fn D::read", COLLIDES)]);
        let why = format!("{AMBIGUOUS} (line 6)");
        assert_eq!(refused(&migrated[1]), [("fn caller", why.as_str())]);
    }
    // Of a crate that a crate of the run depends on.
    let texts = [Unit {
        krate: "top",
        text: &inherent,
    }];
    let base = [Unit {
        krate: "base",
        text: &declared,
    }];
    let visible: Visible = [("top".to_string(), BTreeSet::from(["base".to_string()]))].into();
    let kept = migrate_scoped(&texts, &base, &visible).unwrap();
    assert_eq!(refused(&kept[0]), [("fn D::read", COLLIDES)]);
    // A sibling's trait is not seen.
    let blind: Visible = [("top".to_string(), BTreeSet::new())].into();
    let moved = migrate_scoped(&texts, &base, &blind).unwrap();
    assert_eq!(moved[0].moved, 1);
}

/// `proof_with!` takes a ghost field only as `Ghost(..)` or `Tracked(..)`: a literal that
/// writes it another way keeps the struct in `verus!`, with the field, and is left as written.
#[test]
fn a_ghost_field_written_any_other_way_in_a_literal_keeps_its_struct() {
    for body in [
        "S { a: t, g: ghost_of(t) }",
        "S { a: t, g: t }",
        "let g = t;\n    S { a: t, g }",
    ] {
        let migrated = run(&format!(
            "struct S {{\n    a: u8,\n    g: Ghost<int>,\n}}\n\nfn f(t: u8) -> S {{\n    {body}\n}}\n"
        ));
        assert_eq!(
            refused(&migrated),
            [("struct S", "a type with a ghost or tracked field")],
            "{body}"
        );
        assert!(migrated.text.contains(body), "{}", migrated.text);
        assert!(!migrated.text.contains("proof_with!"), "{}", migrated.text);
    }
}

/// `verus!` takes these in a body and `rustc` does not, or reads something else into them
/// (`||| a ||| b` is a closure): the function stays, and the report names what and where.
#[test]
fn what_only_verus_reads_in_a_body_keeps_its_function_and_is_named() {
    for (body, why) in [
        ("||| x\n    ||| y", "`|||` in exec code (line 6)"),
        ("&&& x\n    &&& y", "`&&&` in exec code (line 6)"),
        ("x is A", "`is` in exec code (line 6)"),
        ("x isnt A", "`isnt` in exec code (line 6)"),
        ("x has y", "`has` in exec code (line 6)"),
        ("x matches A(z)", "`matches` in exec code (line 6)"),
        ("x->A_0", "`->` in exec code (line 6)"),
        ("x@", "a view `@` in exec code (line 6)"),
        ("final(x)", "`final` in exec code (line 6)"),
        (
            "#[verifier::truncate]\n    (x as u8)",
            "`#[cfg_attr(verus_keep_ghost, verifier::truncate)]` inside the body",
        ),
        (
            "#[verifier::external]\n    x",
            "`#[verifier::external]` inside the body",
        ),
        (
            "#[verus::internal(x)]\n    x",
            "`#[verus::internal(x)]` inside the body",
        ),
    ] {
        let migrated = run(&format!("fn f(x: u8, y: u8) -> u8 {{\n    {body}\n}}\n"));
        assert_eq!(migrated.moved, 0, "{body}\n{}", migrated.text);
        assert_eq!(refused(&migrated), [("fn f", why)], "{body}");
    }
}

#[test]
fn a_ghost_value_handed_to_a_macro_or_beside_a_variable_named_proof_keeps_its_function() {
    for body in [
        "let v = vec![Ghost(x)];",
        "take(proof, Ghost(x));",
        "take(proof_with, Tracked(x));",
        "let v = vec![x - pick(Ghost(x))];",
        "let v = vec![x != Ghost(x)];",
    ] {
        let migrated = run(&format!(
            "fn f(x: u8, proof: u8, proof_with: u8) {{\n    {body}\n}}\n"
        ));
        let name = if body.contains("Tracked") {
            "`Tracked` outside a proof block"
        } else {
            "`Ghost` outside a proof block"
        };
        assert_eq!(refused(&migrated), [("fn f", name)], "{body}");
    }
}

/// A `with` clause takes `Ghost(x): Ghost<T>`, `Tracked(x): Tracked<T>` and a ghost counter;
/// the report says which way another form misses it.
#[test]
fn a_ghost_parameter_in_a_form_a_with_clause_does_not_take_is_named() {
    const BY_NAME: &str = "a `Ghost<..>` parameter bound by name, not as `Ghost(x)`";
    const INSIDE: &str = "`Ghost` or `Tracked` inside a parameter's type";
    for (parameter, why) in [
        ("t: Tracked<u8>", BY_NAME),
        ("Tracked(t): Ghost<int>", BY_NAME),
        ("Ghost(a, b): Ghost<int>", BY_NAME),
        ("t: &Ghost<int>", INSIDE),
        ("t: &mut Tracked<int>", INSIDE),
        ("t: Option<Ghost<int>>", INSIDE),
    ] {
        let block = format!("fn f({parameter}) {{}}\n");
        let migrated = run(&block);
        assert_eq!(migrated.text, unchanged(&block), "{parameter}");
        assert_eq!(refused(&migrated), [("fn f", why)], "{parameter}");
    }
}

/// A crate's own function hides the one of the same name in a crate it depends on: a caller
/// that stays in `verus!` keeps its own crate's `scan` there, and not the dependency's.
#[test]
fn a_caller_that_stays_keeps_its_own_crate_s_function_and_not_a_dependency_s() {
    const SCAN: &str = "fn scan(x: u8, Ghost(t): Ghost<int>) -> u8 {\n    x\n}\n";
    let base = unchanged(SCAN);
    let top = unchanged(&format!(
        "{SCAN}\n#[verus::internal(spec)]\nfn caller(x: u8) -> u8 {{\n    scan(x, Ghost(0))\n}}\n"
    ));
    let units = [
        Unit {
            krate: "base",
            text: &base,
        },
        Unit {
            krate: "top",
            text: &top,
        },
    ];
    let visible: Visible = [("top".to_string(), BTreeSet::from(["base".to_string()]))].into();
    let migrated = migrate_scoped(&units, &[], &visible).unwrap();
    assert_eq!(migrated[0].moved, 1, "{}", migrated[0].text);
    assert_eq!(migrated[1].moved, 0, "{}", migrated[1].text);
}

#[test]
fn a_ghost_value_left_in_a_function_that_returns_a_ghost_keeps_it() {
    let block = "fn f(x: u8) -> Ghost<int> {\n    let v = vec![Ghost(x)];\n    Ghost(0)\n}\n";
    let migrated = run(block);
    assert_eq!(migrated.text, unchanged(block));
    assert_eq!(
        refused(&migrated),
        [("fn f", "`Ghost` outside a proof block")]
    );
}

/// A match arm that is a ghost statement without a block has no plain-Rust form.
#[test]
fn a_ghost_statement_that_is_a_match_arm_keeps_its_function() {
    for (arm, why) in [
        ("assert(x == 0)", "a ghost `assert` outside a statement"),
        (
            "assert forall|i: u8| i == i by {}",
            "a ghost `assert forall` outside a statement",
        ),
        ("assume(false)", "an `assume` outside a statement"),
        ("reveal(g)", "a `reveal` outside a statement"),
    ] {
        let block = format!(
            "fn f(x: u8) {{\n    match x {{\n        0 => {arm},\n        _ => (),\n    }}\n}}\n"
        );
        let migrated = run(&block);
        assert_eq!(migrated.text, unchanged(&block), "{arm}");
        assert_eq!(refused(&migrated), [("fn f", why)], "{arm}");
    }
}

/// A ghost field is `cfg`'d out of a normal build once its struct moves: exec code that
/// reads it keeps the struct in `verus!`, and a pattern that names it keeps its function.
#[test]
fn exec_code_that_names_a_ghost_field_does_not_lose_it() {
    const S: &str = "struct S {\n    a: u8,\n    g: Ghost<int>,\n}\n\n";
    let read = run(&format!("{S}fn f(s: S) {{\n    let w = s.g;\n}}\n"));
    assert_eq!(
        refused(&read),
        [("struct S", "a type with a ghost or tracked field")]
    );
    let pattern = run(&format!(
        "{S}fn f(s: S) {{\n    let S {{ g, .. }} = s;\n}}\n"
    ));
    assert_eq!(
        refused(&pattern),
        [("fn f", "a pattern that names a ghost field (line 11)")]
    );
}

/// `c.reads` is not a name the check of the result knows as ghost: only the call itself shows
/// that the caller cannot move, inside a larger expression or inside a `Ghost(..)`.
#[test]
fn a_call_with_ghost_arguments_that_is_no_statement_keeps_both() {
    for (result, body) in [
        ("bool", "x > 0 && count(x, &mut c.reads) > 0"),
        ("Ghost<int>", "Ghost(count(x, &mut c.reads))"),
    ] {
        let block = format!(
            "fn count(x: u8, reads: &mut Ghost<int>) -> u8 {{\n    x\n}}\n\nfn f(x: u8, c: &mut C) -> {result} {{\n    {body}\n}}\n"
        );
        let migrated = run(&block);
        assert_eq!(migrated.text, unchanged(&block), "{body}");
    }
}

#[test]
fn a_closure_with_one_clause_that_is_not_an_argument_keeps_its_function() {
    for clause in ["requires x > 0", "ensures k == x"] {
        let migrated = run(&format!(
            "fn f() {{\n    let c = |x: u8| -> (k: u8) {clause} {{ x }};\n}}\n"
        ));
        assert_eq!(migrated.moved, 0, "{clause}\n{}", migrated.text);
        assert_eq!(
            refused(&migrated),
            [(
                "fn f",
                "a closure with a contract that is not a call's argument (an attribute there needs a nightly feature): pass it inline, or name it as a `fn` (line 6)"
            )],
            "{clause}"
        );
    }
}

/// A struct literal is taken out of its statement like a call, and not before a read of what
/// a field that stays may change.
#[test]
fn a_literal_with_a_ghost_field_does_not_move_before_a_read_of_what_it_changes() {
    const ITEMS: &str = "struct T {\n    a: u8,\n    g: Ghost<int>,\n}\n\n";
    let text = out(&format!(
        "{ITEMS}fn f(mut v: u8) {{\n    let w = (1u8, T {{ a: v, g: Ghost(0) }});\n}}\n"
    ));
    assert!(
        text.contains(
            "proof_with! { g: Ghost(0) }\n    let call_1 = T { a: v };\n    let w = (1u8, call_1);"
        ),
        "{text}"
    );
    let body = "let w = (v, T { a: touch(&mut v), g: Ghost(0) });";
    let migrated = run(&format!("{ITEMS}fn f(mut v: u8) {{\n    {body}\n}}\n"));
    assert!(migrated.text.contains(body), "{}", migrated.text);
    assert!(!migrated.text.contains("call_1"), "{}", migrated.text);
}

/// The result's ghost value goes into `proof_with!`: on the line above the last expression of
/// a block, and in braces around any other exit, however the lines break.
#[test]
fn a_ghost_result_s_exit_is_braced_unless_it_ends_a_block_on_its_own_line() {
    let text = out(concat!(
        "fn f(x: u8) -> (u8, Ghost<int>) {\n",
        "    match x {\n        0 =>\n            (0, Ghost(0)),\n",
        "        1 => { (1, Ghost(1)) }\n",
        "        _ => {\n            (2, Ghost(2))\n        }\n    }\n}\n",
    ));
    for want in [
        "0 =>\n            { proof_with! { |= Ghost(0) } 0 },",
        "1 => { { proof_with! { |= Ghost(1) } 1 } }",
        "_ => {\n            proof_with! { |= Ghost(2) }\n            2\n        }",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    assert_plain_outside(&text);
}

#[test]
fn a_comment_that_a_ghost_result_s_rewrite_would_drop_keeps_the_function() {
    for tuple in [
        "(x /* why */, Ghost(0))",
        "(x, // why\n        Ghost(0))",
        "(/* why */ x, Ghost(0))",
        "(x, x /* why */, Ghost(0))",
        "(x, x, // why\n        Ghost(0))",
        "(x, x, /* why */ Ghost(0))",
    ] {
        let ty = if tuple.contains("x, x") {
            "(u8, u8, Ghost<int>)"
        } else {
            "(u8, Ghost<int>)"
        };
        let block = format!("fn f(x: u8) -> {ty} {{\n    {tuple}\n}}\n");
        let migrated = run(&block);
        assert_eq!(migrated.text, unchanged(&block), "{tuple}");
    }
    let migrated = run(
        "fn word(x: u8) -> (u8, Ghost<int>) {\n    (x, Ghost(0))\n}\n\nfn f(x: u8) {\n    let (a, /* why */ Ghost(g)) = word(x);\n}\n",
    );
    assert!(
        migrated
            .text
            .contains("let (a, /* why */ Ghost(g)) = word(x);"),
        "{}",
        migrated.text
    );
}

/// A file that is only read builds a literal of a struct with a ghost field, which it cannot
/// pass outside `verus!`: the struct stays. A struct of that name that the file defines is its
/// own.
#[test]
fn a_literal_in_the_world_keeps_the_struct_it_builds() {
    let own = unchanged("struct S {\n    a: u8,\n    g: Ghost<int>,\n}\n");
    let builds = unchanged("fn f() -> S {\n    S { a: 1, g: Ghost(0) }\n}\n");
    let defines = unchanged("struct S {\n    a: u8,\n}\n\nfn f() -> S {\n    S { a: 1 }\n}\n");
    assert_eq!(migrate_files(&[&own], &[]).unwrap()[0].moved, 1);
    assert_eq!(migrate_files(&[&own], &[&builds]).unwrap()[0].moved, 0);
    assert_eq!(migrate_files(&[&own], &[&defines]).unwrap()[0].moved, 1);
}

#[test]
fn a_ghost_result_bound_by_name_is_the_with_clause_s_output() {
    let text = out(
        "fn word(x: u8) -> (u8, Ghost<int>) {\n    (x, Ghost(0))\n}\n\nfn f(x: u8) {\n    let (a, g) = word(x);\n}\n",
    );
    assert!(
        text.contains("    proof_with! { => g }\n    let a = word(x);\n"),
        "{text}"
    );
}

#[test]
fn a_closure_that_opens_invariants_or_is_a_proof_fn_keeps_its_function() {
    for closure in [
        "|x: u8| -> u8 opens_invariants none { x }",
        "proof_fn |x: u8| x",
    ] {
        let migrated = run(&format!("fn f() {{\n    let c = {closure};\n}}\n"));
        assert_eq!(
            refused(&migrated),
            [("fn f", "a closure with `opens_invariants` or `proof_fn`")],
            "{closure}"
        );
    }
}
