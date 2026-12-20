//! `cargo xtask verus-migrate` on small sources (#4116): what moves out of
//! `verus!`, what stays, and that what moves is plain Rust.

#![expect(
    clippy::string_slice,
    clippy::unwrap_used,
    reason = "a test: a panic is a failed test"
)]

use xtask_verus::migrate::{Migrated, migrate_source, with_hygiene};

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
        "fn ghost_arg(x: u8, g: Ghost<int>) -> u8 {\n    x\n}\n\n",
        "fn view(v: &Vec<u8>) -> usize {\n    let n = v@.len();\n    v.len()\n}\n\n",
        "fn quantified(v: &Vec<u8>) {\n    let k = forall|i: int| i == i;\n}\n\n",
        "#[verifier::nonlinear]\nfn odd(x: u8) -> u8 {\n    x\n}\n\n",
        "struct WithGhost {\n    n: u8,\n    g: Ghost<int>,\n}\n\n",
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
            .any(|(w, y)| *w == "fn odd" && y.contains("nonlinear")),
        "{why:?}"
    );
    assert!(why.iter().any(|(w, _)| *w == "struct WithGhost"), "{why:?}");
    assert!(
        why.iter()
            .any(|(w, _)| w.starts_with("impl ") && w.contains("WithGhost")),
        "{why:?}"
    );
    assert!(migrated.findings.iter().all(|f| !f.by_design), "{why:?}");
    let text = &migrated.text;
    // What stays is untouched, in the contract block; what moved is outside it.
    let block = text.find("verus! {").unwrap();
    assert!(text[block..].contains("fn ghost_arg(x: u8, g: Ghost<int>) -> u8 {"));
    assert!(text[block..].contains("let n = v@.len();"));
    assert!(text[..block].contains("#[verus_verify]\nfn fine() -> u8 {"));
    assert_eq!(migrated.moved, 1);
    assert_plain_outside(text);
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
fn an_indented_block_is_refused_and_reported() {
    let text = "mod m {\n    verus! {\n        fn f() -> u8 { 1 }\n    }\n}\n";
    let migrated = migrate_source(text).unwrap();
    assert_eq!(migrated.text, text);
    assert_eq!(migrated.findings.len(), 1);
    assert!(migrated.findings[0].why.contains("indented"));
}
