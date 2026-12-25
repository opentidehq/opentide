//! Malformed input never panics, and the tree holds every byte: random pieces of LEQL and
//! random text, through every profile and the editor requests.

mod support;

use opentide_leql::{Context, Profile, analyze_with, completions, debug_syntax, hover};
use proptest::prelude::*;

const PIECES: [&str; 48] = [
    "from",
    "where",
    "select",
    "groupby",
    "calculate",
    "having",
    "sort",
    "limit",
    "timeslice",
    "event_type",
    "(",
    ")",
    "[",
    "]",
    ",",
    ":",
    "/",
    "=",
    "!=",
    "==",
    "!",
    ">",
    "<",
    " ",
    "\n",
    "and",
    "or",
    "not",
    "all",
    "IN",
    "CONTAINS",
    "IP",
    "NOCASE",
    "loose",
    "result",
    "door_entry",
    "*",
    ".",
    "\"",
    "'",
    "'''",
    "${",
    "}",
    "\\",
    "count",
    "é",
    "😀",
    "10.0.0.0/8",
];

fn soup() -> impl Strategy<Value = String> {
    prop_oneof![
        proptest::collection::vec(proptest::sample::select(&PIECES[..]), 0..48)
            .prop_map(|p| p.concat()),
        "\\PC{0,80}",
    ]
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 2_000, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn never_panics_and_never_loses_a_byte(source in soup(), at in 0_usize..200) {
        let (root, _) = debug_syntax(&source);
        prop_assert_eq!(root.to_string(), source.clone());
        let catalog = support::catalog();
        for profile in [Profile::Rule, Profile::Search, Profile::Exception] {
            let _ = analyze_with(&source, &Context {
                profile,
                catalog: Some(&catalog),
                event_types: &["door_entry"],
            });
        }
        let _ = hover(&source, at, Some(&catalog));
        let _ = completions(&source, at, Some(&catalog));
    }
}
