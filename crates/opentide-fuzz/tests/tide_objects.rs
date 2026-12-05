//! The Tide targets of #2774, one by one: how they read their first byte,
//! and what each one holds an input to.

#![expect(clippy::expect_used, reason = "a test: a missing target fails it")]

use arbitrary::Unstructured;
use opentide_fuzz::generate::vocab;
use opentide_fuzz::generate::{Draw, objects::ObjectKind};
use opentide_fuzz::targets::tide::objects::{
    self, Mode, config_resolve, mode, revisions, versions, vocabulary,
};

fn run(name: &str, data: &[u8]) {
    let target = opentide_fuzz::find(name).expect("a target");
    let _ = (target.run)(&mut Unstructured::new(data));
}

#[test]
fn the_first_byte_is_the_mode() {
    assert_eq!(mode(&mut Unstructured::new(b"")), Mode::Raw);
    assert_eq!(mode(&mut Unstructured::new(b"\0abc")), Mode::Raw);
    assert_eq!(mode(&mut Unstructured::new(b"\x01abc")), Mode::Generated);
    assert_eq!(mode(&mut Unstructured::new(b"\xffabc")), Mode::Generated);
    // The byte is taken: raw leaves the rest as it was.
    let mut u = Unstructured::new(b"\0abc");
    mode(&mut u);
    assert_eq!(u.len(), 3);
}

#[test]
fn a_format_1_input_is_the_same_after_a_zero() {
    let object = b"name: R\nmetadata: {schema: 'rule::1.1'}\n";
    let (raw, generated) =
        objects::object_input(&mut Unstructured::new(&[&[0u8], &object[..]].concat()));
    assert_eq!(raw, object);
    assert!(generated.is_none());
    let (text, generated) = objects::object_input(&mut Unstructured::new(&[1; 400]));
    assert!(generated.is_some());
    assert!(!text.is_empty());
}

#[test]
fn every_target_runs_in_both_modes_on_short_and_long_inputs() {
    for name in [
        "tide",
        "from_node",
        "semantic",
        "revisions",
        "config_resolve",
        "vocabularies",
    ] {
        for data in [
            &b""[..],
            b"\0",
            b"\0name: x\n",
            b"\x01",
            &[7u8; 3],
            &[9u8; 900],
            &[0xffu8; 900],
        ] {
            run(name, data);
        }
    }
}

#[test]
fn revisions_agrees_with_itself_on_every_kind_and_a_scrambled_schema() {
    for kind in ObjectKind::ALL {
        let mut u = Unstructured::new(&[3u8; 500]);
        let mut draw = Draw::new(&mut u);
        let value = opentide_fuzz::generate::objects::valid(&mut draw, kind);
        let object = opentide_fuzz::generate::objects::finish_without_fault(&mut draw, kind, value);
        revisions(object.text.as_bytes());
    }
    // An unregistered revision, another family's, none, and keys repeated.
    for schema in ["rule::7.0", "threat::1.0", "", "Rule::1.1", "rule::1.0"] {
        let text = format!(
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8000-000000000001\n  schema: {schema:?}\n  \
             version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d\n"
        );
        revisions(text.as_bytes());
    }
    revisions(b"a: 1\na: 2\n");
    revisions(b"\xff\xfe");
}

#[test]
fn a_rule_migrates_to_the_newest_and_stays_there() {
    let mut u = Unstructured::new(&[1u8; 500]);
    let mut draw = Draw::new(&mut u);
    let value = opentide_fuzz::generate::objects::valid(&mut draw, ObjectKind::RuleV1_0);
    let object = opentide_fuzz::generate::objects::finish_without_fault(
        &mut draw,
        ObjectKind::RuleV1_0,
        value,
    );
    revisions(object.text.as_bytes());
}

#[test]
fn config_resolve_checks_what_a_folder_holds() {
    let files = |pairs: &[(&str, &str)]| -> Vec<(String, String)> {
        pairs
            .iter()
            .map(|(name, text)| ((*name).to_owned(), (*text).to_owned()))
            .collect()
    };
    config_resolve(&files(&[]), None);
    config_resolve(
        &files(&[
            (
                "deployment.toml",
                "[[statuses]]\nname = \"A\"\ndescription = \"\"\nstrategy = \"PREVIEW\"\n",
            ),
            (
                "sharing.toml",
                "[[misp]]\nname = \"m\"\nurl = \"https://x.example.org\"\napi_key = \"literal\"\nmax_tlp = \"red\"\n",
            ),
            (
                "platforms/splunk.toml",
                "[platform]\nenabled = true\n[[tenants]]\nname = 3\n",
            ),
        ]),
        Some("[filenames]\nenabled = \"yes\"\n"),
    );
    // Not TOML at all.
    config_resolve(&files(&[("deployment.toml", "= = =")]), Some("= ="));
}

#[test]
fn versions_read_back_from_what_they_print() {
    for text in [
        "1.0",
        "0.0",
        "12.34",
        "4294967295.4294967295",
        "4294967296.0",
        "1",
        "1.",
        " 1.0",
        "-1.0",
        "1.0.0",
        "",
    ] {
        versions(text.as_bytes());
    }
    let mut u = Unstructured::new(&[5u8; 64]);
    let mut draw = Draw::new(&mut u);
    for _ in 0..40 {
        versions(vocab::version_text(&mut draw).as_bytes());
    }
}

#[test]
fn a_valid_vocabulary_reads_with_every_key_and_a_broken_one_does_not_panic() {
    for seed in 0..=255u8 {
        let data = [
            seed,
            seed.wrapping_mul(13),
            seed.wrapping_add(3),
            40,
            200,
            9,
            seed,
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
        ];
        let mut u = Unstructured::new(&data);
        let document = vocab::document(&mut Draw::new(&mut u));
        vocabulary(&document);
    }
}
