//! The Tide vocabularies the editor reads, pre-parsed at build time.
//!
//! They are the one bundled set, `src/opentide/data/vocabulary`, which
//! opentide-schema compiles in for `validate` and the upstream sync
//! (`.github/workflows/vocab-upstream.yml`) writes: a second copy under
//! `data/catalogs/tide/vocabs` had drifted by 538 lines of `actors` alone
//! before UC-1.6 ([#812](https://github.com/opentidehq/opentide/issues/812)).
//!
//! `build.rs` parses every vocabulary file once ([`crate::tide::vocab_model`]) and
//! stores the result as one compressed postcard blob (#1743); the first reader
//! decodes it, with no TOML parse at run time.

use std::collections::BTreeMap;
use std::sync::OnceLock;

pub use crate::tide::vocab_model::{Vocab, VocabKey};

impl Vocab {
    pub fn contains(&self, value: &str) -> bool {
        self.keys.iter().any(|k| k.name == value)
    }

    pub fn get(&self, value: &str) -> Option<&VocabKey> {
        self.keys.iter().find(|k| k.name == value)
    }

    /// The key `value` most likely means ([`opentide_core::suggest`]).
    pub fn suggest(&self, value: &str) -> Option<String> {
        opentide_core::suggest::closest(value, self.keys.iter().map(|k| k.name.as_str()))
            .map(str::to_string)
    }

    pub fn hover(&self, value: &str) -> Option<String> {
        self.get(value).map(|k| {
            let title = k.title.as_deref().unwrap_or(k.name.as_str());
            let mut md = format!("**{title}** (`{}` / `{}`)", k.name, self.field);
            if let Some(d) = &k.description {
                md.push_str("\n\n");
                md.push_str(d);
            }
            md
        })
    }
}

pub fn bundled_vocabs() -> &'static BTreeMap<String, Vocab> {
    static INDEX: OnceLock<BTreeMap<String, Vocab>> = OnceLock::new();
    INDEX.get_or_init(|| {
        opentide_dataset::compiled_value::<Vec<Vocab>>(
            "vocabularies",
            opentide_dataset::blob!("vocabularies"),
        )
        .into_iter()
        .map(|vocab| (vocab.field.clone(), vocab))
        .collect()
    })
}

pub fn vocab_for_field(field: &str) -> Option<&'static Vocab> {
    bundled_vocabs().get(field)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loads_all_vocab_files() {
        let v = bundled_vocabs();
        assert_eq!(v.len(), 33, "expected 33 vocabs, got {}", v.len());
        assert!(!v.contains_key("malapi"));
        assert!(!v.contains_key("stakeholders"));
        assert!(v.contains_key("tlp"));
        assert!(v.contains_key("att&ck"));
        assert!(v.contains_key("actors"));
        assert!(v.contains_key("scheduling"));
        assert!(v.contains_key("detection.types"));
        assert!(v.get("tlp").unwrap().contains("clear"));
        assert!(v.get("att&ck").unwrap().contains("T1059"));
    }

    #[test]
    fn staged_vocabularies_are_written_with_their_stage() {
        // `actors`, `signal.entities` and `surface` are scoped: a value is `<stage>::<key>`.
        let vocabs = bundled_vocabs();
        for field in ["actors", "signal.entities", "surface"] {
            let vocab = vocabs.get(field).unwrap();
            assert!(vocab.scoped, "{field}");
            assert!(!vocab.keys.is_empty(), "{field}");
        }
        assert!(
            vocabs
                .get("signal.entities")
                .unwrap()
                .contains("Host::Process")
        );
        assert!(!vocabs.get("signal.entities").unwrap().contains("Process"));
        assert!(vocabs.get("surface").unwrap().contains("OS::Windows"));
        assert!(
            vocabs
                .get("actors")
                .unwrap()
                .keys
                .iter()
                .all(|key| key.name.contains("::"))
        );
    }

    #[test]
    fn chaining_relations_are_written_bare() {
        // #4073: the stages of `chaining_relations` group its relations, they do not prefix
        // them. `validate` and the authored threats write `relation: preceeds`.
        let chaining = bundled_vocabs().get("chaining_relations").unwrap();
        assert!(!chaining.scoped);
        for relation in [
            "preceeds",
            "succeeds",
            "implemented",
            "implements",
            "enabled",
            "enabling",
            "synergize",
        ] {
            assert!(chaining.contains(relation), "{relation}");
            assert!(
                !chaining.contains(&format!("sequence::{relation}")),
                "{relation}"
            );
        }
        assert!(!chaining.keys.iter().any(|key| key.name.contains("::")));
        assert!(
            chaining
                .hover("preceeds")
                .is_some_and(|md| md.contains("preceeds"))
        );
        assert!(chaining.hover("sequence::preceeds").is_none());
        assert_eq!(chaining.suggest("succeds").as_deref(), Some("succeeds"));
    }

    #[test]
    fn the_scoped_key_of_a_file_beats_the_shape_of_its_stages() {
        let source = |scoped: &str, field: &str| {
            format!(
                "field = \"{field}\"\n{scoped}\n[[stages]]\nid = \"a\"\nname = \"A\"\n\n\
                 [[keys]]\nname = \"k\"\n\"tide.vocab.stages\" = \"a\"\n"
            )
        };
        let parse = |text: String| crate::tide::vocab_model::parse_vocab(&text).unwrap();
        // The shape rule: stage tables scope the keys.
        let shaped = parse(source("", "something"));
        assert!(shaped.scoped);
        assert_eq!(shaped.keys[0].name, "a::k");
        // The key wins either way, including over the grouping exception.
        let unscoped = parse(source("scoped = false", "something"));
        assert!(!unscoped.scoped);
        assert_eq!(unscoped.keys[0].name, "k");
        let scoped = parse(source("scoped = true", "chaining_relations"));
        assert!(scoped.scoped);
        assert_eq!(scoped.keys[0].name, "a::k");
        // Without the key, `chaining_relations` stays bare.
        let grouping = parse(source("", "chaining_relations"));
        assert!(!grouping.scoped);
        assert_eq!(grouping.keys[0].name, "k");
    }
}
