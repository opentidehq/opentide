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
    /// Whether `value` is a key of the newest contract (or the bare shorthand of one).
    pub fn contains(&self, value: &str) -> bool {
        self.keys.iter().any(|k| k.name == value) || self.shorthand_of(value, false).is_some()
    }

    /// The key `value` names: a key of the newest contract, a key it removed (a document written
    /// against an older contract still has it), or, in a vocabulary with a [`Vocab::shorthand`],
    /// the key the bare relation stands for. Never a removed key by its bare name once the
    /// current one has it.
    pub fn get(&self, value: &str) -> Option<&VocabKey> {
        self.keys
            .iter()
            .chain(&self.removed)
            .find(|k| k.name == value)
            .or_else(|| self.shorthand_of(value, true))
    }

    /// The scoped key a bare `value` (`precedes`) stands for, when the vocabulary accepts the
    /// shorthand and the bare name is the name of one key; a removed key too when `removed`.
    fn shorthand_of(&self, value: &str, removed: bool) -> Option<&VocabKey> {
        if !self.shorthand || value.contains("::") {
            return None;
        }
        let ends = |key: &&VocabKey| {
            key.name
                .rsplit_once("::")
                .is_some_and(|(_, bare)| bare == value)
        };
        // The current contract's keys first: `precedes`, never its removed spelling.
        self.keys
            .iter()
            .find(ends)
            .or_else(|| removed.then(|| self.removed.iter().find(ends)).flatten())
    }

    /// The key of the newest contract `value` most likely means ([`opentide_core::suggest`]),
    /// scoped as the vocabulary writes its values.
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
    fn chaining_relations_are_scoped_and_the_bare_relation_is_a_shorthand() {
        // RFC 0009: a relation is written `<stage>::<relation>` (`sequence::precedes`), the form
        // completion offers; the bare relation stays readable (hover, a diagnostic), as #4074
        // made `validate` accept it.
        let chaining = bundled_vocabs().get("chaining_relations").unwrap();
        assert!(chaining.scoped && chaining.shorthand);
        for relation in [
            "sequence::precedes",
            "sequence::succeeds",
            "atomicity::implemented",
            "atomicity::implements",
            "support::enabled",
            "support::enabling",
            "support::synergize",
        ] {
            assert!(
                chaining.keys.iter().any(|key| key.name == relation),
                "{relation}"
            );
            assert!(chaining.contains(relation), "{relation}");
            let bare = relation.rsplit("::").next().unwrap();
            assert!(chaining.contains(bare), "{bare}");
            assert!(!chaining.keys.iter().any(|key| key.name == bare), "{bare}");
        }
        assert!(chaining.keys.iter().all(|key| key.name.contains("::")));
        // A wrong stage is no relation, bare or scoped.
        assert!(!chaining.contains("support::precedes"));
        assert!(!chaining.contains("bogus"));
        // The current contract's relation is the one offered; the misspelling it removed is not.
        assert!(
            !chaining
                .keys
                .iter()
                .any(|key| key.name.ends_with("preceeds"))
        );
        assert!(!chaining.contains("sequence::preceeds") && !chaining.contains("preceeds"));
        assert_eq!(
            chaining
                .removed
                .iter()
                .map(|key| key.name.as_str())
                .collect::<Vec<_>>(),
            ["sequence::preceeds"]
        );
        // Hover knows every form: the scoped one, the bare one and, for a document written against
        // `threat::1.0`, the removed spelling.
        for written in ["sequence::precedes", "precedes"] {
            let md = chaining.hover(written).unwrap();
            assert!(md.contains("sequence::precedes"), "{written}: {md}");
        }
        assert!(
            chaining
                .hover("preceeds")
                .is_some_and(|md| md.contains("Deprecated misspelling of `precedes`"))
        );
        assert!(chaining.hover("support::precedes").is_none());
        // A suggestion is a scoped relation of the current contract.
        assert_eq!(
            chaining.suggest("sequence::succeds").as_deref(),
            Some("sequence::succeeds")
        );
        assert_eq!(
            chaining.suggest("sequence::preceeds").as_deref(),
            Some("sequence::precedes")
        );
        // A scoped vocabulary without the shorthand takes no bare value.
        let surface = bundled_vocabs().get("surface").unwrap();
        assert!(!surface.shorthand);
        assert!(surface.hover("Windows").is_none());
    }

    #[test]
    fn a_key_removed_at_the_newest_contract_is_known_but_not_offered() {
        let parse = |text: &str| crate::tide::vocab_model::parse_vocab(text).unwrap();
        let source = "field = \"something\"\n\
            [[keys]]\nversion = \"1.0\"\nremoved = \"2.0\"\nname = \"old\"\n\
            [[keys]]\nversion = \"2.0\"\nname = \"new\"\n\
            [[keys]]\nversion = \"1.0\"\nremoved = \"3.0\"\nname = \"later\"\n\
            [[keys]]\nname = \"plain\"\n";
        let vocab = parse(source);
        let names = |keys: &[VocabKey]| -> Vec<String> {
            keys.iter().map(|key| key.name.clone()).collect()
        };
        // `removed = "2.0"` is gone at the newest contract (2.0); `3.0` has not happened yet.
        assert_eq!(names(&vocab.keys), ["new", "later", "plain"]);
        assert_eq!(names(&vocab.removed), ["old"]);
        assert!(!vocab.contains("old") && vocab.get("old").is_some());
        // Without a key at the removing contract, nothing is removed (ATT&CK's pins are 1.x).
        let att = bundled_vocabs().get("att&ck").unwrap();
        assert!(att.removed.is_empty());
        assert!(att.contains("T1059"));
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
        // `chaining_relations` is scoped by the shape of its stages, as every staged vocabulary
        // is; `scoped = false` in its file would make it bare.
        let shaped = parse(source("", "chaining_relations"));
        assert!(shaped.scoped && shaped.shorthand);
        assert_eq!(shaped.keys[0].name, "a::k");
        let bare = parse(source("scoped = false", "chaining_relations"));
        assert!(!bare.scoped && !bare.shorthand);
        assert_eq!(bare.keys[0].name, "k");
    }
}
