//! A Tide object as sharing reads it: the text it publishes (the
//! `opentide-object` attribute and the ledger's content hash are its bytes)
//! and the mapping it parses to, read for the event's envelope only. The text
//! is the file's as it is, but for a rule's exclusions: those that name
//! `tenants`, and the `ticket` of the others, are taken out as the file is
//! read ([`shared::rule`]), so nothing after can publish them.

use std::path::{Path, PathBuf};

use opentide_compile::json::{Json, Object};
use opentide_schema::migration::shared;
use opentide_workspace::Workspace;

use super::OBJECT_FAMILIES;

/// One threat, objective or rule document (`TideDocument`).
#[derive(Clone, Debug)]
pub struct TideDocument {
    /// The text that is published: the file's, without a rule's private exclusions. Empty when
    /// they could not be taken out ([`Self::unshareable`]).
    pub text: String,
    /// The parsed mapping; empty when the file did not parse.
    pub body: Object,
    /// The file.
    pub path: Option<PathBuf>,
    /// Why the file did not parse: `missing`, `encoding`, `yaml` or `root`.
    pub parse_error: Option<&'static str>,
    /// Why a rule's private exclusions could not be taken out of its text: it is not shared.
    pub unshareable: Option<String>,
    /// For an objective of a workspace: the objectives that own the signals it binds, lower
    /// case, ascending, never itself ([`opentide_workspace::coverage::bound_owners`]). The
    /// event's `opentide-relation`s name them; only the workspace's library knows them, so a
    /// document read alone has none.
    pub bound_owners: Vec<String>,
}

impl TideDocument {
    fn failed(text: String, path: Option<PathBuf>, error: &'static str) -> Self {
        Self {
            text,
            body: Object::new(),
            path,
            parse_error: Some(error),
            unshareable: None,
            bound_owners: Vec::new(),
        }
    }

    /// The SHA-256 of the text, lowercase hex (`content_hash`): the verbatim bytes of the
    /// object's document, whatever relations its event names (misp-1.0, Identity; a binding does
    /// not change the consumer's hash, RFC 0011, Sharing).
    pub fn content_hash(&self) -> String {
        opentide_core::text::sha256_hex(self.text.as_bytes())
    }

    /// A fingerprint of the owners of the signals an objective binds, which its event names as
    /// `opentide-relation`s: the text does not hold them, and a signal that moves to another
    /// owner changes the event, so the ledger must not call the object unchanged. Empty when
    /// there are none, which is also what a ledger line from before the fingerprint holds.
    pub fn relations_hash(&self) -> String {
        if self.bound_owners.is_empty() {
            return String::new();
        }
        opentide_core::text::sha256_hex(self.bound_owners.join("\n").as_bytes())
    }

    /// Whether the ledger's *line* holds the object as it is now: its text and its bound owners.
    pub fn matches_ledger(&self, line: &Object) -> bool {
        line.get("content_hash").and_then(Json::as_str) == Some(self.content_hash().as_str())
            && line
                .get("relations_hash")
                .and_then(Json::as_str)
                .unwrap_or_default()
                == self.relations_hash()
    }

    /// `metadata`, when it is a mapping.
    pub fn metadata(&self) -> Option<&Object> {
        self.body.get("metadata").and_then(Json::as_object)
    }

    /// A key of `metadata`.
    pub fn meta(&self, key: &str) -> Option<&Json> {
        self.metadata().and_then(|metadata| metadata.get(key))
    }

    fn meta_str(&self, key: &str) -> Option<&str> {
        self.meta(key)
            .and_then(Json::as_str)
            .filter(|value| !value.is_empty())
    }

    /// `metadata.uuid`.
    pub fn uuid(&self) -> Option<&str> {
        self.meta_str("uuid")
    }

    /// `metadata.schema`.
    pub fn schema_id(&self) -> Option<&str> {
        self.meta_str("schema")
    }

    /// The schema's family, when sharing knows it.
    pub fn family(&self) -> Option<&str> {
        let (family, _) = self.schema_id()?.split_once("::")?;
        OBJECT_FAMILIES.contains(&family).then_some(family)
    }

    /// `name`, when it is a string.
    pub fn name(&self) -> Option<&str> {
        self.body.get("name").and_then(Json::as_str)
    }
}

/// Parses `raw`; the text kept is the file's, but for a rule's private exclusions.
pub fn load(raw: &[u8], path: Option<PathBuf>) -> TideDocument {
    let Ok(text) = std::str::from_utf8(raw) else {
        return TideDocument::failed(String::new(), path, "encoding");
    };
    let text = text.to_owned();
    let Ok(document) = opentide_schema::node::load(&text) else {
        return TideDocument::failed(text, path, "yaml");
    };
    match document.root_node().map(Json::from_node) {
        Some(Json::Object(body)) => public(TideDocument {
            text,
            body,
            path,
            parse_error: None,
            unshareable: None,
            bound_owners: Vec::new(),
        }),
        _ => TideDocument::failed(text, path, "root"),
    }
}

/// `document` as it is published: a rule without its private exclusions.
fn public(mut document: TideDocument) -> TideDocument {
    if document.family() != Some("rule") {
        return document;
    }
    match shared::rule(&document.text) {
        Ok(None) => {}
        Ok(Some(text)) => document.text = text,
        Err(reason) => {
            document.text.clear();
            document.unshareable = Some(reason);
        }
    }
    document
}

/// `path` resolved through its links where it
/// exists, as written where it does not.
pub fn resolve(path: &Path) -> PathBuf {
    soft_canonicalize::soft_canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn read(path: Option<&Path>) -> TideDocument {
    match path {
        Some(path) if path.is_file() => match std::fs::read(path) {
            Ok(bytes) => load(&bytes, Some(path.to_path_buf())),
            Err(_) => TideDocument::failed(String::new(), Some(path.to_path_buf()), "missing"),
        },
        other => TideDocument::failed(String::new(), other.map(Path::to_path_buf), "missing"),
    }
}

/// Every object of the workspace, then every file that did not load.
pub fn catalogue(workspace: &Workspace) -> Vec<TideDocument> {
    let index = workspace.index();
    let mut documents = Vec::new();
    let mut seen: Vec<PathBuf> = Vec::new();
    for family in OBJECT_FAMILIES {
        let Some(objects) = index.objects.get(family) else {
            continue;
        };
        for uuid in objects.keys() {
            let path = index.file_paths.get(uuid).cloned();
            if let Some(path) = &path {
                seen.push(resolve(path));
            }
            let mut document = read(path.as_deref());
            if family == "objective"
                && let Some(root) = objects.get(uuid).and_then(opentide_workspace::Object::root)
            {
                document.bound_owners = opentide_workspace::coverage::bound_owners(root, index);
            }
            documents.push(document);
        }
    }
    for failure in &index.load_errors {
        let resolved = resolve(&failure.path);
        if seen.contains(&resolved) {
            continue;
        }
        seen.push(resolved);
        documents.push(read(Some(&failure.path)));
    }
    documents
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn documents_keep_their_text_and_read_their_envelope() {
        let text = "name: A\nmetadata:\n  uuid: u1\n  schema: rule::1.0\n";
        let document = load(text.as_bytes(), None);
        assert_eq!(document.text, text);
        assert_eq!(document.uuid(), Some("u1"));
        assert_eq!(document.family(), Some("rule"));
        assert_eq!(document.name(), Some("A"));
        assert_eq!(document.parse_error, None);
        assert_eq!(
            document.content_hash(),
            "dfba71d757f4d9f0c912dd02dcaa807a366a8742f42f04a24aaf48887dd86cb7"
        );
        assert_eq!(load(b"\xff", None).parse_error, Some("encoding"));
        assert_eq!(load(b"a: [", None).parse_error, Some("yaml"));
        assert_eq!(load(b"- a", None).parse_error, Some("root"));
        assert_eq!(load(b"", None).parse_error, Some("root"));
        let other = load(b"metadata:\n  schema: signal::1.0\n  uuid: ''\n", None);
        assert_eq!(other.family(), None);
        assert_eq!(other.uuid(), None);
        assert_eq!(read(None).parse_error, Some("missing"));
    }

    #[test]
    fn the_content_hash_is_the_text_s_and_the_bound_owners_are_a_fingerprint_of_their_own() {
        let text = "name: A\nmetadata:\n  uuid: u1\n  schema: objective::1.1\n";
        let mut document = load(text.as_bytes(), None);
        let expected = opentide_core::text::sha256_hex(text.as_bytes());
        assert_eq!(document.content_hash(), expected);
        assert_eq!(document.relations_hash(), "");
        document.bound_owners = vec!["o-1".to_owned()];
        // misp-1.0, Identity: the hash is the document's bytes, owners or not.
        assert_eq!(document.content_hash(), expected);
        let one = document.relations_hash();
        assert_ne!(one, "");
        // A signal that moved to another owner, or a second owner, is another fingerprint.
        document.bound_owners = vec!["o-2".to_owned()];
        assert_ne!(document.relations_hash(), one);
        document.bound_owners = vec!["o-1".to_owned(), "o-2".to_owned()];
        assert_ne!(document.relations_hash(), one);
        document.bound_owners = vec!["o-1".to_owned()];
        assert_eq!(document.relations_hash(), one);
    }

    #[test]
    fn a_ledger_line_matches_by_text_and_by_owners_and_one_without_the_field_is_no_owners() {
        let text = "name: A\nmetadata:\n  uuid: u1\n  schema: objective::1.1\n";
        let mut document = load(text.as_bytes(), None);
        let mut line = Object::new();
        line.insert("content_hash".into(), Json::Str(document.content_hash()));
        // A line from before the fingerprint: an object without owners is unchanged.
        assert!(document.matches_ledger(&line));
        document.bound_owners = vec!["o-1".to_owned()];
        assert!(!document.matches_ledger(&line));
        line.insert(
            "relations_hash".into(),
            Json::Str(document.relations_hash()),
        );
        assert!(document.matches_ledger(&line));
        document.bound_owners = vec!["o-2".to_owned()];
        assert!(!document.matches_ledger(&line));
    }
}
