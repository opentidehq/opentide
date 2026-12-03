#### `opentide-core`
- **The YAML node tree's old storage is gone: read and build trees through `opentide_core::tree`** ([#1595](https://github.com/opentidehq/opentide/issues/1595), ADR 0019). A document is now one arena (a vector of node records, one of child ids and one string buffer) behind the `tree::Node` and `tree::NodeRef` handles.
  - removed: `node::Node`, `node::Value`, `node::Entry` (and their public fields), `Node::get`, `Node::entry`, `Node::null_at`, `Document::root` and `Document::with_root`
  - `Document::from_tree(text, &NodeRef)` replaces `with_root`; `root_node()` and `root_ref()` replace `root()`
  - equality (`PartialEq` on `tree::Node` and `NodeRef`, `same_value`, `Any`) holds a node equal to itself without comparing it, so a `.nan` now equals its own aliases (two `.nan`s written apart are still unequal)
  - `LoadErrorKind::TooLarge`: a document past the arena's limits (`u32::MAX` nodes or children, a 4 GiB text buffer, a 128 MiB written scalar) is refused instead of wrapping; a `match` on `LoadErrorKind` needs the arm
#### `opentide-schema`
- **Models read `tree::Node` handles** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `FromNode::from_node` takes a `tree::Node<'_>`, and `#[derive(FromNode)]` generates that signature; `Any` holds a `NodeRef`; `configuration`'s resolved tree (`Resolved::tree`), `merge_layers` and `toml::parse` give `NodeRef`s; `generate::schema::Sources::config` is a `NodeRef`.
  - `opentide_schema::tree` re-exports `opentide_core::tree`; `opentide_schema::node` keeps `load`, `Document`, `Mark` and the errors
#### `opentide-workspace`
- **The index keeps handles** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `Signal::node` is a `NodeRef`, `Object::root()` returns `Option<tree::Node<'_>>`, `validate::CompileRule::root` is a `tree::Node`, and the readers that took `&Node` or `&Arc<Node>` (`fields`, `coverage`, `info`, `catalogue::build_from`, `vocabularies::object_vocabularies`, `objects::Graph::new`, the CVE readers, `states::legacy_external_id_keys`, the views) take `tree::Node<'_>`.
#### `opentide-analysis`
- **The Tide objects keep handles** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `TideObject`'s `response`, `configurations`, `objective`, `threat` and `extra` and `TideMetadata`'s `version` and `organisation` are `NodeRef`s; `IndexEntry::body` is a `NodeRef`; `tide::index_value` and `IndexedObject::from_body` take a `NodeRef`, `TideObject::from_node` and `object_refs` a `tree::Node<'_>`.
#### `opentide-compile`
- **A rule keeps a handle** ([#1595](https://github.com/opentidehq/opentide/issues/1595)). `Rule::node` is a `NodeRef` and `Rule::new` takes a `tree::Node<'_>`; `plan::read_object_file` and `plan::select`'s reader give `NodeRef`s; `typed::json_node`, `google_secops::node_of` and `block_node` return `NodeRef` results; `promotion`, `strategy`, `generate::relations` and `generate::inflight` take and return `tree::Node`s.
#### `opentide-connectors`
- **`plugin::host::enabled_outside_builtin` and `workspace_warnings` take `Option<tree::Node<'_>>`** ([#1595](https://github.com/opentidehq/opentide/issues/1595)).
