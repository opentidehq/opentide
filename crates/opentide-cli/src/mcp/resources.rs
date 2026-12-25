//! The `opentide://` resources: the index, the objects, the generated
//! schemas and templates, the
//! vocabularies and the platforms, each an indented JSON document
//! (`application/json`), except an object template (`opentide://templates/{type}`),
//! which is its YAML as it is (`application/yaml`). `templates/systems` and the
//! unknown-template error are JSON.

use std::path::{Path, PathBuf};

use opentide_schema::generate::router::template_artifact_name;
use opentide_schema::generate::workspace::{
    identifiers_for_families, schema_id_from_template_filename,
};
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::{KeyKind, OBJECT_TYPES, Vocabularies, Vocabulary};
use opentide_workspace::{FileSystem, OsFs, Workspace};
use serde_json::json;

use super::catalog::{PLATFORMS, get_object, node_json, require, workspace};
use super::server::Answer;
use super::tools::Context;
use crate::json::{Json, Object, document_text};

/// The resources with a fixed URI, and whether each needs the workspace.
const FIXED: [(&str, bool); 6] = [
    ("opentide://index", true),
    ("opentide://rules", true),
    ("opentide://threats", true),
    ("opentide://objectives", true),
    ("opentide://vocabularies", false),
    ("opentide://platforms", true),
];

/// The resource templates: the URI's prefix, whether the variable is a
/// reserved expansion (`{+name}`), and whether it needs the workspace.
const TEMPLATES: [(&str, bool, bool); 7] = [
    ("opentide://rules/", false, true),
    ("opentide://catalogs/sysdig/", false, true),
    ("opentide://threats/", false, true),
    ("opentide://objectives/", false, true),
    ("opentide://schemas/", false, false),
    ("opentide://templates/", false, false),
    ("opentide://vocabularies/", true, false),
];

/// `resources/read` of `uri`.
pub fn read(uri: &str, context: &Context<'_>) -> Answer {
    // A resource only reads: on the process's warm workspace (#1942).
    let _warm = opentide_workspace::session::activate();
    let text = if let Some((_, needs)) = FIXED.iter().find(|(fixed, _)| *fixed == uri) {
        fixed(uri, *needs, context)
    } else if let Some((prefix, value, needs)) =
        TEMPLATES.iter().find_map(|(prefix, reserved, needs)| {
            let rest = uri.strip_prefix(prefix)?;
            Some((*prefix, expand(rest, *reserved)?, *needs))
        })
    {
        templated(prefix, &value, needs, context)
    } else {
        return Answer::Error(json!({
            "code": -32602,
            "message": format!("Unknown resource: {uri}"),
            "data": {"uri": uri},
        }));
    };
    match text {
        Ok(document) => {
            // An object template is YAML, served as it is; every other
            // resource is a JSON document (`templates/systems` too: an object
            // of YAML strings).
            let (mime, text) = match &document {
                Json::Str(yaml) if uri.starts_with("opentide://templates/") => {
                    ("application/yaml", yaml.clone())
                }
                _ => ("application/json", document_text(&document, true)),
            };
            // JSON is trimmed of its closing newline; a template keeps the
            // one its file ends with.
            let text = if mime == "application/yaml" {
                text.as_str()
            } else {
                text.trim_end_matches('\n')
            };
            Answer::Result(json!({
                "contents": [{"uri": uri, "mimeType": mime, "text": text}],
            }))
        }
        Err(problem) => {
            tracing::error!(uri = %uri, problem = %problem, "could not read the resource");
            Answer::Error(json!({
                "code": -32603,
                "message": format!("Error reading resource {uri}"),
                "data": {"uri": uri},
            }))
        }
    }
}

/// The value of a template's variable, for RFC 6570's simple (`{name}`) and
/// reserved (`{+name}`) expansions. An empty value does not match, nor does
/// one holding a stop character: `/`, `?`, `#`, `&` or `,` for a simple
/// expansion, `?` or `#` for a reserved one. Either is percent-decoded.
fn expand(raw: &str, reserved: bool) -> Option<String> {
    let stops = if reserved { "?#" } else { "/?#&," };
    if raw.is_empty() || raw.chars().any(|c| stops.contains(c)) {
        return None;
    }
    Some(
        percent_encoding::percent_decode_str(raw)
            .decode_utf8_lossy()
            .into_owned(),
    )
}

fn fixed(uri: &str, needs: bool, context: &Context<'_>) -> Result<Json, String> {
    let open = || {
        if needs {
            require(context)
        } else {
            workspace(context)
        }
    };
    match uri {
        "opentide://index" => Ok(index(&open()?, context)),
        "opentide://rules" => Ok(bodies(&open()?, "rule")),
        "opentide://threats" => Ok(bodies(&open()?, "threat")),
        "opentide://objectives" => Ok(bodies(&open()?, "objective")),
        "opentide://vocabularies" => {
            let objects = workspace(context).ok();
            Ok(vocabularies_listing(objects.as_ref()))
        }
        _ => Ok(platforms(&open()?)),
    }
}

fn templated(
    prefix: &str,
    value: &str,
    needs: bool,
    context: &Context<'_>,
) -> Result<Json, String> {
    let open = || {
        if needs {
            require(context)
        } else {
            workspace(context)
        }
    };
    match prefix {
        "opentide://rules/" => Ok(one(&open()?, "rule", "Rule", value)),
        "opentide://threats/" => Ok(one(&open()?, "threat", "Threat", value)),
        "opentide://objectives/" => Ok(one(&open()?, "objective", "Objective", value)),
        "opentide://schemas/" => Ok(schema(&open()?, value)),
        "opentide://templates/" => Ok(template(&open()?, value)),
        "opentide://catalogs/sysdig/" => Ok(sysdig_snapshot(&open()?, value)),
        _ => {
            let objects = workspace(context).ok();
            Ok(vocabulary(objects.as_ref(), value))
        }
    }
}

/// Every object of `family`, by UUID.
fn bodies(workspace: &Workspace, family: &str) -> Json {
    Json::Object(
        workspace
            .index()
            .objects
            .get(family)
            .map(|bucket| {
                bucket
                    .iter()
                    .map(|(uuid, object)| {
                        (uuid.clone(), object.root().map_or(Json::Null, node_json))
                    })
                    .collect()
            })
            .unwrap_or_default(),
    )
}

fn one(workspace: &Workspace, family: &str, noun: &str, uuid: &str) -> Json {
    match get_object(workspace.index(), uuid) {
        Some(found) if found.family == family => found.body.map_or(Json::Null, node_json),
        _ => Json::object([("error", Json::Str(format!("{noun} {uuid} not found")))]),
    }
}

/// `tenant`'s Sysdig snapshot (#3452), as `opentide sync sysdig` wrote it:
/// `meta`, `policies`, `rules`, `macros` and `lists`; an `error` when the
/// workspace has none (with the tenants that have one, `available`) or a
/// file is not what a sync writes.
fn sysdig_snapshot(workspace: &Workspace, tenant: &str) -> Json {
    use opentide_workspace::catalogs::sysdig::{read, tenants};
    let error = |message: String| Json::object([("error", Json::Str(message))]);
    match read(workspace.fs().as_ref(), workspace.root(), tenant) {
        Ok(Some((snapshot, meta))) => {
            let members = serde_json::json!({
                "meta": meta,
                "policies": snapshot.policies,
                "rules": snapshot.rules,
                "macros": snapshot.macros,
                "lists": snapshot.lists,
            });
            Json::parse(&members.to_string()).unwrap_or(Json::Null)
        }
        Ok(None) => {
            // The name came from a URI: quoted, the command is one to paste.
            let command =
                opentide_core::text::shell_line(["opentide", "sync", "sysdig", "--tenant", tenant]);
            let available = tenants(workspace.fs().as_ref(), workspace.root());
            Json::object([
                (
                    "error",
                    Json::Str(format!(
                        "no Sysdig snapshot of tenant {tenant:?}: run {command}"
                    )),
                ),
                ("available", sorted_names(&available)),
            ])
        }
        Err(failed) => error(failed.to_string()),
    }
}

fn sorted_names<'a>(names: impl IntoIterator<Item = &'a String>) -> Json {
    let mut names: Vec<&String> = names.into_iter().collect();
    names.sort();
    Json::Array(names.into_iter().map(Json::str).collect())
}

/// `rule::1.0`, `rule.1.0` or `rule` as its family and version, the family's
/// plural read as the family.
fn split_schema_id(identifier: &str) -> (String, Option<String>) {
    let text = identifier.trim();
    let (family, version) = text
        .split_once("::")
        .or_else(|| text.split_once('.'))
        .unwrap_or((text, ""));
    let family = family.trim().to_lowercase();
    let family = match family.as_str() {
        "rules" => "rule".to_owned(),
        "threats" => "threat".to_owned(),
        "objectives" => "objective".to_owned(),
        "visibilities" => "visibility".to_owned(),
        _ => family,
    };
    let version = version.trim();
    (family, (!version.is_empty()).then(|| version.to_owned()))
}

/// A version's sort key: numbers before words, each compared in kind.
fn version_order(version: &str) -> Vec<(u8, u64, String)> {
    version
        .split('.')
        .map(|chunk| match chunk.parse::<u64>() {
            Ok(number) if chunk.chars().all(|c| c.is_ascii_digit()) => (0, number, String::new()),
            _ => (1, 0, chunk.to_owned()),
        })
        .collect()
}

/// The key of `keys` a family alias names, the highest version first.
fn resolve_family_key<'k>(
    keys: impl IntoIterator<Item = &'k str>,
    requested: &str,
) -> Option<String> {
    let keys: Vec<&str> = keys.into_iter().collect();
    if keys.contains(&requested) {
        return Some(requested.to_owned());
    }
    let (family, version) = split_schema_id(requested);
    keys.iter()
        .filter_map(|key| {
            let (key_family, key_version) = split_schema_id(key);
            (key_family == family && (version.is_none() || key_version == version)).then(|| {
                (
                    version_order(key_version.as_deref().unwrap_or("0")),
                    (*key).to_owned(),
                )
            })
        })
        .max()
        .map(|(_, key)| key)
}

/// `paths.toml`'s `[paths]` value at `section`.`key`, when it is text.
fn paths_value(config: Node<'_>, section: &str, key: &str) -> Option<String> {
    let value = config.get("paths")?.get("paths")?.get(section)?.get(key)?;
    value.as_str().map(str::to_owned)
}

/// `paths.toml`'s `[artifacts]` table `kind`: `(key, file name)`.
fn artifacts(config: Node<'_>, kind: &str) -> Vec<(String, String)> {
    let Some(Value::Map(entries)) = config
        .get("paths")
        .and_then(|paths| paths.get("artifacts"))
        .and_then(|artifacts| artifacts.get(kind))
        .map(Node::value)
    else {
        return Vec::new();
    };
    entries
        .iter()
        .filter_map(|entry| Some((entry.key.to_string(), entry.value.as_str()?.to_owned())))
        .collect()
}

fn workspace_dir(workspace: &Workspace, relative: &str) -> PathBuf {
    workspace.roots().workspace.join(relative)
}

/// `rule.1.0.schema.json` as `rule::1.0`.
fn schema_artifact_identifier(name: &str) -> Option<String> {
    let stem = name.strip_suffix(".schema.json")?;
    let mut parts = stem.split('.');
    let family = parts.next()?;
    let major: u64 = parts.next()?.parse().ok()?;
    let minor: u64 = parts.next()?.parse().ok()?;
    Some(format!("{family}::{major}.{minor}"))
}

/// The generated JSON Schemas of the workspace, by identifier, with their
/// files.
fn json_schemas(workspace: &Workspace) -> Vec<(String, PathBuf, Json)> {
    let config = workspace.configuration().resolved.tree.node();
    let dir = workspace_dir(
        workspace,
        &paths_value(config, "opentide", "schemas").unwrap_or_else(|| ".opentide/schemas/".into()),
    );
    let fs = &OsFs;
    let mut found: Vec<(String, PathBuf, Json)> = Vec::new();
    let mut names: Vec<String> = opentide_workspace::fs::list(&dir)
        .map(|entries| {
            entries
                .into_iter()
                .map(|entry| entry.file_name().to_string_lossy().into_owned())
                .filter(|name| name.ends_with(".schema.json") && name != "opentide.schema.json")
                .collect()
        })
        .unwrap_or_default();
    names.sort();
    let read = |path: &Path| -> Option<Json> {
        let bytes = fs.read(path).ok()?;
        Json::parse(std::str::from_utf8(&bytes).ok()?).ok()
    };
    for name in names {
        let path = dir.join(&name);
        if let (Some(identifier), Some(content)) = (schema_artifact_identifier(&name), read(&path))
        {
            found.push((identifier, path, content));
        }
    }
    for (meta, file) in artifacts(config, "schemas") {
        if meta == "router" || meta == "visibility" {
            continue;
        }
        let path = dir.join(&file);
        if !fs.is_file(&path) {
            continue;
        }
        let identifier = schema_artifact_identifier(&file).unwrap_or(meta);
        if found.iter().any(|(known, ..)| *known == identifier) {
            continue;
        }
        if let Some(content) = read(&path) {
            found.push((identifier, path, content));
        }
    }
    found
}

fn schema(workspace: &Workspace, object_type: &str) -> Json {
    let schemas = json_schemas(workspace);
    let names: Vec<String> = schemas.iter().map(|(name, ..)| name.clone()).collect();
    match resolve_family_key(names.iter().map(String::as_str), object_type) {
        Some(key) => schemas
            .into_iter()
            .find(|(name, ..)| *name == key)
            .map_or(Json::Null, |(_, _, content)| content),
        None => Json::object([
            (
                "error",
                Json::Str(format!("No JSON Schema generated for {object_type:?}")),
            ),
            ("available", sorted_names(&names)),
            ("hint", Json::str("run 'opentide generate schemas'")),
        ]),
    }
}

/// The templates: the workspace's generated object
/// templates by family, and every configured platform's block template
/// under `systems`.
fn templates(workspace: &Workspace) -> Object {
    let config = workspace.configuration().resolved.tree.node();
    let dir = workspace_dir(
        workspace,
        &paths_value(config, "opentide", "templates")
            .unwrap_or_else(|| ".opentide/templates/".into()),
    );
    let mut out = Object::new();
    if OsFs.is_dir(&dir) {
        let read = |file: &str| {
            OsFs.read(&dir.join(file))
                .ok()
                .map(|bytes| Json::Str(String::from_utf8_lossy(&bytes).into_owned()))
        };
        for (family, file) in artifacts(config, "templates") {
            // The family's newest revision, which `opentide new` starts an
            // object on; the configured file (the editor's default revision,
            // which can be older) only when that one was not generated.
            let newest = identifiers_for_families(&[family.as_str()])
                .last()
                .and_then(|id| read(&template_artifact_name(id)));
            if let Some(text) = newest.or_else(|| read(&file)) {
                out.insert(family, text);
            }
        }
    }
    let mut systems = Object::new();
    if let Some(Value::Map(platforms)) = config.get("platforms").map(Node::value) {
        for entry in platforms {
            let name = entry.key.to_string();
            if !matches!(
                entry.value.get("platform").map(Node::value),
                Some(Value::Map(_))
            ) {
                continue;
            }
            if let Ok(Some(text)) = opentide_schema::generate::workspace::platform_template(&name) {
                systems.insert(name, Json::Str(text));
            }
        }
    }
    out.insert("systems".to_owned(), Json::Object(systems));
    out
}

/// The generated template of each object revision in the workspace
/// (`rule.1.0.template.yaml` as `rule::1.0`).
fn revision_templates(workspace: &Workspace) -> Object {
    let config = workspace.configuration().resolved.tree.node();
    let dir = workspace_dir(
        workspace,
        &paths_value(config, "opentide", "templates")
            .unwrap_or_else(|| ".opentide/templates/".into()),
    );
    let mut names: Vec<String> = opentide_workspace::fs::list(&dir)
        .map(|entries| {
            entries
                .into_iter()
                .map(|entry| entry.file_name().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    names.sort();
    names
        .into_iter()
        .filter_map(|name| {
            let identifier = schema_id_from_template_filename(&name)?;
            let bytes = OsFs.read(&dir.join(&name)).ok()?;
            Some((
                identifier,
                Json::Str(String::from_utf8_lossy(&bytes).into_owned()),
            ))
        })
        .collect()
}

/// `opentide://templates/{object_type}`: a family (`rule`, `rules`) is its
/// newest revision's template, as `opentide new` writes it; a revision
/// (`rule::1.0`, `rule.1.1`) is that revision's generated template.
fn template(workspace: &Workspace, object_type: &str) -> Json {
    let mut templates = templates(workspace);
    for (identifier, text) in revision_templates(workspace) {
        templates.entry(identifier).or_insert(text);
    }
    let names: Vec<String> = templates.keys().cloned().collect();
    let key = resolve_family_key(names.iter().map(String::as_str), object_type);
    match key.and_then(|key| templates.into_map().shift_remove(&key)) {
        Some(text) => text,
        None => Json::object([
            (
                "error",
                Json::Str(format!("No template available for {object_type:?}")),
            ),
            ("available", sorted_names(&names)),
        ]),
    }
}

/// A bundled vocabulary as the registry's index holds it.
fn index_vocabulary(vocabulary: &Vocabulary) -> Json {
    let metadata = &vocabulary.metadata;
    let id = metadata.key == KeyKind::Id;
    let stages: Vec<Json> = metadata
        .stages
        .iter()
        .map(|stage| {
            let mut members = Object::new();
            for (key, value) in [
                ("id", &stage.id),
                ("name", &stage.name),
                ("description", &stage.description),
            ] {
                if let Some(value) = value {
                    members.insert(key.to_owned(), Json::str(value));
                }
            }
            Json::Object(members)
        })
        .collect();
    let mut meta = Object::from([
        ("name".to_owned(), Json::str(&metadata.name)),
        ("field".to_owned(), Json::str(&metadata.field)),
        ("description".to_owned(), Json::str(&metadata.description)),
        ("icon".to_owned(), Json::str(&metadata.icon)),
        ("key".to_owned(), Json::str(if id { "id" } else { "name" })),
        ("model".to_owned(), Json::Bool(id)),
        ("stages".to_owned(), Json::Array(stages)),
    ]);
    for (key, value) in &metadata.extra {
        meta.insert(key.clone(), value.clone());
    }
    let entries = vocabulary
        .entries
        .iter()
        .map(|(key, entry)| {
            let mut members = Object::from([
                ("name".to_owned(), Json::str(&entry.name)),
                ("version".to_owned(), Json::Str(entry.version.to_string())),
            ]);
            if let Some(removed) = entry.removed {
                members.insert("removed".to_owned(), Json::Str(removed.to_string()));
            }
            members.extend([
                (
                    "description".to_owned(),
                    Json::str(entry.description.as_str()),
                ),
                ("icon".to_owned(), Json::str(&entry.icon)),
                ("link".to_owned(), Json::str(&entry.link)),
                (
                    "tide.vocab.stages".to_owned(),
                    Json::Array(entry.stages.iter().map(Json::str).collect()),
                ),
            ]);
            for (name, value) in &entry.extra {
                members.insert(name.clone(), value.clone());
            }
            (key.clone(), Json::Object(members))
        })
        .collect();
    Json::object([
        ("metadata", Json::Object(meta)),
        ("entries", Json::Object(entries)),
    ])
}

fn text_of(node: Option<Node<'_>>) -> Option<Json> {
    match node.map(Node::value) {
        None | Some(Value::Null) => None,
        Some(Value::Str(text)) => Some(Json::Str(text.replace("\n ", " "))),
        Some(_) => node.map(node_json),
    }
}

/// The child under `key`, when it is a mapping.
fn map_child<'a>(body: Node<'a>, key: &str) -> Option<Node<'a>> {
    body.get(key)
        .filter(|child| matches!(child.value(), Value::Map(_)))
}

/// One object's entry in its family's vocabulary: `None` for an object with no
/// metadata or no name.
fn vocabulary_entry(family: &str, body: Node<'_>) -> Option<Object> {
    let object_name = body.get("name");
    let named = object_name.is_some_and(opentide_workspace::index::holds_name);
    let meta = map_child(body, "metadata")?;
    if !named {
        return None;
    }
    let mut entry = Object::from([
        (
            "name".to_owned(),
            text_of(object_name).unwrap_or(Json::Null),
        ),
        ("model".to_owned(), Json::Bool(true)),
        (
            "tlp".to_owned(),
            text_of(meta.get("tlp")).unwrap_or_else(|| Json::str("")),
        ),
    ]);
    if let Some(criticality) = text_of(body.get("criticality")) {
        entry.insert("criticality".to_owned(), criticality);
    }
    if let Some(aliases) = body
        .get("actor")
        .filter(|actor| matches!(actor.value(), Value::Map(_)))
        .and_then(|actor| text_of(actor.get("aliases")))
    {
        entry.insert("aliases".to_owned(), aliases);
    }
    let nested = map_child(body, family);
    let description = match family {
        "rule" => text_of(body.get("description")).unwrap_or_else(|| Json::str("")),
        _ => match nested {
            Some(nested) => text_of(nested.get("description")).unwrap_or(Json::Null),
            None => Json::str(""),
        },
    };
    if family == "objective"
        && let Some(priority) = nested.and_then(|n| text_of(n.get("priority")))
    {
        entry.insert("priority".to_owned(), priority);
    }
    if description != Json::Null {
        entry.insert("description".to_owned(), description);
    }
    Some(entry)
}

/// The entries of an objective's signals, each under its own uuid and
/// pointing back at the objective.
fn objective_signal_entries(uuid: &str, body: Node<'_>) -> Vec<(String, Json)> {
    let object_name = body.get("name");
    let Some(meta) = map_child(body, "metadata") else {
        return Vec::new();
    };
    let nested = map_child(body, "objective");
    let signals = nested
        .and_then(|n| n.get("signals"))
        .and_then(Node::items)
        .unwrap_or_default();
    let mut entries = Vec::new();
    for signal in signals {
        let field = |key: &str| text_of(signal.get(key));
        let (Some(Json::Str(signal_uuid)), Some(Json::Str(signal_name))) =
            (field("uuid"), field("name"))
        else {
            continue;
        };
        if signal_uuid.is_empty() || signal_name.is_empty() {
            continue;
        }
        let base = match object_name.map(Node::value) {
            Some(value) => value.to_string(),
            None => String::new(),
        };
        let mut entry = Object::from([
            (
                "name".to_owned(),
                Json::Str(format!("{base}::{signal_name}").replace("\n ", " ")),
            ),
            ("model".to_owned(), Json::Bool(true)),
            (
                opentide_schema::keys::OBJECT_PARENT.to_owned(),
                Json::str(uuid),
            ),
            (
                "tlp".to_owned(),
                text_of(meta.get("tlp")).unwrap_or_else(|| Json::str("")),
            ),
        ]);
        for key in ["severity", "description"] {
            if let Some(value) = field(key) {
                entry.insert(key.to_owned(), value);
            }
        }
        entries.push((signal_uuid, Json::Object(entry)));
    }
    entries
}

/// The workspace's object vocabularies as the registry's index holds them,
/// in the families' order.
fn object_vocabularies(workspace: &Workspace) -> Object {
    let config = workspace.configuration().resolved.tree.node();
    let documentation = config.get("documentation");
    let setting = |table: &str, family: &str| {
        documentation
            .and_then(|doc| doc.get(table))
            .and_then(|names| names.get(family))
            .and_then(|node| node.as_str().map(str::to_owned))
    };
    let index = workspace.index();
    let mut out = Object::new();
    for family in OBJECT_TYPES {
        if !workspace
            .configuration()
            .families
            .iter()
            .any(|known| known == family)
        {
            continue;
        }
        let name = setting("object_names", family).unwrap_or_else(|| family.to_owned());
        let metadata = Json::object([
            ("field", Json::str(family)),
            (
                "icon",
                Json::Str(setting("icons", family).unwrap_or_default()),
            ),
            ("name", Json::str(&name)),
            ("description", Json::str(&name)),
            ("model", Json::Bool(true)),
        ]);
        let mut entries = Object::new();
        for (uuid, body) in opentide_workspace::coverage::bucket(index, family) {
            let Some(entry) = vocabulary_entry(family, body) else {
                continue;
            };
            entries.insert(uuid.to_owned(), Json::Object(entry));
            if family == "objective" {
                entries.extend(objective_signal_entries(uuid, body));
            }
        }
        out.insert(
            family.to_owned(),
            Json::object([("metadata", metadata), ("entries", Json::Object(entries))]),
        );
    }
    out
}

/// Every vocabulary in the index's form: the bundled ones, then the
/// workspace's object vocabularies.
fn index_vocabularies(objects: Option<&Workspace>) -> Object {
    let bundled = Vocabularies::bundled();
    let mut out: Object = bundled
        .fields()
        .into_iter()
        .filter_map(|field| {
            bundled
                .get(field)
                .map(|vocabulary| (field.to_owned(), index_vocabulary(&vocabulary)))
        })
        .collect();
    if let Some(workspace) = objects {
        for (field, vocabulary) in object_vocabularies(workspace) {
            out.shift_remove(&field);
            out.insert(field, vocabulary);
        }
    }
    out
}

fn text_member(members: &Object, key: &str) -> String {
    match members.get(key) {
        Some(Json::Str(text)) => text.clone(),
        Some(Json::Null) | None => String::new(),
        Some(other) => document_text(other, false).trim_end().to_owned(),
    }
}

/// An index-form vocabulary as the registry's typed definition dumps it: the
/// metadata's and each entry's other keys under `extra`.
fn definition(vocabulary: &Json) -> Json {
    let members = |key: &str| match vocabulary.get(key) {
        Some(Json::Object(members)) => members.clone(),
        _ => Object::new(),
    };
    let meta = members("metadata");
    let key = match meta.get("key") {
        Some(Json::Str(key)) if key == "id" || key == "name" => key.clone(),
        _ => {
            let model = matches!(meta.get("model"), Some(Json::Bool(true)));
            if model { "id" } else { "name" }.to_owned()
        }
    };
    let stages = match meta.get("stages") {
        Some(Json::Array(stages)) => stages
            .iter()
            .filter_map(|stage| match stage {
                Json::Object(_) => Some(stage.clone()),
                Json::Str(name) => Some(Json::object([("name", Json::str(name))])),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    };
    const META_KNOWN: [&str; 6] = ["name", "description", "icon", "model", "key", "stages"];
    let extra: Object = meta
        .iter()
        .filter(|(name, _)| !META_KNOWN.contains(&name.as_str()))
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect();
    let metadata = Json::object([
        ("name", Json::Str(text_member(&meta, "name"))),
        ("field", Json::Str(text_member(&meta, "field"))),
        ("description", Json::Str(text_member(&meta, "description"))),
        ("icon", Json::Str(text_member(&meta, "icon"))),
        ("key", Json::Str(key.clone())),
        ("model", Json::Bool(key == "id")),
        ("stages", Json::Array(stages)),
        ("extra", Json::Object(extra)),
    ]);
    const ENTRY_RESERVED: [&str; 7] = [
        "name",
        "version",
        "removed",
        "description",
        "icon",
        "link",
        "tide.vocab.stages",
    ];
    let entries = members("entries")
        .into_iter()
        .map(|(key, entry)| {
            let Json::Object(fields) = entry else {
                return (key, Json::Null);
            };
            let removed = text_member(&fields, "removed");
            let version = text_member(&fields, "version");
            let stages = match fields.get("tide.vocab.stages") {
                Some(Json::Array(items)) => items.clone(),
                Some(Json::Str(stage)) => vec![Json::str(stage)],
                _ => Vec::new(),
            };
            let extra: Object = fields
                .iter()
                .filter(|(name, _)| !ENTRY_RESERVED.contains(&name.as_str()))
                .map(|(name, value)| (name.clone(), value.clone()))
                .collect();
            (
                key,
                Json::object([
                    ("name", Json::Str(text_member(&fields, "name"))),
                    (
                        "version",
                        Json::Str(if version.is_empty() {
                            "1.0".to_owned()
                        } else {
                            version
                        }),
                    ),
                    (
                        "removed",
                        if removed.is_empty() {
                            Json::Null
                        } else {
                            Json::Str(removed)
                        },
                    ),
                    (
                        "description",
                        Json::Str(text_member(&fields, "description")),
                    ),
                    ("icon", Json::Str(text_member(&fields, "icon"))),
                    ("link", Json::Str(text_member(&fields, "link"))),
                    ("tide.vocab.stages", Json::Array(stages)),
                    ("extra", Json::Object(extra)),
                ]),
            )
        })
        .collect();
    Json::object([("metadata", metadata), ("entries", Json::Object(entries))])
}

/// `opentide://vocabularies`: each vocabulary's metadata, entry count and URI.
fn vocabularies_listing(objects: Option<&Workspace>) -> Json {
    Json::Object(
        index_vocabularies(objects)
            .into_iter()
            .map(|(field, vocabulary)| {
                let dumped = definition(&vocabulary);
                let count = match dumped.get("entries") {
                    Some(Json::Object(entries)) => entries.len(),
                    _ => 0,
                };
                let listing = Json::object([
                    (
                        "metadata",
                        dumped.get("metadata").cloned().unwrap_or(Json::Null),
                    ),
                    ("entry_count", Json::from(count)),
                    ("uri", Json::Str(format!("opentide://vocabularies/{field}"))),
                ]);
                (field, listing)
            })
            .collect(),
    )
}

fn vocabulary(objects: Option<&Workspace>, name: &str) -> Json {
    let all = index_vocabularies(objects);
    match all.get(name) {
        Some(vocabulary) => definition(vocabulary),
        None => Json::object([
            ("error", Json::Str(format!("Unknown vocabulary {name:?}"))),
            ("available", sorted_names(all.keys())),
        ]),
    }
}

/// `opentide://platforms`: what each platform can do here.
fn platforms(workspace: &Workspace) -> Json {
    let resolved = &workspace.configuration().resolved;
    Json::Array(
        PLATFORMS
            .iter()
            .map(|name| {
                let enabled = resolved.platform_enabled(name);
                Json::object([
                    ("name", Json::str(*name)),
                    ("enabled", Json::Bool(enabled)),
                    ("can_deploy", Json::Bool(true)),
                    (
                        "can_validate",
                        Json::Bool(
                            opentide_schema::platforms::get(name)
                                .is_some_and(|platform| platform.live_check),
                        ),
                    ),
                    (
                        "can_query",
                        Json::Bool(super::queries::query_platforms().contains(name)),
                    ),
                    (
                        "backtest",
                        opentide_schema::platforms::get(name)
                            .map_or(Json::Null, |platform| backtest_json(platform.backtest)),
                    ),
                    (
                        "exclusions",
                        opentide_schema::platforms::get(name).map_or(Json::Null, |platform| {
                            serialised(&opentide_workspace::info::ExclusionInfo::of(
                                platform.exclusions,
                            ))
                        }),
                    ),
                ])
            })
            .collect(),
    )
}

/// A platform's `backtest` capability, serialised from the one type
/// `opentide info --json` prints ([`opentide_workspace::info::BacktestInfo`]),
/// so the two documents cannot drift apart.
fn backtest_json(support: opentide_schema::platforms::BacktestSupport) -> Json {
    serialised(&opentide_workspace::info::BacktestInfo::of(support))
}

/// `value` as `opentide info --json` writes it.
fn serialised(value: &impl serde::Serialize) -> Json {
    serde_json::to_string(value)
        .ok()
        .and_then(|text| Json::parse(&text).ok())
        .unwrap_or(Json::Null)
}

fn path_json(path: &Path) -> Json {
    Json::Str(path.to_string_lossy().into_owned())
}

/// The `paths` member of the index: where the workspace keeps its objects,
/// schemas, templates, exports and documentation.
fn index_paths(workspace: &Workspace) -> Object {
    let config = workspace.configuration().resolved.tree.node();
    let root = workspace.roots().workspace.clone();
    let relative = |section: &str, key: &str, default: &str| {
        let value = paths_value(config, section, key).unwrap_or_else(|| default.to_owned());
        OsFs.resolve(&root.join(value))
    };
    let objects = |key: &str| {
        paths_value(config, "objects", key).map(|value| OsFs.resolve(&root.join(value)))
    };
    let mut tide = Object::new();
    for family in OBJECT_TYPES {
        if let Some(path) = objects(family) {
            tide.insert(family.to_owned(), path_json(&path));
        }
    }
    let opentide = root.join(".opentide");
    let mut exports =
        paths_value(config, "exports", "root").unwrap_or_else(|| ".opentide/exports/".into());
    if !exports.ends_with('/') {
        exports.push('/');
    }
    tide.extend([
        (
            "json_schemas".to_owned(),
            path_json(&relative("opentide", "schemas", ".opentide/schemas/")),
        ),
        (
            "templates".to_owned(),
            path_json(&relative("opentide", "templates", ".opentide/templates/")),
        ),
        (
            "exports".to_owned(),
            path_json(&OsFs.resolve(&root.join(&exports))),
        ),
        (
            "snippet_file".to_owned(),
            path_json(
                &OsFs.resolve(
                    &root.join(
                        paths_value(config, "objects", "snippet_file")
                            .unwrap_or_else(|| ".vscode/model-templates.code-snippets".into()),
                    ),
                ),
            ),
        ),
        (
            "custom_configurations".to_owned(),
            path_json(&opentide.join("configurations")),
        ),
    ]);
    let docs = |key: &str, default: &str| path_json(&relative("docs", key, default));
    let mut paths = Object::from([
        ("_workspace_root".to_owned(), path_json(&root)),
        ("opentide".to_owned(), path_json(&opentide)),
    ]);
    paths.extend(
        tide.iter()
            .filter(|(key, _)| key.as_str() != "custom_configurations")
            .map(|(key, value)| (key.clone(), value.clone())),
    );
    paths.extend([
        ("inflight".to_owned(), path_json(&opentide.join("inflight"))),
        ("docs_folder".to_owned(), docs("root", "docs/")),
        ("rules_docs_folder".to_owned(), docs("rules", "docs/rules/")),
        (
            "objectives_docs_folder".to_owned(),
            docs("objectives", "docs/objectives/"),
        ),
        (
            "threats_docs_folder".to_owned(),
            docs("threats", "docs/threats/"),
        ),
        (
            "custom_configurations".to_owned(),
            path_json(&opentide.join("configurations")),
        ),
        ("_artifacts".to_owned(), artifact_files(config)),
        ("tide".to_owned(), Json::Object(tide.clone())),
    ]);
    paths
}

/// The generated files of each artifact kind, by kind.
fn artifact_files(config: Node<'_>) -> Json {
    Json::Object(
        ["schemas", "templates", "exports"]
            .into_iter()
            .map(|kind| {
                (
                    kind.to_owned(),
                    Json::Object(
                        artifacts(config, kind)
                            .into_iter()
                            .map(|(key, file)| (key, Json::Str(file)))
                            .collect(),
                    ),
                )
            })
            .collect(),
    )
}

/// The `objects` member of the index: each family's objects, then the
/// signals under their own family.
fn index_objects(index: &opentide_workspace::index::Index) -> Object {
    let mut families: Object = index
        .objects
        .iter()
        .map(|(family, bucket)| {
            (
                family.clone(),
                Json::Object(
                    bucket
                        .iter()
                        .map(|(uuid, object)| {
                            (uuid.clone(), object.root().map_or(Json::Null, node_json))
                        })
                        .collect(),
                ),
            )
        })
        .collect();
    families.insert(
        opentide_workspace::index::SIGNAL_FAMILY.to_owned(),
        Json::Object(
            index
                .signals
                .values()
                .map(|signal| {
                    let mut body = node_json(signal.node.node());
                    if let Json::Object(members) = &mut body {
                        members.insert(
                            opentide_workspace::index::SIGNAL_OWNER_FIELD.to_owned(),
                            Json::str(&signal.owner),
                        );
                    }
                    (signal.uuid.clone(), body)
                })
                .collect(),
        ),
    );
    families
}

/// The files that did not load, with the code and error of each.
fn parse_errors_json(index: &opentide_workspace::index::Index) -> Json {
    Json::Array(
        index
            .load_errors
            .iter()
            .map(|error| {
                Json::object([
                    ("path", path_json(&error.path)),
                    ("object_type", Json::str(&error.family)),
                    ("code", Json::str(error.code)),
                    ("error", Json::str(&error.error)),
                ])
            })
            .collect(),
    )
}

/// The files that repeat an object's uuid.
fn duplicate_files_json(index: &opentide_workspace::index::Index) -> Json {
    Json::Array(
        index
            .duplicates
            .iter()
            .map(|duplicate| {
                Json::object([
                    ("path", path_json(&duplicate.path)),
                    ("object_type", Json::str(&duplicate.family)),
                    ("uuid", Json::str(&duplicate.uuid)),
                    ("message", Json::str(&duplicate.message)),
                ])
            })
            .collect(),
    )
}

/// The object files found inside another object's folder.
fn nested_files_json(index: &opentide_workspace::index::Index) -> Json {
    Json::Array(
        index
            .nested
            .iter()
            .map(|nested| {
                Json::object([
                    ("path", path_json(&nested.path)),
                    ("folder", path_json(&nested.folder)),
                    ("object_type", Json::str(&nested.family)),
                ])
            })
            .collect(),
    )
}

/// `opentide://index`: the registry's index as far as it
/// is the workspace's: its paths, configuration, vocabularies, generated
/// schemas and templates, objects and the files they came from.
fn index(workspace: &Workspace, context: &Context<'_>) -> Json {
    let _ = context;
    let config = workspace.configuration().resolved.tree.node();
    let paths = index_paths(workspace);
    let schemas = json_schemas(workspace);
    let index = workspace.index();
    let families = index_objects(index);
    let object_vocab = object_vocabularies(workspace);
    Json::object([
        ("paths", Json::Object(paths)),
        ("configurations", node_json(config)),
        ("vocabs", Json::Object(index_vocabularies(Some(workspace)))),
        (
            "framework_schemas",
            Json::Object(
                schemas
                    .iter()
                    .map(|(identifier, path, _)| (identifier.clone(), path_json(path)))
                    .collect(),
            ),
        ),
        (
            "json_schemas",
            Json::Object(
                schemas
                    .into_iter()
                    .map(|(identifier, _, content)| (identifier, content))
                    .collect(),
            ),
        ),
        ("templates", Json::Object(templates(workspace))),
        ("parse_errors", parse_errors_json(index)),
        ("duplicate_files", duplicate_files_json(index)),
        ("nested_object_files", nested_files_json(index)),
        ("objects", Json::Object(families)),
        (
            "files",
            Json::Object(
                index
                    .files()
                    .into_iter()
                    .map(|(uuid, name)| (uuid, Json::Str(name)))
                    .collect(),
            ),
        ),
        (
            "file_paths",
            Json::Object(
                index
                    .file_paths
                    .iter()
                    .map(|(uuid, path)| (uuid.clone(), path_json(path)))
                    .collect(),
            ),
        ),
        (
            "indexes",
            Json::object([("objects", Json::object(object_vocab))]),
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_simple_variable_takes_no_reserved_character_and_a_reserved_one_does() {
        assert_eq!(expand("att%26ck", false), Some("att&ck".to_owned()));
        assert_eq!(expand("att&ck", false), None);
        assert_eq!(
            expand("att&ck.groups", true),
            Some("att&ck.groups".to_owned())
        );
        assert_eq!(expand("a/b", false), None);
        assert_eq!(expand("rule::1.1", false), Some("rule::1.1".to_owned()));
        assert_eq!(expand("a?b", true), None);
        assert_eq!(expand("", true), None);
    }

    #[test]
    fn a_family_alias_resolves_to_its_highest_version() {
        let keys = ["rule::1.0", "rule::1.1", "threat::1.0"];
        assert_eq!(
            resolve_family_key(keys, "rules").as_deref(),
            Some("rule::1.1")
        );
        assert_eq!(
            resolve_family_key(keys, "rule.1.0").as_deref(),
            Some("rule::1.0")
        );
        assert_eq!(
            resolve_family_key(keys, "rule::1.0").as_deref(),
            Some("rule::1.0")
        );
        assert_eq!(resolve_family_key(keys, "widget"), None);
        assert_eq!(
            schema_artifact_identifier("rule.1.0.schema.json").as_deref(),
            Some("rule::1.0")
        );
        assert_eq!(schema_artifact_identifier("opentide.schema.json"), None);
    }

    #[test]
    fn a_vocabulary_dumps_its_other_keys_under_extra() {
        let vocabulary = Vocabularies::bundled().get("tlp").unwrap();
        let dumped = definition(&index_vocabulary(&vocabulary));
        let metadata = dumped.get("metadata").unwrap();
        assert_eq!(metadata.get("key"), Some(&Json::str("name")));
        assert_eq!(
            metadata.get("extra").and_then(|extra| extra.get("field")),
            Some(&Json::str("tlp"))
        );
        let Some(Json::Object(entries)) = dumped.get("entries") else {
            panic!("no entries");
        };
        let (_, first) = entries.get_index(0).unwrap();
        assert_eq!(first.get("removed"), Some(&Json::Null));
        assert!(first.get("extra").is_some());
    }

    /// A vocabulary's other keys reach the registry's index as the document
    /// wrote them (#1967): a nested table, non-ASCII text, integers at the
    /// `i64` bounds, a float, a date as its text, and a list, at the top level and
    /// in an entry, each table in key order. The expected text is what the
    /// `toml::Value` conversion this replaced wrote.
    #[test]
    fn a_vocabulary_index_keeps_the_values_of_its_other_keys() {
        let vocabulary = opentide_schema::vocab::Vocabulary::parse(
            r#"
name = "Edge"
field = "edge"
key = "name"
released = 2024-05-06
ratio = 2.0
"vocab.search_hints" = false
[reference]
title = "日本語 é 😀"
pages = [1, 2]
[reference.nested]
deep = { x = 9223372036854775807, y = -9223372036854775808 }
[[keys]]
name = "ünï"
alias = ["Ä", 2, true]
seen = 2023-01-02T03:04:05Z
[keys.more]
"dotted.key" = "日本"
"#,
            "edge",
        )
        .unwrap();
        let dumped = index_vocabulary(&vocabulary);
        let metadata = dumped.get("metadata").unwrap();
        let entry = dumped
            .get("entries")
            .and_then(|entries| entries.get("ünï"))
            .unwrap();
        assert_eq!(
            metadata.to_compact(),
            concat!(
                r#"{"name":"Edge","field":"edge","description":"","icon":"","key":"name","model":false,"stages":[],"#,
                r#""ratio":2.0,"reference":{"nested":{"deep":{"x":9223372036854775807,"y":-9223372036854775808}},"#,
                r#""pages":[1,2],"title":"日本語 é 😀"},"released":"2024-05-06","vocab.search_hints":false}"#,
            )
        );
        assert_eq!(
            entry.to_compact(),
            concat!(
                r#"{"name":"ünï","version":"1.0","description":"","icon":"","link":"","tide.vocab.stages":[],"#,
                r#""alias":["Ä",2,true],"more":{"dotted.key":"日本"},"seen":"2023-01-02T03:04:05Z"}"#,
            )
        );
    }

    #[test]
    fn a_family_alias_takes_a_worded_version_after_every_number() {
        let keys = ["rule::1.10", "rule::1.beta", "rule::1.rc", "rule::1.9"];
        assert_eq!(
            resolve_family_key(keys, "rule").as_deref(),
            Some("rule::1.rc")
        );
        assert_eq!(
            resolve_family_key(["rule::1.10", "rule::1.9"], "rule").as_deref(),
            Some("rule::1.10")
        );
    }

    #[test]
    fn a_missing_artifacts_table_names_no_file() {
        let document = opentide_schema::node::load("paths:\n  artifacts: none\n").unwrap();
        assert!(artifacts(document.root_node().unwrap(), "schemas").is_empty());
    }

    /// The typed form takes what a vocabulary's document holds, whatever its
    /// shape: a stage may be its name alone, a value that is no text is
    /// written as JSON, and what is no table is empty.
    #[test]
    fn a_vocabulary_of_loose_shapes_is_dumped_as_the_typed_form() {
        let vocabulary = Json::parse(
            r#"{"metadata": {"name": 7, "model": true,
                             "stages": ["build", {"id": "s"}, 4]},
                "entries": {"a": {"name": [1], "tide.vocab.stages": "build"}, "b": "bare"}}"#,
        )
        .unwrap();
        let dumped = definition(&vocabulary);
        assert_eq!(
            dumped.get("metadata").unwrap().to_compact(),
            r#"{"name":"7","field":"","description":"","icon":"","key":"id","model":true,"stages":[{"name":"build"},{"id":"s"}],"extra":{}}"#
        );
        assert_eq!(
            dumped.get("entries").unwrap().to_compact(),
            r#"{"a":{"name":"[1]","version":"1.0","removed":null,"description":"","icon":"","link":"","tide.vocab.stages":["build"],"extra":{}},"b":null}"#
        );
        let empty = definition(&Json::str("none"));
        assert_eq!(empty.get("entries"), Some(&Json::object::<&str>([])));
        assert_eq!(
            empty.get("metadata").and_then(|m| m.get("key")),
            Some(&Json::str("name"))
        );
    }
}
