//! Inflight preview shards:
//! open pull requests' objects, one `<uuid>.json` per object under
//! `.opentide/inflight/`, published to the default branch so the explorer
//! and the documentation can preview them.
//!
//! A shard is an envelope (`schema: inflight.shard::1.0`, `written_at`,
//! `object`, `change`) or, from before the envelope, the object itself.
//! [`overlay`] lays them over an index, version-gated: a shard replaces the
//! committed object when its `metadata.version` is higher, or equal and the
//! shard is an envelope.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use indexmap::IndexMap;
use opentide_schema::node::Document;
use opentide_schema::tree::{Node, Value};
use opentide_workspace::Index;
use opentide_workspace::index::{ReferenceKind, fold_uuid};

use super::relations::node_text;
use crate::json::Json;

/// The envelope's schema.
pub const SHARD_SCHEMA: &str = "inflight.shard::1.0";

/// One shard file that parsed.
#[derive(Debug, Clone)]
pub struct Shard {
    /// The file.
    pub path: PathBuf,
    /// What it holds.
    pub document: Arc<Document>,
}

impl Shard {
    /// The shard's root mapping.
    pub fn root(&self) -> Option<Node<'_>> {
        self.document
            .root_node()
            .filter(|root| matches!(root.value(), Value::Map(_)))
    }

    /// Whether it is an envelope.
    pub fn is_wrapped(&self) -> bool {
        self.root()
            .and_then(|root| root.get("schema"))
            .and_then(Node::as_str)
            .is_some_and(|schema| schema.starts_with("inflight.shard"))
    }

    /// The object it carries (`shard_object`): an envelope's `object`, or the
    /// shard itself.
    pub fn object(&self) -> Option<Node<'_>> {
        let root = self.root()?;
        if self.is_wrapped()
            && let Some(object) = root.get("object")
            && matches!(object.value(), Value::Map(_))
        {
            return Some(object);
        }
        Some(root)
    }
}

/// `metadata.version` as an integer: a float truncated toward zero, a
/// boolean as 0 or 1, a string parsed after trimming; 0 when it is missing
/// or not a number.
pub fn object_version(body: Node<'_>) -> i64 {
    let Some(metadata) = body
        .get("metadata")
        .filter(|m| matches!(m.value(), Value::Map(_)))
    else {
        return 0;
    };
    match metadata.get("version").map(Node::value) {
        Some(Value::Int(version)) => version,
        #[expect(
            clippy::cast_possible_truncation,
            reason = "a float version truncates toward zero, as this cast does; out of range saturates"
        )]
        Some(Value::Float(version)) if version.is_finite() => version.trunc() as i64,
        Some(Value::Bool(flag)) => i64::from(flag),
        Some(Value::Str(text)) => text.trim().parse().unwrap_or(0),
        _ => 0,
    }
}

/// An object's UUID: `uuid`, else `metadata.uuid`.
pub fn object_uuid(body: Node<'_>) -> Option<String> {
    let named = |node: &Node<'_>| opentide_workspace::index::holds_name(*node);
    body.get("uuid")
        .filter(named)
        .or_else(|| {
            body.get("metadata")
                .filter(|m| matches!(m.value(), Value::Map(_)))
                .and_then(|metadata| metadata.get("uuid"))
                .filter(named)
        })
        .map(node_text)
}

/// The family an object says it is: its schema's prefix,
/// else the first section it has.
pub fn object_family(body: Node<'_>) -> Option<String> {
    if let Some(schema) = body
        .get("metadata")
        .filter(|m| matches!(m.value(), Value::Map(_)))
        .and_then(|metadata| metadata.get("schema"))
        .and_then(Node::as_str)
        && schema.contains("::")
    {
        return schema.split("::").next().map(str::to_owned);
    }
    let has = |key: &str| {
        body.get(key).is_some_and(
            |value| matches!(value.value(), Value::Map(entries) if !entries.is_empty()),
        )
    };
    if has("threat") {
        Some("threat".into())
    } else if has("objective") {
        Some("objective".into())
    } else if has("configurations") {
        Some("rule".into())
    } else {
        None
    }
}

/// The shard files of `dir` that parse, by the UUID of the object each
/// carries, in file name order: a later file with
/// the same UUID replaces an earlier one. A file that is not JSON is
/// skipped.
pub fn load(dir: &Path) -> IndexMap<String, Shard> {
    let mut shards = IndexMap::new();
    let Ok(entries) = opentide_workspace::fs::list(dir) else {
        return shards;
    };
    let mut paths: Vec<PathBuf> = entries
        .into_iter()
        .map(opentide_workspace::fs::Listed::into_path)
        .filter(|path| path.extension().is_some_and(|ext| ext == "json") && path.is_file())
        .collect();
    paths.sort();
    for path in paths {
        let Some(document) = std::fs::read_to_string(&path)
            .ok()
            .and_then(|text| parse(&text))
        else {
            tracing::warn!(path = %path.display(), "inflight_shard_invalid_json");
            continue;
        };
        let shard = Shard {
            path,
            document: Arc::new(document),
        };
        if let Some(uuid) = shard.object().and_then(object_uuid) {
            shards.insert(uuid, shard);
        }
    }
    shards
}

/// A JSON document, as a node tree in its keys' order.
fn parse(text: &str) -> Option<Document> {
    serde_json::from_str::<serde::de::IgnoredAny>(text).ok()?;
    opentide_schema::node::load(text).ok()
}

/// Whether `shard` replaces `existing`.
fn replaces(existing: Node<'_>, shard: &Shard, object: Node<'_>) -> bool {
    let (current, candidate) = (object_version(existing), object_version(object));
    candidate > current || (candidate == current && shard.is_wrapped())
}

/// `index` with `shards` laid over it: a shard of
/// a family the index has replaces the committed object or adds one; the
/// signals of every objective a shard replaced are indexed again once all are
/// in place. A preview that fails its model check, or whose references do not
/// resolve once the others are laid over, is left out ([`vet`]): what it
/// would have replaced stays as committed.
pub fn overlay(index: &Index, shards: &IndexMap<String, Shard>) -> (Index, Vec<Skipped>) {
    vet(
        index,
        previews(index, shards),
        &super::docs::catalog::check_model,
    )
}

/// The objects of `shards` that would replace or add one in `index`:
/// the version gate of [`overlay`], before [`vet`]. A caller that lays a
/// preview over a workspace of its own (`opentide drift`) reads them here.
pub fn previews(index: &Index, shards: &IndexMap<String, Shard>) -> Vec<Preview> {
    let mut previews = Vec::new();
    for (uuid, shard) in shards {
        let Some(object) = shard.object() else {
            continue;
        };
        let Some(family) = object_family(object).filter(|f| index.objects.contains_key(f)) else {
            tracing::warn!(uuid, "inflight_skip_unknown_family");
            continue;
        };
        if let Some(existing) = index
            .object(&family, uuid)
            .and_then(opentide_workspace::Object::root)
            && !replaces(existing, shard, object)
        {
            continue;
        }
        // The object as a document of its own, read back from its JSON.
        let Ok(document) = opentide_schema::node::load(&Json::from_node(object).to_compact())
        else {
            continue;
        };
        previews.push(Preview {
            family,
            uuid: uuid.clone(),
            path: shard.path.clone(),
            document: Arc::new(document),
            change: shard
                .root()
                .filter(|_| shard.is_wrapped())
                .and_then(|root| root.get("change"))
                .map(Json::from_node),
        });
    }
    previews
}

/// An object an inflight shard previews, read and ready to lay over the
/// index.
#[derive(Debug, Clone)]
pub struct Preview {
    /// Its family (`rule`, `threat`, `objective`).
    pub family: String,
    /// Its UUID.
    pub uuid: String,
    /// The shard file.
    pub path: PathBuf,
    /// The object.
    pub document: Arc<Document>,
    /// The shard's `change`: the pull or merge request it comes from.
    pub change: Option<Json>,
}

/// A preview left out of the overlay, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Skipped {
    /// The shard file.
    pub path: PathBuf,
    /// The object's UUID.
    pub uuid: String,
    /// The object's `name`, when it has one.
    pub name: Option<String>,
    /// The pull or merge request, as its forge names it (`PR #12`, `MR !7`),
    /// with its link when the shard has one.
    pub change: Option<String>,
    /// The first error.
    pub error: String,
}

impl Skipped {
    /// The warning a run shows for it: the shard file (from `root` when
    /// inside it), the object, its pull or merge request, the error.
    pub fn warning(&self, root: &Path) -> String {
        let file = self
            .path
            .strip_prefix(root)
            .unwrap_or(&self.path)
            .to_string_lossy()
            .replace('\\', "/");
        let mut object = self.uuid.clone();
        if let Some(name) = &self.name {
            object.push_str(&format!(" {name:?}"));
        }
        if let Some(change) = &self.change {
            object.push_str(&format!(" from {change}"));
        }
        format!(
            "inflight preview {file} skipped: {object}: {}; the committed object is shown instead",
            self.error
        )
    }
}

/// `change` as a reader names it: `PR #12`, `MR !7`, with its URL.
fn change_label(change: &Json) -> Option<String> {
    let number = match change.get("number") {
        Some(Json::Int(number)) => Some(number.to_string()),
        Some(Json::Str(text)) if !text.is_empty() => Some(text.clone()),
        _ => None,
    };
    let url = change
        .get("url")
        .and_then(Json::as_str)
        .filter(|url| !url.is_empty());
    let platform = change.get("platform").and_then(Json::as_str);
    let label = number.map(|number| match platform {
        Some("gitlab") => format!("MR !{number}"),
        _ => format!("PR #{number}"),
    });
    match (label, url) {
        (Some(label), Some(url)) => Some(format!("{label} ({url})")),
        (Some(label), None) => Some(label),
        (None, Some(url)) => Some(url.to_owned()),
        (None, None) => change
            .get("source_path")
            .and_then(Json::as_str)
            .map(|path| format!("a change to {path}")),
    }
}

/// `index` with the `previews` that hold up laid over it, and those that do
/// not. A preview is left out when its object fails `check`, its model check
/// ([`check_model`](super::docs::catalog::check_model)), or when, laid over
/// with the others, a reference that has to resolve (a rule's
/// `detection_model`, an objective's `threats`) no longer does: its own, or a
/// committed object's that named a signal the preview drops. The check runs
/// again after each round that leaves one out, so a preview that only held
/// up through a left-out one is left out too. A reference already broken in
/// `index` is not a preview's doing.
pub fn vet(
    index: &Index,
    previews: Vec<Preview>,
    check: &dyn Fn(&str, &Document) -> Result<(), super::PhaseError>,
) -> (Index, Vec<Skipped>) {
    let mut skipped = Vec::new();
    let mut kept = Vec::new();
    for preview in previews {
        match check(&preview.family, &preview.document) {
            Ok(()) => kept.push(preview),
            Err(error) => skipped.push(skip(preview, error.detail)),
        }
    }
    let committed = broken_references(index);
    loop {
        let overlaid = apply(index, &kept);
        let mut blamed: IndexMap<String, String> = IndexMap::new();
        for reference in &overlaid.references {
            if !must_resolve(&reference.kind)
                || reference.target.is_empty()
                || resolves(&overlaid, reference)
                || committed.contains(&(reference.from.clone(), reference.target.clone()))
            {
                continue;
            }
            let field = reference.field_path.join(".");
            let (culprit, error) = if kept.iter().any(|p| same(&p.uuid, &reference.from)) {
                (
                    reference.from.clone(),
                    format!(
                        "{field}: {} does not exist in the catalogue",
                        reference.target
                    ),
                )
            } else if let Some(owner) = index
                .signal(&reference.target)
                .map(|signal| signal.owner.clone())
                .filter(|owner| kept.iter().any(|p| same(&p.uuid, owner)))
            {
                (
                    owner,
                    format!(
                        "it drops the signal {}, which {} names in {field}",
                        reference.target, reference.from
                    ),
                )
            } else {
                continue;
            };
            blamed
                .entry(fold_uuid(&culprit).into_owned())
                .or_insert(error);
        }
        if blamed.is_empty() {
            for preview in &skipped {
                tracing::warn!(
                    path = %preview.path.display(),
                    uuid = preview.uuid.as_str(),
                    change = preview.change.as_deref().unwrap_or_default(),
                    error = preview.error.as_str(),
                    "inflight_preview_skipped"
                );
            }
            return (overlaid, skipped);
        }
        let mut still = Vec::new();
        for preview in kept {
            match blamed.get(fold_uuid(&preview.uuid).as_ref()) {
                Some(error) => {
                    let error = error.clone();
                    skipped.push(skip(preview, error));
                }
                None => still.push(preview),
            }
        }
        kept = still;
    }
}

fn skip(preview: Preview, error: String) -> Skipped {
    let name = preview
        .document
        .root_node()
        .and_then(|root| root.get("name"))
        .and_then(Node::as_str)
        .filter(|name| !name.is_empty())
        .map(str::to_owned);
    Skipped {
        path: preview.path,
        uuid: preview.uuid,
        name,
        change: preview.change.as_ref().and_then(change_label),
        error,
    }
}

/// `index` with `previews` laid over it, its signals and references read
/// again.
fn apply(index: &Index, previews: &[Preview]) -> Index {
    let mut overlaid = index.clone();
    for preview in previews {
        overlaid.overlay(
            &preview.family,
            &preview.uuid,
            preview.path.clone(),
            Arc::clone(&preview.document),
        );
    }
    // Any family's preview can take a UUID a definition had, so the library is read again.
    overlaid.rebuild_signals();
    overlaid.refresh_references();
    overlaid
}

/// The references the documentation cannot render without: a rule's
/// `detection_model`, an objective's `threats` and the signals an objective binds (`reuse`).
fn must_resolve(kind: &ReferenceKind) -> bool {
    matches!(
        kind,
        ReferenceKind::DetectionModel | ReferenceKind::Threat | ReferenceKind::Binding
    )
}

/// Whether two UUIDs are one, without regard to case.
fn same(a: &str, b: &str) -> bool {
    fold_uuid(a) == fold_uuid(b)
}

/// Whether `index` holds what `reference` names, in any case (RFC 0011): a binding names a
/// signal of the library; any other reference an object of any family or a signal.
fn resolves(index: &Index, reference: &opentide_workspace::index::Reference) -> bool {
    let uuid = reference.target.as_str();
    if reference.kind == ReferenceKind::Binding {
        return index.signal(uuid).is_some();
    }
    index.canonical(uuid).is_some()
}

/// The references of `index` that already do not resolve, as (from, target).
fn broken_references(index: &Index) -> HashSet<(String, String)> {
    index
        .references
        .iter()
        .filter(|reference| must_resolve(&reference.kind) && !resolves(index, reference))
        .map(|reference| (reference.from.clone(), reference.target.clone()))
        .collect()
}

/// Whether `path`, relative to the workspace with `/`, is an object file
/// the shards preview: `objects/<threats|objectives|rules>/<name>.yaml` (or
/// `.yml`).
pub fn is_object_yaml(path: &str) -> bool {
    let path = path.replace('\\', "/");
    let parts: Vec<&str> = path.split('/').collect();
    let [first, family, file] = parts.as_slice() else {
        return false;
    };
    *first == "objects"
        && ["threats", "objectives", "rules"].contains(family)
        && [".yaml", ".yml"].iter().any(|extension| {
            file.strip_suffix(extension)
                .is_some_and(|stem| !stem.is_empty())
        })
}

/// The environment, as the change metadata reads it.
pub type Env<'a> = &'a dyn Fn(&str) -> Option<String>;

/// A variable's value, `None` when unset.
fn var(env: Env<'_>, name: &str) -> Json {
    env(name).map_or(Json::Null, Json::Str)
}

/// `os.getenv(name) or fallback`: an empty value falls through.
fn var_or(env: Env<'_>, name: &str, fallback: Option<&Json>) -> Json {
    match env(name).filter(|value| !value.is_empty()) {
        Some(value) => Json::Str(value),
        None => fallback.cloned().unwrap_or(Json::Null),
    }
}

/// What a path segment of an Azure Repos URL escapes: controls, the space
/// and the characters a URL path gives a meaning (`"#%/<>?\`{}`). Letters,
/// digits, `-`, `.`, `_` and `~` stay as they are, as the web portal writes
/// them.
const SEGMENT: &percent_encoding::AsciiSet = &percent_encoding::CONTROLS
    .add(b' ')
    .add(b'"')
    .add(b'#')
    .add(b'%')
    .add(b'/')
    .add(b'<')
    .add(b'>')
    .add(b'?')
    .add(b'\\')
    .add(b'`')
    .add(b'{')
    .add(b'}');

/// An Azure Repos pull request's web address. Azure Pipelines defines no
/// variable that holds it: `SYSTEM_PULLREQUEST_PULLREQUESTURI` is read when
/// a pipeline sets it, otherwise it is built from the collection, the project,
/// the repository and the pull request id, as the web portal forms it. Null
/// when one of them is missing, and when the pipeline builds a repository
/// Azure Repos does not host (`BUILD_REPOSITORY_PROVIDER` other than
/// `TfsGit`, such as `Bitbucket`): the change would then be recorded under the
/// `azure` forge with another forge's pull request, so the run names none.
/// A GitHub repository's pull request is [`azure_github_change`]'s.
fn azure_url(env: Env<'_>) -> Json {
    use percent_encoding::utf8_percent_encode;
    let filled = |name: &str| env(name).filter(|value| !value.trim().is_empty());
    if !filled("BUILD_REPOSITORY_PROVIDER")
        .is_some_and(|provider| provider.trim().eq_ignore_ascii_case("TfsGit"))
    {
        return Json::Null;
    }
    if let Some(uri) = filled("SYSTEM_PULLREQUEST_PULLREQUESTURI") {
        return Json::Str(uri);
    }
    let (Some(collection), Some(project), Some(repository), Some(id)) = (
        filled("SYSTEM_COLLECTIONURI"),
        filled("SYSTEM_TEAMPROJECT"),
        filled("BUILD_REPOSITORY_NAME"),
        filled("SYSTEM_PULLREQUEST_PULLREQUESTID"),
    ) else {
        return Json::Null;
    };
    let segment = |text: &str| utf8_percent_encode(text.trim(), SEGMENT).to_string();
    Json::Str(format!(
        "{}/{}/_git/{}/pullrequest/{}",
        collection.trim().trim_end_matches('/'),
        segment(&project),
        segment(&repository),
        segment(&id)
    ))
}

/// Whether an Azure Pipelines run builds a repository GitHub hosts
/// (`BUILD_REPOSITORY_PROVIDER` is `GitHub`): its pull requests are GitHub's,
/// so they are recorded under the `github` forge.
fn azure_builds_github(env: Env<'_>) -> bool {
    env("BUILD_REPOSITORY_PROVIDER")
        .is_some_and(|provider| provider.trim().eq_ignore_ascii_case("GitHub"))
}

/// The forge a CI run's pull or merge requests belong to, the one its
/// records name as `platform`: the CI's own, but GitHub on Azure Pipelines
/// when the pipeline builds a GitHub repository. `None` outside CI.
#[must_use]
pub fn forge(env: Env<'_>) -> Option<opentide_workspace::state::inflight::Forge> {
    use opentide_workspace::state::inflight::Forge;
    match crate::git::ci(env) {
        crate::git::Ci::GitHub => Some(Forge::GitHub),
        crate::git::Ci::GitLab => Some(Forge::GitLab),
        crate::git::Ci::Azure if azure_builds_github(env) => Some(Forge::GitHub),
        crate::git::Ci::Azure => Some(Forge::Azure),
        crate::git::Ci::Local => None,
    }
}

/// The number and web address of the GitHub pull request an Azure Pipelines
/// run builds ([`azure_builds_github`]), each null when the run does not give
/// it. The number is `SYSTEM_PULLREQUEST_PULLREQUESTNUMBER` alone:
/// `SYSTEM_PULLREQUEST_PULLREQUESTID` is GitHub's internal id of the pull
/// request, which names no pull request on the web or in its API. The address
/// needs `BUILD_REPOSITORY_NAME` as `owner/name`.
fn azure_github_change(env: Env<'_>) -> (Json, Json) {
    use percent_encoding::utf8_percent_encode;
    let number = number(
        env("SYSTEM_PULLREQUEST_PULLREQUESTNUMBER")
            .map(|value| value.trim().to_owned())
            .filter(|value| !value.is_empty()),
    );
    let repository = env("BUILD_REPOSITORY_NAME").unwrap_or_default();
    let url = match (&number, repository.trim().split_once('/')) {
        (Json::Int(number), Some((owner, name)))
            if !owner.is_empty() && !name.is_empty() && !name.contains('/') =>
        {
            Json::Str(format!(
                "https://github.com/{}/{}/pull/{number}",
                utf8_percent_encode(owner, SEGMENT),
                utf8_percent_encode(name, SEGMENT)
            ))
        }
        _ => Json::Null,
    };
    (number, url)
}

/// A number when the value is all digits, else the value.
fn number(value: Option<String>) -> Json {
    match value {
        Some(text) if !text.is_empty() && text.chars().all(|c| c.is_ascii_digit()) => {
            text.parse().map_or(Json::Str(text), Json::Int)
        }
        Some(text) => Json::Str(text),
        None => Json::Null,
    }
}

/// The pull or merge request a shard comes from, as the CI platform
/// describes it: `INFLIGHT_CHANGE_JSON` when it
/// holds a JSON object, else the platform's variables (GitHub's event file
/// for the number, link and title). Its `platform` is the forge that hosts the
/// pull request: `github` on Azure Pipelines too, when the pipeline builds a
/// GitHub repository. `source_path` is the object file from the
/// workspace; `event` the GitHub event file's text, when there is one.
pub fn change(
    env: Env<'_>,
    ci: crate::git::Ci,
    source_path: &str,
    event: Option<&str>,
    recorded_at: &str,
) -> Json {
    if let Some(text) = env("INFLIGHT_CHANGE_JSON").filter(|text| !text.trim().is_empty())
        && let Some(document) = parse(text.trim())
        && let Some(root) = document.root_node()
        && let Json::Object(mut data) = Json::from_node(root)
    {
        data.entry("source_path".into())
            .or_insert_with(|| Json::from(source_path));
        data.entry("recorded_at".into())
            .or_insert_with(|| Json::from(recorded_at));
        return Json::Object(data);
    }
    let mut meta = crate::json::Object::new();
    let mut put = |key: &str, value: Json| {
        meta.insert(key.to_owned(), value);
    };
    match ci {
        crate::git::Ci::GitHub => {
            let payload = event
                .and_then(parse)
                .and_then(|document| document.root_node().map(Json::from_node))
                .unwrap_or(Json::Null);
            let pull = payload
                .get("pull_request")
                .filter(|pull| pull.as_object().is_some());
            let field = |key: &str| {
                pull.and_then(|pull| pull.get(key))
                    .cloned()
                    .unwrap_or(Json::Null)
            };
            let side = |name: &str, key: &str| {
                pull.and_then(|pull| pull.get(name))
                    .filter(|side| side.as_object().is_some())
                    .and_then(|side| side.get(key))
                    .cloned()
            };
            put("platform", Json::from("github"));
            put("number", field("number"));
            put("url", field("html_url"));
            put("title", field("title"));
            put(
                "head_ref",
                var_or(env, "GITHUB_HEAD_REF", side("head", "ref").as_ref()),
            );
            put(
                "base_ref",
                var_or(env, "GITHUB_BASE_REF", side("base", "ref").as_ref()),
            );
            put(
                "head_sha",
                var_or(env, "GITHUB_SHA", side("head", "sha").as_ref()),
            );
        }
        crate::git::Ci::GitLab => {
            let iid = env("CI_MERGE_REQUEST_IID");
            let project = env("CI_PROJECT_URL").unwrap_or_default();
            let url = match &iid {
                Some(iid) if !iid.is_empty() && !project.is_empty() => {
                    Json::Str(format!("{project}/-/merge_requests/{iid}"))
                }
                _ => Json::Null,
            };
            put("platform", Json::from("gitlab"));
            put("number", number(iid));
            put("url", url);
            put("title", var(env, "CI_MERGE_REQUEST_TITLE"));
            put("head_ref", var(env, "CI_MERGE_REQUEST_SOURCE_BRANCH_NAME"));
            put("base_ref", var(env, "CI_MERGE_REQUEST_TARGET_BRANCH_NAME"));
            put("head_sha", var(env, "CI_COMMIT_SHA"));
        }
        crate::git::Ci::Azure => {
            let (platform, number, url) = if azure_builds_github(env) {
                let (number, url) = azure_github_change(env);
                ("github", number, url)
            } else {
                let text = env("SYSTEM_PULLREQUEST_PULLREQUESTNUMBER")
                    .filter(|value| !value.is_empty())
                    .or_else(|| env("SYSTEM_PULLREQUEST_PULLREQUESTID"));
                ("azure", number(text), azure_url(env))
            };
            let branch =
                |name: &str| Json::Str(env(name).unwrap_or_default().replace("refs/heads/", ""));
            put("platform", Json::from(platform));
            put("number", number);
            put("url", url);
            put("title", var(env, "SYSTEM_PULLREQUEST_PULLREQUESTTITLE"));
            put("head_ref", branch("SYSTEM_PULLREQUEST_SOURCEBRANCH"));
            put("base_ref", branch("SYSTEM_PULLREQUEST_TARGETBRANCH"));
            put("head_sha", var(env, "BUILD_SOURCEVERSION"));
        }
        crate::git::Ci::Local => {
            put("platform", Json::from("local"));
            for key in ["number", "url", "title", "head_ref", "base_ref", "head_sha"] {
                put(key, Json::Null);
            }
        }
    }
    put("source_path", Json::from(source_path));
    put("recorded_at", Json::from(recorded_at));
    Json::Object(meta)
}

/// The pull or merge request a deploy records its bindings against, in the
/// inflight id record (deployment-state 1.23): the forge, the number and the
/// URL of *change* ([`change`]'s metadata). `None` when the metadata does not
/// name one (a local run, a number or URL the CI platform did not give), and
/// such a run writes no record.
#[must_use]
pub fn pull_request(change: &Json) -> Option<PullRequest> {
    let forge =
        opentide_workspace::state::inflight::Forge::parse(change.get("platform")?.as_str()?)?;
    let number = match change.get("number")? {
        Json::Int(number) => u64::try_from(*number).ok().filter(|number| *number >= 1)?,
        _ => return None,
    };
    let url = change.get("url")?.as_str()?.trim();
    (!url.is_empty()).then(|| PullRequest {
        forge,
        number,
        url: url.to_owned(),
    })
}

/// The pull or merge request the run's CI metadata names (*env*, and
/// GitHub's event file at `GITHUB_EVENT_PATH`), as the inflight id record
/// lists it; `None` when it names none (such a run records nothing either).
#[must_use]
pub fn this_change(env: Env<'_>) -> Option<(opentide_workspace::state::inflight::Forge, u64)> {
    let ci = crate::git::ci(env);
    let event = env("GITHUB_EVENT_PATH")
        .filter(|path| !path.is_empty())
        .and_then(|path| std::fs::read_to_string(path).ok());
    let meta = change(env, ci, "", event.as_deref(), "");
    pull_request(&meta).map(|pull| (pull.forge, pull.number))
}

/// Whether *record*'s binding of *platform* and *tenant* is held by
/// *change* alone: the copy only that pull or merge request made, which its
/// own run may delete. One another change lists too, open or merged, stays
/// for that change and for `opentide deploy retire-staging`.
#[must_use]
pub fn held_alone(
    record: &opentide_workspace::state::inflight::DeploymentRecord,
    platform: &str,
    tenant: &str,
    change: Option<(opentide_workspace::state::inflight::Forge, u64)>,
) -> bool {
    change.is_some_and(|change| {
        matches!(
            record.changes_of(platform, tenant),
            [only] if (only.forge, only.number) == change
        )
    })
}

/// Why *change* (a pull or merge request run's [`change`] metadata, made
/// in *ci*) names no pull or merge request, in the reader's words: the
/// values the CI platform did not give. `None` when it names one, or the run
/// is local. *event_read* is whether GitHub's event file could be read.
#[must_use]
pub fn unnamed(change: &Json, ci: crate::git::Ci, event_read: bool) -> Option<String> {
    if ci == crate::git::Ci::Local || pull_request(change).is_some() {
        return None;
    }
    let lacks = |key: &str| {
        change.get(key).is_none_or(|value| {
            value.as_str().is_some_and(|text| text.trim().is_empty()) || matches!(value, Json::Null)
        })
    };
    let mut missing: Vec<&str> = Vec::new();
    match ci {
        crate::git::Ci::GitHub if !event_read => {
            missing.push("the event file GITHUB_EVENT_PATH names (unset or unreadable)");
        }
        crate::git::Ci::GitHub => {
            if lacks("number") {
                missing.push("pull_request.number in the event file");
            }
            if lacks("url") {
                missing.push("pull_request.html_url in the event file");
            }
        }
        crate::git::Ci::GitLab => {
            if lacks("number") {
                missing.push("CI_MERGE_REQUEST_IID");
            }
            if lacks("url") {
                missing.push("CI_PROJECT_URL");
            }
        }
        crate::git::Ci::Azure
            if change.get("platform").and_then(Json::as_str) == Some("github") =>
        {
            if lacks("number") {
                missing.push("SYSTEM_PULLREQUEST_PULLREQUESTNUMBER");
            } else if lacks("url") {
                missing.push("BUILD_REPOSITORY_NAME as owner/name");
            }
        }
        crate::git::Ci::Azure => {
            if lacks("number") {
                missing.push(
                    "SYSTEM_PULLREQUEST_PULLREQUESTNUMBER or SYSTEM_PULLREQUEST_PULLREQUESTID",
                );
            }
            if lacks("url") {
                missing.push(
                    "BUILD_REPOSITORY_PROVIDER GitHub, or TfsGit (a repository Azure Repos \
                     hosts) with \
                     SYSTEM_COLLECTIONURI, SYSTEM_TEAMPROJECT, BUILD_REPOSITORY_NAME and \
                     SYSTEM_PULLREQUEST_PULLREQUESTID (or SYSTEM_PULLREQUEST_PULLREQUESTURI)",
                );
            }
        }
        crate::git::Ci::Local => {}
    }
    if missing.is_empty() {
        missing.push("a pull or merge request number of 1 or more");
    }
    Some(missing.join("; "))
}

/// A pull or merge request, as [`pull_request`] reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PullRequest {
    /// Its forge.
    pub forge: opentide_workspace::state::inflight::Forge,
    /// Its number, or the merge request IID.
    pub number: u64,
    /// Its URL.
    pub url: String,
}

impl PullRequest {
    /// The record's entry for a deploy of a rule at *version*
    /// (`metadata.version`; a version below 1 is kept as `None`, which the
    /// record refuses) made at *recorded_at*.
    #[must_use]
    pub fn change(
        &self,
        version: i64,
        recorded_at: &str,
    ) -> opentide_workspace::state::inflight::Change {
        opentide_workspace::state::inflight::Change {
            forge: self.forge,
            number: self.number,
            url: self.url.clone(),
            version: u64::try_from(version).ok().filter(|version| *version >= 1),
            recorded_at: recorded_at.to_owned(),
            merged: false,
        }
    }
}

/// The shard of `object`.
pub fn shard(object: Node<'_>, written_at: &str, change: Json) -> Json {
    let mut shard = crate::json::Object::new();
    shard.insert("schema".into(), Json::from(SHARD_SCHEMA));
    shard.insert("written_at".into(), Json::from(written_at));
    shard.insert("object".into(), Json::from_node(object));
    shard.insert("change".into(), change);
    Json::Object(shard)
}

/// The shard files of `dir` the default branch has caught up with: its object's committed version
/// (in `index`)
/// is at least the shard's. In file name order.
pub fn superseded(dir: &Path, index: &Index) -> Vec<(String, PathBuf)> {
    let Ok(entries) = opentide_workspace::fs::list(dir) else {
        return Vec::new();
    };
    let mut paths: Vec<PathBuf> = entries
        .into_iter()
        .map(opentide_workspace::fs::Listed::into_path)
        .filter(|path| path.extension().is_some_and(|ext| ext == "json") && path.is_file())
        .collect();
    paths.sort();
    let mut pruned = Vec::new();
    for path in paths {
        let Some(document) = std::fs::read_to_string(&path)
            .ok()
            .and_then(|text| parse(&text))
        else {
            continue;
        };
        let shard = Shard {
            path: path.clone(),
            document: Arc::new(document),
        };
        let Some(object) = shard.object() else {
            continue;
        };
        let Some(uuid) = object_uuid(object) else {
            continue;
        };
        let committed = ["threat", "objective", "rule"].iter().find_map(|family| {
            index
                .object(family, &uuid)
                .and_then(opentide_workspace::Object::root)
        });
        if let Some(committed) = committed
            && object_version(committed) >= object_version(object)
        {
            pruned.push((uuid, path));
        }
    }
    pruned
}

#[cfg(test)]
mod tests {
    use super::*;

    fn index_of(objects: &[(&str, &str, &str)]) -> Index {
        let mut index = Index::default();
        for (family, uuid, text) in objects {
            index.objects.entry((*family).to_owned()).or_default();
            index.overlay(
                family,
                uuid,
                PathBuf::from(format!("{uuid}.yaml")),
                Arc::new(opentide_schema::node::load(text).unwrap()),
            );
        }
        index.rebuild_signals();
        index
    }

    fn write(dir: &Path, name: &str, text: &str) {
        std::fs::write(dir.join(name), text).unwrap();
    }

    #[test]
    fn object_files_are_found_by_their_place() {
        assert!(is_object_yaml("objects/rules/a.yaml"));
        assert!(is_object_yaml("objects\\threats\\a.yml"));
        assert!(!is_object_yaml("objects/rules/.yaml"));
        assert!(!is_object_yaml("objects/rules/sub/a.yaml"));
        assert!(!is_object_yaml("objects/signals/a.yaml"));
        assert!(!is_object_yaml("x/objects/rules/a.yaml"));
        assert!(!is_object_yaml("objects/rules/a.json"));
    }

    #[test]
    fn a_change_is_described_by_its_ci_platform() {
        use crate::git::Ci;
        let vars = |pairs: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                pairs
                    .iter()
                    .find(|(key, _)| *key == name)
                    .map(|(_, value)| (*value).to_owned())
            }
        };
        let line = Json::to_compact;
        let local = vars(&[]);
        assert_eq!(
            line(&change(
                &local,
                Ci::Local,
                "objects/rules/a.yaml",
                None,
                "t"
            )),
            "{\"platform\":\"local\",\"number\":null,\"url\":null,\"title\":null,\"head_ref\":null,\"base_ref\":null,\"head_sha\":null,\"source_path\":\"objects/rules/a.yaml\",\"recorded_at\":\"t\"}"
        );
        let github = vars(&[("GITHUB_HEAD_REF", ""), ("GITHUB_SHA", "abc")]);
        let event = r#"{"pull_request": {"number": 7, "html_url": "u", "title": "T", "head": {"ref": "feat", "sha": "def"}, "base": {"ref": "main"}}}"#;
        assert_eq!(
            line(&change(&github, Ci::GitHub, "p", Some(event), "t")),
            "{\"platform\":\"github\",\"number\":7,\"url\":\"u\",\"title\":\"T\",\"head_ref\":\"feat\",\"base_ref\":\"main\",\"head_sha\":\"abc\",\"source_path\":\"p\",\"recorded_at\":\"t\"}"
        );
        let gitlab = vars(&[
            ("CI_MERGE_REQUEST_IID", "12"),
            ("CI_PROJECT_URL", "https://g/p"),
        ]);
        let described = change(&gitlab, Ci::GitLab, "p", None, "t");
        assert_eq!(described.get("number"), Some(&Json::Int(12)));
        assert_eq!(
            described.get("url"),
            Some(&Json::from("https://g/p/-/merge_requests/12"))
        );
        // Without the project's URL there is no link to write.
        let unlinked = vars(&[("CI_MERGE_REQUEST_IID", "12")]);
        let described = change(&unlinked, Ci::GitLab, "p", None, "t");
        assert_eq!(described.get("number"), Some(&Json::Int(12)));
        assert_eq!(described.get("url"), Some(&Json::Null));
        let azure = vars(&[
            ("SYSTEM_PULLREQUEST_PULLREQUESTNUMBER", ""),
            ("SYSTEM_PULLREQUEST_PULLREQUESTID", "x9"),
            ("SYSTEM_PULLREQUEST_SOURCEBRANCH", "refs/heads/feat"),
        ]);
        let described = change(&azure, Ci::Azure, "p", None, "t");
        assert_eq!(described.get("number"), Some(&Json::from("x9")));
        assert_eq!(described.get("head_ref"), Some(&Json::from("feat")));
        assert_eq!(described.get("base_ref"), Some(&Json::from("")));
        let given = vars(&[(
            "INFLIGHT_CHANGE_JSON",
            r#"{"platform": "manual", "recorded_at": "then"}"#,
        )]);
        assert_eq!(
            line(&change(&given, Ci::GitHub, "p", None, "now")),
            "{\"platform\":\"manual\",\"recorded_at\":\"then\",\"source_path\":\"p\"}"
        );
    }

    #[test]
    fn shards_the_default_branch_caught_up_with_are_superseded() {
        let dir = tempfile::tempdir().unwrap();
        let index = index_of(&[
            (
                "rule",
                "r1",
                "metadata: {uuid: r1, version: 2}\nconfigurations: {a: {}}\n",
            ),
            (
                "rule",
                "r2",
                "metadata: {uuid: r2, version: 1}\nconfigurations: {a: {}}\n",
            ),
        ]);
        write(
            dir.path(),
            "r1.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "r1", "version": 2}}}"#,
        );
        write(
            dir.path(),
            "r2.json",
            r#"{"metadata": {"uuid": "r2", "version": 2}}"#,
        );
        write(
            dir.path(),
            "r3.json",
            r#"{"metadata": {"uuid": "r3", "version": 1}}"#,
        );
        let pruned: Vec<String> = superseded(dir.path(), &index)
            .into_iter()
            .map(|(uuid, _)| uuid)
            .collect();
        assert_eq!(pruned, ["r1"]);
    }

    #[test]
    fn versions_read_as_integers() {
        let version = |text: &str| {
            object_version(
                opentide_schema::node::load(text)
                    .unwrap()
                    .root_node()
                    .unwrap(),
            )
        };
        assert_eq!(version("metadata: {version: 3}"), 3);
        assert_eq!(version("metadata: {version: '4'}"), 4);
        assert_eq!(version("metadata: {version: 2.9}"), 2);
        assert_eq!(version("metadata: {version: x}"), 0);
        assert_eq!(version("metadata: {}"), 0);
        assert_eq!(version("name: x"), 0);
    }

    #[test]
    fn shards_replace_older_objects_and_move_signals() {
        let dir = tempfile::tempdir().unwrap();
        let index = index_of(&[
            (
                "objective",
                "o1",
                "metadata: {uuid: o1, version: 1}\nobjective: {signals: [{uuid: s1}]}\n",
            ),
            (
                "objective",
                "o2",
                "metadata: {uuid: o2, version: 5}\nobjective: {}\n",
            ),
            (
                "rule",
                "r1",
                "metadata: {uuid: r1, version: 2}\nconfigurations: {a: {}}\n",
            ),
        ]);
        // o1 drops s1, o2 now defines it: whichever is applied first.
        write(
            dir.path(),
            "a.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o2", "version": 5}, "objective": {"signals": [{"uuid": "s1"}]}}}"#,
        );
        write(
            dir.path(),
            "b.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o1", "version": 2}, "objective": {"signals": []}}}"#,
        );
        // A raw shard at the same version does not replace; a lower one never does.
        write(
            dir.path(),
            "c.json",
            r#"{"metadata": {"uuid": "r1", "version": 2}, "configurations": {"b": {}}}"#,
        );
        write(
            dir.path(),
            "d.json",
            r#"{"metadata": {"uuid": "r2", "version": 1}, "configurations": {"c": {}}}"#,
        );
        write(dir.path(), "e.json", "not json");
        write(
            dir.path(),
            "f.json",
            r#"{"metadata": {"uuid": "x1", "schema": "widget::1.0"}}"#,
        );
        let shards = load(dir.path());
        assert_eq!(
            shards.keys().collect::<Vec<_>>(),
            ["o2", "o1", "r1", "r2", "x1"]
        );
        // The models are not this test's: every preview passes.
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        assert!(skipped.is_empty());
        assert_eq!(overlaid.signals.get("s1").unwrap().owner, "o2");
        let rules: Vec<&String> = overlaid.objects["rule"].keys().collect();
        assert_eq!(rules, ["r1", "r2"]);
        assert!(
            overlaid.objects["rule"]["r1"]
                .root()
                .unwrap()
                .get("configurations")
                .unwrap()
                .get("a")
                .is_some()
        );
        assert!(!overlaid.objects.contains_key("widget"));
    }

    #[test]
    fn a_binding_resolves_to_a_signal_a_preview_adds_and_pins_one_it_would_remove() {
        let dir = tempfile::tempdir().unwrap();
        let index = index_of(&[
            (
                "objective",
                "o1",
                "metadata: {uuid: o1, version: 1}\nobjective: {signals: [{uuid: s1}]}\n",
            ),
            (
                "objective",
                "o2",
                "metadata: {uuid: o2, version: 1}\nobjective: {signals: [{reuse: S1}]}\n",
            ),
        ]);
        // o1 drops s1, which o2 binds (in another case): the preview is left out.
        write(
            dir.path(),
            "a.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o1", "version": 2}, "objective": {"signals": [{"uuid": "s7"}]}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        let left: Vec<(&str, &str)> = skipped
            .iter()
            .map(|s| (s.uuid.as_str(), s.error.as_str()))
            .collect();
        assert_eq!(
            left,
            [(
                "o1",
                "it drops the signal S1, which o2 names in objective.signals.0.reuse"
            )]
        );
        assert_eq!(overlaid.signals.get("s1").unwrap().owner, "o1");

        // A new objective that defines s3 and one that binds it: both are kept, the binding
        // resolving to a definition only a preview adds.
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "b.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o3", "version": 1}, "objective": {"signals": [{"uuid": "s3"}]}}}"#,
        );
        write(
            dir.path(),
            "c.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o4", "version": 1}, "objective": {"signals": [{"reuse": "S3"}]}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        assert!(skipped.is_empty(), "{skipped:?}");
        assert_eq!(overlaid.signal("S3").unwrap().owner, "o3");

        // A new objective that binds a signal nobody defines is left out.
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "d.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o5", "version": 1}, "objective": {"signals": [{"reuse": "gone"}]}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        assert_eq!(skipped.len(), 1);
        assert_eq!(skipped[0].uuid, "o5");
        assert!(!overlaid.objects["objective"].contains_key("o5"));
    }

    /// A reference names its object in any case (RFC 0011, #4071): a preview rule on `O1` and
    /// an objective listing `T1` resolve to the committed `o1` and `t1`, and one that names
    /// nothing is left out in any case.
    #[test]
    fn a_reference_in_another_case_resolves_to_a_committed_object() {
        let dir = tempfile::tempdir().unwrap();
        let index = index_of(&[
            (
                "threat",
                "t1",
                "metadata: {uuid: t1, version: 1}\nthreat: {a: 1}\n",
            ),
            (
                "objective",
                "o1",
                "metadata: {uuid: o1, version: 1}\nobjective: {threats: [t1], signals: [{uuid: s1}]}\n",
            ),
            (
                "rule",
                "r1",
                "metadata: {uuid: r1, version: 1}\ndetection_model: o1\nconfigurations: {a: {}}\n",
            ),
        ]);
        write(
            dir.path(),
            "a.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "r2", "schema": "rule::1.1", "version": 1}, "detection_model": "O1", "configurations": {"a": {}}}}"#,
        );
        write(
            dir.path(),
            "b.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o2", "schema": "objective::1.0", "version": 1}, "objective": {"threats": ["T1"], "signals": []}}}"#,
        );
        write(
            dir.path(),
            "c.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "r3", "schema": "rule::1.1", "version": 1}, "detection_model": "GONE", "configurations": {"a": {}}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        let left: Vec<&str> = skipped.iter().map(|s| s.uuid.as_str()).collect();
        assert_eq!(left, ["r3"], "{skipped:?}");
        assert!(overlaid.objects["rule"].contains_key("r2"));
        assert!(overlaid.objects["objective"].contains_key("o2"));

        // A preview of `t1` written `T1` is the committed threat's next version: it replaces it
        // (its own UUID kept) and the objective still resolves it.
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "d.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"name": "Newer", "metadata": {"uuid": "T1", "schema": "threat::1.0", "version": 2}, "threat": {"a": 2}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        assert!(skipped.is_empty(), "{skipped:?}");
        assert_eq!(overlaid.objects["threat"].len(), 1);
        assert_eq!(
            object_version(overlaid.objects["threat"]["t1"].root().unwrap()),
            2
        );
    }

    /// A model check for these tests: an object with `bad` fails it.
    fn bad_fails(_family: &str, document: &Document) -> Result<(), crate::generate::PhaseError> {
        match document.root_node().and_then(|root| root.get("bad")) {
            Some(_) => Err(crate::generate::PhaseError::new(
                "metadata.created: input is not a valid date",
            )),
            None => Ok(()),
        }
    }

    /// A reference already broken in the committed index is not a preview's doing: a newer
    /// version of the object that holds it, still broken the same way, is kept; one that
    /// breaks a reference of its own is not.
    #[test]
    fn a_reference_broken_before_the_preview_does_not_blame_it() {
        let dir = tempfile::tempdir().unwrap();
        let mut index = index_of(&[(
            "rule",
            "r0",
            "metadata: {uuid: r0, version: 1}\ndetection_model: gone\nconfigurations: {a: {}}\n",
        )]);
        index.refresh_references();
        write(
            dir.path(),
            "a.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "r0", "schema": "rule::1.1", "version": 2}, "detection_model": "gone", "configurations": {"a": {}}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        assert!(skipped.is_empty(), "{skipped:?}");
        assert_eq!(
            object_version(overlaid.objects["rule"]["r0"].root().unwrap()),
            2
        );

        // The same rule, now naming another missing object, is the preview's doing.
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "b.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "r0", "schema": "rule::1.1", "version": 2}, "detection_model": "other", "configurations": {"a": {}}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &|_, _| Ok(()));
        assert_eq!(skipped.len(), 1, "{skipped:?}");
        assert_eq!(
            object_version(overlaid.objects["rule"]["r0"].root().unwrap()),
            1
        );
    }

    #[test]
    fn previews_that_do_not_hold_up_are_left_out_and_named() {
        let dir = tempfile::tempdir().unwrap();
        let index = index_of(&[
            (
                "threat",
                "t1",
                "metadata: {uuid: t1, version: 1}\nthreat: {a: 1}\n",
            ),
            (
                "objective",
                "o1",
                "metadata: {uuid: o1, version: 1}\nobjective: {threats: [t1], signals: [{uuid: s1}]}\n",
            ),
            (
                "rule",
                "r1",
                "name: Committed\nmetadata: {uuid: r1, version: 1}\ndetection_model: s1\nconfigurations: {a: {}}\n",
            ),
            // Broken before any preview: not a preview's doing.
            (
                "rule",
                "r0",
                "metadata: {uuid: r0, version: 1}\ndetection_model: gone\nconfigurations: {a: {}}\n",
            ),
        ]);
        // A new objective with a typo'd date, defining s9 …
        write(
            dir.path(),
            "a.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"name": "Typo", "bad": 1, "metadata": {"uuid": "o9", "schema": "objective::1.0", "version": 1}, "objective": {"threats": ["t1"], "signals": [{"uuid": "s9"}]}}, "change": {"platform": "gitlab", "number": 7, "url": "https://g/p/-/merge_requests/7"}}"#,
        );
        // … a new rule on s9, fine alone, left out with it …
        write(
            dir.path(),
            "b.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"name": "On s9", "metadata": {"uuid": "r9", "schema": "rule::1.1", "version": 1}, "detection_model": "s9", "configurations": {"a": {}}}, "change": {"platform": "github", "number": 12}}"#,
        );
        // … an objective that drops s1, which the committed r1 needs …
        write(
            dir.path(),
            "c.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"metadata": {"uuid": "o1", "schema": "objective::1.0", "version": 2}, "objective": {"threats": ["t1"], "signals": []}}}"#,
        );
        // … and a valid newer threat, kept.
        write(
            dir.path(),
            "d.json",
            r#"{"schema": "inflight.shard::1.0", "object": {"name": "Newer", "metadata": {"uuid": "t1", "schema": "threat::1.0", "version": 2}, "threat": {"a": 2}}}"#,
        );
        let shards = load(dir.path());
        let (overlaid, skipped) = vet(&index, previews(&index, &shards), &bad_fails);
        let left: Vec<(&str, &str)> = skipped
            .iter()
            .map(|s| (s.uuid.as_str(), s.error.as_str()))
            .collect();
        assert_eq!(
            left,
            [
                ("o9", "metadata.created: input is not a valid date"),
                ("r9", "detection_model: s9 does not exist in the catalogue"),
                (
                    "o1",
                    "it drops the signal s1, which r1 names in detection_model"
                ),
            ]
        );
        // What was committed stays; the valid preview is laid over.
        assert!(!overlaid.objects["objective"].contains_key("o9"));
        assert!(!overlaid.objects["rule"].contains_key("r9"));
        assert_eq!(overlaid.signals.get("s1").unwrap().owner, "o1");
        assert_eq!(
            object_version(overlaid.objects["objective"]["o1"].root().unwrap()),
            1
        );
        assert_eq!(
            object_version(overlaid.objects["threat"]["t1"].root().unwrap()),
            2
        );
        let root = dir.path();
        assert_eq!(
            skipped[0].warning(root),
            "inflight preview a.json skipped: o9 \"Typo\" from MR !7 (https://g/p/-/merge_requests/7): \
             metadata.created: input is not a valid date; the committed object is shown instead"
        );
        assert_eq!(
            skipped[1].warning(root),
            "inflight preview b.json skipped: r9 \"On s9\" from PR #12: detection_model: s9 does \
             not exist in the catalogue; the committed object is shown instead"
        );
        assert_eq!(
            skipped[2].warning(root),
            "inflight preview c.json skipped: o1: it drops the signal s1, which r1 names in \
             detection_model; the committed object is shown instead"
        );
    }
}

#[cfg(test)]
mod pull_request_tests {
    use super::{Json, azure_builds_github, azure_url, change, forge, pull_request, unnamed};
    use crate::git::Ci;
    use opentide_workspace::state::inflight::Forge;

    fn env_of<'a>(pairs: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Option<String> + 'a {
        move |name: &str| {
            pairs
                .iter()
                .find(|(key, _)| *key == name)
                .map(|(_, value)| (*value).to_owned())
        }
    }

    /// Azure defines no pull request URL: it is built from the collection,
    /// the project and repository (escaped) and the id; a URL a pipeline
    /// sets wins; one missing part gives none.
    #[test]
    fn an_azure_pull_requests_url_is_built_from_its_parts() {
        let parts = [
            ("BUILD_REPOSITORY_PROVIDER", "TfsGit"),
            ("SYSTEM_COLLECTIONURI", "https://dev.azure.com/org/"),
            ("SYSTEM_TEAMPROJECT", "Detection-Eng Team"),
            ("BUILD_REPOSITORY_NAME", "rules_v2.x~1"),
            ("SYSTEM_PULLREQUEST_PULLREQUESTID", "17"),
        ];
        // A hyphen, a dot, an underscore and a tilde stay; a space does not.
        assert_eq!(
            azure_url(&env_of(&parts)),
            Json::Str(
                "https://dev.azure.com/org/Detection-Eng%20Team/_git/rules_v2.x~1/pullrequest/17"
                    .to_owned()
            )
        );
        let mut slashed = parts.to_vec();
        slashed[3] = ("BUILD_REPOSITORY_NAME", "a/b?c#d");
        assert_eq!(
            azure_url(&env_of(&slashed)),
            Json::Str(
                "https://dev.azure.com/org/Detection-Eng%20Team/_git/a%2Fb%3Fc%23d/pullrequest/17"
                    .to_owned()
            )
        );
        let mut set = parts.to_vec();
        set.push((
            "SYSTEM_PULLREQUEST_PULLREQUESTURI",
            "https://example.test/pr/17",
        ));
        assert_eq!(
            azure_url(&env_of(&set)),
            Json::Str("https://example.test/pr/17".to_owned())
        );
        for skipped in 0..parts.len() {
            let mut some = parts.to_vec();
            some.remove(skipped);
            assert_eq!(azure_url(&env_of(&some)), Json::Null, "{skipped}");
        }
    }

    /// The variables of a pipeline that builds a pull request of a GitHub
    /// repository: the id is GitHub's internal one, not the number.
    const ON_GITHUB: [(&str, &str); 8] = [
        ("BUILD_REPOSITORY_PROVIDER", "GitHub"),
        ("BUILD_REPOSITORY_NAME", "owner/repo.x"),
        ("SYSTEM_PULLREQUEST_PULLREQUESTNUMBER", "17"),
        ("SYSTEM_PULLREQUEST_PULLREQUESTID", "903"),
        ("SYSTEM_COLLECTIONURI", "https://dev.azure.com/org/"),
        ("SYSTEM_TEAMPROJECT", "Detection"),
        ("SYSTEM_PULLREQUEST_SOURCEBRANCH", "feat"),
        ("SYSTEM_PULLREQUEST_TARGETBRANCH", "main"),
    ];

    /// [`ON_GITHUB`] with *name* set to *value*.
    fn on_github_with<'a>(name: &str, value: &'a str) -> Vec<(&'a str, &'a str)> {
        ON_GITHUB
            .iter()
            .map(|(key, held)| (*key, if *key == name { value } else { *held }))
            .collect()
    }

    /// A pipeline that builds a GitHub repository names GitHub's pull
    /// request, under the `github` forge: a GitHub Actions run, or an answer
    /// of GitHub's API, names the same one.
    #[test]
    fn an_azure_pipeline_on_a_github_repository_names_githubs_pull_request() {
        for provider in ["GitHub", " github "] {
            let env = on_github_with("BUILD_REPOSITORY_PROVIDER", provider);
            let described = change(&env_of(&env), Ci::Azure, "p", None, "t");
            assert_eq!(described.get("platform"), Some(&Json::from("github")));
            assert_eq!(described.get("head_ref"), Some(&Json::from("feat")));
            assert_eq!(described.get("base_ref"), Some(&Json::from("main")));
            let pull = pull_request(&described).unwrap();
            assert_eq!(pull.forge, Forge::GitHub);
            assert_eq!(pull.number, 17);
            assert_eq!(pull.url, "https://github.com/owner/repo.x/pull/17");
            assert_eq!(unnamed(&described, Ci::Azure, false), None);
        }
        // Blanks around a value are not part of it.
        let mut padded = on_github_with("BUILD_REPOSITORY_NAME", " owner/repo.x ");
        padded[2].1 = " 17 ";
        let described = change(&env_of(&padded), Ci::Azure, "p", None, "t");
        assert_eq!(
            pull_request(&described).map(|pull| (pull.number, pull.url)),
            Some((17, "https://github.com/owner/repo.x/pull/17".to_owned()))
        );
        // Azure Repos' pull request stays under the `azure` forge.
        let tfs = on_github_with("BUILD_REPOSITORY_PROVIDER", "TfsGit");
        let pull = pull_request(&change(&env_of(&tfs), Ci::Azure, "p", None, "t")).unwrap();
        assert_eq!(pull.forge, Forge::Azure);
    }

    /// A CI's changes are its own forge's, except on Azure Pipelines, where
    /// the repository's provider decides.
    #[test]
    fn a_ci_runs_forge_is_the_one_that_hosts_its_repository() {
        let github = ("BUILD_REPOSITORY_PROVIDER", "GitHub");
        for (env, expected) in [
            (&[("GITHUB_ACTIONS", "true")][..], Some(Forge::GitHub)),
            (&[("CI", "true")][..], Some(Forge::GitLab)),
            (&[("TF_BUILD", "True")][..], Some(Forge::Azure)),
            (
                &[
                    ("TF_BUILD", "True"),
                    ("BUILD_REPOSITORY_PROVIDER", "TfsGit"),
                ][..],
                Some(Forge::Azure),
            ),
            (&[("TF_BUILD", "True"), github][..], Some(Forge::GitHub)),
            // The variable means nothing outside Azure Pipelines.
            (&[("CI", "true"), github][..], Some(Forge::GitLab)),
            (&[github][..], None),
        ] {
            assert_eq!(forge(&env_of(env)), expected, "{env:?}");
        }
    }

    /// GitHub's internal id is never taken for the number, and a repository
    /// name that is not `owner/name` gives no URL: the run names no change,
    /// and says which value is missing.
    #[test]
    fn a_github_pull_request_azure_does_not_name_is_not_guessed() {
        for (name, value, missing) in [
            (
                "SYSTEM_PULLREQUEST_PULLREQUESTNUMBER",
                " ",
                "SYSTEM_PULLREQUEST_PULLREQUESTNUMBER",
            ),
            (
                "BUILD_REPOSITORY_NAME",
                "",
                "BUILD_REPOSITORY_NAME as owner/name",
            ),
            (
                "BUILD_REPOSITORY_NAME",
                "repo",
                "BUILD_REPOSITORY_NAME as owner/name",
            ),
            (
                "BUILD_REPOSITORY_NAME",
                "/repo",
                "BUILD_REPOSITORY_NAME as owner/name",
            ),
            (
                "BUILD_REPOSITORY_NAME",
                "owner/",
                "BUILD_REPOSITORY_NAME as owner/name",
            ),
            (
                "BUILD_REPOSITORY_NAME",
                "a/b/c",
                "BUILD_REPOSITORY_NAME as owner/name",
            ),
        ] {
            let env = on_github_with(name, value);
            let described = change(&env_of(&env), Ci::Azure, "p", None, "t");
            assert_eq!(pull_request(&described), None, "{name}={value:?}");
            assert_eq!(
                unnamed(&described, Ci::Azure, false).as_deref(),
                Some(missing),
                "{name}={value:?}"
            );
        }
    }

    /// Another provider's repository names no change, not even with a URL
    /// the pipeline sets: no forge of the record hosts it. The run says why.
    #[test]
    fn an_azure_pipeline_on_another_hosts_repository_names_no_change() {
        for provider in ["Bitbucket", "GitHubEnterprise", ""] {
            let mut env = on_github_with("BUILD_REPOSITORY_PROVIDER", provider);
            env.push((
                "SYSTEM_PULLREQUEST_PULLREQUESTURI",
                "https://example.test/pull/17",
            ));
            assert!(!azure_builds_github(&env_of(&env)), "{provider}");
            assert_eq!(azure_url(&env_of(&env)), Json::Null, "{provider}");
            let described = change(&env_of(&env), Ci::Azure, "p", None, "t");
            assert_eq!(pull_request(&described), None, "{provider}");
            let why = unnamed(&described, Ci::Azure, false).unwrap_or_default();
            assert!(
                why.starts_with("BUILD_REPOSITORY_PROVIDER GitHub, or TfsGit"),
                "{why}"
            );
        }
    }

    /// A pull or merge request run whose metadata names no change says which
    /// values its CI platform did not give; one that names it, or a local
    /// run, says nothing.
    #[test]
    fn metadata_that_names_no_change_says_what_is_missing() {
        let at = "2026-12-22T10:00:00+00:00";
        let gitlab = |pairs: &[(&str, &str)]| {
            let meta = change(&env_of(pairs), Ci::GitLab, "", None, at);
            unnamed(&meta, Ci::GitLab, false)
        };
        assert_eq!(
            gitlab(&[("CI_MERGE_REQUEST_IID", "4")]).as_deref(),
            Some("CI_PROJECT_URL")
        );
        assert_eq!(
            gitlab(&[("CI_PROJECT_URL", "https://gitlab.test/g/p")]).as_deref(),
            Some("CI_MERGE_REQUEST_IID; CI_PROJECT_URL")
        );
        assert_eq!(
            gitlab(&[
                ("CI_MERGE_REQUEST_IID", "4"),
                ("CI_PROJECT_URL", "https://gitlab.test/g/p")
            ]),
            None
        );
        let github = |event: Option<&str>| {
            let meta = change(&env_of(&[]), Ci::GitHub, "", event, at);
            unnamed(&meta, Ci::GitHub, event.is_some())
        };
        assert!(github(None).unwrap().contains("GITHUB_EVENT_PATH"));
        assert_eq!(
            github(Some(r#"{"pull_request": {"number": 3}}"#)).as_deref(),
            Some("pull_request.html_url in the event file")
        );
        assert_eq!(
            github(Some(
                r#"{"pull_request": {"number": 3, "html_url": "https://g.test/3"}}"#
            )),
            None
        );
        let azure = change(
            &env_of(&[("SYSTEM_PULLREQUEST_PULLREQUESTID", "5")]),
            Ci::Azure,
            "",
            None,
            at,
        );
        assert!(
            unnamed(&azure, Ci::Azure, false)
                .unwrap()
                .starts_with("BUILD_REPOSITORY_PROVIDER GitHub, or TfsGit")
        );
        let local = change(&env_of(&[]), Ci::Local, "", None, at);
        assert_eq!(unnamed(&local, Ci::Local, false), None);
        // A number that is not one: named as such.
        let zero = change(
            &env_of(&[
                ("CI_MERGE_REQUEST_IID", "0"),
                ("CI_PROJECT_URL", "https://gitlab.test/g/p"),
            ]),
            Ci::GitLab,
            "",
            None,
            at,
        );
        assert_eq!(
            unnamed(&zero, Ci::GitLab, false).as_deref(),
            Some("a pull or merge request number of 1 or more")
        );
    }

    fn meta(platform: &str, number: Json, url: Json) -> Json {
        let mut object = crate::json::Object::new();
        object.insert("platform".into(), Json::from(platform));
        object.insert("number".into(), number);
        object.insert("url".into(), url);
        Json::Object(object)
    }

    /// A change the CI platform named is read whole; one it did not, or
    /// named with a number below 1 or no URL, records nowhere.
    #[test]
    fn a_pull_request_is_read_only_when_the_metadata_names_it_whole() {
        let url = || Json::from("https://github.com/o/r/pull/41");
        let pull = pull_request(&meta("github", Json::Int(41), url())).unwrap();
        assert_eq!(
            (pull.forge, pull.number, pull.url.as_str()),
            (Forge::GitHub, 41, "https://github.com/o/r/pull/41")
        );
        assert_eq!(
            pull_request(&meta("gitlab", Json::Int(7), url()))
                .unwrap()
                .forge,
            Forge::GitLab
        );
        assert_eq!(
            pull_request(&meta("azure", Json::Int(1), url()))
                .unwrap()
                .number,
            1
        );
        assert!(pull_request(&meta("local", Json::Int(41), url())).is_none());
        assert!(pull_request(&meta("github", Json::Null, url())).is_none());
        assert!(pull_request(&meta("github", Json::Int(0), url())).is_none());
        assert!(pull_request(&meta("github", Json::from("41"), url())).is_none());
        assert!(pull_request(&meta("github", Json::Int(41), Json::Null)).is_none());
        assert!(pull_request(&meta("github", Json::Int(41), Json::from("  "))).is_none());
        let change = pull.change(3, "2026-12-21T10:15:00+00:00");
        assert_eq!((change.version, change.merged), (Some(3), false));
        assert_eq!(change.recorded_at, "2026-12-21T10:15:00+00:00");
        assert_eq!(pull.change(0, "t").version, None);
        assert_eq!(pull.change(1, "t").version, Some(1));
    }
}
