//! Installing agent skills (UC-4.4d, #834): `opentide setup skills`,
//! `setup --skills` and `--plugin`.
//!
//! A run downloads each skill tree from the opentidehq/skills repository
//! (the packaged authoring skills come from the package, but for the
//! catalogue's `detection-engineering` when it lists one), puts it under
//! `.agents/skills/<slug>/`, copies it for each harness that reads skills
//! from its own folder, writes each harness's entrypoint file when the
//! repository has none, and with `--plugin` registers the opentidehq/skills
//! Agent Plugin in `.claude/settings.json`. Everything goes through a
//! [`Stage`]: every byte of every skill is read before anything is written,
//! so a failed download leaves the previous tree as it was.
//!
//! What the user already has stays theirs: an entrypoint file that exists is
//! left alone (with a warning when it is not opentide's), a harness copy
//! keeps the files the skill does not ship, nothing is written through a
//! link, and `.claude/settings.json` is edited in place on its syntax tree,
//! so its comments, layout, line endings and byte-order mark stay.

use std::cell::OnceCell;
use std::path::{Component, Path, PathBuf};

use super::files::{StepResult, strings};
use super::jsonc;
use super::stage::Stage;
use crate::commands::skills::{self as catalogue, Failure, Manifest, Network};
use crate::json::Json;

/// The skills installed when none is named.
pub const STARTER_SKILLS: [&str; 2] = ["opentide-detection-rule", "detection-engineering"];

/// A skill's files: each one's path in the skill and its bytes.
type Files = Vec<(String, Vec<u8>)>;

/// A bundled skill: its slug and its files.
type Bundled = (
    &'static str,
    &'static [(&'static str, fn() -> &'static [u8])],
);

/// The authoring skills' files, shipped with opentide
/// (`data/setup/skills/authoring/<slug>/`).
const BUNDLED: [Bundled; 4] = [
    (
        "detection-engineering",
        &[("SKILL.md", || {
            opentide_dataset::text!(
                "src/opentide/data/setup/skills/authoring/detection-engineering/SKILL.md"
            )
            .as_bytes()
        })],
    ),
    (
        "opentide-detection-objective",
        &[("SKILL.md", || {
            opentide_dataset::text!(
                "src/opentide/data/setup/skills/authoring/opentide-detection-objective/SKILL.md"
            )
            .as_bytes()
        })],
    ),
    (
        "opentide-detection-rule",
        &[("SKILL.md", || {
            opentide_dataset::text!(
                "src/opentide/data/setup/skills/authoring/opentide-detection-rule/SKILL.md"
            )
            .as_bytes()
        })],
    ),
    (
        "opentide-threat-vector",
        &[("SKILL.md", || {
            opentide_dataset::text!(
                "src/opentide/data/setup/skills/authoring/opentide-threat-vector/SKILL.md"
            )
            .as_bytes()
        })],
    ),
];

/// The entrypoint templates (`data/setup/skills/`).
fn claude_template() -> &'static str {
    opentide_dataset::text!("src/opentide/data/setup/skills/CLAUDE.md.template")
}
fn agents_template() -> &'static str {
    opentide_dataset::text!("src/opentide/data/setup/skills/AGENTS.md.template")
}
fn copilot_template() -> &'static str {
    opentide_dataset::text!("src/opentide/data/setup/skills/copilot-instructions.md")
}

/// The preview deploy the templates name.
const DEPLOY: &str = "opentide deploy --dry-run --strategy PREVIEW --all";

/// The marketplace and plugin name in opentidehq/skills' `.claude-plugin/`.
pub const MARKETPLACE: &str = "opentide";
/// The plugin's id: `opentide@opentide`.
pub const PLUGIN_ID: &str = "opentide@opentide";
/// Where Claude Code reads a project's plugins.
pub const CLAUDE_SETTINGS: &str = ".claude/settings.json";

/// How each other host installs the plugin (opentidehq/skills README).
const OTHER_HOSTS: [(&str, &str); 3] = [
    ("cursor", "/add-plugin opentidehq/skills"),
    (
        "vscode",
        "Chat: Install Plugin From Source → opentidehq/skills (needs chat.plugins.enabled)",
    ),
    (
        "copilot-cli",
        "copilot plugin marketplace add opentidehq/skills && copilot plugin install opentide@opentide",
    ),
];

/// The harness a skills install is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// `.cursor/skills/`.
    Cursor,
    /// `CLAUDE.md` and `.claude/skills/`.
    ClaudeCode,
    /// `AGENTS.md`.
    Generic,
    /// `.github/copilot-instructions.md`, and `AGENTS.md`.
    GithubCopilot,
}

impl Target {
    /// The target a flag or wizard key names: `claude-code`.
    pub fn parse(key: &str) -> Option<Target> {
        match key {
            "cursor" => Some(Target::Cursor),
            "claude-code" => Some(Target::ClaudeCode),
            "generic" => Some(Target::Generic),
            "github-copilot" => Some(Target::GithubCopilot),
            _ => None,
        }
    }
}

/// What to install.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// The harnesses, in the order given.
    pub targets: Vec<Target>,
    /// `--install`, in the order given; empty for the starter skills.
    pub slugs: Vec<String>,
    /// `--all`: every skill of the catalogue.
    pub all: bool,
    /// The entrypoints' heading; the folder's name by default.
    pub name: Option<String>,
    /// The organisation the entrypoints name.
    pub org: Option<String>,
    /// The paragraph under their heading.
    pub description: Option<String>,
    /// `--plugin`.
    pub plugin: bool,
}

/// Why an install stopped. What it wrote before stopping stays staged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// A usage error: an unknown `--install` slug.
    Usage(String),
    /// The catalogue or a skill could not be read.
    Failed(String),
}

impl Error {
    /// The text of either kind, as the command reports it.
    pub fn message(&self) -> &str {
        match self {
            Error::Usage(message) | Error::Failed(message) => message,
        }
    }
}

/// The opentidehq/skills repository as one run reads it: the catalogue and
/// the repository's file list, each fetched once, on first use, and kept for
/// the rest of the run.
pub struct Catalogue<'a> {
    network: Network<'a>,
    manifest: OnceCell<Result<Manifest, String>>,
    tree: OnceCell<Result<Vec<String>, Failure>>,
}

impl std::fmt::Debug for Catalogue<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Catalogue")
            .field("network", &self.network)
            .finish_non_exhaustive()
    }
}

impl<'a> Catalogue<'a> {
    /// The repository, read through `network` when first needed.
    pub fn new(network: Network<'a>) -> Self {
        Self {
            network,
            manifest: OnceCell::new(),
            tree: OnceCell::new(),
        }
    }

    /// The live catalogue.
    ///
    /// # Errors
    ///
    /// It cannot be read: the message users read.
    pub fn manifest(&self) -> Result<&Manifest, String> {
        self.manifest
            .get_or_init(|| catalogue::load(false, self.network))
            .as_ref()
            .map_err(Clone::clone)
    }

    /// Every file of the repository at the catalogue's ref.
    fn tree(&self, git_ref: &str) -> Result<&[String], Failure> {
        self.tree
            .get_or_init(|| catalogue::fetch_tree(git_ref, self.network))
            .as_deref()
            .map_err(Clone::clone)
    }

    /// The files under `folder/`, sorted; an error when the list cannot be
    /// read or names a path that would leave the folder.
    fn files_under(&self, folder: &str, git_ref: &str) -> Result<Vec<String>, Failure> {
        let blobs = self.tree(git_ref)?;
        let prefix = format!("{folder}/");
        let mut paths = Vec::new();
        for path in blobs {
            let Some(rest) = path.strip_prefix(&prefix) else {
                continue;
            };
            if catalogue::repo_file_path(rest).is_none() {
                tracing::warn!(path = path.as_str(), "skills_tree_path_rejected");
                return Err(Failure::Unusable("a file outside the skill is named"));
            }
            paths.push(path.clone());
        }
        paths.sort();
        Ok(paths)
    }

    /// The bytes of the repository's file at `path`.
    fn file(&self, path: &str, git_ref: &str) -> Result<Vec<u8>, Failure> {
        catalogue::fetch_file(path, git_ref, self.network)
    }
}

/// Whether `slug` ships with opentide.
fn is_bundled(slug: &str) -> bool {
    BUNDLED.iter().any(|(name, _)| *name == slug)
}

/// The message of a skill that could not be downloaded.
fn download_error(slug: &str, git_ref: &str, failure: &Failure) -> Error {
    Error::Failed(format!(
        "Could not download skill '{slug}' from {}@{git_ref}: {failure}. Check network access and that the skills repository is publicly reachable.",
        catalogue::DEFAULT_SOURCE
    ))
}

/// The slugs a run installs.
fn resolve_slugs(options: &Options, catalogue: &Catalogue<'_>) -> Result<Vec<String>, Error> {
    let manifest = catalogue.manifest().map_err(Error::Failed)?;
    if options.all {
        return Ok(manifest
            .entries
            .iter()
            .map(|entry| entry.slug.clone())
            .collect());
    }
    if options.slugs.is_empty() {
        return Ok(STARTER_SKILLS
            .iter()
            .map(|slug| (*slug).to_owned())
            .collect());
    }
    let unknown: Vec<&str> = options
        .slugs
        .iter()
        .filter(|slug| !manifest.entries.iter().any(|entry| entry.slug == **slug))
        .map(String::as_str)
        .collect();
    if !unknown.is_empty() {
        return Err(Error::Usage(format!(
            "Unknown skill slug(s): {}. Run 'opentide setup skills discover' to list available skills.",
            unknown.join(", ")
        )));
    }
    Ok(options.slugs.clone())
}

/// The skills of `options` that cannot be fetched, checked before anything
/// is written: the wizards' preflight.
///
/// # Errors
///
/// The catalogue cannot be read, or a slug is unknown.
pub fn unavailable(options: &Options, catalogue: &Catalogue<'_>) -> Result<Vec<String>, Error> {
    let slugs = resolve_slugs(options, catalogue)?;
    let git_ref = catalogue.manifest().map_err(Error::Failed)?.git_ref.clone();
    Ok(slugs
        .into_iter()
        .filter(|slug| {
            !is_bundled(slug)
                && catalogue
                    .file(&format!("skills/{slug}/SKILL.md"), &git_ref)
                    .is_err()
        })
        .collect())
}

/// Packaged skills that install the catalogue's copy when the catalogue
/// lists the slug, keeping the package's as a fallback
/// (`CATALOGUE_FIRST_SKILLS`): the catalogue's is the one `discover` and
/// `show` describe. Named, not inferred from the catalogue, so a slug the
/// catalogue starts listing again (`opentide-detection-rule` once taught
/// `mdr::` that way, #405) keeps installing the package's copy.
pub const CATALOGUE_FIRST_SKILLS: [&str; 1] = ["detection-engineering"];

/// Where one skill's files came from.
#[derive(Debug)]
enum Fetched {
    /// Files to write under `.agents/skills/<slug>/`.
    Write(Files),
    /// The installed copy, kept because the catalogue's could not be
    /// downloaded: its files, for the harness copies, and nothing written.
    Kept(Files),
}

/// The packaged files of `slug`, when it ships with opentide.
fn bundled_files(slug: &str) -> Option<Files> {
    BUNDLED
        .iter()
        .find(|(name, _)| *name == slug)
        .map(|(_, files)| {
            files
                .iter()
                .map(|(name, bytes)| ((*name).to_owned(), bytes().to_vec()))
                .collect()
        })
}

/// Every file under `skills/<slug>/` in the catalogue, by its path in the
/// skill; an error when one is missing.
fn catalogue_files(slug: &str, git_ref: &str, catalogue: &Catalogue<'_>) -> Result<Files, Failure> {
    let folder = format!("skills/{slug}");
    let paths = catalogue.files_under(&folder, git_ref)?;
    let prefix = format!("{folder}/");
    let mut files = Vec::with_capacity(paths.len());
    for path in paths {
        let bytes = catalogue.file(&path, git_ref)?;
        if let Some(relative) = path.strip_prefix(&prefix) {
            files.push((relative.to_owned(), bytes));
        }
    }
    files
        .iter()
        .any(|(name, _)| name == "SKILL.md")
        .then_some(files)
        .ok_or(Failure::Unusable("the skill has no SKILL.md there"))
}

/// The files of the skill installed at `dest`, read through `stage`.
fn installed_files(stage: &Stage, dest: &Path) -> Files {
    files_below(stage, dest)
        .into_iter()
        .filter_map(|relative| {
            let bytes = stage.read(&dest.join(&relative)).ok().flatten()?;
            Some((relative, bytes))
        })
        .collect()
}

/// One skill's files, by their path in the skill, sorted. Every skill is the full
/// tree under `skills/<slug>/` in the catalogue; the packaged authoring
/// skills install from the package, except a [`CATALOGUE_FIRST_SKILLS`]
/// slug the catalogue lists (`catalogued`). When that copy cannot be
/// downloaded, the copy installed at `dest` is kept and, with none, the
/// package's is written; either way a line goes to `warnings`.
fn skill_files(
    stage: &Stage,
    slug: &str,
    dest: &Path,
    catalogue: &Catalogue<'_>,
    warnings: &mut Vec<String>,
) -> Result<Fetched, Error> {
    if !catalogue::slug_is_contained(slug) {
        return Err(Error::Failed(format!(
            "Refusing skill slug {}",
            super::repr(slug)
        )));
    }
    let manifest = catalogue.manifest().map_err(Error::Failed)?;
    let git_ref = manifest.git_ref.as_str();
    let catalogued = manifest.catalogue_slugs.iter().any(|known| known == slug);
    let bundled = bundled_files(slug);
    if let Some(files) = &bundled
        && !(catalogued && CATALOGUE_FIRST_SKILLS.contains(&slug))
    {
        return Ok(Fetched::Write(files.clone()));
    }
    let failure = match catalogue_files(slug, git_ref, catalogue) {
        Ok(files) => return Ok(Fetched::Write(files)),
        Err(failure) => failure,
    };
    let Some(packaged) = bundled else {
        return Err(download_error(slug, git_ref, &failure));
    };
    let source = catalogue::DEFAULT_SOURCE;
    let place = format!(".agents/skills/{slug}");
    if stage.is_file(&dest.join("SKILL.md")) {
        tracing::warn!(slug, source, "ref" = git_ref, "skill_kept_installed_copy");
        warnings.push(format!(
            "Kept the installed {place}: its files could not be downloaded from {source}@{git_ref}. Run the command again to update it."
        ));
        return Ok(Fetched::Kept(installed_files(stage, dest)));
    }
    tracing::warn!(
        slug,
        source,
        "ref" = git_ref,
        "skill_installed_from_package"
    );
    warnings.push(format!(
        "Installed opentide's short packaged copy of {place}: the catalogue's could not be downloaded from {source}@{git_ref}. Run the command again for the full skill."
    ));
    Ok(Fetched::Write(packaged))
}

/// `relative` under `root`, refused when it would leave it.
fn contained(root: &Path, relative: &str) -> Result<PathBuf, Error> {
    let refused = || Error::Failed(format!("Refusing skill path {}", super::repr(relative)));
    if relative.is_empty() || relative.starts_with(['/', '\\']) || relative.contains('\\') {
        return Err(refused());
    }
    let mut out = root.to_path_buf();
    for part in relative.split('/') {
        if matches!(part, "" | "." | "..") {
            return Err(refused());
        }
        out.push(part);
    }
    if Path::new(relative)
        .components()
        .any(|component| !matches!(component, Component::Normal(_)))
    {
        return Err(refused());
    }
    Ok(out)
}

/// Every file under `dir`, relative to it with `/`, sorted; links to
/// folders are not followed.
fn files_below(stage: &Stage, dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let mut pending = vec![(dir.to_path_buf(), String::new())];
    while let Some((folder, prefix)) = pending.pop() {
        for name in stage.entries(&folder) {
            let path = folder.join(&name);
            let relative = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}/{name}")
            };
            if stage.is_file(&path) {
                out.push(relative);
            } else if stage.is_dir(&path) && !path.is_symlink() {
                pending.push((path, relative));
            }
        }
    }
    out.sort();
    out
}

/// Puts `files` at `dest`, the skill's own folder: what it held before goes,
/// the files an older version shipped included. Links in
/// it are removed, never written through.
fn replace_tree(stage: &mut Stage, dest: &Path, files: &[(String, Vec<u8>)]) -> Result<(), Error> {
    let mut paths = Vec::with_capacity(files.len());
    for (relative, _) in files {
        paths.push(contained(dest, relative)?);
    }
    if dest.is_symlink() {
        stage.unlink(dest);
    } else if stage.is_dir(dest) {
        unlink_below(stage, dest);
        for old in files_below(stage, dest) {
            if !files.iter().any(|(relative, _)| *relative == old) {
                stage.remove(&dest.join(&old));
            }
        }
        for folder in folders_below(dest) {
            let kept = files
                .iter()
                .any(|(relative, _)| dest.join(relative).starts_with(&folder));
            if !kept {
                stage.remove_dir(&folder);
            }
        }
    }
    stage.mkdir(dest);
    for (path, (_, bytes)) in paths.iter().zip(files) {
        stage.write_mode(path, bytes.clone(), false);
    }
    Ok(())
}

/// Every folder under `dir` on disk, links to folders not followed.
fn folders_below(dir: &Path) -> Vec<PathBuf> {
    opentide_workspace::fs::walk(dir)
        .into_iter()
        .filter(opentide_workspace::fs::Listed::is_dir)
        .map(opentide_workspace::fs::Listed::into_path)
        .collect()
}

/// Removes every link under `dir`, links to folders included, unfollowed.
fn unlink_below(stage: &mut Stage, dir: &Path) {
    for entry in opentide_workspace::fs::walk(dir)
        .into_iter()
        .filter(opentide_workspace::fs::Listed::is_symlink)
    {
        stage.unlink(entry.path());
    }
}

/// `path` with its links resolved.
fn resolved(path: &Path) -> PathBuf {
    super::real(path)
}

/// The warning for the files a copy kept.
fn kept_warning(place: &str, kept: &[String]) -> String {
    format!(
        "Kept {} file(s) in {place} that the skill does not ship ({}); delete them by hand if they are left over from an older version.",
        kept.len(),
        shown_some(kept)
    )
}

/// The first five of `items`, then how many more.
fn shown_some(items: &[String]) -> String {
    let mut shown = items.iter().take(5).cloned().collect::<Vec<_>>().join(", ");
    if items.len() > 5 {
        shown.push_str(&format!(" and {} more", items.len() - 5));
    }
    shown
}

/// Copies the skill at `src` (its `files`) over `dest`, keeping the files
/// in `dest` it does not ship. A link at a path the skill
/// ships is replaced by the skill's own file, with a warning; a `dest` that
/// resolves outside `root` is left alone, with a warning.
fn copy_skill(
    stage: &mut Stage,
    root: &Path,
    src: &Path,
    dest: &Path,
    files: &[(String, Vec<u8>)],
    place: &str,
    warnings: &mut Vec<String>,
) {
    let real_dest = resolved(dest);
    if real_dest == resolved(src) {
        // `.claude/skills` links to `.agents/skills` (or this skill's folder
        // does): the skill is already there.
        return;
    }
    if !real_dest.starts_with(resolved(root)) {
        warnings.push(format!(
            "Left {place} as it is: it links outside this repository, to {}. Copy the skill there by hand if that folder should have it.",
            real_dest.display()
        ));
        return;
    }
    let mut shipped: Vec<&String> = files.iter().map(|(relative, _)| relative).collect();
    shipped.sort();
    let kept: Vec<String> = if dest.is_symlink() || !stage.is_dir(dest) {
        Vec::new()
    } else {
        files_below(stage, dest)
            .into_iter()
            .filter(|relative| !shipped.contains(&relative))
            .collect()
    };
    stage.mkdir(&real_dest);
    let mut replaced: Vec<String> = Vec::new();
    for relative in &shipped {
        let parts: Vec<&str> = relative.split('/').collect();
        let mut out = dest.to_path_buf();
        for (depth, part) in parts.iter().enumerate() {
            out.push(part);
            if out.is_symlink() && !stage.unlinked(&out) {
                stage.unlink(&out);
                replaced.push(parts[..=depth].join("/"));
            }
            if depth + 1 < parts.len() {
                stage.mkdir(&out);
            }
        }
        if let Some((_, bytes)) = files.iter().find(|(name, _)| name == *relative) {
            stage.write_mode(&out, bytes.clone(), false);
        }
    }
    if !replaced.is_empty() {
        warnings.push(format!(
            "Replaced {} link(s) in {place} with the skill's own files ({}), rather than write through them.",
            replaced.len(),
            shown_some(&replaced)
        ));
    }
    if !kept.is_empty() {
        warnings.push(kept_warning(place, &kept));
    }
}

/// The entrypoint files a run left alone, and why.
#[derive(Default)]
struct Entrypoints {
    skipped: Vec<String>,
    warnings: Vec<String>,
}

impl Entrypoints {
    /// Writes `content` to `relative` unless the file exists: it is the
    /// repository's own agent instructions.
    fn write(
        &mut self,
        stage: &mut Stage,
        root: &Path,
        relative: &str,
        content: &str,
    ) -> Vec<String> {
        let dest = root.join(relative);
        if stage.exists(&dest) {
            self.skipped.push(relative.to_owned());
            let same = stage
                .read(&dest)
                .ok()
                .flatten()
                .is_some_and(|bytes| bytes == content.as_bytes());
            if !same {
                self.warnings.push(format!(
                    "Left {relative} unchanged because the file already exists; point it at .agents/skills/ by hand, or delete it and re-run to write opentide's template."
                ));
            }
            return Vec::new();
        }
        stage.write(&dest, content.as_bytes().to_vec());
        vec![relative.to_owned()]
    }
}

/// A template with the run's values and `{deploy}`,
/// in one pass: a value that holds `{org}` is written as it is.
fn render(template: &str, context: &[(&str, String)]) -> String {
    let values: Vec<(&str, &str)> = std::iter::once(("deploy", DEPLOY))
        .chain(context.iter().map(|(key, value)| (*key, value.as_str())))
        .collect();
    opentide_core::text::fill(template, &values)
}

/// The plugin's settings, as the template merged into `.claude/settings.json`.
fn plugin_settings() -> Json {
    Json::object([
        (
            "extraKnownMarketplaces",
            Json::object([(
                MARKETPLACE,
                Json::object([(
                    "source",
                    Json::object([
                        ("source", Json::str("github")),
                        ("repo", Json::str(catalogue::DEFAULT_SOURCE)),
                    ]),
                )]),
            )]),
        ),
        (
            "enabledPlugins",
            Json::object([(PLUGIN_ID, Json::Bool(true))]),
        ),
    ])
}

/// Adds the opentide marketplace and plugin to `root`'s Claude Code settings,
/// every other setting kept, on the file's
/// syntax tree: its comments, layout, line endings and byte-order mark stay.
///
/// # Errors
///
/// The file is not JSON with comments, not an object, or holds either key
/// as something other than an object: why, and the file is left as it is.
fn register_plugin(stage: &mut Stage, root: &Path) -> Result<String, String> {
    let dest = root.join(CLAUDE_SETTINGS);
    let template = plugin_settings();
    let text = if stage.is_file(&dest) {
        let existing = match stage.read(&dest) {
            Ok(Some(bytes)) => String::from_utf8(bytes)
                .map_err(|_| "is not valid JSON (the file is not UTF-8)".to_owned())?,
            Ok(None) => String::new(),
            Err(error) => return Err(format!("is not valid JSON ({error})")),
        };
        // A `null` member is refused as any other non-object is.
        if let Ok(serde_json::Value::Object(members)) = jsonc::parse(&existing) {
            for key in ["extraKnownMarketplaces", "enabledPlugins"] {
                if members.get(key).is_some_and(serde_json::Value::is_null) {
                    return Err(jsonc::MergeError::MemberNotAnObject(key.to_owned()).to_string());
                }
            }
        }
        jsonc::merge(&existing, &template).map_err(|error| error.to_string())?
    } else {
        jsonc::dumps(&template, "\n")
    };
    stage.write(&dest, text);
    Ok(CLAUDE_SETTINGS.to_owned())
}

/// Installs the skills of `options` into `root` through `stage`:
/// the step's result.
///
/// # Errors
///
/// No target, an unknown slug, or a catalogue or skill that cannot be
/// read. What was staged before the error stays staged.
pub fn install(
    stage: &mut Stage,
    root: &Path,
    options: &Options,
    catalogue: &Catalogue<'_>,
) -> Result<StepResult, Error> {
    if options.targets.is_empty() && !options.plugin {
        return Err(Error::Usage(
            "Choose at least one skills target (--cursor, --claude-code, --generic, --github-copilot, --plugin)"
                .to_owned(),
        ));
    }
    let mut written: Vec<String> = Vec::new();
    let mut plugin_warnings: Vec<String> = Vec::new();
    if options.plugin {
        match register_plugin(stage, root) {
            Ok(relative) => written.push(relative),
            Err(problem) => plugin_warnings.push(format!(
                "{CLAUDE_SETTINGS} {problem}; left unchanged. Install the plugin in Claude Code with /plugin marketplace add opentidehq/skills."
            )),
        }
    }
    // With the plugin, Claude Code takes the skills from it: copying them
    // into .claude/skills/ as well would load every skill twice.
    let copies = options
        .targets
        .iter()
        .any(|target| !(options.plugin && *target == Target::ClaudeCode));
    let slugs = if copies {
        resolve_slugs(options, catalogue)?
    } else {
        Vec::new()
    };
    let context = template_context(root, options);
    let mut entrypoints = Entrypoints::default();
    let mut download_warnings: Vec<String> = Vec::new();
    let trees = stage_skill_trees(
        stage,
        root,
        &slugs,
        catalogue,
        &mut written,
        &mut download_warnings,
    )?;
    let mut also_applied: Vec<String> = Vec::new();
    let copy_into = |stage: &mut Stage, folder: &str, warnings: &mut Vec<String>| {
        let mut out = Vec::new();
        for (slug, files) in &trees {
            let src = root.join(".agents").join("skills").join(slug);
            let dest = root.join(folder).join("skills").join(slug);
            let place = format!("{folder}/skills/{slug}");
            copy_skill(stage, root, &src, &dest, files, &place, warnings);
            out.push(format!("{place}/SKILL.md"));
        }
        out
    };
    for target in &options.targets {
        match target {
            Target::Cursor => {
                written.extend(copy_into(stage, ".cursor", &mut entrypoints.warnings));
            }
            Target::ClaudeCode => {
                let claude = render(claude_template(), &context);
                written.extend(entrypoints.write(stage, root, "CLAUDE.md", &claude));
                if !options.plugin {
                    written.extend(copy_into(stage, ".claude", &mut entrypoints.warnings));
                }
            }
            Target::Generic => {
                let agents = render(agents_template(), &context);
                written.extend(entrypoints.write(stage, root, "AGENTS.md", &agents));
            }
            Target::GithubCopilot => {
                if !options.targets.contains(&Target::Generic) {
                    let agents = render(agents_template(), &context);
                    written.extend(entrypoints.write(stage, root, "AGENTS.md", &agents));
                    also_applied.push("generic".to_owned());
                }
                let copilot = render(copilot_template(), &context);
                written.extend(entrypoints.write(
                    stage,
                    root,
                    ".github/copilot-instructions.md",
                    &copilot,
                ));
            }
        }
    }
    tracing::debug!(
        detail = %root.display(),
        files = ?written,
        skills = ?slugs,
        "agent_skills_created"
    );
    let mut warnings = plugin_warnings;
    warnings.append(&mut download_warnings);
    warnings.append(&mut entrypoints.warnings);
    Ok(install_result(
        root,
        options,
        &InstallOutcome {
            slugs: &slugs,
            written: &written,
            also_applied: &also_applied,
            skipped: &entrypoints.skipped,
            warnings: &warnings,
        },
    ))
}

/// The placeholders the entrypoint templates are filled with.
fn template_context(root: &Path, options: &Options) -> [(&'static str, String); 3] {
    [
        (
            "name",
            super::files::trimmed(options.name.as_deref())
                .map_or_else(|| super::files::folder_name(root), str::to_owned),
        ),
        (
            "org",
            super::files::trimmed(options.org.as_deref())
                .unwrap_or_default()
                .to_owned(),
        ),
        (
            "description",
            options.description.clone().unwrap_or_default(),
        ),
    ]
}

/// Stages every skill of `slugs` under `.agents/skills/` and returns the
/// trees (staged or kept), recording the files written.
fn stage_skill_trees(
    stage: &mut Stage,
    root: &Path,
    slugs: &[String],
    catalogue: &Catalogue<'_>,
    written: &mut Vec<String>,
    download_warnings: &mut Vec<String>,
) -> Result<Vec<(String, Files)>, Error> {
    let mut trees: Vec<(String, Files)> = Vec::new();
    for slug in slugs {
        let dest = root.join(".agents").join("skills").join(slug);
        match skill_files(stage, slug, &dest, catalogue, download_warnings)? {
            Fetched::Write(files) => {
                replace_tree(stage, &dest, &files)?;
                written.extend(
                    files
                        .iter()
                        .map(|(relative, _)| format!(".agents/skills/{slug}/{relative}")),
                );
                trees.push((slug.clone(), files));
            }
            Fetched::Kept(files) => trees.push((slug.clone(), files)),
        }
    }
    Ok(trees)
}

/// What `install` did, for the step's result.
struct InstallOutcome<'a> {
    slugs: &'a [String],
    written: &'a [String],
    also_applied: &'a [String],
    skipped: &'a [String],
    warnings: &'a [String],
}

/// The step's result for what `install` did.
fn install_result(root: &Path, options: &Options, outcome: &InstallOutcome<'_>) -> StepResult {
    let mut result = StepResult::new([
        ("message", Json::str("Agent skills installed")),
        ("path", Json::str(super::files::shown(root))),
        ("skills", strings(outcome.slugs)),
        ("files", strings(outcome.written)),
    ]);
    if !outcome.also_applied.is_empty() {
        result.set("also_applied", strings(outcome.also_applied));
    }
    if !outcome.skipped.is_empty() {
        result.set("skipped", strings(outcome.skipped));
    }
    if options.plugin {
        result.set("plugin", Json::str(PLUGIN_ID));
        let hosts: Vec<String> = OTHER_HOSTS
            .iter()
            .map(|(host, how)| format!("{host}: {how}"))
            .collect();
        result.set(
            "advice",
            Json::str(format!(
                "Claude Code offers the opentide plugin to whoever opens this project. The plugin starts opentide mcp start itself: other agents install it with {}.",
                hosts.join("; ")
            )),
        );
    }
    if !outcome.warnings.is_empty() {
        result.set("warnings", strings(outcome.warnings));
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offline_env() -> crate::env::Env {
        crate::env::Env::from_pairs([
            ("HTTPS_PROXY".to_owned(), "http://127.0.0.1:9".to_owned()),
            ("HTTP_PROXY".to_owned(), "http://127.0.0.1:9".to_owned()),
        ])
    }

    fn never() -> bool {
        false
    }

    /// A catalogue whose manifest is already loaded: no request is sent.
    fn loaded(network: Network<'_>, manifest: Result<Manifest, String>) -> Catalogue<'_> {
        let catalogue = Catalogue::new(network);
        let _ = catalogue.manifest.set(manifest);
        catalogue
    }

    fn manifest() -> Manifest {
        catalogue::parse_manifest(&serde_json::Map::new(), false)
    }

    fn read(path: &Path) -> String {
        std::fs::read_to_string(path).unwrap()
    }

    #[test]
    fn templates_take_each_value_as_it_is() {
        // A name or description that holds a placeholder is not filled in
        // again: `{org}` stays `{org}`, `{deploy}` stays `{deploy}`.
        let context = [
            ("name", "{org}".to_owned()),
            ("org", "Acme".to_owned()),
            ("description", "Run {deploy} {unknown}".to_owned()),
        ];
        assert_eq!(
            render(
                "# {name} / {org} / {description} / {deploy} / {other}",
                &context
            ),
            "# {org} / Acme / Run {deploy} {unknown} / \
             opentide deploy --dry-run --strategy PREVIEW --all / {other}"
        );
    }

    #[test]
    fn the_plugin_is_merged_into_existing_settings_in_place() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".claude")).unwrap();
        let existing = "\u{feff}{\r\n  // the team's\r\n  \"permissions\": {\"allow\": [\"Bash(ls)\"]},\r\n  \"enabledPlugins\": {\"other@x\": false}\r\n}\r\n";
        std::fs::write(root.join(CLAUDE_SETTINGS), existing).unwrap();
        let mut stage = Stage::new();
        assert_eq!(register_plugin(&mut stage, root).unwrap(), CLAUDE_SETTINGS);
        stage.commit().unwrap();
        let text = read(&root.join(CLAUDE_SETTINGS));
        assert!(text.starts_with("\u{feff}{\r\n  // the team's\r\n  \"permissions\": {\"allow\": [\"Bash(ls)\"]},\r\n"), "{text:?}");
        assert!(text.contains("\"other@x\": false"), "{text:?}");
        assert!(text.contains("\"opentide@opentide\": true"), "{text:?}");
        assert!(!text.replace("\r\n", "").contains('\n'), "{text:?}");
        let value = jsonc::parse(&text).unwrap();
        assert_eq!(
            value["extraKnownMarketplaces"]["opentide"]["source"]["repo"],
            "opentidehq/skills"
        );
        // Again: the same document.
        let mut again = Stage::new();
        register_plugin(&mut again, root).unwrap();
        again.commit().unwrap();
        assert_eq!(
            jsonc::parse(&read(&root.join(CLAUDE_SETTINGS))).unwrap(),
            value
        );
    }

    /// A second run on a file that already has the plugin changes no byte
    /// and does not touch the file (#743): comments, a trailing comma, CRLF
    /// and the byte-order mark stay as the user wrote them.
    #[test]
    fn a_registered_plugin_leaves_the_settings_file_untouched() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".claude")).unwrap();
        let file = root.join(CLAUDE_SETTINGS);
        let mine = "\u{feff}// mine\r\n{\r\n  \"extraKnownMarketplaces\": {\"opentide\": {\"source\": \
                    {\"source\": \"github\", \"repo\": \"opentidehq/skills\"}}}, // kept\r\n  \
                    \"enabledPlugins\": {\"opentide@opentide\": true,},\r\n}\r\n";
        std::fs::write(&file, mine).unwrap();
        let past = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
        std::fs::File::options()
            .write(true)
            .open(&file)
            .unwrap()
            .set_modified(past)
            .unwrap();
        let mut again = Stage::new();
        register_plugin(&mut again, root).unwrap();
        again.commit().unwrap();
        assert_eq!(read(&file), mine);
        assert_eq!(std::fs::metadata(&file).unwrap().modified().unwrap(), past);
    }

    #[test]
    fn settings_the_plugin_cannot_join_are_left_alone() {
        for (text, problem) in [
            ("[1]", "is not a JSON object"),
            (
                "{\"enabledPlugins\": null}",
                "has a \"enabledPlugins\" that is not a JSON object",
            ),
            (
                "{\"extraKnownMarketplaces\": []}",
                "has a \"extraKnownMarketplaces\" that is not a JSON object",
            ),
        ] {
            let dir = tempfile::tempdir().unwrap();
            std::fs::create_dir_all(dir.path().join(".claude")).unwrap();
            std::fs::write(dir.path().join(CLAUDE_SETTINGS), text).unwrap();
            let mut stage = Stage::new();
            assert_eq!(
                register_plugin(&mut stage, dir.path()).unwrap_err(),
                problem
            );
            stage.commit().unwrap();
            assert_eq!(read(&dir.path().join(CLAUDE_SETTINGS)), text);
        }
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".claude")).unwrap();
        std::fs::write(dir.path().join(CLAUDE_SETTINGS), "{,").unwrap();
        let mut stage = Stage::new();
        assert!(
            register_plugin(&mut stage, dir.path())
                .unwrap_err()
                .starts_with("is not valid JSON (")
        );
    }

    #[test]
    fn a_fresh_install_writes_the_starter_skills_and_entrypoints() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Cursor, Target::ClaudeCode, Target::GithubCopilot],
            name: Some("Detections".into()),
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        assert_eq!(
            result.strings("skills"),
            ["opentide-detection-rule", "detection-engineering"]
        );
        assert_eq!(
            result.strings("files"),
            [
                ".agents/skills/opentide-detection-rule/SKILL.md",
                ".agents/skills/detection-engineering/SKILL.md",
                ".cursor/skills/opentide-detection-rule/SKILL.md",
                ".cursor/skills/detection-engineering/SKILL.md",
                "CLAUDE.md",
                ".claude/skills/opentide-detection-rule/SKILL.md",
                ".claude/skills/detection-engineering/SKILL.md",
                "AGENTS.md",
                ".github/copilot-instructions.md",
            ]
        );
        assert_eq!(result.strings("also_applied"), ["generic"]);
        assert!(result.get("warnings").is_none());
        assert!(read(&root.join("CLAUDE.md")).starts_with("# Detections\n"));
        assert_eq!(
            std::fs::read(root.join(".claude/skills/detection-engineering/SKILL.md")).unwrap(),
            BUNDLED[0].1[0].1()
        );
    }

    /// `--name` and `--org` reach the agent files without their surrounding
    /// spaces, as they reach the README (#1729, E2E-2): `--name "  Mine  "`
    /// wrote `#   Mine   — Agent Guide`.
    #[test]
    fn the_name_and_the_org_are_trimmed_in_the_agent_files() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Generic, Target::ClaudeCode],
            name: Some("  Mine  ".into()),
            org: Some("  Acme  ".into()),
            ..Options::default()
        };
        install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        for file in ["AGENTS.md", "CLAUDE.md"] {
            let text = read(&root.join(file));
            let heading = text.lines().next().unwrap();
            assert!(heading.starts_with("# Mine"), "{file}: {heading:?}");
            assert!(!heading.contains("  "), "{file}: {heading:?}");
            assert!(!text.contains("  Acme"), "{file}");
        }
        // A name of only spaces is the folder's.
        let other = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(other.path()).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Generic],
            name: Some("   ".into()),
            ..Options::default()
        };
        install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        let folder = root.file_name().unwrap().to_string_lossy().into_owned();
        assert!(
            read(&root.join("AGENTS.md")).starts_with(&format!("# {folder}")),
            "{}",
            read(&root.join("AGENTS.md"))
        );
    }

    /// A catalogue that lists `detection-engineering`, whose files cannot be
    /// downloaded: the run is offline and the file list is empty.
    fn catalogue_listing_detection_engineering(network: Network<'_>) -> Catalogue<'_> {
        let mut listed = manifest();
        listed.catalogue_slugs = vec!["detection-engineering".to_owned()];
        let catalogue = loaded(network, Ok(listed));
        let _ = catalogue.tree.set(Ok(Vec::new()));
        catalogue
    }

    #[test]
    fn only_detection_engineering_installs_the_catalogues_copy_first() {
        assert_eq!(CATALOGUE_FIRST_SKILLS, ["detection-engineering"]);
        let parsed = catalogue::parse_manifest(
            serde_json::json!({"skills": [{"slug": "detection-engineering"}, {"slug": "other"}]})
                .as_object()
                .unwrap(),
            false,
        );
        assert_eq!(parsed.catalogue_slugs, ["detection-engineering", "other"]);
        assert!(parsed.entries.len() > parsed.catalogue_slugs.len());
    }

    #[test]
    fn a_catalogued_skill_that_cannot_be_downloaded_installs_the_package_copy() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = catalogue_listing_detection_engineering(network);
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Cursor],
            slugs: vec!["detection-engineering".into()],
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        assert_eq!(
            result.strings("files"),
            [
                ".agents/skills/detection-engineering/SKILL.md",
                ".cursor/skills/detection-engineering/SKILL.md",
            ]
        );
        assert_eq!(
            std::fs::read(root.join(".agents/skills/detection-engineering/SKILL.md")).unwrap(),
            BUNDLED[0].1[0].1()
        );
        let warnings = result.strings("warnings");
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(
            warnings[0].starts_with(
                "Installed opentide's short packaged copy of .agents/skills/detection-engineering: the catalogue's could not be downloaded from opentidehq/skills@"
            ),
            "{warnings:?}"
        );
    }

    #[test]
    fn a_catalogued_skill_that_cannot_be_downloaded_keeps_the_installed_copy() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = catalogue_listing_detection_engineering(network);
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let installed = root.join(".agents/skills/detection-engineering");
        std::fs::create_dir_all(installed.join("references")).unwrap();
        std::fs::write(
            installed.join("SKILL.md"),
            "the catalogue's, from last time",
        )
        .unwrap();
        std::fs::write(installed.join("references/kql.md"), "kql").unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Cursor],
            slugs: vec!["detection-engineering".into()],
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        // Nothing under .agents/ is written; the harness copy is the kept one.
        assert_eq!(
            result.strings("files"),
            [".cursor/skills/detection-engineering/SKILL.md"]
        );
        assert_eq!(
            read(&installed.join("SKILL.md")),
            "the catalogue's, from last time"
        );
        let copy = root.join(".cursor/skills/detection-engineering");
        assert_eq!(
            read(&copy.join("SKILL.md")),
            "the catalogue's, from last time"
        );
        assert_eq!(read(&copy.join("references/kql.md")), "kql");
        let warnings = result.strings("warnings");
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(
            warnings[0].starts_with(
                "Kept the installed .agents/skills/detection-engineering: its files could not be downloaded from opentidehq/skills@"
            ) && warnings[0].ends_with("Run the command again to update it."),
            "{warnings:?}"
        );
    }

    #[test]
    fn a_packaged_skill_the_catalogue_lists_still_installs_from_the_package() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let mut listed = manifest();
        listed.catalogue_slugs = vec!["opentide-detection-rule".to_owned()];
        let catalogue = loaded(network, Ok(listed));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Generic],
            slugs: vec!["opentide-detection-rule".into()],
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        assert!(result.get("warnings").is_none());
        assert_eq!(
            std::fs::read(root.join(".agents/skills/opentide-detection-rule/SKILL.md")).unwrap(),
            BUNDLED[2].1[0].1()
        );
    }

    #[test]
    fn an_install_over_the_users_files_keeps_them() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        std::fs::write(root.join("CLAUDE.md"), "\u{feff}# Ours\r\n").unwrap();
        let ours = root.join(".claude/skills/detection-engineering");
        std::fs::create_dir_all(&ours).unwrap();
        std::fs::write(ours.join("NOTES.md"), "team notes").unwrap();
        let agents = root.join(".agents/skills/detection-engineering");
        std::fs::create_dir_all(agents.join("old")).unwrap();
        std::fs::write(agents.join("old/gone.md"), "an older version's").unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::ClaudeCode],
            slugs: vec!["detection-engineering".into()],
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        let changes = stage.step();
        assert!(
            changes
                .iter()
                .any(|change| change.action == "delete" && change.path.ends_with("old/gone.md")),
            "{changes:?}"
        );
        stage.commit().unwrap();
        assert_eq!(read(&root.join("CLAUDE.md")), "\u{feff}# Ours\r\n");
        assert_eq!(read(&ours.join("NOTES.md")), "team notes");
        assert!(!agents.join("old/gone.md").exists());
        assert!(!agents.join("old").exists());
        assert_eq!(result.strings("skipped"), ["CLAUDE.md"]);
        assert_eq!(
            result.strings("warnings"),
            [
                "Left CLAUDE.md unchanged because the file already exists; point it at .agents/skills/ by hand, or delete it and re-run to write opentide's template.",
                "Kept 1 file(s) in .claude/skills/detection-engineering that the skill does not ship (NOTES.md); delete them by hand if they are left over from an older version.",
            ]
        );
    }

    #[cfg(unix)]
    #[test]
    fn nothing_is_written_through_a_link() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap().join("repo");
        let outside = std::fs::canonicalize(dir.path()).unwrap().join("outside");
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(outside.join("SKILL.md"), "theirs").unwrap();
        let cursor = root.join(".cursor/skills/detection-engineering");
        std::fs::create_dir_all(&cursor).unwrap();
        std::os::unix::fs::symlink(outside.join("SKILL.md"), cursor.join("SKILL.md")).unwrap();
        std::fs::create_dir_all(root.join(".claude")).unwrap();
        std::os::unix::fs::symlink(&outside, root.join(".claude/skills")).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Cursor, Target::ClaudeCode],
            slugs: vec!["detection-engineering".into()],
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        assert_eq!(read(&outside.join("SKILL.md")), "theirs");
        assert!(!cursor.join("SKILL.md").is_symlink());
        assert_eq!(
            std::fs::read(cursor.join("SKILL.md")).unwrap(),
            BUNDLED[0].1[0].1()
        );
        let warnings = result.strings("warnings");
        assert_eq!(
            warnings[0],
            "Replaced 1 link(s) in .cursor/skills/detection-engineering with the skill's own files (SKILL.md), rather than write through them."
        );
        assert!(
            warnings[1].starts_with(
                "Left .claude/skills/detection-engineering as it is: it links outside this repository, to "
            ),
            "{warnings:?}"
        );
    }

    #[test]
    fn unknown_slugs_and_an_unreadable_catalogue_stop_the_run() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let dir = tempfile::tempdir().unwrap();
        let catalogue = loaded(network, Ok(manifest()));
        let options = Options {
            targets: vec![Target::Generic],
            slugs: vec!["nope".into(), "detection-engineering".into(), "gone".into()],
            plugin: true,
            ..Options::default()
        };
        let mut stage = Stage::new();
        assert_eq!(
            install(&mut stage, dir.path(), &options, &catalogue),
            Err(Error::Usage(
                "Unknown skill slug(s): nope, gone. Run 'opentide setup skills discover' to list available skills."
                    .into()
            ))
        );
        // The plugin is registered before the slugs are checked: its
        // settings file is staged although the run is refused.
        assert!(stage.is_file(&dir.path().join(CLAUDE_SETTINGS)));
        let offline = catalogue::unavailable(&Failure::Unreachable(catalogue::RAW_HOST));
        let failing = loaded(network, Err(offline.clone()));
        let mut stage = Stage::new();
        assert_eq!(
            install(
                &mut stage,
                dir.path(),
                &Options {
                    targets: vec![Target::Generic],
                    ..Options::default()
                },
                &failing
            ),
            Err(Error::Failed(offline))
        );
        assert_eq!(
            install(&mut stage, dir.path(), &Options::default(), &failing)
                .unwrap_err()
                .message(),
            "Choose at least one skills target (--cursor, --claude-code, --generic, --github-copilot, --plugin)"
        );
        // A plugin alone, or with Claude Code, reads no catalogue.
        let result = install(
            &mut Stage::new(),
            dir.path(),
            &Options {
                targets: vec![Target::ClaudeCode],
                plugin: true,
                ..Options::default()
            },
            &failing,
        )
        .unwrap();
        assert_eq!(result.strings("files"), [CLAUDE_SETTINGS, "CLAUDE.md"]);
        assert_eq!(result.text("plugin"), Some(PLUGIN_ID));
    }

    #[test]
    fn a_remote_skill_that_cannot_be_read_is_a_download_error() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let mut known = manifest();
        known.entries.push(catalogue::Entry {
            name: "Remote".into(),
            slug: "remote".into(),
            description: String::new(),
        });
        let catalogue = loaded(network, Ok(known));
        let _ = catalogue.tree.set(Ok(vec![
            "skills/remote/SKILL.md".into(),
            "skills/remote/../escape".into(),
        ]));
        let dir = tempfile::tempdir().unwrap();
        let options = Options {
            targets: vec![Target::Generic],
            slugs: vec!["remote".into()],
            ..Options::default()
        };
        let error = install(&mut Stage::new(), dir.path(), &options, &catalogue).unwrap_err();
        assert_eq!(
            error.message(),
            "Could not download skill 'remote' from opentidehq/skills@main: a file outside the skill is named. Check network access and that the skills repository is publicly reachable."
        );
        // The preflight names it: its SKILL.md cannot be fetched here.
        assert_eq!(unavailable(&options, &catalogue).unwrap(), ["remote"]);
    }

    #[test]
    fn skill_paths_stay_in_the_skill() {
        let root = Path::new("/r");
        assert!(contained(root, "SKILL.md").is_ok());
        assert!(contained(root, "a/b.md").is_ok());
        for bad in ["", "/etc", "\\x", "a\\b", "a/../b", "./a", "a//b"] {
            assert!(contained(root, bad).is_err(), "{bad}");
        }
        assert_eq!(
            shown_some(&(1..=7).map(|n| n.to_string()).collect::<Vec<_>>()),
            "1, 2, 3, 4, 5 and 2 more"
        );
    }

    #[test]
    fn a_catalogues_debug_form_names_its_network_and_no_more() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: Some("http://ana:hunter2@proxy:8080"),
            interrupted: &never,
        };
        assert_eq!(
            format!("{:?}", Catalogue::new(network)),
            "Catalogue { network: Network { proxy: Some(\"***\"), .. }, .. }"
        );
    }

    #[test]
    fn each_target_has_its_key() {
        assert_eq!(
            ["cursor", "claude-code", "generic", "github-copilot", "vim"].map(Target::parse),
            [
                Some(Target::Cursor),
                Some(Target::ClaudeCode),
                Some(Target::Generic),
                Some(Target::GithubCopilot),
                None
            ]
        );
    }

    #[test]
    fn all_installs_every_skill_of_the_catalogue() {
        let env = offline_env();
        let network = Network {
            env: &env,
            // Every download fails at once: no proxy to ask.
            proxy: Some("http://[proxy"),
            interrupted: &never,
        };
        let options = Options {
            targets: vec![Target::Generic],
            all: true,
            ..Options::default()
        };
        let remote = catalogue::parse_manifest(
            serde_json::json!({"skills": [{"slug": "remote-only"}]})
                .as_object()
                .unwrap(),
            false,
        );
        // The preflight asks for the one that does not ship with opentide.
        assert_eq!(
            unavailable(&options, &loaded(network, Ok(remote))),
            Ok(vec!["remote-only".to_owned()])
        );

        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let mut stage = Stage::new();
        let result = install(
            &mut stage,
            &root,
            &options,
            &loaded(network, Ok(manifest())),
        )
        .unwrap();
        stage.commit().unwrap();
        let slugs = result.strings("skills");
        assert_eq!(
            slugs,
            [
                "detection-engineering",
                "opentide-detection-objective",
                "opentide-detection-rule",
                "opentide-threat-vector"
            ]
        );
        // Each authoring skill is its own packaged file.
        for slug in slugs {
            let text = read(&root.join(".agents/skills").join(&slug).join("SKILL.md"));
            assert!(
                text.starts_with(&format!("---\nname: {slug}\n")),
                "{slug}: {text:.60}"
            );
        }
    }

    #[test]
    fn a_slug_that_is_not_one_folder_name_is_never_fetched_or_written() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let mut warnings = Vec::new();
        let refused = skill_files(
            &Stage::new(),
            "../escape",
            Path::new("/nowhere"),
            &loaded(network, Ok(manifest())),
            &mut warnings,
        );
        assert_eq!(
            refused.unwrap_err(),
            Error::Failed("Refusing skill slug \"../escape\"".to_owned())
        );
        assert_eq!(warnings, Vec::<String>::new());
    }

    /// A link where the skill, or a folder of it, was is replaced; what it
    /// points at is left as it was.
    #[cfg(unix)]
    #[test]
    fn links_in_the_installed_skill_are_removed_not_followed() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let top = std::fs::canonicalize(dir.path()).unwrap();
        let root = top.join("repo");
        let outside = top.join("outside");
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(outside.join("notes.md"), "theirs").unwrap();
        let skills = root.join(".agents/skills");
        // The whole skill folder is a link; in the other, a folder of it is.
        let whole = skills.join("opentide-detection-rule");
        let inside = skills.join("detection-engineering");
        std::fs::create_dir_all(&inside).unwrap();
        std::os::unix::fs::symlink(&outside, &whole).unwrap();
        std::os::unix::fs::symlink(&outside, inside.join("references")).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::Generic],
            ..Options::default()
        };
        install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        assert!(!whole.is_symlink());
        assert!(whole.join("SKILL.md").is_file());
        assert!(std::fs::symlink_metadata(inside.join("references")).is_err());
        assert!(inside.join("SKILL.md").is_file());
        assert_eq!(read(&outside.join("notes.md")), "theirs");
        assert_eq!(std::fs::read_dir(&outside).unwrap().count(), 1);
    }

    /// `.claude/skills` linking to `.agents/skills` already holds the skill.
    #[cfg(unix)]
    #[test]
    fn a_harness_folder_linked_to_the_skills_is_left_linked() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        // An older version of the skill, with a file the new one does not have.
        let installed = root.join(".agents/skills/opentide-detection-rule");
        std::fs::create_dir_all(&installed).unwrap();
        std::fs::write(installed.join("old.md"), "old").unwrap();
        std::fs::create_dir_all(root.join(".claude")).unwrap();
        std::os::unix::fs::symlink("../.agents/skills", root.join(".claude/skills")).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            targets: vec![Target::ClaudeCode],
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        assert!(result.get("warnings").is_none(), "{result:?}");
        assert!(root.join(".claude/skills").is_symlink());
        assert!(!installed.join("old.md").exists());
        assert!(
            root.join(".claude/skills/opentide-detection-rule/SKILL.md")
                .is_file()
        );
    }

    #[test]
    fn a_plugin_the_settings_cannot_take_is_a_warning_and_the_run_goes_on() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        std::fs::create_dir_all(root.join(".claude")).unwrap();
        std::fs::write(root.join(CLAUDE_SETTINGS), [0xff, 0xfe]).unwrap();
        let mut stage = Stage::new();
        let options = Options {
            plugin: true,
            ..Options::default()
        };
        let result = install(&mut stage, &root, &options, &catalogue).unwrap();
        stage.commit().unwrap();
        assert_eq!(
            result.strings("warnings"),
            [
                ".claude/settings.json is not valid JSON (the file is not UTF-8); left unchanged. \
              Install the plugin in Claude Code with /plugin marketplace add opentidehq/skills."
            ]
        );
        assert_eq!(result.strings("files"), Vec::<String>::new());
        assert_eq!(
            std::fs::read(root.join(CLAUDE_SETTINGS)).unwrap(),
            [0xff, 0xfe]
        );
    }

    #[test]
    fn an_install_logs_what_it_wrote_at_debug_level() {
        let env = offline_env();
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let catalogue = loaded(network, Ok(manifest()));
        let dir = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let options = Options {
            plugin: true,
            ..Options::default()
        };
        let log = crate::commands::skills::tests::logged(true, || {
            install(&mut Stage::new(), &root, &options, &catalogue).unwrap();
        });
        let line = format!(
            "{{\"detail\":{},\"files\":\"[\\\".claude/settings.json\\\"]\",\"skills\":\"[]\",\"event\":\"agent_skills_created\",\"level\":\"debug\",\"timestamp\":\"t\"}}",
            serde_json::json!(root.display().to_string())
        );
        assert!(log.lines().any(|written| written == line), "{log}");
    }
}
