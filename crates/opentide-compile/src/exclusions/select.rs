//! Change selection for `exclusions.toml` (exclusions 1.0, "Applying at
//! deploy"): a run that deploys the rules its change touched also selects each
//! rule whose applicable entries of the file, on a tenant, differ between the
//! two ends of the change, on those tenants. Without it an edit of the file
//! reaches no tenant. A change of a Sysdig tenant's snapshot selects, the same
//! way, each tuning whose applicable entries compile by another source there.
//!
//! Verus: out of scope (rule 4): git and configuration reads, and the narrowing of the run's maps

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_core::sysdig::RuleSources;
use opentide_schema::configuration::exclusions::{self, FILE, WorkspaceExclusions};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::catalogs::sysdig;
use opentide_workspace::{MemoryFs, Workspace};

use crate::git::{self, GitError};
use crate::plan::{self, Scope};
use crate::rule::{Rule, canonical_uuid};
use crate::{Json, Owned};

/// The configuration folder, from the workspace.
const FOLDER: &str = ".opentide/configurations";

/// A rule the file's change selects.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Reselected {
    /// Its file.
    path: PathBuf,
    /// The (platform, tenant) pairs on which its entries differ.
    targets: BTreeSet<(String, String)>,
}

/// The rules a change of `exclusions.toml` selects, by canonical uuid.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Reselection(BTreeMap<String, Reselected>);

impl Reselection {
    /// Adds to `scope` the files of the rules the change of the file selects
    /// that it does not hold, and forgets the ones it does: a rule whose own
    /// file changed is deployed wherever it goes.
    pub fn add_to(&mut self, scope: &mut Scope, rules: &Path) {
        self.0.retain(|_, found| {
            let Some(name) = found.path.file_name() else {
                return false;
            };
            // Only a file directly in the rules folder is deployed (#312).
            let file = rules.join(name);
            if scope.files.contains(&file) || found.path.parent() != Some(rules) {
                return false;
            }
            scope.files.push(file);
            true
        });
    }

    /// Takes out of the platforms' rules each rule this selected on a platform
    /// where it differs on no tenant.
    pub fn narrow_platforms(&self, platforms: &mut IndexMap<String, Vec<String>>) {
        for (platform, uuids) in platforms.iter_mut() {
            uuids.retain(|uuid| {
                self.0
                    .get(&canonical_uuid(uuid))
                    .is_none_or(|found| found.targets.iter().any(|(on, _)| on == platform))
            });
        }
        platforms.retain(|_, uuids| !uuids.is_empty());
    }

    /// Takes out of each tenant's rules each rule this selected that does not
    /// differ there.
    pub fn narrow_targets(&self, targets: &mut IndexMap<String, IndexMap<String, Vec<String>>>) {
        for (platform, tenants) in targets.iter_mut() {
            for (tenant, uuids) in tenants.iter_mut() {
                uuids.retain(|uuid| {
                    self.0.get(&canonical_uuid(uuid)).is_none_or(|found| {
                        found.targets.contains(&(platform.clone(), tenant.clone()))
                    })
                });
            }
            tenants.retain(|_, uuids| !uuids.is_empty());
        }
    }
}

/// The entries of `file` that apply to `tenant` on the run's date, as what is
/// compiled of each: its name and the text its digest covers.
fn applicable(
    file: &WorkspaceExclusions,
    owned: &Owned,
    rule: &Rule,
    platform: &str,
    tenant: &str,
) -> BTreeSet<(String, String)> {
    super::targeting(file, &rule.uuid, rule.block(platform), platform)
        .unwrap_or_default()
        .into_iter()
        .filter(|entry| super::applies(&entry.exclusion, tenant, owned.today))
        .map(|entry| (entry.exclusion.name, entry.content))
        .collect()
}

/// The file at the change's base: the workspace's as the base held it, under
/// the parent instance's as it is now.
fn base_file(
    workspace: &Workspace,
    cwd: &Path,
    env: git::Env<'_>,
) -> Result<Option<WorkspaceExclusions>, GitError> {
    let source = git::diff_source(env);
    let Some(files) = git::base_files(workspace.root(), cwd, env, source, FOLDER)? else {
        return Ok(None);
    };
    let own = format!("{FOLDER}/{FILE}");
    let mut layers: Vec<(String, String)> = files
        .into_iter()
        .filter(|(path, _)| *path == own)
        .map(|(path, bytes)| (path, String::from_utf8_lossy(&bytes).into_owned()))
        .collect();
    if let Some(folder) = workspace.configuration().folders.get(1) {
        let parent = folder.join(FILE);
        if let Ok(bytes) = workspace.fs().read(&parent) {
            layers.push((
                parent.to_string_lossy().into_owned(),
                String::from_utf8_lossy(&bytes).into_owned(),
            ));
        }
    }
    Ok(Some(exclusions::read_layers(
        layers
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str())),
    )))
}

/// Whether an entry of `rule`'s block or of the file applies on `tenant` and
/// compiles by another source than it did with `base`, the Sysdig snapshots'
/// sources at the change's base.
fn resourced(base: &RuleSources, owned: &Owned, rule: &Rule, tenant: &str) -> bool {
    let id = PlatformId::Sysdig;
    let platform = id.as_str();
    let target = super::target(rule, id);
    let then = target.clone().with_rule_sources(base);
    let now = target.with_rule_sources(&owned.config.sysdig_rule_sources);
    then.rule_source(tenant) != now.rule_source(tenant)
        && (!applicable(&owned.config.exclusions, owned, rule, platform, tenant).is_empty()
            || super::read(super::block_written(rule, id), id)
                .unwrap_or_default()
                .iter()
                .any(|entry| super::applies(entry, tenant, owned.today)))
}

/// The sources of the Sysdig snapshots at the change's base; `None` when it
/// has none.
fn base_sources(
    workspace: &Workspace,
    cwd: &Path,
    env: git::Env<'_>,
) -> Result<Option<RuleSources>, GitError> {
    let source = git::diff_source(env);
    let files = git::base_files(workspace.root(), cwd, env, source, &snapshots())?;
    Ok(files.map(|files| {
        let held = MemoryFs::new();
        for (path, bytes) in files {
            held.write(workspace.root().join(path), bytes);
        }
        sysdig::rule_sources(&held, workspace.root())
    }))
}

/// The folder of the Sysdig snapshots, from the workspace.
fn snapshots() -> String {
    format!(".opentide/{}", sysdig::FOLDER)
}

/// The rules the run's change of `exclusions.toml` or of a Sysdig snapshot
/// selects: none when the change leaves both alone, or has no base (every file
/// is then in it).
/// A faulty file at the head selects every rule on every tenant, so that the
/// run fails rather than deploy nothing without a word.
///
/// # Errors
///
/// [`GitError`]: the diff or its base cannot be read.
pub fn reselected(
    workspace: &Workspace,
    owned: &Owned,
    cwd: &Path,
    env: git::Env<'_>,
) -> Result<Reselection, GitError> {
    let mut found = Reselection::default();
    let own = format!("{FOLDER}/{FILE}");
    let source = git::diff_source(env);
    let nested = format!("/{own}");
    let is_file = |path: &str| path == own || path.ends_with(&nested);
    let folder = format!("{}/", snapshots());
    let within = format!("/{folder}");
    let is_snapshot = |path: &str| path.starts_with(&folder) || path.contains(&within);
    let changed = |keep: &dyn Fn(&str) -> bool| {
        git::changed_rules(workspace.root(), cwd, env, source, keep).map(|it| !it.0.is_empty())
    };
    // Deleting the file lifts every entry it held, so a deleted file counts.
    let base = if changed(&is_file)? {
        base_file(workspace, cwd, env)?
    } else {
        None
    };
    let sources = if changed(&is_snapshot)? {
        base_sources(workspace, cwd, env)?
    } else {
        None
    };
    if base.is_none() && sources.is_none() {
        return Ok(found);
    }
    let head = &owned.config.exclusions;
    let faulty = !head.issues.is_empty();
    for object in workspace.index().rules() {
        let Some(root) = object.root() else {
            continue;
        };
        let rule = Rule::new(root, Some(object.path.to_string_lossy().into_owned()));
        let platforms: Vec<String> = match Json::from_node(root).get("configurations") {
            Some(Json::Object(blocks)) => blocks.keys().cloned().collect(),
            _ => continue,
        };
        let mut targets = BTreeSet::new();
        for platform in platforms {
            for tenant in plan::tenants(&owned.config, &PlatformKey::new(&platform)) {
                let name = &tenant.name;
                let edited = base.as_ref().is_some_and(|base| {
                    faulty
                        || applicable(base, owned, &rule, &platform, name)
                            != applicable(head, owned, &rule, &platform, name)
                });
                let resourced = platform == PlatformId::Sysdig.as_str()
                    && (sources.as_ref())
                        .is_some_and(|sources| resourced(sources, owned, &rule, name));
                if edited || resourced {
                    targets.insert((platform.clone(), name.clone()));
                }
            }
        }
        if !targets.is_empty() {
            found.0.insert(
                canonical_uuid(&object.uuid),
                Reselected {
                    path: object.path.clone(),
                    targets,
                },
            );
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reselection() -> Reselection {
        let found = |path: &str, targets: &[(&str, &str)]| Reselected {
            path: PathBuf::from(path),
            targets: targets
                .iter()
                .map(|(platform, tenant)| ((*platform).to_owned(), (*tenant).to_owned()))
                .collect(),
        };
        Reselection(BTreeMap::from([
            (
                "a".to_owned(),
                found("/w/rules/a.yaml", &[("sentinel", "lab")]),
            ),
            (
                "b".to_owned(),
                found("/w/rules/b.yaml", &[("sentinel", "lab")]),
            ),
            (
                "c".to_owned(),
                found("/w/rules/sub/c.yaml", &[("sentinel", "lab")]),
            ),
        ]))
    }

    #[test]
    fn a_selected_rule_is_added_once_and_a_changed_one_is_not_narrowed() {
        let mut found = reselection();
        let mut scope = Scope {
            files: vec![PathBuf::from("/w/rules/b.yaml")],
            nested: Vec::new(),
        };
        found.add_to(&mut scope, Path::new("/w/rules"));
        assert_eq!(
            scope.files,
            [
                PathBuf::from("/w/rules/b.yaml"),
                PathBuf::from("/w/rules/a.yaml")
            ]
        );
        assert_eq!(found.0.keys().collect::<Vec<_>>(), ["a"]);
    }

    #[test]
    fn a_selected_rule_goes_only_where_it_differs() {
        let found = reselection();
        let ids = || vec!["a".to_owned(), "z".to_owned()];
        let mut platforms = IndexMap::from([
            ("sentinel".to_owned(), ids()),
            ("splunk".to_owned(), vec!["a".to_owned()]),
        ]);
        found.narrow_platforms(&mut platforms);
        assert_eq!(platforms, IndexMap::from([("sentinel".to_owned(), ids())]));
        let mut targets = IndexMap::from([(
            "sentinel".to_owned(),
            IndexMap::from([
                ("lab".to_owned(), ids()),
                ("prod".to_owned(), ids()),
                ("eu".to_owned(), vec!["a".to_owned()]),
            ]),
        )]);
        found.narrow_targets(&mut targets);
        assert_eq!(
            targets["sentinel"],
            IndexMap::from([
                ("lab".to_owned(), ids()),
                ("prod".to_owned(), vec!["z".to_owned()]),
            ])
        );
    }
}
