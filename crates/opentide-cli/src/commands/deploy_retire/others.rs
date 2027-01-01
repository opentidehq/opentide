//! The other workspaces of the repository (#5410): a rule one of them holds
//! and deploys to the backend of a tenant is not retired there, whether the
//! rule moved to it in an earlier commit or it keeps a copy. Nor is an id its
//! deployment state binds there, which a pull request may have adopted
//! (#6097). A workspace that provably deploys to other backends only keeps
//! nothing. Where the run cannot tell, the rule stays and the run warns.
//! `opentide deploy retire-staging` reads the same workspaces. So do it and
//! `opentide deploy` for a name-keyed object, a Splunk search macro or a
//! Sysdig macro or list: one that another workspace's state file names on the
//! same backend is neither overwritten nor deleted (#6106).
//!
//! Verus: out of scope (rule 4): opens the workspaces of the checkout and
//! reads their files.

use std::cell::OnceCell;
use std::collections::HashMap;
use std::path::Path;

use opentide_compile::Json as CJson;
use opentide_compile::backend::{Across, Holds, peers_of};
use opentide_compile::config::Config;
use opentide_compile::git::{CommittedWorkspace, committed_workspaces, target_tip_files};
use opentide_compile::plan;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::{Options, RootOptions, Workspace};

use super::{Binding, Found, Request, Retirement, Search, deploy_state, lost, selected, strays};
use crate::env::Env;

/// Another workspace of the repository.
pub(in crate::commands) struct Other {
    /// As a warning names it.
    pub name: String,
    pub found: CommittedWorkspace,
    /// What it holds; else why its tenants are not known.
    pub held: Result<Held, &'static str>,
}

/// What a workspace whose configuration reads holds.
pub(in crate::commands) struct Held {
    config: Config,
    /// Each rule its files hold, with their `configurations`; null for a file
    /// that deploy does not read there, which may select any tenant.
    pub rules: HashMap<String, Vec<CJson>>,
    /// Whether it has a file that does not read, so may hold any rule.
    pub unread: bool,
    /// Its rules folder, as it spells it.
    rules_folder: String,
}

impl Held {
    /// Its tenants of *platform* that are, or may be, of the backend of
    /// *tenant* of *config*, those that certainly are first.
    pub(in crate::commands) fn peers(
        &self,
        config: &Config,
        platform: &str,
        tenant: &str,
        env: &Env,
    ) -> Vec<Across> {
        self.holding(config, platform, tenant, Holds::Rules, env)
    }

    /// [`Held::peers`], for what *holds* asks about.
    fn holding(
        &self,
        config: &Config,
        platform: &str,
        tenant: &str,
        holds: Holds,
        env: &Env,
    ) -> Vec<Across> {
        let env = |name: &str| env.get(name).map(str::to_owned);
        peers_of(config, platform, tenant, &self.config, holds, &env)
    }

    /// The first of *peers*, tenants of *platform*, that a rule of *blocks*
    /// selects.
    pub(in crate::commands) fn selecting(
        &self,
        peers: &[Across],
        platform: &str,
        blocks: &[CJson],
    ) -> Option<Across> {
        let tables = plan::tenants(&self.config, &PlatformKey::new(platform));
        let selects = |across: &&Across| {
            let name = across.peer.tenant.as_str();
            let manual = (tables.iter()).any(|table| table.name == name && table.manual);
            (blocks.iter()).any(|blocks| selected(blocks, platform, name, manual))
        };
        peers.iter().find(selects).cloned()
    }
}

/// Why another workspace's tenants are not known.
const NOT_CHECKED_OUT: &str = "has configuration files in the checked-out commit that are not in \
     the work tree, so whether it deploys the rule to the same backend is not known: check them out";
const NOT_RESOLVED: &str = "has a configuration that does not load, so whether it deploys the rule \
     to the same backend is not known: fix it (opentide validate there shows where)";

/// Takes out of *found* each retirement that would delete what another
/// workspace of the repository deploys, and warns about it.
pub(super) fn keep_held(search: &Search<'_>, found: &mut Found) {
    let deletes = |retirement: &Retirement| matches!(retirement.request, Request::Delete { .. });
    // Nothing is sent otherwise, and the repository is not read.
    if !found.retirements.iter().any(deletes) {
        return;
    }
    let others = match discover(search.workspace, search.env, search.cwd) {
        Ok(others) => others,
        Err(error) => {
            found.warnings.push(format!(
                "the checked-out commit could not be read, so deploy cannot tell what another \
                 workspace of the repository deploys: nothing is retired: {error}"
            ));
            found.retirements.retain(|retirement| !deletes(retirement));
            return;
        }
    };
    let warnings = &mut found.warnings;
    found.retirements.retain(|retirement| {
        let Some(warning) = held_elsewhere(search, &others, retirement) else {
            return true;
        };
        // HarfangLab may retire one rule twice on a tenant.
        if !warnings.contains(&warning) {
            warnings.push(warning);
        }
        false
    });
}

/// The workspaces of the repository other than *workspace*, each opened as a
/// run in its folder would be.
///
/// # Errors
///
/// The checked-out commit cannot be read.
pub(in crate::commands) fn discover(
    workspace: &Workspace,
    env: &Env,
    cwd: &Path,
) -> Result<Vec<Other>, String> {
    let fs = workspace.fs();
    let lookup = |name: &str| env.get(name).map(str::to_owned);
    let all = committed_workspaces(workspace.root(), &lookup).map_err(|error| error.message())?;
    let own = fs.resolve(workspace.root());
    Ok(all
        .into_iter()
        .filter(|found| fs.resolve(&found.folder) != own)
        .map(|found| Other {
            name: if found.below.is_empty() {
                "the workspace at the top of the repository".to_owned()
            } else {
                format!("the workspace {}/ of the repository", found.below)
            },
            held: if found.configuration_missing {
                Err(NOT_CHECKED_OUT)
            } else {
                open(workspace, env, cwd, &found).ok_or(NOT_RESOLVED)
            },
            found,
        })
        .collect())
}

/// Which of *others* has a name-keyed object of *tenant* of *platform*: its
/// state file names it (*names*, asked of the workspace's folder and its
/// tenant) on a tenant that is, or may be, of the same backend. As a message
/// says it; `None` when none does.
///
/// # Errors
///
/// None is known to, and one cannot be read: why.
pub(in crate::commands) fn named_by_another<'o>(
    others: impl IntoIterator<Item = &'o Other>,
    (config, env): (&Config, &Env),
    (platform, tenant): (&str, &str),
    names: impl Fn(&Path, &str) -> Result<bool, String>,
) -> Result<Option<String>, String> {
    let mut unknown = None;
    for other in others {
        let name = &other.name;
        let Ok(held) = &other.held else {
            let why = if other.found.configuration_missing {
                "has configuration files in the checked-out commit that are not in the work tree, \
                 so its tenants are not known: check them out"
            } else {
                "has a configuration that does not load, so its tenants are not known: fix it \
                 (opentide validate there shows where)"
            };
            unknown.get_or_insert_with(|| format!("{name} {why}"));
            continue;
        };
        for across in held.holding(config, platform, tenant, Holds::Named, env) {
            match names(&other.found.folder, &across.peer.tenant) {
                Ok(false) => {}
                Ok(true) => {
                    let backend = if across.peer.certain {
                        "the same backend"
                    } else {
                        "what may be the same backend"
                    };
                    return Ok(Some(format!(
                        "the deployment state of {name} names it on {backend} (its tenant {:?}){}",
                        across.peer.tenant,
                        untold(&across)
                    )));
                }
                Err(why) => {
                    unknown.get_or_insert_with(|| {
                        format!("the deployment state of {name} cannot be read: {why}")
                    });
                }
            }
        }
    }
    unknown.map_or(Ok(None), Err)
}

/// The other workspaces of the repository, read when first asked about: a
/// deploy that deletes no name-keyed object and overwrites none by a record
/// alone reads none.
pub(in crate::commands) struct Neighbours<'r> {
    workspace: &'r Workspace,
    env: &'r Env,
    read: OnceCell<Result<Vec<Other>, String>>,
}

impl<'r> Neighbours<'r> {
    pub(in crate::commands) fn of(workspace: &'r Workspace, env: &'r Env) -> Self {
        Self {
            workspace,
            env,
            read: OnceCell::new(),
        }
    }

    /// Why the object *names* finds is not this workspace's alone on *at*
    /// ([`named_by_another`]): another has it, or whether one does cannot be
    /// read. `None` when none does.
    pub(in crate::commands) fn holder(
        &self,
        config: &Config,
        at: (&str, &str),
        names: impl Fn(&Path, &str) -> Result<bool, String>,
    ) -> Option<String> {
        let read = self
            .read
            .get_or_init(|| discover(self.workspace, self.env, self.workspace.root()));
        match read {
            Ok(others) => {
                named_by_another(others, (config, self.env), at, names).unwrap_or_else(Some)
            }
            Err(error) => Some(format!(
                "the checked-out commit could not be read, so deploy cannot tell what another \
                 workspace of the repository has: {error}"
            )),
        }
    }
}

/// What *other* holds; `None` when its configuration does not load. Nothing
/// of this run's workspace variables applies to it.
fn open(run: &Workspace, env: &Env, cwd: &Path, other: &CommittedWorkspace) -> Option<Held> {
    let options = Options {
        roots: RootOptions {
            repo: Some(other.folder.clone()),
            cwd: cwd.to_path_buf(),
            ceilings: run.options().roots.ceilings.clone(),
            ..RootOptions::default()
        },
    };
    let workspace = Workspace::open(run.fs().clone(), options).ok()?;
    let config = Config::from_resolved(&workspace.configuration().resolved).ok()?;
    let index = workspace.index();
    let strays = strays::strays(&workspace, env);
    let mut rules: HashMap<String, Vec<CJson>> = super::present(index)
        .into_iter()
        .map(|(uuid, files)| (uuid, super::configurations(&files)))
        .collect();
    for uuid in strays.rules.into_keys().chain(strays.left_out.into_keys()) {
        rules.entry(uuid).or_default().push(CJson::Null);
    }
    Some(Held {
        config,
        rules,
        unread: !index.load_errors.is_empty()
            || !strays.unread.is_empty()
            || strays.commit_error.is_some(),
        rules_folder: opentide_compile::dry_run::rules_folder(&workspace).1,
    })
}

/// The `configurations` of each file of *other*'s rules folder that holds the
/// rule *uuid* at the commit production deploys from.
fn at_production(env: &Env, other: &Other, held: &Held, uuid: &str) -> Result<Vec<CJson>, String> {
    let lookup = |name: &str| env.get(name).map(str::to_owned);
    let files = target_tip_files(&other.found.folder, &lookup, &held.rules_folder)?;
    let blocks = files.iter().filter_map(|(_, text)| {
        let document = opentide_schema::node::load_bytes(text.as_bytes()).ok()?;
        let data = CJson::from_node(document.root_node()?);
        (super::uuid_of(&data).as_deref() == Some(uuid))
            .then(|| data.get("configurations").cloned().unwrap_or(CJson::Null))
    });
    Ok(blocks.collect())
}

/// How another workspace keeps a retirement back.
enum Kept<'a> {
    /// What it deploys is not known: why.
    Unknown(&'a Other, String),
    /// It selects a tenant that is, or may be, of the backend; `holds` when
    /// it certainly has the rule.
    Tenant {
        other: &'a Other,
        across: Across,
        holds: bool,
    },
    /// Its deployment state binds the id on such a tenant; `unread` when the
    /// state does not read, so may.
    Bound {
        other: &'a Other,
        across: Across,
        unread: bool,
    },
}

impl Kept<'_> {
    fn certain(&self) -> bool {
        match self {
            Self::Unknown(..) => false,
            Self::Tenant { across, holds, .. } => *holds && across.peer.certain,
            Self::Bound { across, unread, .. } => !*unread && across.peer.certain,
        }
    }
}

/// Why *retirement* is not sent: the warning; `None` when no other workspace
/// of *others* keeps it back. One that certainly does is named first.
fn held_elsewhere(
    search: &Search<'_>,
    others: &[Other],
    retirement: &Retirement,
) -> Option<String> {
    let Request::Delete {
        rule_id, binding, ..
    } = &retirement.request
    else {
        return None;
    };
    let mut kept: Vec<Kept<'_>> = others
        .iter()
        .filter_map(|other| keeps(search, other, retirement, rule_id, binding))
        .collect();
    kept.sort_by_key(|kept| !kept.certain());
    Some(warning(retirement, binding, kept.first()?))
}

/// Whether *other* keeps back *retirement*, the delete of *rule_id* by
/// *binding*.
fn keeps<'a>(
    search: &Search<'_>,
    other: &'a Other,
    retirement: &Retirement,
    rule_id: &str,
    binding: &Binding,
) -> Option<Kept<'a>> {
    let held = match &other.held {
        Ok(held) => held,
        Err(why) => return Some(Kept::Unknown(other, (*why).to_owned())),
    };
    let (platform, uuid) = (retirement.platform.as_str(), retirement.uuid.as_str());
    let peers = held.peers(
        &search.owned.config,
        platform,
        &retirement.tenant,
        search.env,
    );
    // A binding only this change's record holds is its own copy's, unless the
    // id is one both can come to: a rule adopted by its marker has the id the
    // other workspace binds, whether or not it still holds the rule's file,
    // and a HarfangLab Sigma rule's address is its uuid.
    let record = matches!(binding, Binding::Record { .. });
    let address = platform == opentide_compile::harfanglab::PLATFORM && rule_id == uuid;
    if record {
        if let Some((across, unread)) = bound(search, other, (platform, uuid), rule_id, &peers) {
            return Some(Kept::Bound {
                other,
                across,
                unread,
            });
        }
        if !address {
            return None;
        }
    }
    let files = held.rules.get(uuid);
    let mut blocks = files.cloned().unwrap_or_default();
    // A change that moved the file here and dropped it again leaves it where
    // production deploys from.
    if record && blocks.is_empty() && !peers.is_empty() {
        match at_production(search.env, other, held, uuid) {
            Ok(there) => blocks = there,
            Err(why) => {
                return Some(Kept::Unknown(
                    other,
                    format!("may deploy the rule, and what it deploys is not known: {why}"),
                ));
            }
        }
    }
    let holds = !blocks.is_empty();
    if !holds {
        if !held.unread {
            return None;
        }
        blocks = vec![CJson::Null];
    }
    let across = held.selecting(&peers, platform, &blocks)?;
    Some(Kept::Tenant {
        other,
        across,
        holds,
    })
}

/// The first of *peers* on which the deployment state of *other* binds *id*
/// to the rule *uuid*, and whether that is because it does not read.
fn bound(
    search: &Search<'_>,
    other: &Other,
    (platform, uuid): (&str, &str),
    id: &str,
    peers: &[Across],
) -> Option<(Across, bool)> {
    let fs = search.workspace.fs().as_ref();
    match deploy_state::Shard::load(fs, &other.found.folder, uuid) {
        Ok(shard) => (peers.iter())
            .find(|across| shard.get(platform, &across.peer.tenant) == Some(id))
            .map(|across| (across.clone(), false)),
        Err(_) => peers.first().map(|across| (across.clone(), true)),
    }
}

/// What a warning adds when the setups do not tell two backends apart.
fn untold(across: &Across) -> String {
    if across.peer.certain {
        return String::new();
    }
    let mut untold = ": this run cannot tell the two backends apart by their setup".to_owned();
    if !across.unset.is_empty() {
        let unset: Vec<String> = across.unset.iter().map(|name| format!("${name}")).collect();
        untold.push_str(&format!(" (not set in this run: {})", unset.join(", ")));
    }
    untold
}

/// The warning of *retirement*, by *binding*, that *kept* keeps back.
fn warning(retirement: &Retirement, binding: &Binding, kept: &Kept<'_>) -> String {
    let Retirement {
        platform,
        tenant,
        uuid,
        name,
        ..
    } = retirement;
    // A rule known only from deployment state has no name.
    let label = if name == uuid {
        uuid.clone()
    } else {
        format!("{name} ({uuid})")
    };
    let start = format!(
        "rule {label} {} and is not retired from {platform} tenant {tenant:?}:",
        lost(retirement.deselected)
    );
    let (other, across, holds) = match kept {
        Kept::Unknown(other, why) => return format!("{start} {} {why}", other.name),
        Kept::Bound {
            other,
            across,
            unread,
        } => {
            let backend = if across.peer.certain {
                "the same backend"
            } else {
                "what may be the same backend"
            };
            let (binds, fix) = if *unread {
                ("does not read, so may bind", ". Fix the file")
            } else {
                ("binds", "")
            };
            return format!(
                "{start} the deployment state of {} {binds} its id on {backend} (its tenant \
                 {:?}){}{fix}",
                other.name,
                across.peer.tenant,
                untold(across)
            );
        }
        Kept::Tenant {
            other,
            across,
            holds,
        } => (&other.name, across, *holds),
    };
    let holding = if holds {
        "holds the rule"
    } else {
        "has a file that could not be read, so may hold the rule,"
    };
    let reaching = if across.peer.certain {
        "deploys to"
    } else {
        "may deploy to"
    };
    let mut warning = format!(
        "{start} {other} {holding} and {reaching} the same backend (its tenant {:?}){}",
        across.peer.tenant,
        untold(across)
    );
    if !holds {
        warning.push_str(". Fix the file (opentide validate there shows where)");
    } else if across.peer.certain && *binding == Binding::Shard {
        warning.push_str(&format!(
            ". Once it has deployed the rule there, remove the {tenant:?} entry of {platform} from \
             .opentide/states/deployment/{uuid}.json of this workspace to end this warning"
        ));
    } else if across.peer.certain && *binding == Binding::None {
        warning
            .push_str(". If it does not deploy the rule there, remove it from the tenant by hand");
    }
    warning
}
