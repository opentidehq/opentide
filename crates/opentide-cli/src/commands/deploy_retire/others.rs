//! The other workspaces of the repository (#5410): a rule one of them holds
//! and deploys to the backend of a tenant is not retired there, whether the
//! rule moved to it in an earlier commit or it keeps a copy. A workspace that
//! provably deploys to other backends only keeps nothing. Where the run
//! cannot tell, the rule stays and the run warns.
//!
//! Verus: out of scope (rule 4): opens the workspaces of the checkout and
//! reads their files.

use std::collections::HashMap;

use opentide_compile::Json as CJson;
use opentide_compile::backend::{Across, peers_of};
use opentide_compile::config::Config;
use opentide_compile::git::{CommittedWorkspace, committed_workspaces};
use opentide_compile::plan;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::{Options, RootOptions, Workspace};

use super::{Binding, Found, Request, Retirement, Search, deploy_state, lost, selected, strays};

/// Another workspace of the repository.
struct Other {
    /// As a warning names it.
    name: String,
    found: CommittedWorkspace,
    /// What it holds; else why its tenants are not known.
    held: Result<Held, &'static str>,
}

/// What a workspace whose configuration reads holds.
struct Held {
    config: Config,
    /// Each rule its files hold, with their `configurations`; null for a file
    /// that deploy does not read there, which may select any tenant.
    rules: HashMap<String, Vec<CJson>>,
    /// Whether it has a file that does not read, so may hold any rule.
    unread: bool,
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
    let others = match others(search) {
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

/// The workspaces of the repository other than the run's own.
fn others(search: &Search<'_>) -> Result<Vec<Other>, String> {
    let fs = search.workspace.fs();
    let root = search.workspace.root();
    let env = |name: &str| search.env.get(name).map(str::to_owned);
    let all = committed_workspaces(root, &env).map_err(|error| error.message())?;
    let own = fs.resolve(root);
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
                open(search, &found).ok_or(NOT_RESOLVED)
            },
            found,
        })
        .collect())
}

/// What *other* holds, opened as a run in its folder would; `None` when its
/// configuration does not load. Nothing of this run's workspace variables
/// applies to it.
fn open(search: &Search<'_>, other: &CommittedWorkspace) -> Option<Held> {
    let options = Options {
        roots: RootOptions {
            repo: Some(other.folder.clone()),
            cwd: search.cwd.to_path_buf(),
            ceilings: search.workspace.options().roots.ceilings.clone(),
            ..RootOptions::default()
        },
    };
    let workspace = Workspace::open(search.workspace.fs().clone(), options).ok()?;
    let config = Config::from_resolved(&workspace.configuration().resolved).ok()?;
    let index = workspace.index();
    let strays = strays::strays(&workspace, search.env);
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
    })
}

/// How another workspace keeps a retirement back.
enum Kept<'a> {
    /// Its tenants are not known.
    Unknown(&'a Other, &'static str),
    /// It selects a tenant that is, or may be, of the backend; `holds` when
    /// it certainly has the rule.
    Tenant {
        other: &'a Other,
        across: Across,
        holds: bool,
    },
}

impl Kept<'_> {
    fn certain(&self) -> bool {
        matches!(self, Self::Tenant { across, holds: true, .. } if across.peer.certain)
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
        Err(why) => return Some(Kept::Unknown(other, why)),
    };
    let (platform, uuid) = (retirement.platform.as_str(), retirement.uuid.as_str());
    // A binding only this change's record holds is its own copy's, which no
    // other workspace's rule is, unless the id is one both can come to: a
    // HarfangLab Sigma rule's address is its uuid, and a rule adopted by its
    // marker has the id the other workspace binds.
    let address = platform == opentide_compile::harfanglab::PLATFORM && rule_id == uuid;
    if matches!(binding, Binding::Record { .. })
        && !address
        && !binds(search, other, (platform, uuid), rule_id)
    {
        return None;
    }
    let files = held.rules.get(uuid);
    let blocks = match files {
        Some(blocks) => blocks.as_slice(),
        None if held.unread => &[CJson::Null],
        None => return None,
    };
    let tables = plan::tenants(&held.config, &PlatformKey::new(platform));
    let selects = |across: &Across| {
        let name = across.peer.tenant.as_str();
        let manual = (tables.iter()).any(|table| table.name == name && table.manual);
        (blocks.iter()).any(|blocks| selected(blocks, platform, name, manual))
    };
    let env = |name: &str| search.env.get(name).map(str::to_owned);
    let across = peers_of(
        &search.owned.config,
        platform,
        &retirement.tenant,
        &held.config,
        &env,
    )
    .into_iter()
    .find(selects)?;
    Some(Kept::Tenant {
        other,
        across,
        holds: files.is_some(),
    })
}

/// Whether the deployment state of *other* binds *id* to the rule *uuid* on
/// a tenant of *platform*; also when it does not read.
fn binds(search: &Search<'_>, other: &Other, (platform, uuid): (&str, &str), id: &str) -> bool {
    let fs = search.workspace.fs().as_ref();
    match deploy_state::Shard::load(fs, &other.found.folder, uuid) {
        Ok(shard) => (shard.platforms.get(platform))
            .is_some_and(|tenants| tenants.values().any(|bound| bound == id)),
        Err(_) => true,
    }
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
        "{start} {other} {holding} and {reaching} the same backend (its tenant {:?})",
        across.peer.tenant
    );
    if !across.peer.certain {
        warning.push_str(": this run cannot tell the two backends apart by their setup");
        if !across.unset.is_empty() {
            let unset: Vec<String> = across.unset.iter().map(|name| format!("${name}")).collect();
            warning.push_str(&format!(" (not set in this run: {})", unset.join(", ")));
        }
    }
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
