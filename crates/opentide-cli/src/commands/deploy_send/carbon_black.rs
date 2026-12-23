//! Verus: out of scope (rule 4): resolves tenants' setup through the connectors' credential lookup and reads the workspace index; the comparison is `carbon_black::Organization::same`, held by tests.
//! Carbon Black Cloud's tenants of one organization
//! (platform-carbon-black-cloud 1.10, "Tenants of one organization"): two
//! configured tenants with equal console `url` and `org_key` reach one
//! organization, whatever their watchlists. Deploy refuses a rule whose block
//! resolves to one watchlist on two of them
//! (`carbon_black_tenant_watchlist_shared`), and retire reads the `RELEASE`
//! guard across them.

use std::collections::HashMap;

use opentide_compile::config::Tenant as TenantTable;
use opentide_connectors::credentials::Mode;
use opentide_connectors::{Environment, HttpSettings, Tenant};
use opentide_schema::objects::platform::carbon_black::{
    self as model, Organization, SharedWatchlist,
};
use opentide_workspace::Workspace;

/// The platform's id.
const PLATFORM: &str = opentide_connectors::carbon_black::PLATFORM;

/// The organization *table* reaches, its `url` and `org_key` resolved in
/// *environment*; `None` when either does not resolve (a variable this run
/// does not set).
pub(crate) fn resolved(table: &TenantTable, environment: &Environment) -> Option<Organization> {
    let setup = table.setup.as_object().cloned().unwrap_or_default();
    let opened = Tenant::from_setup(
        PLATFORM,
        &table.name,
        &setup,
        environment,
        Mode::Counting,
        &HttpSettings::default(),
    )
    .ok()?;
    Some(Organization {
        url: opened.secret("url").ok()?.expose().to_owned(),
        org_key: opened.secret("org_key").ok()?.expose().to_owned(),
    })
}

/// The first two tenants of one organization on which *uuid*'s block
/// resolves to one watchlist, when *tenant* is one of them
/// (`carbon_black_tenant_watchlist_shared`), as `validate` reads them
/// ([`model::ReportTarget::shared_watchlists`]). A tenant is compared by its
/// organization as *tables* resolve in *environment*, else as written (the
/// text `validate` compares): a deploy that cannot resolve another tenant's
/// variables still refuses what `validate` refuses.
pub(super) fn shared(
    workspace: &Workspace,
    tables: &[TenantTable],
    environment: &Environment,
    uuid: &str,
    tenant: &str,
) -> Option<SharedWatchlist> {
    let index = workspace.index();
    let target = model::report_target(index.get("rule", uuid)?.root()?)?;
    let configuration = workspace.configuration();
    let platforms = configuration.resolved.get("platforms");
    let tenants = model::configured_tenants(platforms);
    let modifiers = model::configured_modifiers(platforms, &tenants);
    let mut organizations: HashMap<String, Organization> = model::organizations(platforms);
    for table in tables {
        if let Some(organization) = resolved(table, environment) {
            organizations.insert(table.name.clone(), organization);
        }
    }
    target
        .shared_watchlists(&tenants, &modifiers, |a, b| {
            match (organizations.get(a), organizations.get(b)) {
                (Some(a), Some(b)) => a.same(b),
                _ => false,
            }
        })
        .into_iter()
        .find(|shared| shared.names(tenant))
}
