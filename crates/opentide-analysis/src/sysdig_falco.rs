//! What the Falco engine says of the entries of `platforms/sysdig-falco.toml`
//! (sysdig-1.1 1.13, #3493): a macro's condition checked offline, and an
//! append's base. The file's shape, tenants, names, duplicates and cycles are
//! `opentide_schema::configuration::falco::read`'s findings; these need the
//! engine and the tenants' snapshots, so they come from here, and the caller
//! (`opentide validate`, the editor) places each at its entry.

use opentide_core::sysdig::{Definition, DefinitionKind, FalcoWorkspace, Tenants};
use opentide_core::{Diagnostic, Position, Range, Severity, codes};
use opentide_falco::{Catalog, Context};

/// One finding about an entry.
#[derive(Debug, Clone)]
pub struct EntryFinding {
    /// The entry, as an index into [`FalcoWorkspace::definitions`].
    pub entry: usize,
    /// The key of the entry the finding is at: `condition` (the diagnostic's
    /// range is then within the condition's text) or `name`.
    pub field: &'static str,
    /// The finding.
    pub diagnostic: Diagnostic,
}

fn here() -> Range {
    Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 0,
        },
    }
}

/// The findings of every macro's condition, and of every append that has no
/// base, over the entries of `workspace`, against `snapshots`.
pub fn falco_entry_diagnostics(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
) -> Vec<EntryFinding> {
    let mut out = Vec::new();
    for (entry, definition) in workspace.definitions.iter().enumerate() {
        if definition.kind == DefinitionKind::Macro {
            let ctx = Context {
                sysdig: true,
                macro_condition: true,
                append: Some(definition.append),
                tenants: snapshots
                    .map(|all| {
                        all.iter()
                            .filter(|(tenant, _)| definition.deploys_to(tenant))
                            .map(|(tenant, names)| (tenant.clone(), std::sync::Arc::clone(names)))
                            .collect()
                    })
                    .unwrap_or_default(),
                definitions: Some(std::sync::Arc::clone(&workspace.definitions)),
                block_tenants: Some(definition.tenants.clone()),
                configured_tenants: workspace.tenants.clone(),
                ..Context::default()
            };
            for diagnostic in opentide_falco::analyze_with(&definition.condition, &ctx).diagnostics
            {
                out.push(EntryFinding {
                    entry,
                    field: "condition",
                    diagnostic,
                });
            }
        }
        if definition.append {
            out.extend(base_missing(workspace, snapshots, entry, definition));
        }
    }
    out
}

/// `sysdig_falco_base_missing` for `definition`, an append, on each of its
/// tenants where no base is: not in the file, not in the tenant's snapshot,
/// and (without a snapshot) not among the bundled Falco defaults. An error
/// with a snapshot, a warning without one.
fn base_missing(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
    entry: usize,
    definition: &Definition,
) -> Option<EntryFinding> {
    let catalog = Catalog::cached();
    let mut errors: Vec<&str> = Vec::new();
    let mut warnings: Vec<&str> = Vec::new();
    for tenant in &definition.tenants {
        let in_file = workspace.definitions.iter().any(|d| {
            !d.append
                && d.kind == definition.kind
                && d.name == definition.name
                && d.deploys_to(tenant)
        });
        if in_file {
            continue;
        }
        match snapshots.and_then(|all| all.get(tenant)) {
            Some(names) => {
                let held = match definition.kind {
                    DefinitionKind::Macro => names.macros.contains_key(&definition.name),
                    DefinitionKind::List => names.lists.contains_key(&definition.name),
                };
                if !held {
                    errors.push(tenant);
                }
            }
            None => {
                let held = match definition.kind {
                    DefinitionKind::Macro => catalog.macros.contains_key(&definition.name),
                    DefinitionKind::List => catalog.lists.contains_key(&definition.name),
                };
                if !held {
                    warnings.push(tenant);
                }
            }
        }
    }
    let (severity, tenants) = if errors.is_empty() {
        (Severity::Warning, warnings)
    } else {
        (Severity::Error, errors)
    };
    if tenants.is_empty() {
        return None;
    }
    let message = format!(
        "`{}` is appended to for {}, where it has no base: not in this file, nor in the tenant's snapshot or the Falco defaults, so Sysdig refuses the append",
        definition.name,
        opentide_falco::tenants_shown(&tenants)
    );
    let diagnostic = match severity {
        Severity::Error => Diagnostic::error(codes::SYSDIG_FALCO_BASE_MISSING, message, here()),
        _ => Diagnostic::warning(codes::SYSDIG_FALCO_BASE_MISSING, message, here()),
    };
    Some(EntryFinding {
        entry,
        field: "name",
        diagnostic,
    })
}
