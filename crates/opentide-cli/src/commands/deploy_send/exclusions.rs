//! The record of applied exclusions a sending run keeps (exclusions 1.0, "The
//! record"): after a rule's write on a tenant succeeded or found it
//! unchanged, what was compiled into it there; after a delete or a
//! retirement, nothing. A run that cannot persist state records nothing.
//!
//! Verus: out of scope (rule 4): a command's writes of the record files and its log events.

use opentide_compile::strategy::StatusStrategy;
use opentide_schema::platforms::PlatformId;
use opentide_workspace::OsFs;
use opentide_workspace::state::exclusions::{self, Applied, Source};

use super::{RuleResult, Sender};
use crate::commands::deploy_state::StateError;

/// The warning of a record that did not read: it is replaced.
const UNREADABLE: &str = opentide_core::codes::EXCLUSION_STATE_UNREADABLE;

impl Sender<'_, '_> {
    /// Records what the deploy of *rule* to *tenant* compiled into it: none
    /// for a deletion. A platform that compiles no exclusion has no record.
    pub(super) fn record_applied(
        &mut self,
        result: &mut RuleResult,
        (platform, tenant): (&str, &str),
        rule: &opentide_compile::Rule,
    ) {
        let Some(id) =
            PlatformId::parse(platform).filter(|id| opentide_compile::exclusions::compiles(*id))
        else {
            return;
        };
        let deletion = matches!(
            self.strategy_of(rule, platform),
            Ok(StatusStrategy::Deletion)
        );
        let applied = if deletion {
            Vec::new()
        } else {
            // A list that does not read compiled nothing: the rule was not sent.
            let Ok(compiled) =
                opentide_compile::exclusions::compiled_block(self.compile, rule, id, tenant)
            else {
                return;
            };
            compiled
                .into_iter()
                .map(|entry| Applied {
                    digest: format!(
                        "sha256:{}",
                        opentide_core::text::sha256_hex(entry.content.as_bytes())
                    ),
                    expires: entry.expires,
                    name: entry.name,
                    source: if entry.workspace {
                        Source::Workspace
                    } else {
                        Source::Rule
                    },
                })
                .collect()
        };
        self.write_record(result, (platform, tenant), applied);
    }

    /// Writes *applied* as what *tenant* of *platform* holds of the rule of
    /// *result*.
    pub(super) fn write_record(
        &mut self,
        result: &mut RuleResult,
        (platform, tenant): (&str, &str),
        applied: Vec<Applied>,
    ) {
        if !self.with_planning(|planning| planning.persists()) {
            return;
        }
        let root = self.workspace.root();
        let uuid = result.id.clone();
        // An ignored folder only warns, once a run, and only when there is
        // something to keep.
        if !applied.is_empty()
            && let Some(rule) =
                opentide_compile::git::exclusions_ignore(root, &self.cx.env.os_lookup())
            && self.warn_once("exclusions_ignored".to_owned())
        {
            self.warned = true;
            tracing::warn!(
                detail = format!(
                    "git ignores .opentide/states/exclusions/ ({}): commit the records, or the \
                     next run does not know what this one applied",
                    rule.describe()
                )
                .as_str(),
                code = "deployment_state_ignored",
                "deployment_state_ignored"
            );
        }
        match exclusions::write(&OsFs, root, &uuid, platform, tenant, applied) {
            Ok(None) => {}
            Ok(Some(why)) => {
                self.warned = true;
                tracing::warn!(
                    detail = format!(
                        "{} did not read and was replaced: {why}",
                        exclusions::path(root, &uuid).display()
                    )
                    .as_str(),
                    code = UNREADABLE,
                    uuid = uuid.as_str(),
                    "{UNREADABLE}"
                );
            }
            Err(error) => {
                let error = StateError {
                    code: "deployment_state_write_failed",
                    message: format!(
                        "{platform} took the rule {uuid} on tenant {:?}, but the applied \
                         exclusions could not be recorded ({error})",
                        tenant.trim()
                    ),
                };
                self.report_failure(&error, &uuid, platform, tenant);
                result.fail(&error.message);
            }
        }
    }
}
