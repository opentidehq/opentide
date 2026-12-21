//! Verus: out of scope (rule 3): three arms on the number of ids found, each held by a unit test
//!
//! Find before create (#4228, contract items 1 and 3): what a deployer does
//! with a request that names no recorded id on a platform that adopts by
//! marker ([`DeployRequest::adopt`]), written once for every platform.
//!
//! A platform's connector implements only the lookup: "the ids of the rules on
//! this tenant that carry the rule's opentide marker" (its listing call,
//! cached for the run where it can be). [`deploy`] does the rest:
//!
//! - the lookup failed: the rule fails with the lookup's error, and nothing is
//!   written (never a create on a failed lookup);
//! - several rules carry the marker: the rule fails
//!   `<platform>_rule_duplicated` naming their ids, and nothing is written;
//! - one carries it: it is adopted. The request's operation is applied to it
//!   (a create updates it, a disable disables it, a delete deletes it), its id
//!   is recorded as a create's ([`IdChange::Record`]), and
//!   `<platform>_rule_adopted` is raised with the id (`rule_id`);
//! - none carries it: a create goes ahead; a disable or a delete fails the rule
//!   with `external_id_missing`, which `opentide deploy` reports as the warning
//!   it raises today for a rule with no id ([`MISSING`]).
//!
//! A request that does not adopt is applied as it is.

use std::future::Future;

use super::outcome::IdChange;
use crate::connector::Operation;
use crate::connector::{DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest};

/// The code of a disable or a delete that found no rule carrying the marker:
/// the warning `opentide deploy` raises for a rule with no id
/// (`external_id_missing`), as planning raised it before platforms adopted.
pub const MISSING: &str = "external_id_missing";

/// A platform's codes for what adoption raises, as `<platform>_rule_adopted`
/// and `<platform>_rule_duplicated`: each connector declares its own as
/// constants (`DeployFailure` codes are static).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Codes {
    /// The product, as a message names it (`SentinelOne`).
    pub product: &'static str,
    /// The event of a rule adopted (`sentinel_one_rule_adopted`).
    pub adopted: &'static str,
    /// The failure of a marker several rules carry
    /// (`sentinel_one_rule_duplicated`).
    pub duplicated: &'static str,
}

/// What the lookup by marker decided ([`resolve`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// No rule carries the marker: the create goes ahead.
    Create,
    /// One rule carries it, under this id: the request's operation applies to
    /// it.
    Existing(String),
}

/// What the lookup by marker found, for *request*: a [`Target`] to apply the
/// request to, or the rule's failure.
///
/// *found* is the lookup's answer: the ids of the rules on the tenant that
/// carry the rule's marker, in the order the tenant listed them. An id listed
/// twice (a listing that pages over a moving set) counts once; a blank one is
/// not an id.
///
/// # Errors
///
/// The lookup's own error, as it is; `codes.duplicated` when several rules
/// carry the marker (its `ids` field lists them, comma-separated); [`MISSING`]
/// for a disable or a delete that found none. Each is the rule's
/// ([`DeployScope::Rule`]) unless the lookup's error says otherwise.
pub fn resolve(
    codes: &Codes,
    request: &DeployRequest,
    found: Result<Vec<String>, DeployError>,
) -> Result<Target, DeployError> {
    let mut ids: Vec<String> = Vec::new();
    for id in found? {
        let id = id.trim();
        if !id.is_empty() && !ids.iter().any(|seen| seen == id) {
            ids.push(id.to_owned());
        }
    }
    let uuid = request.rule_id.as_str();
    match ids.as_slice() {
        [] if request.operation == Operation::Create => Ok(Target::Create),
        [] => Err(DeployError::rule(DeployFailure::new(
            MISSING,
            format!(
                "rule {uuid} has no {} id recorded for this tenant, and no rule there carries its \
                 opentide marker, so there is nothing to {}. If a remote copy exists without \
                 the marker, it must be removed by hand.",
                codes.product,
                if request.operation == Operation::Delete {
                    "delete"
                } else {
                    "disable"
                }
            ),
        ))),
        [one] => Ok(Target::Existing(one.clone())),
        several => Err(DeployError::rule(
            DeployFailure::new(
                codes.duplicated,
                format!(
                    "{} {} rules on this tenant carry the opentide marker of rule {uuid}: {}. \
                     Nothing was written. Delete all but one of them, or all of them, and \
                     deploy again.",
                    several.len(),
                    codes.product,
                    several.join(", ")
                ),
            )
            .with_field("ids", several.join(",")),
        )),
    }
}

/// *done*, the outcome of a request applied to the rule adopted under *id*,
/// as an adoption reports it: the id recorded as a create's (unless the rule
/// was deleted, which forgets it), and `codes.adopted` first among its events
/// with the id as `rule_id`.
#[must_use]
pub fn adopted(codes: &Codes, id: &str, mut done: DeployOutcome) -> DeployOutcome {
    if done.operation != Operation::Delete {
        // Nothing is stored for the rule: a connector's `Keep` (the id it was
        // given still names the rule) is the id to record.
        if matches!(done.id_change, None | Some(IdChange::Keep)) {
            if done.id_change.is_some() {
                done.id_change = Some(IdChange::Record(id.to_owned()));
            }
            if done
                .remote_id
                .as_deref()
                .is_none_or(|kept| kept.trim().is_empty())
            {
                done.remote_id = Some(id.to_owned());
            }
        }
    }
    done.events
        .insert(0, DeployEvent::new(codes.adopted).with_field("rule_id", id));
    done
}

/// *request* applied as an adoption says (see the module): `find` is the
/// platform's lookup by marker, `apply` sends the request to the [`Target`]
/// it decided (a create, or the rule adopted under its id) and is called at
/// most once. A request that does not adopt is sent to its own `rule_id`
/// ([`Target::Existing`] for anything but a create) without a lookup.
///
/// # Errors
///
/// What [`resolve`] fails with, and `apply`'s own error. A failure of `apply`
/// on an adopted rule keeps the adoption event on its partial outcome, so
/// the log says which rule it was.
pub async fn deploy<Find, Apply, Applied>(
    codes: &Codes,
    request: &DeployRequest,
    find: Find,
    apply: Apply,
) -> Result<DeployOutcome, DeployError>
where
    Find: Future<Output = Result<Vec<String>, DeployError>>,
    Apply: FnOnce(Target) -> Applied,
    Applied: Future<Output = Result<DeployOutcome, DeployError>>,
{
    if !request.adopt {
        let target = if request.operation == Operation::Create {
            Target::Create
        } else {
            Target::Existing(request.rule_id.clone())
        };
        return apply(target).await;
    }
    match resolve(codes, request, find.await)? {
        Target::Create => apply(Target::Create).await,
        Target::Existing(id) => match apply(Target::Existing(id.clone())).await {
            Ok(done) => Ok(adopted(codes, &id, done)),
            Err(mut error) => {
                let partial = error
                    .partial
                    .take()
                    .map_or_else(|| DeployOutcome::new(None, request.operation), |p| *p);
                let mut partial = adopted(codes, &id, partial);
                // The rule found is the rule's, whatever failed after the
                // lookup: its id is recorded, and the next run updates it by
                // id rather than looking it up again.
                if partial.remote_id.is_none() && request.operation != Operation::Delete {
                    partial.remote_id = Some(id);
                }
                Err(error.with_partial(partial))
            }
        },
    }
}

#[cfg(test)]
#[path = "adopt_tests.rs"]
mod tests;
