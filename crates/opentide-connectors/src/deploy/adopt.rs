//! Verus: out of scope (rule 3): arms on what a lookup by marker answered, each held by a unit test
//!
//! Find before create (#4228; deployment-state, "Deploy decisions" rows 3b,
//! 4 and 7, and "Adoption"): what a deployer does with a request on a
//! platform that adopts by marker, written once for every platform.
//!
//! A platform's connector implements two things: the lookup ("the ids of the
//! rules on this tenant that carry the rule's opentide marker", as a
//! [`Listing`] that says whether it read the whole tenant), and `apply`, which
//! sends the request to a [`Target`] and answers [`Sent::Gone`] when a rule it
//! was sent to by id is not on the tenant (rather than creating it again
//! itself). [`deploy`] does the rest:
//!
//! - a request with no recorded id ([`DeployRequest::adopt`]) is looked up.
//!   None found: a create goes ahead; a disable or a delete fails the rule
//!   with `external_id_missing`, the warning `opentide deploy` raises for a
//!   rule with no id ([`MISSING`]). One found: it is adopted (below). Several:
//!   the rule fails `<platform>_rule_duplicated` naming their ids, and
//!   nothing is written. The lookup failed (an error of the rule's, a
//!   listing stopped at its page cap, or fewer rules read than the tenant
//!   reported): the rule fails `<platform>_rule_lookup_failed`, and nothing
//!   is written: a failed lookup never falls through to a create;
//! - a request sent to its recorded id that the tenant answers not found
//!   (row 3b) is looked up the same way, the lookup told that id. A listing
//!   that still holds it, marked or not, contradicts the answer (a scope, a
//!   permission, a delay on the vendor's side): the rule fails
//!   `<platform>_rule_lookup_failed`, nothing is written and the id is kept
//!   (#4507). Otherwise the rule is gone: none found, an
//!   update creates the rule again, a disable fails [`MISSING`] (the stale id
//!   forgotten) and a delete reports the connector's own answer for a rule
//!   gone; one found is adopted. When state cannot record a new id
//!   ([`DeployRequest::recreate_refusal`]), the rule fails with that refusal
//!   instead, and a delete reports the rule gone. A request that names no
//!   marker ([`DeployRequest::uuid`]: an SDK caller's) is not looked up and
//!   is decided as one none carries: a gone rule is never a success with
//!   nothing done. Its disable is an `Err`, [`MISSING`], whose message says
//!   no lookup was made, with the stale id forgotten through the partial;
//! - an adopted rule has the request's operation applied to it (a create or
//!   an update updates it, a disable disables it, a delete deletes it), its
//!   id is recorded as a create's ([`IdChange::Record`]), and
//!   `<platform>_rule_adopted` is raised first among its events with the id
//!   (`rule_id`).
//!
//! A rule whose id is bound to another rule ([`DeployRequest::bound_elsewhere`])
//! is never a candidate, whatever marker it carries.

use std::future::Future;

use super::outcome::IdChange;
use crate::connector::Operation;
use crate::connector::{
    DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, DeployScope,
    DeployWarning, RULE_GONE,
};

/// The code of a disable or a delete that found no rule carrying the marker:
/// the warning `opentide deploy` raises for a rule with no id
/// (`external_id_missing`), as planning raised it before platforms adopted.
pub const MISSING: &str = "external_id_missing";

/// A platform's codes for what adoption raises, as `<platform>_rule_adopted`,
/// `<platform>_rule_duplicated` and `<platform>_rule_lookup_failed`: each
/// connector declares its own as constants (`DeployFailure` codes are
/// static).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Codes {
    /// The product, as a message names it (`SentinelOne`).
    pub product: &'static str,
    /// The event of a rule adopted (`sentinel_one_rule_adopted`).
    pub adopted: &'static str,
    /// The failure of a marker several rules carry
    /// (`sentinel_one_rule_duplicated`).
    pub duplicated: &'static str,
    /// The failure of a lookup that could not say which rules carry the
    /// marker (`sentinel_one_rule_lookup_failed`).
    pub lookup_failed: &'static str,
}

/// What a platform's lookup by marker read of the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Listing {
    /// The whole listing was read, to the API's own end marker: the ids of
    /// the rules that carry the marker, in the order the tenant listed them
    /// (empty when none does).
    Complete(Vec<String>),
    /// The whole listing was read and still holds the recorded id the lookup
    /// was told the tenant answered not found, whatever marker it carries:
    /// the rule is not known to be gone.
    StillListed,
    /// The listing reached the platform's page cap with more to read, after
    /// `read` rules: it says nothing of the rules it did not read.
    Capped {
        /// The rules read before the cap.
        read: usize,
    },
    /// The listing ended with fewer rules read than the tenant reported.
    Short {
        /// The rules read.
        read: usize,
        /// The rules the tenant reported.
        total: usize,
    },
}

/// Where [`deploy`] sends a request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// No rule carries the marker (or the recorded one is gone): create it.
    Create,
    /// The rule under this id: the request's operation applies to it.
    Existing(String),
}

/// What `apply` answered for a [`Target`].
#[derive(Clone, Debug, PartialEq)]
pub enum Sent {
    /// The tenant took the request.
    Done(DeployOutcome),
    /// The rule the request was sent to by id is not on the tenant (the
    /// vendor answered not found), and nothing was written: the outcome the
    /// connector reports for a rule gone (its warning, a delete's forgotten
    /// id), which [`deploy`] reports when no other rule carries the marker
    /// and the request does not create it again. Never the answer to
    /// [`Target::Create`].
    Gone(DeployOutcome),
}

/// What the lookup by marker found for *request*: a [`Target`] to apply the
/// request to, or the rule's failure.
///
/// *found* is the lookup's answer ([`Listing`]). An id listed twice (a
/// listing that pages over a moving set) counts once; a blank one is not an
/// id; one in [`DeployRequest::bound_elsewhere`] is not a candidate.
///
/// # Errors
///
/// `codes.lookup_failed` when the lookup failed for the rule, or read only
/// part of the tenant; a tenant's failure and an interrupt as they are;
/// `codes.duplicated` when several rules carry the marker (its `ids` field
/// lists them, comma-separated); [`MISSING`] for a disable or a delete that
/// found none.
pub fn resolve(
    codes: &Codes,
    request: &DeployRequest,
    found: Result<Listing, DeployError>,
) -> Result<Target, DeployError> {
    match candidate(codes, request, None, found)? {
        Some(id) => Ok(Target::Existing(id)),
        None if request.operation == Operation::Create => Ok(Target::Create),
        None => Err(missing(codes, request, None)),
    }
}

/// The rule's UUID, its marker: the request's own for a lookup, else the
/// one `opentide deploy` gave it ([`DeployRequest::uuid`]).
fn uuid(request: &DeployRequest) -> &str {
    if request.adopt {
        &request.rule_id
    } else {
        request.uuid.as_deref().unwrap_or(&request.rule_id)
    }
}

/// The one rule *found* that carries the marker, `None` when none does; the
/// ids bound to other rules are not candidates. *stale* is the recorded id
/// the tenant answered not found: a listing that holds it fails the lookup.
fn candidate(
    codes: &Codes,
    request: &DeployRequest,
    stale: Option<&str>,
    found: Result<Listing, DeployError>,
) -> Result<Option<String>, DeployError> {
    let uuid = uuid(request);
    if let Some(why) = &request.bound_unknown {
        return Err(DeployError::rule(lookup_failed(
            codes,
            format!(
                "the ids other rules bind on this tenant are not known ({why}), so a {} rule \
                 carrying the opentide marker of rule {uuid} could be another rule's. Nothing \
                 was written.",
                codes.product
            ),
        )));
    }
    let listed =
        match found {
            Ok(Listing::Complete(listed)) => listed,
            Ok(Listing::StillListed) => return Err(still_listed(codes, uuid, stale)),
            Ok(Listing::Capped { read }) => {
                return Err(DeployError::rule(lookup_failed(
                codes,
                format!(
                    "the {} listing stopped at its page cap after {read} rules, with more to \
                     read, so whether a rule there carries the opentide marker of rule {uuid} is \
                     not known. Nothing was written.",
                    codes.product
                ),
            )
            .with_field("read", read.to_string())));
            }
            Ok(Listing::Short { read, total }) => {
                return Err(DeployError::rule(lookup_failed(
                codes,
                format!(
                    "the {} listing ended after {read} of the {total} rules the tenant reported, \
                     so whether a rule there carries the opentide marker of rule {uuid} is not \
                     known. Nothing was written.",
                    codes.product
                ),
            )
            .with_field("read", read.to_string())
            .with_field("total", total.to_string())));
            }
            Err(error) if error.scope != DeployScope::Rule || error.is_interrupted() => {
                return Err(error);
            }
            Err(mut error) => {
                let failure = std::mem::replace(
                    &mut error.failure,
                    DeployFailure::new(codes.lookup_failed, String::new()),
                );
                error.failure.message = format!(
                    "the lookup of rule {uuid} by its opentide marker failed, so nothing was \
                 written: {}",
                    failure.message
                );
                error.failure.status = failure.status;
                error.failure.fields = failure.fields;
                return Err(error);
            }
        };
    if stale.is_some_and(|stale| listed.iter().any(|id| id.trim() == stale)) {
        return Err(still_listed(codes, uuid, stale));
    }
    let mut ids: Vec<String> = Vec::new();
    for id in &listed {
        let id = id.trim();
        let excluded = request.bound_elsewhere.iter().any(|bound| bound == id);
        if !id.is_empty() && !excluded && !ids.iter().any(|seen| seen == id) {
            ids.push(id.to_owned());
        }
    }
    match ids.as_slice() {
        [] => Ok(None),
        [_] => Ok(ids.pop()),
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

/// The failure of the rule *uuid* whose recorded rule *stale* the tenant
/// answered not found and lists all the same: were it read as gone, the rule
/// would be created or adopted a second time beside it.
fn still_listed(codes: &Codes, uuid: &str, stale: Option<&str>) -> DeployError {
    let id = stale.unwrap_or_default();
    let product = codes.product;
    DeployError::rule(
        lookup_failed(
            codes,
            format!(
                "the tenant answered not found for {product} rule {id}, the one recorded for rule \
                 {uuid}, but still lists it, so it is not known to be gone. Nothing more was \
                 written and the recorded id is kept: check that the tenant's credentials and \
                 scope can change that rule, then deploy again."
            ),
        )
        .with_field("rule_id", id),
    )
}

/// Whether [`deploy`] looks *request* up once the rule *id* answered
/// [`Sent::Gone`]: *id* is its recorded one, and it names its marker. The
/// lookup then says whether the rule is gone, so a connector does not take
/// *id* out of the run's listing before it.
#[must_use]
pub fn looks_up_gone(request: &DeployRequest, id: &str) -> bool {
    !request.adopt
        && request.uuid.is_some()
        && request.recreate_refusal.is_none()
        && !gone_is_done(request)
        && request.rule_id == id
}

/// Whether *request* is a delete that a gone recorded rule finishes, with no
/// lookup ([`DeployRequest::no_gone_lookup`]).
fn gone_is_done(request: &DeployRequest) -> bool {
    request.no_gone_lookup && request.operation == Operation::Delete
}

/// The failure `codes.lookup_failed`, saying *message*.
fn lookup_failed(codes: &Codes, message: String) -> DeployFailure {
    DeployFailure::new(codes.lookup_failed, message)
}

/// [`MISSING`] for *request*, a disable or a delete that found nothing:
/// with no id recorded, or with *stale*, the recorded id the tenant answered
/// gone (row 3b; only a disable: a delete of it is done). A request that
/// names no marker was not looked up, and the message says so rather than
/// that no rule carries it.
fn missing(codes: &Codes, request: &DeployRequest, stale: Option<&str>) -> DeployError {
    let verb = if request.operation == Operation::Delete {
        "delete"
    } else {
        "disable"
    };
    let recorded = match stale {
        Some(id) => format!(
            "its recorded {} rule {id} is gone from this tenant",
            codes.product
        ),
        None => format!("it has no {} id recorded for this tenant", codes.product),
    };
    let found = if request.adopt || request.uuid.is_some() {
        "no rule there carries its opentide marker"
    } else {
        "the request names no opentide marker to look one up by"
    };
    DeployError::rule(DeployFailure::new(
        MISSING,
        format!(
            "rule {}: {recorded}, and {found}, so there is nothing to {verb}. If a remote copy \
             exists without the marker, it must be removed by hand.",
            uuid(request),
        ),
    ))
}

/// *done*, the outcome of a request applied to the rule adopted under *id*,
/// as an adoption reports it: the id recorded as a create's (unless the rule
/// was deleted, which forgets it, or the connector recorded another), and
/// `codes.adopted` first among its events with the id as `rule_id`.
#[must_use]
pub fn adopted(codes: &Codes, id: &str, mut done: DeployOutcome) -> DeployOutcome {
    if done.operation != Operation::Delete && matches!(done.id_change, None | Some(IdChange::Keep))
    {
        // A connector's `Keep` (the id it was given still names the rule), or
        // no word at all, is the id to record: whatever state holds for the
        // rule (nothing, or a stale id) is replaced by it.
        done.id_change = Some(IdChange::Record(id.to_owned()));
        done.remote_id = Some(id.to_owned());
    }
    done.events
        .insert(0, DeployEvent::new(codes.adopted).with_field("rule_id", id));
    done
}

/// *done* after *gone*, the answer for the rule the request named: *gone*'s
/// warnings and events first, but for its [`RULE_GONE`], which says nothing
/// was deleted: *done* acted on another rule in its place.
fn after(gone: DeployOutcome, mut done: DeployOutcome) -> DeployOutcome {
    let mut warnings = gone.warnings;
    warnings.append(&mut done.warnings);
    done.warnings = warnings;
    let mut events = gone.events;
    events.retain(|event| event.name != RULE_GONE);
    events.append(&mut done.events);
    done.events = events;
    done
}

/// *request* applied as an adoption says (see the module): `find` is the
/// platform's lookup by marker, called at most once, and only when the
/// request has no recorded id or its recorded rule answered not found, whose
/// id it is then given: it answers [`Listing::StillListed`] when a listing
/// begun after that answer holds the id; `apply` sends the
/// request to a [`Target`], at most twice (the recorded id, then the rule the
/// lookup decided).
///
/// # Errors
///
/// What [`resolve`] fails with, and `apply`'s own error. A failure of `apply`
/// on an adopted rule keeps the adoption event on its partial outcome, so
/// the log says which rule it was. A rule listed as carrying the marker that
/// the tenant then answers not found fails `codes.lookup_failed`.
pub async fn deploy<Find, Found, Apply, Applied>(
    codes: &Codes,
    request: &DeployRequest,
    find: Find,
    mut apply: Apply,
) -> Result<DeployOutcome, DeployError>
where
    Find: FnOnce(Option<String>) -> Found,
    Found: Future<Output = Result<Listing, DeployError>>,
    Apply: FnMut(Target) -> Applied,
    Applied: Future<Output = Result<Sent, DeployError>>,
{
    if request.adopt {
        return match resolve(codes, request, find(None).await)? {
            Target::Create => created(apply(Target::Create).await?),
            Target::Existing(id) => adopt(codes, request, id, &mut apply).await,
        };
    }
    if request.operation == Operation::Create {
        return created(apply(Target::Create).await?);
    }
    let gone = match apply(Target::Existing(request.rule_id.clone())).await? {
        Sent::Done(done) => return Ok(done),
        Sent::Gone(gone) => gone,
    };
    // Row 3b (deployment-state 1.22): the recorded rule is gone, so the rule
    // has no binding. A delete that may not look an unbound rule up
    // (deployment 1.20) is done.
    if gone_is_done(request) {
        return Ok(gone);
    }
    if let Some(refusal) = request.recreate_refusal.clone() {
        if request.operation == Operation::Delete {
            return Ok(gone);
        }
        return Err(DeployError::rule(refusal).with_partial(gone));
    }
    // A request that names no marker (an SDK caller's, or a retirement of a
    // rule the workspace no longer has) is not looked up: no rule can be
    // found carrying it, so it is decided as one that none carries. A gone
    // rule is never an answer on its own: an update creates the rule again,
    // a disable is [`MISSING`], and only a delete is done.
    let found = match request.uuid {
        Some(_) => {
            let stale = request.rule_id.clone();
            let found = find(Some(stale)).await;
            candidate(codes, request, Some(&request.rule_id), found)?
        }
        None => None,
    };
    match found {
        Some(id) => Ok(after(gone, adopt(codes, request, id, &mut apply).await?)),
        None if request.operation == Operation::Update => {
            Ok(after(gone, created(apply(Target::Create).await?)?))
        }
        // A deletion whose rule is gone and found nowhere else is done: the
        // binding is forgotten.
        None if request.operation == Operation::Delete => Ok(gone),
        // A disablement has nothing to disable: [`MISSING`], the stale
        // binding forgotten through the partial.
        None => {
            let error = missing(codes, request, Some(&request.rule_id));
            let mut gone = gone;
            gone.remote_id = None;
            gone.warnings
                .push(DeployWarning::new(MISSING, error.failure.message.clone()));
            Err(error.with_partial(gone))
        }
    }
}

/// The code of a create its connector answered [`Sent::Gone`]: a rule gone
/// is no answer to a create, so the connector broke its contract.
pub const CREATE_GONE: &str = "deploy_create_answered_gone";

/// What a create answered. [`Sent::Gone`] is no answer to one: the rule
/// fails with [`CREATE_GONE`], the outcome kept as its partial, never read as
/// a success.
fn created(sent: Sent) -> Result<DeployOutcome, DeployError> {
    match sent {
        Sent::Done(done) => Ok(done),
        Sent::Gone(gone) => Err(DeployError::rule(DeployFailure::new(
            CREATE_GONE,
            "the connector answered a create with \"rule gone\", which only a request by \
             id can be: nothing is known to have been created. This is a bug in the \
             connector; deploy again, and report it if it persists.",
        ))
        .with_partial(gone)),
    }
}

/// *request*'s operation applied to the rule adopted under *id*.
async fn adopt<Apply, Applied>(
    codes: &Codes,
    request: &DeployRequest,
    id: String,
    apply: &mut Apply,
) -> Result<DeployOutcome, DeployError>
where
    Apply: FnMut(Target) -> Applied,
    Applied: Future<Output = Result<Sent, DeployError>>,
{
    match apply(Target::Existing(id.clone())).await {
        Ok(Sent::Done(done)) => Ok(adopted(codes, &id, done)),
        Ok(Sent::Gone(_)) => Err(DeployError::rule(
            lookup_failed(
                codes,
                format!(
                    "the {} rule {id} carries the opentide marker of rule {}, but the tenant \
                     answered not found when it was sent there. Nothing was written; deploy \
                     again.",
                    codes.product,
                    uuid(request)
                ),
            )
            .with_field("rule_id", id),
        )),
        Err(mut error) => {
            let partial = error
                .partial
                .take()
                .map_or_else(|| DeployOutcome::new(None, request.operation), |p| *p);
            let mut partial = partial;
            partial.events.insert(
                0,
                DeployEvent::new(codes.adopted).with_field("rule_id", &id),
            );
            // The rule found is the rule's, whatever failed after the
            // lookup: its id is recorded, and the next run updates it by id
            // rather than looking it up again.
            if partial.remote_id.is_none() && request.operation != Operation::Delete {
                partial.remote_id = Some(id);
            }
            Err(error.with_partial(partial))
        }
    }
}

#[cfg(test)]
#[path = "adopt_tests.rs"]
mod tests;
