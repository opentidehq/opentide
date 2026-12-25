//! Verus: out of scope (rule 3): arms on what the watchlist listing and the report reads answered, over async I/O, each held by a test
//! A closed pull request's Carbon Black Cloud staging copy
//! ([`Deployer::retire_staged`](crate::connector::Deployer::retire_staged),
//! platform-carbon-black-cloud 1.9, "Retiring a closed pull request").
//!
//! The binding is the IOC id, the rule's lower-case uuid; the record keeps no
//! report id, and the closed change's `watchlist` is not on the default
//! branch. So retire lists every watchlist of the org, reads each distinct
//! report id that a watchlist without a `classifier` lists, once, and finds
//! the reports whose `iocs_v2` hold an entry of exactly that id:
//!
//! - none, every listed report read: gone, and nothing is sent;
//! - each that holds that IOC alone: `DELETE .../reports/{id}`. A rename cut
//!   off before it retired the old report leaves two (#4856);
//! - each that holds it among others: left, never edited (not proven
//!   opentide's).
//!
//! A listing or a report that does not read as its shape, any failed read,
//! and every listed report answering `404` (a misrouted base URL, not a tenant
//! whose reports all vanished) fail the rule with nothing deleted: a report
//! that cannot be read could be the rule's. A report's `404` is its own
//! not-found only when the body is JSON naming the report id
//! ([`names_report`]); any other `404` is a failed read.

use opentide_workspace::state::delete::{DeletePermit, Identity};
use serde_json::Value;

use super::{CarbonBlack, NO_BODY, Org, PLATFORM, SdkError, sdk_error};
use crate::answer::Answer;
use crate::connector::{
    DeployError, DeployScope, Retired, StagedDelete, TenantContext, refused_delete,
};
use crate::error::ConnectorError;
use crate::segment::seg;
use crate::transport::Method;

/// The watchlist manager's org paths.
const ORGS: &str = "/threathunter/watchlistmgr/v3/orgs";

impl CarbonBlack {
    /// [`Deployer::retire_staged`](crate::connector::Deployer::retire_staged).
    pub(super) async fn retire(
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let ioc = request.id();
        let tenant = cx.tenant.label.tenant.as_str();
        // The binding is the IOC id deploy writes, the rule's uuid; any other
        // id names an IOC opentide did not write for this rule.
        if ioc != request.uuid() {
            return Ok(Retired::Left(format!(
                "Carbon Black Cloud IOC {ioc:?} of tenant {tenant:?} is not proven opentide's: \
                 retire deletes only the report holding {:?}, the IOC id deploy writes for the \
                 rule",
                request.uuid()
            )));
        }
        let org = Org::of(cx)?;
        let reports = format!("{ORGS}/{}/reports", seg(&cx.tenant.label, &org.key)?);
        let holders = Self::holders(cx, &org, ioc).await?;
        let (own, others): (Vec<_>, Vec<_>) = holders.into_iter().partition(|(_, held)| *held == 1);
        let mut left: Vec<String> = (others.iter())
            .map(|(report, held)| {
                format!(
                    "Carbon Black Cloud report {report:?} of tenant {tenant:?} holds IOC {ioc:?} \
                     among {held} IOCs, where deploy writes the rule's alone: not proven \
                     opentide's, so it is not edited"
                )
            })
            .collect();
        // Every report of the rule's is asked for before a refusal fails the
        // rule: the next run finds those that are left.
        let (mut deleted, mut refused) = (Vec::new(), None);
        let cleared = request.cleared();
        for (report, _) in &own {
            // A report of the rule's IOC, and of no other.
            let permit = match cleared.permit_addressed(ioc, report, Identity::Proven) {
                Ok(permit) => permit,
                Err(why) => {
                    let what = format!("Carbon Black Cloud report {report:?}");
                    left.push(refused_delete(&what, tenant, why));
                    continue;
                }
            };
            match Self::retire_report(cx, &org, &reports, permit, (report, ioc)).await {
                Ok(true) => deleted.push(format!("{report:?}")),
                Ok(false) => {}
                Err(error) if error.scope == DeployScope::Rule => {
                    refused.get_or_insert(error);
                }
                Err(error) => return Err(error),
            }
        }
        if let Some(error) = refused {
            return Err(error);
        }
        if left.is_empty() {
            return Ok(if deleted.is_empty() {
                Retired::Gone
            } else {
                Retired::Deleted
            });
        }
        if !deleted.is_empty() {
            left.push(format!(
                "report {}, which held it alone, was deleted",
                deleted.join(" and report ")
            ));
        }
        Ok(Retired::Left(left.join("; ")))
    }

    /// Deletes, by *permit*, the report *report* under *reports*, which holds
    /// the IOC *ioc* alone; `false` when the tenant answers its own not-found,
    /// and no earlier copy of the `DELETE` may have run.
    async fn retire_report(
        cx: TenantContext<'_>,
        org: &Org,
        reports: &str,
        permit: DeletePermit,
        (report, ioc): (&str, &str),
    ) -> Result<bool, DeployError> {
        let (uri, answer) = Self::delete_report(cx, org, reports, permit).await?;
        if names_report(&answer, report) {
            return Ok(answer.earlier_copy_may_have_run);
        }
        match sdk_error("DELETE", &uri, &answer) {
            Some(error) => Err(failed(cx, &error, ioc)),
            None => Ok(true),
        }
    }

    /// The reports that hold the IOC *ioc*, each with how many IOCs it
    /// holds, in order of listing: every watchlist listed, and each distinct
    /// report id that a watchlist without a `classifier` lists read once
    /// (retire step 1). Empty only when every listed report was read, or
    /// answered its own not-found, and not every one did.
    ///
    /// # Errors
    ///
    /// A listing or report that does not read as its shape, a failed read,
    /// or every listed report answering `404`.
    async fn holders(
        cx: TenantContext<'_>,
        org: &Org,
        ioc: &str,
    ) -> Result<Vec<(String, usize)>, DeployError> {
        let key = seg(&cx.tenant.label, &org.key)?;
        let watchlists = format!("{ORGS}/{key}/watchlists");
        let reports = format!("{ORGS}/{key}/reports");
        let (uri, listing) = Self::send(cx, org, Method::GET, &watchlists, NO_BODY).await?;
        if let Some(error) = sdk_error("GET", &uri, &listing) {
            return Err(failed(cx, &error, ioc));
        }
        let Some(listed) = listed_reports(&listing) else {
            return Err(unreadable(
                cx,
                ioc,
                &format!(
                    "the watchlist listing (GET {uri}) is not {{\"results\": [...]}} with each \
                     watchlist's name, and a report_ids array of report ids for each watchlist \
                     without a classifier"
                ),
            ));
        };
        let mut holders: Vec<(String, usize)> = Vec::new();
        let mut missing = 0usize;
        for report in &listed {
            let segment = seg(&cx.tenant.label, report).map_err(|_| {
                unreadable(
                    cx,
                    ioc,
                    &format!("the listed report id {report:?} is not one a path can hold"),
                )
            })?;
            let (uri, answer) = Self::send(
                cx,
                org,
                Method::GET,
                &format!("{reports}/{segment}"),
                NO_BODY,
            )
            .await?;
            if names_report(&answer, report) {
                missing += 1;
                continue;
            }
            if let Some(error) = sdk_error("GET", &uri, &answer) {
                return Err(failed(cx, &error, ioc));
            }
            let Some(ids) = ioc_ids(&answer, report) else {
                return Err(unreadable(
                    cx,
                    ioc,
                    &format!(
                        "the answer for report {report:?} (GET {uri}) is not a JSON object whose \
                         id is {report:?} and whose iocs_v2 is an array of objects each with an \
                         id"
                    ),
                ));
            };
            if ids.iter().any(|held| held == ioc) {
                holders.push((report.clone(), ids.len()));
            }
        }
        if !listed.is_empty() && missing == listed.len() {
            return Err(unreadable(
                cx,
                ioc,
                &format!(
                    "every one of the {} reports the watchlists list answered 404, which a \
                     misrouted base URL answers, not a tenant whose reports all vanished",
                    listed.len()
                ),
            ));
        }
        Ok(holders)
    }
}

/// The distinct report ids, in order of first listing, that the watchlist
/// listing *answer* lists in the `report_ids` of each watchlist without a
/// `classifier` (one subscribed to a feed, which holds no report a deploy
/// writes); `None` when the answer is not `{"results": [...]}` of objects
/// each with a string `name`, and, without a classifier (absent or `null`), a
/// `report_ids` array of non-empty strings.
fn listed_reports(answer: &Answer) -> Option<Vec<String>> {
    let body: Value = serde_json::from_slice(&answer.body).ok()?;
    let mut listed: Vec<String> = Vec::new();
    for watchlist in body.get("results")?.as_array()? {
        let watchlist = watchlist.as_object()?;
        watchlist.get("name")?.as_str()?;
        if watchlist
            .get("classifier")
            .is_some_and(|value| !value.is_null())
        {
            continue;
        }
        for id in watchlist.get("report_ids")?.as_array()? {
            let id = id.as_str().filter(|id| !id.is_empty())?;
            if !listed.iter().any(|seen| seen == id) {
                listed.push(id.to_owned());
            }
        }
    }
    Some(listed)
}

/// The ids of the IOCs of the report *id* that *answer* holds, in order;
/// `None` when it is not a JSON object whose `id` is *id* and whose `iocs_v2`
/// is an array of objects each with a string `id`.
fn ioc_ids(answer: &Answer, id: &str) -> Option<Vec<String>> {
    let body: Value = serde_json::from_slice(&answer.body).ok()?;
    let report = body.as_object()?;
    if report.get("id")?.as_str()? != id {
        return None;
    }
    report
        .get("iocs_v2")?
        .as_array()?
        .iter()
        .map(|ioc| Some(ioc.as_object()?.get("id")?.as_str()?.to_owned()))
        .collect()
}

/// Whether *answer* is Carbon Black Cloud's own not-found for the report
/// *id*: a `404` whose body is JSON with a string that names *id* as a
/// whole token, other than as a path segment (`/<id>`). A route's `404` that echoes the request
/// path, an HTML or text body, or JSON that does not name the id is not:
/// that report could still exist (platform-carbon-black-cloud 1.8).
pub(super) fn names_report(answer: &Answer, id: &str) -> bool {
    answer.status == 404
        && !id.is_empty()
        && serde_json::from_slice::<Value>(&answer.body).is_ok_and(|body| names(&body, id))
}

/// Whether a string anywhere in *value* names *id*: holds it as a whole
/// token ([`names_whole`]).
fn names(value: &Value, id: &str) -> bool {
    match value {
        Value::String(text) => names_whole(text, id),
        Value::Array(items) => items.iter().any(|item| names(item, id)),
        Value::Object(members) => members.values().any(|member| names(member, id)),
        _ => false,
    }
}

/// Whether *text* holds *id* with no id character (a letter, a digit, `-`
/// or `_`) on either side, and not after a `/`: `Report <id> not found`
/// names it, `.../reports/<id>` (a route echoing the path) and `<id>0`
/// (another id it begins) do not.
fn names_whole(text: &str, id: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || matches!(c, '-' | '_');
    text.match_indices(id).any(|(at, _)| {
        // `match_indices` yields char boundaries, so both halves exist.
        let before = text.get(..at).and_then(|head| head.chars().next_back());
        let after = text
            .get(at + id.len()..)
            .and_then(|tail| tail.chars().next());
        !before.is_some_and(|c| part(c) || c == '/') && !after.is_some_and(part)
    })
}

/// A refused read or `DELETE` (*error*) of the retire of IOC *ioc*: a `401`
/// refuses the token, the tenant's failure, so its other copies are not
/// asked for; anything else fails the copy, kept for the next run.
fn failed(cx: TenantContext<'_>, error: &SdkError, ioc: &str) -> DeployError {
    let tenant = &cx.tenant.label.tenant;
    let message = format!(
        "{}; the staging copy of IOC {ioc:?} on tenant {tenant:?} is left for the next run",
        error.text()
    );
    match error {
        SdkError::Unauthorized(_) => {
            ConnectorError::authentication(PLATFORM, tenant, error.status(), message).into()
        }
        SdkError::Api(status, _) => {
            ConnectorError::refused(PLATFORM, tenant, *status, message, None).into()
        }
    }
}

/// An answer the retire of IOC *ioc* cannot read (*what*): the copy's
/// failure, with nothing deleted, kept for the next run.
fn unreadable(cx: TenantContext<'_>, ioc: &str, what: &str) -> DeployError {
    let tenant = &cx.tenant.label.tenant;
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "Carbon Black Cloud's answer cannot prove where IOC {ioc:?} of tenant {tenant:?} is: \
             {what}; nothing is deleted, and the staging copy is left for the next run"
        ),
        None,
    )
    .into()
}
