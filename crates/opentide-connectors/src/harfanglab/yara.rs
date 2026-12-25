//! Verus: proved in #5318
//!
//! HarfangLab's YARA files (harfanglab-1.0 1.18, "YARA files"): the tenant assigns a file's id
//! and ignores the one sent, so a file is addressed by the id deployment state records, and a
//! rule with none is found by its marker (deployment-state, "Adoption"), the meta entry
//! `id = "<uuid>"` of a rule in the `content` ([`marker_ids`]).
//!
//! The files are listed once per tenant per run, on the first rule that needs them, and kept in
//! the run's [`TenantState`] ([`tenant_state`]); [`listed`] reads what is kept without listing.
//! A `404` to a recorded id is not proof the file is gone (a source of the other kind answers
//! `404` too): only a complete listing that holds the id in no source is.
//!
//! Not verified on a tenant (harfanglab-1.0, "Unverified"): that the list pages in Django REST
//! Framework's form (`count`, `next`, `results`), and that it returns `id`, `content` and
//! `source_id` for each file. An answer in another form fails the lookup, never passes it. A
//! create's answer is known: HarfangLab 6.3.25 gives the id in its `status` entry
//! (`created_id`).

use std::panic::AssertUnwindSafe;
use std::sync::Arc;

use opentide_compile::Json;
use vstd::prelude::*;
use yara_x_parser::Parser;
use yara_x_parser::ast::{AST, MetaValue};

use super::{Client, PLATFORM, YARA, is_rule_not_found, settle, status_entry};
use crate::connector::{
    AuditError, AuditFailure, Deletion, DeployError, DeployEvent, DeployFailure, DeployOutcome,
    DeployRequest, DeployScope, Operation, RULE_GONE, TenantContext, TenantState,
};
use crate::deploy::adopt::{self, Codes, Listing, Sent, Target};
#[cfg(verus_keep_ghost)]
use crate::deploy::listing::texts_of;
use crate::deploy::listing::{Exact, Keyed, ListedRule, Listings, copied, lists};
use crate::deploy::outcome::IdChange;
use crate::error::ConnectorError;

/// The event of a YARA file found by its marker and adopted: its `rule_id` is the file's id.
pub const RULE_ADOPTED: &str = "harfanglab_rule_adopted";
/// Several YARA files carry one rule's marker: nothing is written.
pub const RULE_DUPLICATED: &str = "harfanglab_rule_duplicated";
/// Which YARA files carry a rule's marker, or whether a recorded one is gone, is not known:
/// nothing is written.
pub const RULE_LOOKUP_FAILED: &str = "harfanglab_rule_lookup_failed";

/// What adoption by marker raises on HarfangLab.
pub const CODES: Codes = Codes {
    product: "HarfangLab",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};

/// The most pages one listing reads (harfanglab-1.0, "Listing").
pub const PAGE_CAP: usize = 1000;

/// The values of the `id` meta entry of each rule in *content*, a YARA source: the markers it
/// carries. A uuid in a comment, a string, or another meta key is not one.
#[must_use]
pub fn marker_ids(content: &str) -> Vec<String> {
    let ast = AST::from(Parser::new(content.as_bytes()));
    ast.rules()
        .flat_map(|rule| rule.meta.iter().flatten())
        .filter(|meta| meta.identifier.name == "id")
        .filter_map(|meta| match &meta.value {
            MetaValue::String((text, _)) => Some((*text).to_owned()),
            // A literal with an escape: its bytes, when they are text.
            MetaValue::Bytes((bytes, _)) => String::from_utf8(bytes.to_vec()).ok(),
            MetaValue::Bool(_) | MetaValue::Integer(_) | MetaValue::Float(_) => None,
        })
        .collect()
}

/// One YARA file as the tenant listed it, or as the run created it.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct YaraFile {
    /// Its id, `None` when the tenant listed `null`.
    pub id: Option<String>,
    /// The source it is in, `None` when it has none.
    pub source_id: Option<String>,
    /// The markers its `content` carries ([`marker_ids`]); of a file the run created, its own
    /// rule's alone.
    pub markers: Vec<String>,
}

verus! {

impl Keyed for YaraFile {
    open spec fn key(&self) -> Option<Seq<char>> {
        match self.id {
            Some(id) => Some(id@),
            None => None,
        }
    }

    open spec fn marks(&self) -> Seq<Seq<char>> {
        texts_of(self.markers@)
    }
}

} // verus!

#[verus_verify]
impl ListedRule for YaraFile {
    type Ids = Exact;

    #[verus_spec]
    fn is(&self, id: &str) -> bool {
        match &self.id {
            Some(held) => held.as_str() == id,
            None => false,
        }
    }

    #[verus_spec]
    #[expect(
        clippy::manual_map,
        reason = "Verus reads the `match`, not the closure"
    )]
    fn again(&self) -> Self {
        Self {
            id: match &self.id {
                Some(id) => Some(id.as_str().to_owned()),
                None => None,
            },
            source_id: self.source_id.clone(),
            markers: copied(&self.markers),
        }
    }
}

/// Why a listing does not say what the tenant holds.
#[derive(Debug, Clone)]
pub(super) enum Incomplete {
    /// A page failed or did not read.
    Failed(String),
    /// [`PAGE_CAP`] pages read, with more to read.
    Capped(usize),
    /// Fewer files read than the tenant reported.
    Short(usize, usize),
}

/// A tenant's listing, read or not complete.
pub(super) type Listed = Result<Vec<YaraFile>, Incomplete>;

/// The listings of a run, by tenant name ([`Listings`]): each read on the first rule of its
/// tenant that needs it and kept, one that is not complete with it.
pub(super) type Cache = Listings<Listed>;

/// The run's listing of *client*'s tenant. A failure of the tenant or an interrupt is returned
/// and not kept.
// unproved(pending #5277)
async fn listing(client: Client<'_>, cache: &Cache) -> Result<Arc<Listed>, DeployError> {
    let load = || async move {
        match list(client).await {
            Ok(files) => Ok(Ok(files)),
            Err(Stopped::Incomplete(why)) => Ok(Err(why)),
            Err(Stopped::Tenant(error)) => Err(*error),
        }
    };
    cache.get(&client.cx.tenant.label.tenant, load).await
}

/// Keeps *tenant*'s listing of the run in step with a file the run wrote: *id* leaves it, and
/// *file*, the one created under that id, takes its place. An incomplete listing stays one.
// unproved(pending #5277)
fn noted(cache: &Cache, tenant: &str, id: &str, file: Option<YaraFile>) {
    match file {
        Some(file) => cache.record(tenant, id, file),
        None => cache.forget(tenant, id),
    }
}

/// The state one run keeps for a HarfangLab tenant: its YARA listing, empty until a rule needs
/// it. Put on every request of the tenant ([`DeployRequest::with_state`]); a request without it
/// lists for itself.
#[must_use]
pub fn tenant_state() -> TenantState {
    TenantState::of(AssertUnwindSafe(Cache::default()))
}

/// The YARA files the run listed on *tenant*, the one of *state*, when it listed them
/// completely, with the files the run created since and without those it deleted. It never lists:
/// `None` before a rule needed the listing, while the first one is being read, and after one that
/// was not complete.
// unproved(pending #5277)
#[must_use]
pub fn listed(state: &TenantState, tenant: &str) -> Option<Arc<Vec<YaraFile>>> {
    let listing = complete(state, tenant)?;
    let files = listing.as_ref().as_ref().ok()?;
    Some(Arc::new(files.clone()))
}

/// [`listed`], as the run keeps it.
// unproved(pending #5277)
pub(super) fn complete(state: &TenantState, tenant: &str) -> Option<Arc<Listed>> {
    let cache = state.get::<AssertUnwindSafe<Cache>>()?;
    cache.0.kept(tenant).filter(|listed| listed.is_ok())
}

/// Why a listing stopped.
enum Stopped {
    /// The listing is not complete: the rule's failure.
    Incomplete(Incomplete),
    /// The tenant's failure, or an interrupt.
    Tenant(Box<DeployError>),
}

/// *error* of a page: the tenant's when it is one, else why the listing is not complete.
fn stopped(error: ConnectorError) -> Stopped {
    let error = DeployError::from(error);
    if error.scope != DeployScope::Rule || error.is_interrupted() {
        Stopped::Tenant(Box::new(error))
    } else {
        Stopped::Incomplete(Incomplete::Failed(error.failure.message))
    }
}

fn unread(why: &str) -> Stopped {
    Stopped::Incomplete(Incomplete::Failed(format!(
        "the list of YARA files does not read: {why}"
    )))
}

/// Every YARA file of the tenant, every page, with no filter: Django REST Framework ignores a
/// query parameter it does not know, so none is trusted.
async fn list(client: Client<'_>) -> Result<Vec<YaraFile>, Stopped> {
    let endpoint = format!("{}{YARA}", client.base().map_err(stopped)?);
    let mut url = endpoint.clone();
    let mut files = Vec::new();
    let mut census = crate::paging::Census::new();
    for _ in 0..PAGE_CAP {
        let request = client
            .request(crate::transport::Method::GET, &url)
            .map_err(stopped)?;
        let answer = client.send(request).await.map_err(stopped)?;
        if answer.status != 200 {
            return Err(stopped(
                client.http_error(&answer, "Could not list the YARA files"),
            ));
        }
        let page = answer.json().ok_or_else(|| unread("a page is not JSON"))?;
        let results = page
            .get("results")
            .and_then(Json::as_array)
            .ok_or_else(|| unread("a page has no `results` list"))?;
        for item in results {
            let file = file_of(item)?;
            let (counted, fresh) = census.item(file.id.clone());
            census = counted;
            if fresh {
                files.push(file);
            }
        }
        match page.get("count") {
            None | Some(Json::Null) => {}
            Some(count) => {
                let count = count
                    .as_u64()
                    .ok_or_else(|| unread("`count` is not a number"))?;
                census = census.total(count);
            }
        }
        match page.get("next") {
            Some(Json::Null) => {
                // A listing that gave no `count` has its last page alone to end on.
                return if census.whole() {
                    Ok(files)
                } else {
                    Err(Stopped::Incomplete(Incomplete::Short(
                        census.held(),
                        census.expected(),
                    )))
                };
            }
            Some(Json::Str(next)) => url = next_page(&endpoint, next)?,
            _ => return Err(unread("a page has no `next` page or end")),
        }
    }
    Err(Stopped::Incomplete(Incomplete::Capped(files.len())))
}

/// The tenant's YARA files, as deploy lists them to find a rule by its marker. Nothing is
/// written.
///
/// # Errors
///
/// The listing failed, or did not come back whole (the rule's
/// `harfanglab_rule_lookup_failed`); a refused token or no answer is the tenant's.
pub async fn list_files(client: Client<'_>) -> Result<Vec<YaraFile>, DeployError> {
    list(client).await.map_err(|stopped| match stopped {
        Stopped::Tenant(error) => *error,
        Stopped::Incomplete(why) => lookup_failed(match why {
            Incomplete::Failed(why) => why,
            Incomplete::Capped(read) => {
                format!("the listing stopped after {read} YARA files, with more to read")
            }
            Incomplete::Short(read, total) => {
                format!("the listing read {read} YARA files of the {total} its answers count")
            }
        }),
    })
}

/// The URL of the page *next* names: its query, on the tenant's own endpoint, so the token is
/// sent nowhere else (a tenant behind a proxy may name another host).
fn next_page(endpoint: &str, next: &str) -> Result<String, Stopped> {
    let query = url::Url::parse(endpoint)
        .and_then(|base| base.join(next))
        .ok()
        .and_then(|url| url.query().map(str::to_owned))
        .ok_or_else(|| unread("`next` names no page"))?;
    Ok(format!("{endpoint}?{query}"))
}

/// One listed file: `id`, `content` and `source_id` must each be there, `null` or not.
fn file_of(item: &Json) -> Result<YaraFile, Stopped> {
    let member = |key: &str| {
        item.get(key)
            .ok_or_else(|| unread(&format!("a file has no `{key}` member")))
    };
    let text = |key: &str| match member(key)? {
        Json::Null => Ok(None),
        Json::Str(text) => Ok(Some(text.clone())),
        number @ (Json::Int(_) | Json::UInt(_)) => Ok(Some(number.to_text())),
        _ => Err(unread(&format!("a file's `{key}` is not text"))),
    };
    let markers = match member("content")? {
        Json::Null => Vec::new(),
        Json::Str(content) => marker_ids(content),
        _ => return Err(unread("a file's `content` is not text")),
    };
    Ok(YaraFile {
        id: text("id")?.filter(|id| !id.trim().is_empty()),
        source_id: text("source_id")?,
        markers,
    })
}

/// The source the tenant's YARA files go to, as compile picks it: `yara_source_id`, else the
/// deprecated `source_id`; a blank one is not set.
pub(crate) fn yara_source(cx: TenantContext<'_>) -> Result<Option<String>, ConnectorError> {
    kind_source(cx, "yara_source_id")
}

/// The source a kind's rules go to: the tenant's *key*, else the deprecated `source_id`; a
/// blank one is not set.
pub(super) fn kind_source(
    cx: TenantContext<'_>,
    key: &str,
) -> Result<Option<String>, ConnectorError> {
    for key in [key, "source_id"] {
        if let Some(value) = cx.tenant.optional_secret(key)?
            && !value.expose().trim().is_empty()
        {
            return Ok(Some(value.expose().to_owned()));
        }
    }
    Ok(None)
}

fn lookup_failed(message: String) -> DeployError {
    DeployError::rule(DeployFailure::new(RULE_LOOKUP_FAILED, message))
}

/// The lookup by marker *uuid*: the ids of the listed files that carry it in the tenant's
/// *source*.
// unproved(pending #5277)
async fn find(
    client: Client<'_>,
    cache: &Cache,
    source: Option<&str>,
    uuid: &str,
) -> Result<Listing, DeployError> {
    let Some(source) = source else {
        return Err(lookup_failed(
            "the tenant has no YARA source: neither `yara_source_id` nor `source_id` is set"
                .to_owned(),
        ));
    };
    Ok(match listing(client, cache).await?.as_ref() {
        Ok(files) => Listing::Complete(candidates(files, source, uuid)),
        Err(Incomplete::Failed(why)) => return Err(lookup_failed(why.clone())),
        Err(Incomplete::Capped(read)) => Listing::Capped { read: *read },
        Err(Incomplete::Short(read, total)) => Listing::Short {
            read: *read,
            total: *total,
        },
    })
}

/// The *files* that carry the marker *uuid* and are in *source*.
fn carriers<'f>(
    files: &'f [YaraFile],
    source: &'f str,
    uuid: &'f str,
) -> impl Iterator<Item = &'f YaraFile> {
    files
        .iter()
        .filter(move |file| file.source_id.as_deref() == Some(source))
        .filter(move |file| file.markers.iter().any(|marker| marker == uuid))
}

/// The ids of *files* that carry the marker *uuid* and are in *source*.
fn candidates(files: &[YaraFile], source: &str, uuid: &str) -> Vec<String> {
    carriers(files, source, uuid)
        .filter_map(|file| file.id.clone())
        .collect()
}

/// After the recorded *id* answered `404`: `Ok` only when the complete listing holds it in no
/// source, the one proof the file is gone.
async fn proven_gone(
    client: Client<'_>,
    cache: &Cache,
    source: Option<&str>,
    id: &str,
) -> Result<(), DeployError> {
    let Some(why) = not_proven_gone(client, cache, source, id).await? else {
        return Ok(());
    };
    let why = format!("{why}. Nothing was written and the recorded id is kept.");
    Err(DeployError::rule(
        DeployFailure::new(RULE_LOOKUP_FAILED, why).with_field("rule_id", id),
    ))
}

/// Why the recorded *id*, which answered `404`, is not proven gone: `None` when the complete
/// listing holds it in no source.
///
/// # Errors
///
/// The tenant's failure while listing, or an interrupt.
// unproved(pending #5277)
pub(super) async fn not_proven_gone(
    client: Client<'_>,
    cache: &Cache,
    source: Option<&str>,
    id: &str,
) -> Result<Option<String>, DeployError> {
    if source.is_none() {
        return Ok(Some(format!(
            "YARA file {id} answered 404, and with no `yara_source_id` or `source_id` set \
             nothing proves it gone"
        )));
    }
    Ok(match listing(client, cache).await?.as_ref() {
        Ok(files) if !lists(files, |file| file.id.as_deref() == Some(id)) => None,
        Ok(files) => files
            .iter()
            .find(|file| file.id.as_deref() == Some(id))
            .map(|file| {
                format!(
                    "YARA file {id} answered 404, but the tenant lists it in {}: check \
                     `yara_source_id`",
                    file.source_id
                        .as_deref()
                        .map_or_else(|| "no source".to_owned(), |held| format!("source {held}"))
                )
            }),
        Err(_) => Some(format!(
            "YARA file {id} answered 404, and the list of YARA files could not be read \
             completely, so it is not known to be gone"
        )),
    })
}

/// What the complete listing says of the files that carry the marker *uuid*, after both
/// addresses of a recorded value that is the rule's UUID answered `404` (harfanglab-1.0 1.25).
pub(super) enum Marked {
    /// No file of the YARA source carries it, or the tenant has no YARA source: the copy is
    /// proven gone.
    None,
    /// The listing could not be read completely: why nothing is proven.
    Unread(String),
    /// The ids of the files of the YARA source that carry it (`with no id` for a file the
    /// listing gives none).
    Files(Vec<String>),
}

impl Marked {
    /// The same answer without the files *named* says are known by their own ids.
    pub(super) fn besides(self, named: impl Fn(&str) -> bool) -> Self {
        let Self::Files(mut ids) = self else {
            return self;
        };
        ids.retain(|id| !named(id));
        if ids.is_empty() {
            Self::None
        } else {
            Self::Files(ids)
        }
    }
}

/// The files of *source* that carry the marker *uuid*, as a fresh complete listing shows them
/// ([`Marked`]); a tenant with no YARA source has none.
///
/// # Errors
///
/// The tenant's failure while listing, or an interrupt.
// unproved(pending #5277)
pub(super) async fn marked_files(
    client: Client<'_>,
    cache: &Cache,
    source: Option<&str>,
    uuid: &str,
) -> Result<Marked, DeployError> {
    let Some(source) = source else {
        return Ok(Marked::None);
    };
    let listed = listing(client, cache).await?;
    let Ok(files) = listed.as_ref() else {
        return Ok(Marked::Unread(format!(
            "the Sigma rule and the YARA file {uuid} answered 404, and the list of YARA files \
             could not be read completely, so it is not known that no file carries the rule's \
             marker"
        )));
    };
    let ids: Vec<String> = carriers(files, source, uuid)
        .map(|file| file.id.clone().unwrap_or_else(|| "with no id".to_owned()))
        .collect();
    Ok(if ids.is_empty() {
        Marked::None
    } else {
        Marked::Files(ids)
    })
}

/// What drift's lookup by marker found (harfanglab-1.0, "Drift read-back"): no candidate, or the
/// id of the one candidate, which the read follows.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Found {
    /// The complete listing holds no file with the rule's marker in the tenant's YARA source.
    Nothing,
    /// The id of the one file that carries it.
    One(String),
}

/// The read-back failure a listing that could not be read is: the tenant's own failure (it is
/// `not_reached`), else `unreadable`.
fn audit_failure(error: &DeployError) -> AuditError {
    error
        .connector
        .as_deref()
        .map_or(AuditError::new(AuditFailure::Unavailable), AuditError::of)
}

/// The YARA source of *cx* for a read-back: a setting that cannot be read is the tenant's.
pub(super) fn drift_source(cx: TenantContext<'_>) -> Result<Option<String>, AuditError> {
    yara_source(cx).map_err(|error| AuditError::of(&error))
}

/// Drift's lookup by marker *uuid* in *source*: `unreadable` (`harfanglab_rule_lookup_failed`)
/// with no source or a listing that is not complete, `unreadable` (`harfanglab_rule_duplicated`)
/// with several candidates. It reads the listing once per tenant per run, as deploy does.
// unproved(pending #5277)
pub(super) async fn drift_find(
    client: Client<'_>,
    cache: &Cache,
    source: Option<&str>,
    uuid: &str,
) -> Result<Found, AuditError> {
    let source = source.ok_or(AuditError::coded(RULE_LOOKUP_FAILED))?;
    let listed = listing(client, cache)
        .await
        .map_err(|error| audit_failure(&error))?;
    let files = listed
        .as_ref()
        .as_ref()
        .map_err(|_| AuditError::coded(RULE_LOOKUP_FAILED))?;
    match candidates(files, source, uuid).as_slice() {
        [] => Ok(Found::Nothing),
        [id] => Ok(Found::One(id.clone())),
        _ => Err(AuditError::coded(RULE_DUPLICATED)),
    }
}

/// After the recorded *id* answered `404` to a read-back: `Ok` only when the complete listing
/// holds it in no source, as deploy's [`proven_gone`]. A listing that still holds it, in any
/// source, one that is not complete, and a tenant with no YARA source are `unreadable`
/// (`harfanglab_rule_lookup_failed`).
// unproved(pending #5277)
pub(super) async fn drift_gone(
    client: Client<'_>,
    cache: &Cache,
    source: Option<&str>,
    id: &str,
) -> Result<(), AuditError> {
    let failed = AuditError::coded(RULE_LOOKUP_FAILED);
    if source.is_none() {
        return Err(failed);
    }
    let listed = listing(client, cache)
        .await
        .map_err(|error| audit_failure(&error))?;
    let files = listed.as_ref().as_ref().map_err(|_| failed)?;
    if files.iter().any(|file| file.id.as_deref() == Some(id)) {
        return Err(failed);
    }
    Ok(())
}

impl Client<'_> {
    /// Creates a YARA file from its compiled *body*: the id the tenant gave it, when its
    /// answer has one.
    async fn create_yara_file(&self, body: &[u8]) -> Result<Option<String>, ConnectorError> {
        let endpoint = format!("{}{YARA}", self.base()?);
        let answer = self
            .send(
                self.request(crate::transport::Method::POST, &endpoint)?
                    .body(body.to_vec()),
            )
            .await?;
        self.stored(
            &answer,
            "the YARA file",
            settle(answer.status, status_entry(&answer)),
        )?;
        Ok(answer.json().as_ref().and_then(created_id))
    }

    /// Puts the YARA file of *id* from its compiled *body*: `false` for the vendor's own `404`.
    async fn put_yara_file(&self, id: &str, body: &[u8]) -> Result<bool, ConnectorError> {
        let url = self.rule_url(super::Kind::Yara, id)?;
        let answer = self
            .send(
                self.request(crate::transport::Method::PUT, &url)?
                    .body(body.to_vec()),
            )
            .await?;
        if answer.status == 404 && is_rule_not_found(&answer) {
            return Ok(false);
        }
        self.stored(
            &answer,
            "the YARA file",
            settle(answer.status, status_entry(&answer)),
        )?;
        Ok(true)
    }
}

/// The id a create's answer gives the file (harfanglab-1.0 1.31, "Id"): the text `id` of the
/// first `status` entry, the one that decides the write, or, in an answer with no `status`, the
/// top-level `id` of the file echoed back. A blank id is none, and an entry without one is never
/// made up for by a top-level `id`.
fn created_id(answer: &Json) -> Option<String> {
    let holder = match answer.get("status") {
        Some(status) => status.as_array()?.first()?,
        None => answer,
    };
    let id = holder.get("id")?.as_str()?;
    (!id.trim().is_empty()).then(|| id.to_owned())
}

/// The `content` of a compiled body.
fn content_of(body: &[u8]) -> Option<String> {
    let body: Json = serde_json::from_slice(body).ok()?;
    Some(body.get("content")?.as_str()?.to_owned())
}

/// A YARA rule's deploy (deployment-state, "Deploy decisions", rows 3b, 4 and 7): *rule* is its
/// compiled body, empty for a delete that sends none.
pub(super) async fn deploy(
    cx: TenantContext<'_>,
    request: &DeployRequest,
    rule: &[u8],
) -> Result<DeployOutcome, DeployError> {
    let client = Client::new(cx);
    let own = Cache::default();
    let cache: &Cache = request
        .state
        .get::<AssertUnwindSafe<Cache>>()
        .map_or(&own, |cache| &cache.0);
    let source = yara_source(cx)?;
    let source = source.as_deref();
    // The ownership check needs the source: without one, no `DELETE` is ever sent.
    if request.operation == Operation::Delete && source.is_none() {
        return Err(lookup_failed(format!(
            "{PLATFORM} tenant {} has no YARA source (`yara_source_id` or `source_id`), so no \
             YARA file is deleted there. Nothing was written and any recorded id is kept.",
            cx.tenant.label.tenant
        )));
    }
    // A caller that names no marker addresses the rule by its uuid.
    let marked;
    let request = if request.adopt || request.uuid.is_some() {
        request
    } else {
        marked = request
            .clone()
            .marked(request.rule_id.clone(), request.bound_elsewhere.clone());
        &marked
    };
    let uuid = if request.adopt {
        request.rule_id.as_str()
    } else {
        request.uuid.as_deref().unwrap_or(&request.rule_id)
    };
    let tenant = cx.tenant.label.tenant.as_str();
    let apply = |target: Target| async move {
        match target {
            Target::Create => {
                let id = client.create_yara_file(rule).await?;
                if let Some(id) = &id {
                    // Its own rule's marker alone: a signature is sent as written, and another
                    // rule whose uuid it holds too must not adopt a file this rule records.
                    let mut markers = content_of(rule)
                        .as_deref()
                        .map(marker_ids)
                        .unwrap_or_default();
                    markers.retain(|marker| marker == uuid);
                    let file = YaraFile {
                        id: Some(id.clone()),
                        source_id: source.map(str::to_owned),
                        markers,
                    };
                    noted(cache, tenant, id, Some(file));
                }
                let mut done = DeployOutcome::new(id.clone(), Operation::Create);
                // A blank record is a create that gave no id: the rule fails.
                done.id_change = Some(IdChange::Record(id.unwrap_or_default()));
                Ok(Sent::Done(done))
            }
            Target::Delete(permit) => {
                let id = permit.id().to_owned();
                let deletion = client.delete_rule(super::Kind::Yara, permit).await?;
                if deletion == Deletion::Deleted {
                    noted(cache, tenant, &id, None);
                    Ok(Sent::Done(DeployOutcome::new(Some(id), Operation::Delete)))
                } else {
                    proven_gone(client, cache, source, &id).await?;
                    let mut gone = DeployOutcome::new(None, Operation::Delete);
                    if deletion == Deletion::AlreadyGone {
                        gone.events.push(DeployEvent::new(RULE_GONE));
                    }
                    Ok(Sent::Gone(gone))
                }
            }
            Target::Existing(id) => {
                if client.put_yara_file(&id, rule).await? {
                    let operation = if request.operation == Operation::Disable {
                        Operation::Disable
                    } else {
                        Operation::Update
                    };
                    let mut done = DeployOutcome::new(Some(id), operation);
                    done.id_change = Some(IdChange::Keep);
                    Ok(Sent::Done(done))
                } else {
                    proven_gone(client, cache, source, &id).await?;
                    Ok(Sent::Gone(DeployOutcome::new(None, request.operation)))
                }
            }
        }
    };
    adopt::deploy(
        &CODES,
        (tenant, request),
        |_| find(client, cache, source, uuid),
        apply,
    )
    .await
}

#[cfg(test)]
#[path = "yara_tests.rs"]
mod tests;
