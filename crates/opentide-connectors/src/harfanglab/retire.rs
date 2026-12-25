//! Verus: out of scope (rule 3): arms on what the tenant answered, each held by a stand-in test
//! of the exact requests sent.
//!
//! The delete of a closed pull request's staging copy (harfanglab-1.0 1.25, "Pull-request
//! staging"). A recorded value that is the rule's UUID is a Sigma rule's address, read under
//! `SigmaRule/` and, when not found there, under `YaraFile/` (a record written before YARA ids
//! were stored), and when not found at either counts as gone only once the complete list of
//! files holds none with the rule's marker in the tenant's YARA source; any other value is the
//! id the tenant gave a YARA file. The copy is deleted at
//! the endpoint that answered, only once the answer is the file or rule asked for, in the
//! tenant's source of its kind and, for a YARA file that is not `displaced`, carrying the
//! rule's marker as adoption matches it ([`marker_ids`](super::yara::marker_ids)).

use opentide_compile::Json;

use super::yara::{self, Marked, RULE_LOOKUP_FAILED, marker_ids};
use super::{Client, Kind, PLATFORM, is_rule_not_found};
use crate::answer::Answer;
use crate::connector::{
    DeployError, DeployFailure, DeployScope, Retired, StagedDelete, TenantContext,
};
use crate::transport::Method;

/// [`Deployer::retire_staged`](crate::connector::Deployer::retire_staged).
pub(super) async fn retire(
    cx: TenantContext<'_>,
    request: &StagedDelete,
) -> Result<Retired, DeployError> {
    let copy = Copy {
        client: Client::new(cx),
        request,
    };
    let id = request.id();
    if !is_one_segment(id) {
        return Err(copy.unread(
            None,
            format!(
                "the recorded value {id:?} cannot be one segment of a request's path, so nothing \
                 was sent"
            ),
        ));
    }
    // A value that is the rule's UUID is a Sigma rule's address.
    let derived = id == request.uuid();
    let mut kind = if derived { Kind::Sigma } else { Kind::Yara };
    let mut answer = copy.read(kind).await?;
    if derived && not_found(&answer) {
        kind = Kind::Yara;
        answer = copy.read(kind).await?;
    }
    if not_found(&answer) {
        return if derived {
            copy.both_gone().await
        } else {
            copy.gone(kind).await
        };
    }
    if answer.status != 200 {
        return Err(copy.refused(kind, &answer, "Could not read the staging copy"));
    }
    let held = held(kind, id, &answer).map_err(|why| {
        copy.unread(
            Some(answer.status),
            format!("the answer is not the {} asked for: {why}", noun(kind)),
        )
    })?;
    if let Some(reason) = copy.not_the_copy(kind, &held)? {
        return Ok(Retired::Left(reason));
    }
    // A marked YARA file at the UUID's address, where the tip deploys the rule to the tenant as
    // a YARA file, is production's (harfanglab-1.0 1.28).
    if kind == Kind::Yara && request.marker_required() && request.is_production_yara() {
        return Ok(Retired::Left(format!(
            "the YARA file {id} carries the rule's marker, and the default branch deploys the \
             rule there as a YARA file, so it is production's"
        )));
    }
    let what = format!("the {} {id}", noun(kind));
    let permit = match request.permit(&what, &cx.tenant.label.tenant) {
        Ok(permit) => permit,
        Err(left) => return Ok(left),
    };
    let answer = copy.client.send_delete(kind, permit).await?;
    if (200..300).contains(&answer.status) {
        return Ok(Retired::Deleted);
    }
    if not_found(&answer) {
        let gone = copy.gone(kind).await?;
        return Ok(gone.deleted_if(answer.earlier_copy_may_have_run));
    }
    Err(copy.refused(kind, &answer, "Could not delete the staging copy"))
}

/// Whether *id* can be one segment of a path, percent-encoded as [`Client::rule_url`] writes it:
/// not blank, `.` or `..`. A HarfangLab YARA file's id holds the file's name, so it can hold any
/// character a rule's name does, a space among them (#4598).
fn is_one_segment(id: &str) -> bool {
    !id.trim().is_empty() && opentide_compile::path::seg(id).is_ok()
}

/// The tenant's own "no such object": a `404` with a string `detail`.
fn not_found(answer: &Answer) -> bool {
    answer.status == 404 && is_rule_not_found(answer)
}

fn noun(kind: Kind) -> &'static str {
    match kind {
        Kind::Sigma => "Sigma rule",
        Kind::Yara => "YARA file",
    }
}

/// What the ownership check reads of a rule or file.
struct Held {
    /// Its `source_id`, `None` for `null`.
    source: Option<String>,
    /// A YARA file's `content`, empty for a Sigma rule.
    content: String,
}

/// The rule or file of *kind* a `200` holds, when it is the one of *id*: a JSON object whose
/// `id`, read as text, is *id*, with a `source_id` member and, for a YARA file, a text
/// `content`.
fn held(kind: Kind, id: &str, answer: &Answer) -> Result<Held, &'static str> {
    let body = answer.json().ok_or("it is not JSON")?;
    let text = |value: &Json| match value {
        Json::Str(text) => Some(text.clone()),
        number @ (Json::Int(_) | Json::UInt(_)) => Some(number.to_text()),
        _ => None,
    };
    if body.get("id").and_then(text).as_deref() != Some(id) {
        return Err("its `id` is not the recorded value");
    }
    let content = match kind {
        Kind::Sigma => String::new(),
        Kind::Yara => body
            .get("content")
            .and_then(Json::as_str)
            .ok_or("it has no text `content`")?
            .to_owned(),
    };
    let source = match body.get("source_id").ok_or("it has no `source_id`")? {
        Json::Null => None,
        value => Some(text(value).ok_or("its `source_id` is not text")?),
    };
    Ok(Held { source, content })
}

/// One staging copy of one tenant.
struct Copy<'a> {
    client: Client<'a>,
    request: &'a StagedDelete,
}

impl Copy<'_> {
    fn url(&self, kind: Kind) -> Result<String, DeployError> {
        Ok(self.client.rule_url(kind, self.request.id())?)
    }

    async fn send(&self, method: Method, url: &str) -> Result<Answer, DeployError> {
        Ok(self.client.send(self.client.request(method, url)?).await?)
    }

    async fn read(&self, kind: Kind) -> Result<Answer, DeployError> {
        let url = self.url(kind)?;
        self.send(Method::GET, &url).await
    }

    /// After a not found of *kind*: a Sigma rule is gone; a YARA file only when the complete
    /// listing holds its id in no source.
    async fn gone(&self, kind: Kind) -> Result<Retired, DeployError> {
        if kind == Kind::Sigma {
            return Ok(Retired::Gone);
        }
        let source = yara::yara_source(self.client.cx)?;
        // A listing of its own: nothing earlier in the run is trusted.
        let cache = yara::Cache::default();
        match yara::not_proven_gone(self.client, &cache, source.as_deref(), self.request.id())
            .await?
        {
            None => Ok(Retired::Gone),
            Some(why) => Err(self.unread(Some(404), why)),
        }
    }

    /// After both reads of a value that is the rule's UUID answered not found: gone only when
    /// no file of the YARA source carries the rule's marker (a tenant with no YARA source needs
    /// no listing). A single marked file is production's, left and forgotten, when the tip
    /// deploys the rule to the tenant as a YARA file (harfanglab-1.0 1.27); otherwise, or with
    /// more than one, nothing proves which copy it is, and the entry is kept (1.28). A file
    /// deployment state names by its own id is not the copy: the rule changed from Sigma to
    /// YARA, and the value is the Sigma rule's (1.45, #4851).
    async fn both_gone(&self) -> Result<Retired, DeployError> {
        let source = yara::yara_source(self.client.cx)?;
        // A listing of its own: nothing earlier in the run is trusted.
        let cache = yara::Cache::default();
        let uuid = self.request.uuid();
        let marked = yara::marked_files(self.client, &cache, source.as_deref(), uuid).await?;
        match marked.besides(|id| self.request.names_file(id)) {
            Marked::None => Ok(Retired::Gone),
            Marked::Unread(why) => Err(self.unread(Some(404), why)),
            Marked::Files(ids) if ids.len() == 1 && self.request.is_production_yara() => {
                Ok(Retired::Left(format!(
                    "the Sigma rule and the YARA file {uuid} answered 404, and the tenant's YARA \
                 source holds {}, which carries the rule's marker: the default branch deploys \
                 the rule there as a YARA file, so it is production's",
                    ids.join(", ")
                )))
            }
            Marked::Files(ids) => Err(self.unread(
                Some(404),
                format!(
                    "the Sigma rule and the YARA file {uuid} answered 404, but the tenant's YARA \
                     source holds a file with the rule's marker, meta id = \"{uuid}\": {}. The \
                     recorded value is not its id, so nothing proves which copy it is",
                    ids.join(", ")
                ),
            )),
        }
    }

    /// Why *held* is not this rule's copy, so it is left: another source than the tenant's of
    /// its kind, or a YARA file without the marker its request requires.
    ///
    /// # Errors
    ///
    /// A tenant that sets no source of the kind proves nothing either way: the rule's failure,
    /// and the entry is kept, as a YARA file's `404` is on such a tenant.
    fn not_the_copy(&self, kind: Kind, held: &Held) -> Result<Option<String>, DeployError> {
        let (key, own) = match kind {
            Kind::Sigma => (
                "sigma_source_id",
                yara::kind_source(self.client.cx, "sigma_source_id")?,
            ),
            Kind::Yara => ("yara_source_id", yara::yara_source(self.client.cx)?),
        };
        let what = format!("HarfangLab {} {}", noun(kind), self.request.id());
        let Some(own) = own else {
            return Err(self.unread(
                Some(200),
                format!(
                    "{what} is not known to be in the tenant's source: neither `{key}` nor \
                     `source_id` is set, so nothing was deleted. Set `{key}`"
                ),
            ));
        };
        if held.source.as_deref() != Some(own.as_str()) {
            let found = held.source.as_deref().map_or_else(
                || "no source".to_owned(),
                |source| format!("source {source}"),
            );
            return Ok(Some(format!(
                "{what} is in {found}, not the tenant's `{key}` {own}"
            )));
        }
        let uuid = self.request.uuid();
        if kind == Kind::Yara
            && self.request.marker_required()
            && !marker_ids(&held.content)
                .iter()
                .any(|marker| marker == uuid)
        {
            return Ok(Some(format!(
                "{what} does not carry the marker of its rule, meta id = \"{uuid}\""
            )));
        }
        Ok(None)
    }

    /// A rule's failure for an answer that does not prove anything, under *status*.
    fn unread(&self, status: Option<u16>, why: String) -> DeployError {
        let failure = DeployFailure::new(RULE_LOOKUP_FAILED, why).with_field("platform", PLATFORM);
        self.left_for_the_next_run(DeployError::rule(match status {
            Some(status) => failure.with_status(status),
            None => failure,
        }))
    }

    /// A status that refused a read or a delete of *kind*. A `403` at a Sigma rule refuses the
    /// credential as a `401` does: the tenant's failure. At a YARA file it is the rule's, as the
    /// connectivity check reads it (harfanglab-1.0, "Setup checks"): a token may deploy Sigma
    /// rules alone, and its other copies are still deleted.
    fn refused(&self, kind: Kind, answer: &Answer, failed: &str) -> DeployError {
        let mut error = DeployError::from(self.client.http_error(answer, failed));
        error.failure.status = Some(answer.status);
        if answer.status == 403 && kind == Kind::Sigma {
            error.scope = DeployScope::Tenant;
            error.failure.code = "authentication_failed";
        }
        if error.scope == DeployScope::Rule {
            self.left_for_the_next_run(error)
        } else {
            error
        }
    }

    fn left_for_the_next_run(&self, mut error: DeployError) -> DeployError {
        let tenant = &self.client.cx.tenant.label.tenant;
        error.failure.message = format!(
            "{}; rule {:?} of tenant {tenant:?} is left for the next run",
            error.failure.message,
            self.request.id()
        );
        error
    }
}
