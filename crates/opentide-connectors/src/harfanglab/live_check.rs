//! `validate query --live` for a Sigma rule: a dry run of its create (harfanglab-1.0 1.45,
//! "Tenant check of a Sigma rule", #4608).
//!
//! The one write sent here is the `POST` to the Sigma endpoint of a [`SigmaCheck`], whose body is
//! always a dry run: a tenant ignores `dry_run` on `POST YaraFile/` and `PUT SigmaRule/{id}/`, so
//! neither is ever sent. A tenant of another version may ignore it there too and store the rule.
//! So until a tenant has shown that it honours it, the check reads its id before and after the
//! `POST` ([`SigmaChecks`]).
//!
//! Verus: out of scope (rule 3): a finite table of answers, tested row by row against the specification's

use opentide_compile::harfanglab::Kind;
use opentide_compile::harfanglab::live_check::SigmaCheck;

use super::{
    Client, ENTRY_CHARS, PLATFORM, is_rule_not_found, refused, setup, sigma_source, status_entry,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, LiveCheck, LiveValidator, QueryRequest, TenantContext};
use crate::error::ConnectorError;
use crate::transport::Method;
use opentide_compile::Json;

/// What the run knows of the tenant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Trust {
    /// It has not shown yet that it honours `dry_run`.
    Unproven,
    /// It accepted a dry run and stored nothing.
    Honours,
    /// It stored a check, or did not say whether it did: nothing more is sent to it.
    Halted,
}

/// One tenant's checks in a run, one after another.
#[derive(Debug)]
pub struct SigmaChecks<'a> {
    client: Client<'a>,
    trust: Trust,
}

/// What a read of the check id found.
enum Held {
    /// The tenant has no such rule.
    Free,
    /// It holds one: an earlier check was stored.
    Stored,
    /// It did not say.
    Unread(ConnectorError),
}

impl<'a> SigmaChecks<'a> {
    /// The checks of a run on the tenant of *cx*.
    pub fn new(cx: TenantContext<'a>) -> Self {
        Self {
            client: Client::new(cx),
            trust: Trust::Unproven,
        }
    }

    /// Checks *rule*: `Ok` when the tenant accepts it.
    ///
    /// # Errors
    ///
    /// [`ConnectorError::Refused`] when the tenant refuses the rule,
    /// [`ConnectorError::Inconclusive`] when its answer says nothing about it,
    /// [`ConnectorError::Authentication`] when it refuses the token, and
    /// [`ConnectorError::Setup`], which ends the run, when it stored the rule.
    pub async fn check(&mut self, rule: &SigmaCheck) -> Result<LiveCheck, ConnectorError> {
        match self.trust {
            Trust::Halted => Err(self.inconclusive(
                0,
                "the rule was not sent: the tenant did not say whether it stored an earlier \
                 check, so it gets no other",
                None,
            )),
            Trust::Honours => self.verdict(self.send(rule).await?),
            Trust::Unproven => {
                match self.held(rule).await {
                    Held::Free => {}
                    Held::Stored => {
                        self.trust = Trust::Halted;
                        return Err(self.stored(rule));
                    }
                    Held::Unread(error) => return Err(error),
                }
                let found = match self.send(rule).await {
                    Ok(answer) => self.verdict(answer),
                    Err(error) => Err(error),
                };
                // A token that may not write stored nothing.
                if let Err(ConnectorError::Authentication { .. } | ConnectorError::Cancelled) =
                    found
                {
                    return found;
                }
                match self.held(rule).await {
                    Held::Stored => {
                        self.trust = Trust::Halted;
                        Err(self.stored(rule))
                    }
                    Held::Free => {
                        if found.is_ok() {
                            self.trust = Trust::Honours;
                        }
                        found
                    }
                    Held::Unread(error) => {
                        self.trust = Trust::Halted;
                        // An accepted rule is only accepted once nothing was stored.
                        found.and(Err(error))
                    }
                }
            }
        }
    }

    /// The dry run: the one write a check sends.
    async fn send(&self, rule: &SigmaCheck) -> Result<Answer, ConnectorError> {
        let url = self.client.endpoint(Kind::Sigma)?;
        let request = self
            .client
            .request(Method::POST, &url)?
            .body(rule.body().to_compact().into_bytes());
        self.client.send(request).await
    }

    /// Reads the check id of *rule*.
    async fn held(&self, rule: &SigmaCheck) -> Held {
        let answer = match self.client.read_rule(Kind::Sigma, rule.id()).await {
            Ok(answer) => answer,
            Err(error) => return Held::Unread(error),
        };
        match answer.status {
            200 if holds(&answer, rule.id()) => Held::Stored,
            404 if is_rule_not_found(&answer) => Held::Free,
            401 | 403 => Held::Unread(self.forbidden(&answer)),
            status => Held::Unread(self.inconclusive(
                status,
                &format!(
                    "HarfangLab tenant {} did not say whether it holds the check's Sigma rule {} \
                     (HTTP {status})",
                    self.tenant(),
                    rule.id()
                ),
                Some(answer.text_head(500)),
            )),
        }
    }

    /// What the dry run's *answer* says of the rule.
    fn verdict(&self, answer: Answer) -> Result<LiveCheck, ConnectorError> {
        let status = answer.status;
        let refuse = |detail: Option<String>| {
            refused(
                self.client.cx,
                Some(status),
                format!(
                    "HarfangLab tenant {} refused the Sigma rule (HTTP {status})",
                    self.tenant()
                ),
                detail,
            )
        };
        match status {
            401 | 403 => return Err(self.forbidden(&answer)),
            200 | 201 => {
                if let Some(entry) = status_entry(&answer) {
                    return if entry.ok {
                        Ok(LiveCheck::default())
                    } else {
                        Err(refuse(entry.text))
                    };
                }
            }
            400 => {
                if let Some(said) = refusal(&answer) {
                    return Err(refuse(Some(said)));
                }
            }
            404 if is_rule_not_found(&answer) => {
                let said = answer
                    .quotable_json()
                    .and_then(|body| body.get("detail").map(Json::to_text));
                return Err(refuse(said));
            }
            _ => {}
        }
        Err(self.inconclusive(
            status,
            &format!(
                "HarfangLab tenant {} answered the check with HTTP {status}, which does not say \
                 whether it accepts the Sigma rule",
                self.tenant()
            ),
            Some(answer.text_head(500)),
        ))
    }

    fn tenant(&self) -> &str {
        &self.client.cx.tenant.label.tenant
    }

    fn inconclusive(&self, status: u16, message: &str, detail: Option<String>) -> ConnectorError {
        ConnectorError::inconclusive(PLATFORM, self.tenant(), status, message, detail)
    }

    /// The token may not check a rule: true of every rule alike, so the tenant's refusal.
    fn forbidden(&self, answer: &Answer) -> ConnectorError {
        let tenant = self.tenant();
        let status = answer.status;
        ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!(
                "HarfangLab tenant {tenant} refused the API token (HTTP {status}): a check needs \
                 the permission to create Sigma rules, as a deploy does"
            ),
        )
    }

    /// The tenant stored a check: the run ends, and the rule is the user's to delete.
    fn stored(&self, rule: &SigmaCheck) -> ConnectorError {
        setup(
            self.client.cx,
            format!(
                "HarfangLab tenant {} ignored the dry run and stored the check as the Sigma rule \
                 {id}, disabled. Delete the rule {id} on the tenant, and don't use --live with \
                 this HarfangLab version: 6.3.25 is the one known to honour the dry run",
                self.tenant(),
                id = rule.id()
            ),
        )
    }
}

/// Whether *answer* is the rule *id*. Any other object, such as a proxy's, is not the rule.
fn holds(answer: &Answer, id: &str) -> bool {
    answer
        .json()
        .and_then(|rule| {
            rule.get("id")
                .and_then(Json::as_str)
                .map(|held| held.eq_ignore_ascii_case(id))
        })
        .unwrap_or_default()
}

/// The messages of a `400`: `{"content": "<compiler message>"}` or `{"<member>": ["<message>", …]}`,
/// each after its member, the request's credentials masked. `None` for a page or an empty object.
fn refusal(answer: &Answer) -> Option<String> {
    let Some(Json::Object(members)) = answer.quotable_json() else {
        return None;
    };
    let said: Vec<String> = members
        .iter()
        .map(|(member, value)| {
            let text = match value {
                Json::Array(items) => {
                    let items: Vec<String> = items.iter().map(Json::to_text).collect();
                    items.join(" ")
                }
                other => other.to_text(),
            };
            format!("{member}: {text}")
        })
        .collect();
    (!said.is_empty()).then(|| said.join("; ").chars().take(ENTRY_CHARS).collect())
}

impl LiveValidator for super::HarfangLab {
    /// `request.text` as a whole Sigma document. The CLI checks a rule's block with
    /// [`SigmaChecks`] instead, compiled as deploy compiles it. Any other text (a YARA rule) is
    /// refused here, and nothing is sent.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move {
            let source = sigma_source(cx).ok_or_else(|| {
                setup(
                    cx,
                    "the tenant sets no sigma_source_id, so it takes no Sigma rule".to_owned(),
                )
            })?;
            let rule = SigmaCheck::of_document(&request.text, &source).map_err(|why| {
                refused(
                    cx,
                    None,
                    format!(
                        "HarfangLab checks a whole Sigma document on the tenant, and never a YARA \
                         rule: {why}"
                    ),
                    None,
                )
            })?;
            SigmaChecks::new(cx).check(&rule).await
        })
    }
}
