//! The body of a Sigma rule's tenant check (`validate query --live`, harfanglab-1.0 1.45,
//! "Tenant check of a Sigma rule", #4608): the rule's create as a dry run.
//!
//! A tenant honours `dry_run` on `POST SigmaRule/` alone. On `POST YaraFile/` and
//! `PUT SigmaRule/{id}/` it changes the tenant for real. So the check is a type, [`SigmaCheck`],
//! that holds a Sigma body with `dry_run: true` whatever built it, and the connector's one
//! request that sends it is the `POST` to the Sigma endpoint.
//!
//! Verus: out of scope (rule 3): six constant members, held by tests against the specification's body

use super::{
    DISPLAY, HarfangLabConfig, PLATFORM, StatusStrategy, document, hl_status, kind_source,
    refuse_sigma_name, sigma, sigma_source, typed, written_exclusions,
};
use crate::Context;
use crate::config::Tenant;
use crate::json::{Json, Object};
use crate::rule::{CompileCode, CompileError, Rule};
use document::{Origin, Sink};
use uuid::Uuid;

/// The name the check id of a rule is derived with.
const CHECK_NAME: &[u8] = b"opentide-live-check";

/// The id the check of the rule *uuid* is sent under, never the rule's own: a tenant that
/// ignored `dry_run` could then touch the rule in production. `None` when *uuid* is no UUID.
pub fn check_id(uuid: &str) -> Option<String> {
    let namespace = Uuid::parse_str(uuid).ok()?;
    Some(Uuid::new_v5(&namespace, CHECK_NAME).to_string())
}

/// The path of the rule's own id, which the Sigma document's `id` is written from.
const OWN_ID: [&str; 2] = ["metadata", "uuid"];

/// The document deploy sends, with *id* where the rule's own id is written.
struct UnderCheckId<'a> {
    id: &'a str,
    text: String,
    written: bool,
}

impl Sink for UnderCheckId<'_> {
    fn run(&mut self, text: &str, origin: Origin<'_>) {
        match origin {
            Origin::Copied { value, .. } | Origin::Escape { value, .. }
                if value.field == OWN_ID =>
            {
                if !self.written {
                    self.text.push_str(self.id);
                    self.written = true;
                }
            }
            _ => self.text.push_str(text),
        }
    }
}

/// A Sigma rule to check on a tenant: disabled, under its [`check_id`], with `dry_run: true`.
/// Its fields are private, so that no other body can be sent as a check.
#[derive(Debug, Clone, PartialEq)]
pub struct SigmaCheck {
    id: String,
    body: Json,
}

impl SigmaCheck {
    /// The check of *rule* on *tenant*: the body deploy sends there under `DISABLEMENT`, whatever
    /// the rule's status and action, with the exclusions that apply there.
    ///
    /// # Errors
    ///
    /// The rule has no Sigma block, or deploy could not compile it for the tenant.
    pub fn of_rule(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Self, CompileError> {
        let no_sigma = || {
            CompileError::new(
                CompileCode::MissingField,
                format!(
                    "{DISPLAY} checks a Sigma rule on the tenant, and the block has no `sigma`"
                ),
                None,
            )
        };
        let block = rule.block(PLATFORM).ok_or_else(no_sigma)?;
        let block: HarfangLabConfig = typed::read_block(block, PLATFORM, DISPLAY)?;
        refuse_sigma_name(rule, &block)?;
        let sigma_block = block.sigma.as_ref().ok_or_else(no_sigma)?;
        kind_source(sigma_source(tenant), "Sigma rules", "sigma_source_id")?;
        let id = check_id(&rule.uuid).ok_or_else(|| {
            CompileError::new(
                CompileCode::InvalidValue,
                format!("metadata.uuid `{}` is not a UUID", rule.uuid),
                None,
            )
            .at(&["metadata", "uuid"])
        })?;
        // Deploy's own body, which also refuses what deploy refuses.
        let body = sigma(
            rule,
            &block,
            sigma_block,
            tenant,
            StatusStrategy::Disablement,
        )?;
        let mut body = body.as_object().cloned().unwrap_or_default();
        let mut content = UnderCheckId {
            id: &id,
            text: String::new(),
            written: false,
        };
        let status = hl_status(&block.maturity);
        document::sigma::write(rule.node.node(), Some(status), &mut content)
            .filter(|()| content.written)
            .ok_or_else(|| {
                CompileError::failed(DISPLAY, "the block's Sigma rule cannot be written")
            })?;
        let content = written_exclusions(cx, rule, &content.text, &tenant.name)?.query;
        body.insert("content".into(), content.into());
        Ok(Self::new(id, body))
    }

    /// The check of a whole Sigma document, *text*, filed under the Sigma source *source*: the
    /// SDK's `validate_query`. The document's `id` is replaced as a rule's is.
    ///
    /// # Errors
    ///
    /// Why *text* is not one Sigma document, in words.
    pub fn of_document(text: &str, source: &str) -> Result<Self, String> {
        let document = opentide_schema::node::load(text).map_err(|error| error.to_string())?;
        let Some(Json::Object(mut document)) = document.root_node().map(Json::from_node) else {
            return Err("it is not a YAML mapping".to_owned());
        };
        for key in ["title", "logsource", "detection"] {
            if !document.contains_key(key) {
                return Err(format!("it has no `{key}`"));
            }
        }
        let id = document
            .get("id")
            .and_then(Json::as_str)
            .and_then(check_id)
            .unwrap_or_else(|| Uuid::new_v5(&Uuid::NAMESPACE_OID, text.as_bytes()).to_string());
        document.insert("id".into(), id.as_str().into());
        let title = document.get("title").map(Json::to_text).unwrap_or_default();
        let options = serde_saphyr::ser_options! {
            indent_step: 4,
            compact_list_indent: false,
            folded_wrap_chars: usize::MAX,
            min_fold_chars: usize::MAX,
        };
        let content = serde_saphyr::to_string_with_options(&Json::Object(document), options)
            .map_err(|error| error.to_string())?;
        let mut body = Object::new();
        body.insert("name".into(), title.into());
        body.insert("content".into(), content.into());
        body.insert("source_id".into(), source.into());
        body.insert("hl_status".into(), "experimental".into());
        body.insert("rule_confidence_override".into(), Json::Null);
        body.insert("rule_level_override".into(), Json::Null);
        Ok(Self::new(id, body))
    }

    /// Every check is built here: whatever *body* says, it is a dry run, of a disabled rule,
    /// under *id*.
    fn new(id: String, mut body: Object) -> Self {
        body.insert("id".into(), id.as_str().into());
        body.insert("enabled".into(), Json::Bool(false));
        body.insert("global_state".into(), "disabled".into());
        body.insert("block_on_agent".into(), Json::Bool(false));
        body.insert("quarantine_on_agent".into(), Json::Bool(false));
        body.insert("dry_run".into(), Json::Bool(true));
        Self {
            id,
            body: Json::Object(body),
        }
    }

    /// The check id: where a tenant that ignored `dry_run` would hold the rule.
    pub fn id(&self) -> &str {
        &self.id
    }

    /// The body of the `POST`.
    pub fn body(&self) -> &Json {
        &self.body
    }
}
