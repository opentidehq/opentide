//! What the deployers whose body is built from a tenant share: the writes a
//! deploy sends for one rule to one tenant, what the deployment state makes
//! of it (create, update or delete) and a tenant's settings.

use opentide_schema::platforms::PlatformKey;
use opentide_schema::tree::Node;

use crate::Context;
use crate::config::Tenant;
use crate::json::{Json, Object};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;

/// One request a deploy sends: its method, its URL (or, for a vendor SDK that
/// builds the URL itself, the REST path), and its body (`null` for none).
#[derive(Debug, Clone, PartialEq)]
pub struct Write {
    /// `POST`, `PUT`, `PATCH` or `DELETE`.
    pub method: &'static str,
    /// The URL, or the REST path for an SDK that builds the URL itself.
    pub url: String,
    /// The JSON body, `null` when the request has none.
    pub body: Json,
}

impl Write {
    /// A request.
    pub fn new(method: &'static str, url: impl Into<String>, body: Json) -> Self {
        Self {
            method,
            url: url.into(),
            body,
        }
    }

    /// `{"method", "url", "body"}`.
    pub fn to_json(&self) -> Json {
        let mut object = Object::new();
        object.insert("method".into(), self.method.into());
        object.insert("url".into(), self.url.clone().into());
        object.insert("body".into(), self.body.clone());
        Json::Object(object)
    }
}

/// The writes, in the order they are sent, as a JSON array.
pub fn writes_json(writes: &[Write]) -> Json {
    Json::Array(writes.iter().map(Write::to_json).collect())
}

/// What a dry run shows for a value a deploy learns only as it sends the
/// request: `<send-time:NAME>` (`minute`, `hour`, `timestamp`).
pub fn send_time(name: &str) -> String {
    format!("<send-time:{name}>")
}

/// What a dry run shows for a value a deploy reads from the tenant as it
/// sends (a Carbon Black watchlist and its id): `<tenant-read:NAME>`.
pub fn tenant_read(name: &str) -> String {
    format!("<tenant-read:{name}>")
}

/// What a dry run that reaches no tenant shows for a value the tenant's
/// `setup` gives: `<tenant:KEY>`.
pub fn tenant_value(key: &str) -> String {
    format!("<tenant:{key}>")
}

/// Whether `text` is a whole [`tenant_value`] placeholder.
pub fn is_tenant_value(text: &str) -> bool {
    text.strip_prefix("<tenant:")
        .and_then(|rest| rest.strip_suffix('>'))
        .is_some_and(|key| !key.is_empty() && !key.contains(['<', '>']))
}

/// What a deployer does for a rule on a tenant that records ids.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    /// No id is recorded: the rule is created.
    Create,
    /// The id recorded: the rule is updated (disabled included).
    Update(String),
    /// The id recorded, and the status is a DELETION: the rule is deleted.
    Delete(String),
}

/// The strategy of `status`, or a failure in `display`'s words that says why
/// the status has none.
pub fn strategy(
    cx: &Context<'_>,
    display: &str,
    status: &str,
) -> Result<StatusStrategy, CompileError> {
    cx.statuses
        .strategy(status)
        .map_err(|error| CompileError::failed(display, &error.to_string()))
}

/// The action for a rule with `status` whose recorded id on the tenant is
/// `known`: update (delete, for a DELETION) a recorded rule, create an
/// unrecorded one, and nothing (`None`) for a DELETION or DISABLEMENT status
/// without an id: nothing is known to exist there (`external_id_missing`).
pub fn action(
    cx: &Context<'_>,
    display: &str,
    status: &str,
    known: Option<&str>,
) -> Result<Option<Action>, CompileError> {
    let strategy = strategy(cx, display, status)?;
    Ok(match known {
        Some(id) if strategy == StatusStrategy::Deletion => Some(Action::Delete(id.to_owned())),
        Some(id) => Some(Action::Update(id.to_owned())),
        None if matches!(
            strategy,
            StatusStrategy::Deletion | StatusStrategy::Disablement
        ) =>
        {
            None
        }
        None => Some(Action::Create),
    })
}

/// A tenant's `setup` value at `key`.
pub fn setup<'t>(tenant: &'t Tenant, key: &str) -> Option<&'t Json> {
    tenant.setup_value(key)
}

/// A tenant's `name`.
pub fn tenant_name(tenant: &Tenant) -> &str {
    &tenant.name
}

/// A setup string, `""` when unset.
pub fn setup_text(tenant: &Tenant, key: &str) -> String {
    setup(tenant, key).map(Json::to_text).unwrap_or_default()
}

/// A tenant setup value that should be on or off and is not
/// ([`setup_switch`]). The text names the key.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum SwitchError {
    /// A `$NAME` placeholder, which is not resolved for the setting.
    #[error(
        "{key} is the placeholder {name:?}, which is not resolved for this setting: write true \
         or false"
    )]
    Placeholder {
        /// The setup key.
        key: String,
        /// The placeholder, as written.
        name: String,
    },
    /// Any other value that is not a boolean.
    #[error("{key} must be true or false, got {value:?}")]
    NotBoolean {
        /// The setup key.
        key: String,
        /// The value, as text.
        value: String,
    },
}

/// A tenant's on-or-off setup value at `key`: `default` when it is unset,
/// else the boolean it holds. Nothing else is on or off: `0`, `""`, `"no"`
/// and `"true"` are refused, and so is a `$NAME` placeholder, which a deploy
/// never resolves for these settings (only `ssl` is resolved, by the
/// connectors). The error names the key; callers wrap it in their platform's
/// [`CompileError`].
pub fn setup_switch(tenant: &Tenant, key: &str, default: bool) -> Result<bool, SwitchError> {
    match setup(tenant, key) {
        None => Ok(default),
        Some(Json::Bool(on)) => Ok(*on),
        Some(Json::Str(name)) if name.starts_with('$') => Err(SwitchError::Placeholder {
            key: key.to_owned(),
            name: name.clone(),
        }),
        Some(other) => Err(SwitchError::NotBoolean {
            key: key.to_owned(),
            value: other.to_text(),
        }),
    }
}

/// The tenants configured for `platform`, in their order.
pub fn tenants<'c>(cx: &'c Context<'_>, platform: &PlatformKey) -> &'c [Tenant] {
    cx.config.tenants(platform.as_str())
}

/// The tenant of `platform` named `name`.
pub fn tenant<'c>(cx: &'c Context<'_>, platform: &PlatformKey, name: &str) -> Option<&'c Tenant> {
    tenants(cx, platform)
        .iter()
        .find(|tenant| tenant_name(tenant) == name)
}

/// A string of the rule at `path` (`metadata.author`), not empty.
pub fn rule_text<'r>(rule: &'r Rule, path: &[&str]) -> Option<&'r str> {
    let mut value = &rule.data;
    for key in path {
        value = value.get(key)?;
    }
    value.as_str().filter(|text| !text.is_empty())
}

/// The rule's value at `path`, unless absent or `null`.
pub fn rule_value<'r>(rule: &'r Rule, path: &[&str]) -> Option<&'r Json> {
    let mut value = &rule.data;
    for key in path {
        value = value.get(key)?;
    }
    (!value.is_null()).then_some(value)
}

/// The rule's techniques it inherits through its detection model, or a
/// failure in `display`'s words whose message is the missing key, quoted.
pub fn inherited_techniques(
    cx: &Context<'_>,
    display: &str,
    rule: &Rule,
) -> Result<Vec<String>, CompileError> {
    crate::attack::techniques(cx.index, &rule.uuid)
        .map_err(|missing| CompileError::failed(display, &format!("{:?}", missing.0)))
}

/// The status a rule's platform `block` names, as the plan selects it: a
/// filled value as its text (`status: 1` is `"1"`), `None` when the block has
/// none, it is empty or a boolean ([`status_text`]). The one reader of a rule's `status` the routing, the
/// change lists and the platform compiles share (#3149, after #2936).
pub fn status(block: &Json) -> Option<String> {
    block.get("status").and_then(status_text)
}

/// A `status` value as [`status`] reads it: its text when filled. A boolean
/// is none (`status: true` names no status a writer means; the routing
/// reports the status missing, and the compiles refuse it at the field).
/// The rule is `opentide_workspace::fields::status_text`, which the
/// workspace's catalogue reads too.
pub fn status_text(status: &Json) -> Option<String> {
    opentide_workspace::fields::status_text(status)
}

/// A rule's `status` read from its YAML tree (a listing's node, not the
/// rule's JSON), as [`status_text`] reads it: the MCP and TUI listings read
/// it as the routing does (#3149).
pub fn node_status(status: Option<Node<'_>>) -> Option<String> {
    opentide_workspace::fields::status(status)
}

/// The strings of a list; nothing for anything else, and the items that are
/// not strings left out.
pub fn strings(value: Option<&Json>) -> Vec<String> {
    match value {
        Some(Json::Array(items)) => items
            .iter()
            .filter_map(|item| item.as_str().map(str::to_owned))
            .collect(),
        _ => Vec::new(),
    }
}

/// The items of a list, each as its text (`Json::to_text`: a string as it is,
/// anything else as the JSON it is); nothing for anything else than a list.
pub fn texts(value: Option<&Json>) -> Vec<String> {
    match value {
        Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
        _ => Vec::new(),
    }
}

/// The ATT&CK ids a platform sends, by one policy on every platform whose
/// block holds a list: the block's `own` techniques when it sets any (an empty
/// list is unset), otherwise those `rule` resolves through its objective.
/// Explicit beats inherited; the two are never merged. De-duplicated, in order.
pub fn platform_techniques(
    cx: &Context<'_>,
    display: &str,
    rule: &Rule,
    own: Vec<String>,
) -> Result<Vec<String>, CompileError> {
    pick_techniques(own, || inherited_techniques(cx, display, rule))
}

fn pick_techniques(
    own: Vec<String>,
    inherited: impl FnOnce() -> Result<Vec<String>, CompileError>,
) -> Result<Vec<String>, CompileError> {
    let chosen = if own.is_empty() { inherited()? } else { own };
    Ok(opentide_core::text::unique(chosen))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `strings` keeps the strings of a list; `texts` keeps every item, as
    /// the text a message or a body holds; neither reads anything but a list.
    #[test]
    fn strings_and_texts_read_a_list_and_nothing_else() {
        let list: Json = serde_json::from_str(r#"["a",1,null,true,"é"]"#).unwrap();
        assert_eq!(strings(Some(&list)), ["a", "é"]);
        assert_eq!(texts(Some(&list)), ["a", "1", "null", "true", "é"]);
        for other in [r#""a""#, "1", "null", r#"{"a":"b"}"#] {
            let value: Json = serde_json::from_str(other).unwrap();
            assert!(strings(Some(&value)).is_empty(), "{other}");
            assert!(texts(Some(&value)).is_empty(), "{other}");
        }
        assert!(strings(None).is_empty());
        assert!(texts(None).is_empty());
    }

    /// A listing's `status` node reads as the routing reads the JSON: a filled
    /// scalar is its text, a number too; no node, null, a boolean or an empty
    /// value name no status.
    #[test]
    fn a_node_status_is_the_text_of_a_filled_scalar() {
        let read = |yaml: &str| {
            let doc = opentide_schema::node::load(yaml).unwrap();
            node_status(doc.root_node().unwrap().get("status"))
        };
        assert_eq!(read("status: Testing").as_deref(), Some("Testing"));
        assert_eq!(read("status: 1").as_deref(), Some("1"));
        assert_eq!(read("status: \"\"").as_deref(), None);
        assert_eq!(read("status: true").as_deref(), None);
        assert_eq!(read("status: ~").as_deref(), None);
        assert_eq!(read("other: 1").as_deref(), None);
        assert_eq!(node_status(None), None);
    }

    /// A switch that is not a boolean is a variant naming the key, and reads
    /// as the message deploy has always given.
    #[test]
    fn a_switch_that_is_not_a_boolean_names_its_key() {
        let tenant = |value: Json| {
            let mut setup = Object::new();
            setup.insert("on".into(), value);
            Tenant {
                setup: Json::Object(setup),
                ..Tenant::default()
            }
        };
        assert_eq!(
            setup_switch(&tenant(Json::Bool(false)), "on", true),
            Ok(false)
        );
        assert_eq!(setup_switch(&Tenant::default(), "on", true), Ok(true));
        let placeholder = setup_switch(&tenant("$ON_é😀".into()), "on", true).unwrap_err();
        assert_eq!(
            placeholder,
            SwitchError::Placeholder {
                key: "on".to_owned(),
                name: "$ON_é😀".to_owned(),
            }
        );
        assert_eq!(
            placeholder.to_string(),
            "on is the placeholder \"$ON_é😀\", which is not resolved for this setting: write \
             true or false"
        );
        let text = setup_switch(&tenant("true".into()), "on", false).unwrap_err();
        assert!(matches!(text, SwitchError::NotBoolean { .. }), "{text:?}");
        assert_eq!(text.to_string(), "on must be true or false, got \"true\"");
    }

    #[test]
    fn the_blocks_techniques_win_and_are_deduplicated() {
        let own = vec!["T1059".to_owned(), "T1003".to_owned(), "T1059".to_owned()];
        let picked = pick_techniques(own, || Ok(vec!["T1562".to_owned()])).unwrap();
        assert_eq!(picked, ["T1059", "T1003"]);
    }

    #[test]
    fn an_empty_list_inherits_the_objectives_deduplicated() {
        let inherited = || {
            Ok(vec![
                "T1562".to_owned(),
                "T1562".to_owned(),
                "T1070".to_owned(),
            ])
        };
        assert_eq!(
            pick_techniques(Vec::new(), inherited).unwrap(),
            ["T1562", "T1070"]
        );
    }

    #[test]
    fn a_path_segment_escapes_separators_and_keeps_index_patterns() {
        let encoded = |value: &str| crate::path::seg(value).unwrap().to_string();
        assert_eq!(encoded("logs-*,x_y.z~"), "logs-*,x_y.z~");
        assert_eq!(encoded("a b/c?d#e%"), "a%20b%2Fc%3Fd%23e%25");
        assert_eq!(encoded("é"), "%C3%A9");
        // #2602: `\` separates segments in an `http(s)` path, as `/` does.
        assert_eq!(encoded("a\\..\\..\\x"), "a%5C..%5C..%5Cx");
    }

    #[test]
    fn placeholders_name_what_they_stand_for() {
        assert_eq!(send_time("minute"), "<send-time:minute>");
        assert_eq!(tenant_value("url"), "<tenant:url>");
        assert_eq!(tenant_read("watchlist"), "<tenant-read:watchlist>");
        assert!(is_tenant_value("<tenant:api>"));
        assert!(!is_tenant_value("<tenant:>"));
        assert!(!is_tenant_value("EU-1"));
        assert!(!is_tenant_value("<send-time:minute>"));
        assert!(!is_tenant_value("<tenant-read:watchlist>"));
    }

    #[test]
    fn a_write_is_method_url_and_body() {
        let write = Write::new("DELETE", "https://x/1", Json::Null);
        assert_eq!(
            writes_json(&[write]).to_compact(),
            r#"[{"method":"DELETE","url":"https://x/1","body":null}]"#
        );
    }
}
