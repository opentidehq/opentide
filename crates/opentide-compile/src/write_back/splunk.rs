//! Splunk's other kind, toward the repository: a search macro's managed
//! fields, written into its entry of the `[[macros]]` of
//! `platforms/splunk.toml` for that tenant (splunk-macros-1.0, "Drift";
//! drift 1.15, *Toward the repository*).
//!
//! The forward mapping this inverts is the connector's `Macro::from_entry`,
//! what deploy sends for an entry: each field as the entry states it, `args`
//! joined with commas, `iseval` as `1` or `0`, `sharing` through the ACL. So
//! each field writes back 1:1: the held text, the held list of argument
//! names (Splunk's `args` split at commas and trimmed), the held boolean, the
//! held sharing when it is one the file takes. What the file cannot say is
//! not expressible: `sharing` `user` (a private macro is refused by the
//! file), `disabled` (the entry's `enabled` says whether opentide deploys it,
//! a person's decision), the owner (always `nobody`), and the app, name and
//! arity, which are the identity.

use std::path::PathBuf;

use super::toml::{New, Op, Seg};
use super::{FileOp, Finding, Intent, Planner, State};
use crate::Json;

/// The app a tenant's saved searches run in when `setup.app` is unset.
const DEFAULT_APP: &str = "search";

/// Why an edit cannot be made: the code, the field, the reason.
type Refusal = (&'static str, Option<&'static str>, String);

fn text<'a>(json: &'a Json, key: &str) -> Option<&'a str> {
    json.get(key).and_then(Json::as_str)
}

/// `splunk.toml` as data, for finding the entry's place; the edit is made on
/// the text.
fn read(p: &Planner<'_>) -> Result<(PathBuf, Json), String> {
    let path = p.ws.root().join(opentide_workspace::splunk_macros::FILE);
    let bytes =
        p.ws.fs()
            .read(&path)
            .map_err(|error| format!("{} cannot be read: {error}", path.display()))?;
    let text = String::from_utf8(bytes).map_err(|_| format!("{} is not UTF-8", path.display()))?;
    let data: Json = ::toml::from_str(&text)
        .map_err(|error| format!("{} does not read: {}", path.display(), error.message()))?;
    Ok((path, data))
}

/// The identity a key names: `{app, name, arity}`.
fn identity(key: &Json) -> Option<(&str, &str, usize)> {
    let arity = usize::try_from(key.get("arity")?.as_i64()?).ok()?;
    Some((text(key, "app")?, text(key, "name")?, arity))
}

/// Whether *entry*, an enabled entry of the file, is the macro of `app`,
/// `name` and `arity` on *tenant*, whose saved searches run in *tenant_app*
/// (`None`: a placeholder the environment fills, unknown offline, so the
/// entry's own `app` alone can say no).
fn is_entry_of(
    entry: &Json,
    (app, name, arity): (&str, &str, usize),
    tenant: &str,
    tenant_app: Option<&str>,
) -> bool {
    let enabled = !matches!(entry.get("enabled"), Some(Json::Bool(false)));
    let arguments = entry
        .get("args")
        .and_then(Json::as_array)
        .map_or(0, Vec::len);
    let names_tenant = entry
        .get("tenants")
        .and_then(Json::as_array)
        .is_some_and(|tenants| tenants.iter().any(|held| held.as_str() == Some(tenant)));
    let in_app = match text(entry, "app") {
        Some(own) => own == app,
        None => tenant_app.is_none_or(|tenant_app| tenant_app == app),
    };
    enabled && names_tenant && text(entry, "name") == Some(name) && arguments == arity && in_app
}

/// The app the tenant's saved searches run in, as `splunk.toml` sets it:
/// `None` for a `$NAME` placeholder.
fn tenant_app(p: &Planner<'_>, tenant: &str) -> Option<String> {
    let tenants = opentide_workspace::splunk_macros::configured_tenants(
        p.ws.configuration().resolved.tree.node(),
    );
    let app = tenants
        .iter()
        .find(|held| held.name == tenant)
        .map_or("", |held| held.app.trim());
    if app.starts_with('$') {
        return None;
    }
    Some(if app.is_empty() { DEFAULT_APP } else { app }.to_owned())
}

/// A search macro's drifted fields.
pub(super) fn search_macro(p: &mut Planner<'_>, index: usize, finding: &Finding) {
    let (code, why) = match finding.state {
        State::Drifted => ("", ""),
        State::Missing => (
            "missing",
            "the macro is absent on the tenant; removing its entry is a person's decision",
        ),
        State::Lingering => (
            "lingering",
            "keeping it means choosing whether opentide deploys it, a person's decision",
        ),
        State::NotDeployed => ("not_deployed", "the cause may be lost deployment state"),
    };
    if !code.is_empty() {
        return p.report(index, code, why);
    }
    if finding.paths.is_empty() {
        return p.refuse(
            index,
            None,
            "no_field_identified",
            "the comparison found the macro drifted and names no field",
        );
    }
    let at = match place(p, finding) {
        Ok(found) => found,
        Err((code, field, reason)) => return p.refuse(index, field, code, reason),
    };
    for path in &finding.paths {
        match field_op(at.1, finding, path) {
            Ok(op) => p.out.intents.push(Intent {
                id: 0,
                findings: vec![index],
                file: at.0.clone(),
                op: FileOp::Toml(op),
                checks: Vec::new(),
            }),
            Err((code, reason)) => p.refuse(index, Some(path), code, reason),
        }
    }
}

/// Whether the merged configuration's `platforms.splunk.macros` is not the
/// workspace file's own (*own*, as read): another layer (a parent
/// instance's `splunk.toml`) sets them, and an array of a later layer
/// replaces the earlier one whole.
fn layered(p: &Planner<'_>, own: &Json) -> bool {
    let merged = p.ws.configuration().resolved.to_json();
    let merged = merged.pointer("/platforms/splunk/macros");
    let own = own
        .get("macros")
        .and_then(|macros| serde_json::to_value(macros).ok());
    merged != own.as_ref()
}

/// The file and the index of the entry of the finding's macro on its
/// tenant: exactly one enabled entry, for that tenant alone.
fn place(p: &Planner<'_>, finding: &Finding) -> Result<(PathBuf, usize), Refusal> {
    let Some(key) = identity(&finding.key) else {
        return Err((
            "bad_key",
            None,
            "the key names no app, name and arity".to_owned(),
        ));
    };
    let (file, data) = read(p).map_err(|why| ("no_file", None, why))?;
    if layered(p, &data) {
        return Err((
            "layered_entry",
            None,
            format!(
                "a configuration layer over {} sets its `[[macros]]`, which replace the file's, so an edit of the file would not be the entries that apply",
                opentide_workspace::splunk_macros::FILE
            ),
        ));
    }
    let app = tenant_app(p, &finding.tenant);
    let found: Vec<(usize, &Json)> = data
        .get("macros")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .enumerate()
        .filter(|(_, entry)| is_entry_of(entry, key, &finding.tenant, app.as_deref()))
        .collect();
    let (at, entry) = match found.as_slice() {
        [one] => *one,
        [] => {
            return Err((
                "no_entry",
                None,
                format!(
                    "no enabled macro entry `{}` with {} arguments for {} in splunk.toml",
                    key.1, key.2, finding.tenant
                ),
            ));
        }
        _ => {
            return Err((
                "duplicate_entry",
                None,
                format!("several enabled macro entries `{}`", key.1),
            ));
        }
    };
    let tenants: Vec<&str> = entry
        .get("tenants")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .filter_map(Json::as_str)
        .collect();
    if tenants != [finding.tenant.as_str()] {
        return Err((
            "shared_entry",
            None,
            format!(
                "the entry names {} tenants; writing it back for {} alone would split it, and 1.0 does not split an entry",
                tenants.len(),
                finding.tenant
            ),
        ));
    }
    Ok((file, at))
}

/// The edit of one field of the entry at *at*: the held value, written as
/// the entry states that field.
fn field_op(at: usize, finding: &Finding, field: &str) -> Result<Op, (&'static str, String)> {
    let value = reverse(field, finding.held.get(field))?;
    Ok(Op::set_or_add(
        vec![Seg::key("macros"), Seg::Index(at), Seg::key(field)],
        value,
    ))
}

/// The reverse mapping of one field: what the entry's key holds for the
/// tenant's *held* value of *field*, or why it cannot.
///
/// # Errors
///
/// The reason's code and words: a field the file does not manage
/// (`follows_enabled` for `disabled`, `not_managed` for the owner,
/// `no_reverse_mapping` for any other), a value the file cannot hold
/// (`outside_schema`), or no value held (`not_held`).
pub fn reverse(field: &str, held: Option<&Json>) -> Result<New, (&'static str, String)> {
    let not_held = || ("not_held", format!("the tenant holds no {field}"));
    match field {
        "definition" | "validation" | "errormsg" | "description" => {
            let value = held.and_then(Json::as_str).ok_or_else(not_held)?;
            // Trailing white space of a definition is not compared, and the
            // file's reader would keep it: it is not written.
            Ok(New::Text(if field == "definition" {
                value.trim_end().to_owned()
            } else {
                value.to_owned()
            }))
        }
        "args" => {
            let items = held.and_then(Json::as_array).ok_or_else(not_held)?;
            items
                .iter()
                .map(|item| item.as_str().map(|item| item.trim().to_owned()))
                .collect::<Option<Vec<String>>>()
                .map(New::Texts)
                .ok_or((
                    "outside_schema",
                    "an argument name is not a string".to_owned(),
                ))
        }
        "iseval" => match held {
            Some(Json::Bool(flag)) => Ok(New::Bool(*flag)),
            Some(Json::Null) => Err((
                "outside_schema",
                "the tenant's iseval is no Splunk boolean".to_owned(),
            )),
            _ => Err(not_held()),
        },
        "sharing" => match held.and_then(Json::as_str) {
            Some(sharing @ ("app" | "global")) => Ok(New::Text(sharing.to_owned())),
            Some(other) => Err((
                "outside_schema",
                format!(
                    "the tenant shares the macro as `{other}`; the file takes `app` or `global`, and a private macro cannot be called by the saved searches it is for"
                ),
            )),
            None => Err(not_held()),
        },
        "disabled" => Err((
            "follows_enabled",
            "whether opentide deploys the macro is the entry's `enabled`, a person's decision; a disabled stanza is enabled again by a deploy".to_owned(),
        )),
        "owner" => Err((
            "not_managed",
            "opentide writes every macro as `nobody`; the owner is not in the file".to_owned(),
        )),
        _ => Err((
            "no_reverse_mapping",
            format!("`{field}` has no reverse mapping to splunk.toml"),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each field the file manages maps its held value 1:1, as the entry
    /// states it; the others are refused with their own code.
    #[test]
    fn each_managed_field_maps_its_held_value_and_the_others_are_refused() {
        let held = Json::str("index=main ");
        assert_eq!(
            reverse("definition", Some(&held)),
            Ok(New::Text("index=main".to_owned()))
        );
        for field in ["validation", "errormsg", "description"] {
            assert_eq!(
                reverse(field, Some(&Json::str("x "))),
                Ok(New::Text("x ".to_owned())),
                "{field}"
            );
            assert_eq!(reverse(field, None).unwrap_err().0, "not_held");
        }
        assert_eq!(
            reverse(
                "args",
                Some(&Json::Array(vec![Json::str(" user"), Json::str("proc ")]))
            ),
            Ok(New::Texts(vec!["user".to_owned(), "proc".to_owned()]))
        );
        assert_eq!(
            reverse("args", Some(&Json::Array(vec![Json::Int(1)])))
                .unwrap_err()
                .0,
            "outside_schema"
        );
        assert_eq!(reverse("args", None).unwrap_err().0, "not_held");
        assert_eq!(
            reverse("iseval", Some(&Json::Bool(true))),
            Ok(New::Bool(true))
        );
        assert_eq!(
            reverse("iseval", Some(&Json::Bool(false))),
            Ok(New::Bool(false))
        );
        assert_eq!(
            reverse("iseval", Some(&Json::Null)).unwrap_err().0,
            "outside_schema"
        );
        assert_eq!(reverse("iseval", None).unwrap_err().0, "not_held");
        for sharing in ["app", "global"] {
            assert_eq!(
                reverse("sharing", Some(&Json::str(sharing))),
                Ok(New::Text(sharing.to_owned()))
            );
        }
        assert_eq!(
            reverse("sharing", Some(&Json::str("user"))).unwrap_err().0,
            "outside_schema"
        );
        assert_eq!(reverse("sharing", None).unwrap_err().0, "not_held");
        assert_eq!(
            reverse("disabled", Some(&Json::Bool(true))).unwrap_err().0,
            "follows_enabled"
        );
        assert_eq!(
            reverse("owner", Some(&Json::str("admin"))).unwrap_err().0,
            "not_managed"
        );
        assert_eq!(
            reverse("app", Some(&Json::str("x"))).unwrap_err().0,
            "no_reverse_mapping"
        );
    }

    /// The key is `{app, name, arity}`, the arity a count.
    #[test]
    fn a_key_is_app_name_and_arity() {
        let key = Json::object([
            ("app", Json::str("search")),
            ("name", Json::str("m")),
            ("arity", Json::Int(2)),
        ]);
        assert_eq!(identity(&key), Some(("search", "m", 2)));
        let negative = Json::object([
            ("app", Json::str("search")),
            ("name", Json::str("m")),
            ("arity", Json::Int(-1)),
        ]);
        assert_eq!(identity(&negative), None);
        assert_eq!(identity(&Json::Null), None);
    }

    /// The entry of a macro on a tenant: enabled, naming the tenant, of the
    /// name and argument count, in the app (its own, else the tenant's, which
    /// a placeholder leaves open).
    #[test]
    fn the_entry_of_a_macro_is_its_enabled_entry_for_the_tenant_in_its_app() {
        let entry = |extra: &str| -> Json {
            ::toml::from_str(&format!(
                "name = \"m\"\nargs = [\"a\"]\ndefinition = \"x\"\ntenants = [\"prod\"]\n{extra}"
            ))
            .unwrap()
        };
        let key = ("search", "m", 1);
        assert!(is_entry_of(&entry(""), key, "prod", Some("search")));
        assert!(is_entry_of(&entry(""), key, "prod", None));
        assert!(!is_entry_of(&entry(""), key, "prod", Some("other")));
        assert!(is_entry_of(
            &entry("app = \"search\""),
            key,
            "prod",
            Some("other")
        ));
        assert!(!is_entry_of(&entry("app = \"soc\""), key, "prod", None));
        assert!(!is_entry_of(&entry("enabled = false"), key, "prod", None));
        assert!(is_entry_of(&entry("enabled = true"), key, "prod", None));
        assert!(!is_entry_of(&entry(""), key, "dev", None));
        assert!(!is_entry_of(&entry(""), ("search", "m", 0), "prod", None));
        assert!(!is_entry_of(&entry(""), ("search", "n", 1), "prod", None));
    }
}
