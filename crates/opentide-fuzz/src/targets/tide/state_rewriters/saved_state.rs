//! `state` (#2776): the saved deployment state and what moves into it.
//!
//! The input is `<mode byte><rest>`; the mode (the byte modulo 5) says what
//! the rest is:
//!
//! | mode | the rest | what runs |
//! |------|----------|-----------|
//! | 0 | the text of a shard file | `Shard::from_file` and `Shard::load` |
//! | 1 | bytes a generator turns into a shard file | the same, on a file that mostly loads |
//! | 2 | the text of a rule file | `migrate::plan`, then `run::migrate` on it |
//! | 3 | bytes a generator turns into a rule file with vendor ids | the same |
//! | 4 | the text of a review window | `Window::parse` |
//!
//! What each checks: a shard that loads renders to a text that loads back as
//! itself, and rendering that again changes nothing; a migration that moves
//! ids leaves every one in the shard, strips only whole lines of the rule,
//! leaves a rule that plans to nothing more, and a second run does nothing;
//! a rule that cannot be migrated is left as it was.

use std::path::Path;

use arbitrary::Unstructured;
use opentide_workspace::fs::{MemoryFs, WriteFs};
use opentide_workspace::review::{WINDOW_POSITIVE, WINDOW_SHAPE, Window, window_text};
use opentide_workspace::state::SCHEMA_ID;
use opentide_workspace::state::migrate::run::{self, RuleOutcome};
use opentide_workspace::state::migrate::{self, Binding};
use opentide_workspace::state::shard::{ExternalId, Shard, state_dir};
use serde_json::{Map, Value, json};

use crate::input::{rest, text};
use crate::oracles;

/// The rule's UUID in every input that does not choose its own.
const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

/// The workspace folder in memory.
const WORKSPACE: &str = "/w";

/// The rules folder of that workspace.
const RULES: &str = "/w/objects/rules";

/// The rule file a migration reads.
const RULE: &str = "/w/objects/rules/fuzz.yaml";

/// The most a rule file or shard of an input may be: more only slows a run.
const MAX_TEXT: usize = 16 * 1024;

pub(super) fn state(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    mode(u).map(|_| ())
}

/// Runs the mode the first byte names and returns its name (what the tests
/// tell the modes apart by).
fn mode(u: &mut Unstructured<'_>) -> arbitrary::Result<&'static str> {
    Ok(match u.arbitrary::<u8>()? % 5 {
        // The bytes as they are: a BOM, CRLF and what is no UTF-8 reach the reader.
        0 => {
            shard(rest(u));
            "shard"
        }
        1 => {
            let file = shard_file(u)?;
            shard(file.as_bytes());
            "generated shard"
        }
        2 => {
            migration(text(u));
            "migration"
        }
        3 => {
            let rule = rule_file(u)?;
            migration(&rule);
            "generated migration"
        }
        _ => {
            window(text(u));
            "window"
        }
    })
}

// ---- The shard ----

/// The path of the shard of [`UUID`] in the workspace.
fn shard_path() -> std::path::PathBuf {
    state_dir(Path::new(WORKSPACE)).join(format!("{UUID}.json"))
}

/// Loads `file` as the shard of [`UUID`], both ways ([`Shard::from_file`] and
/// [`Shard::load`]), and when it loads, checks that it renders to itself.
/// Returns whether it was read: `false` for a file over [`MAX_TEXT`].
fn shard(file: &[u8]) -> bool {
    if file.len() > MAX_TEXT {
        return false;
    }
    let fs = MemoryFs::new();
    let path = shard_path();
    fs.write(&path, file);
    let from_file = Shard::from_file(&fs, &path, Some(UUID));
    let loaded = Shard::load(&fs, Path::new(WORKSPACE), UUID);
    // The two readers agree on the file; the plain read takes the name from
    // the file when none is expected.
    assert_eq!(
        from_file.as_ref().map(|shard| &shard.platforms).ok(),
        loaded.as_ref().map(|shard| &shard.platforms).ok(),
        "from_file and load read the same file differently"
    );
    // A file that loads for its name loads without one.
    let nameless = Shard::from_file(&fs, &path, None);
    if from_file.is_ok() {
        assert!(
            nameless.is_ok(),
            "loads for its name and not without: {nameless:?}"
        );
    }
    let Ok(shard) = from_file else {
        return true;
    };
    assert!(shard.exists, "a shard read from a file exists");
    for (platform, tenants) in &shard.platforms {
        assert!(!tenants.is_empty(), "{platform}: a platform with no tenant");
        for (tenant, id) in tenants {
            assert!(
                !tenant.is_empty() && tenant.trim() == tenant,
                "{platform}: the tenant {tenant:?} is not trimmed and not empty"
            );
            assert!(!id.trim().is_empty(), "{platform}.{tenant}: a blank id");
            assert_eq!(shard.get(platform, tenant), Some(id.as_str()));
        }
    }
    renders_to_itself(&shard);
    sysdig_bindings(&shard);
    true
}

/// What a loaded shard's Sysdig bindings hold (`state::sysdig`): a binding
/// read is a binding that `set_sysdig` writes back as it was, and `unbind`
/// removes it with its object, so setting the id again brings nothing back.
fn sysdig_bindings(shard: &Shard) {
    let Some(tenants) = shard.platforms.get("sysdig") else {
        return;
    };
    for (tenant, id) in tenants {
        let Some(binding) = shard.sysdig_binding(tenant) else {
            continue;
        };
        assert_eq!(&binding.id, id, "{tenant}: the binding names another id");
        assert_eq!(
            shard.sysdig_recorded(tenant).as_ref(),
            Some(&binding.recorded)
        );
        let mut again = shard.clone();
        assert_eq!(again.set_sysdig(tenant, &binding).as_ref(), Ok(id));
        assert_eq!(again.sysdig_binding(tenant).as_ref(), Some(&binding));
        assert_eq!(again.unbind("sysdig", tenant).as_ref(), Some(id));
        assert_eq!(again.sysdig_binding(tenant), None);
        assert_eq!(again.get("sysdig", tenant), None);
        // A bare id with no object is not a binding.
        let _ = again.set("sysdig", tenant, &ExternalId::Text(id.clone()));
        assert_eq!(again.sysdig_binding(tenant), None);
        assert!(
            again.render().is_err(),
            "{tenant}: a bare Sysdig id was written"
        );
    }
}

/// `shard` rendered, written and read again is `shard`, and its render is
/// the render of what was read.
fn renders_to_itself(shard: &Shard) -> String {
    let reads = |rendered: &String| -> Result<Shard, String> {
        let fs = MemoryFs::new();
        fs.write(&shard.path, rendered.as_str());
        Shard::from_file(&fs, &shard.path, Some(&shard.object_uuid))
            .map_err(|error| format!("{}: {}", error.code, error.message))
    };
    oracles::round_trip(
        reads,
        |shard: &Shard| shard.render().map_err(|error| error.to_string()),
        shard,
    );
    let rendered = shard.render().unwrap_or_default();
    assert!(
        rendered.ends_with('\n') && !rendered.ends_with("\n\n"),
        "a render ends in one line break: {rendered:?}"
    );
    oracles::idempotent(
        |text: &String| match reads(text).map(|shard| shard.render()) {
            Ok(Ok(again)) => again,
            other => panic!("a render does not read and render again: {other:?}"),
        },
        &rendered,
    );
    rendered
}

/// What a generated shard's pieces are drawn from: a name, a tenant, an id,
/// each often valid and sometimes not.
const PLATFORMS: &[&str] = &[
    "sentinel_one",
    "crowdstrike",
    "splunk",
    "",
    "Sentinel_One",
    "sysdig",
];

/// A Sysdig rule's id: a canonical decimal integer, mostly.
const SYSDIG_IDS: &[&str] = &["1", "42", "123456789", "0", "007", " 7 ", "x", ""];

/// A Sysdig binding's names (a rule's, and the rule a replacement retires).
const SYSDIG_NAMES: &[&str] = &["Terminal shell in container", "Tuned rule", " ", ""];
const TENANTS: &[&str] = &["prod", "dev", "eu west", " padded ", "", "é"];
const IDS: &[&str] = &[
    "1",
    "0",
    "123456789012345678",
    "0123",
    "a1b2c3d4e5f60718293a4b5c6d7e8f90",
    "A1B2C3D4E5F60718293A4B5C6D7E8F90",
    "not an id",
    "",
    " 7 ",
];

/// One of `pool`, or a string drawn from the bytes.
fn pick(u: &mut Unstructured<'_>, pool: &[&str]) -> arbitrary::Result<String> {
    Ok(if u.ratio(7, 8)? {
        (*u.choose(pool)?).to_owned()
    } else {
        let text: String = u.arbitrary()?;
        text.chars().take(24).collect()
    })
}

/// A Sysdig binding object (`state::sysdig::read`): the id, the name, the
/// policies, and now and then a tuning, a replacement or a key it does not
/// read, each often valid and sometimes not.
fn sysdig_binding(u: &mut Unstructured<'_>) -> arbitrary::Result<Value> {
    let mut object = Map::new();
    if u.ratio(15, 16)? {
        object.insert("id".into(), Value::String(pick(u, SYSDIG_IDS)?));
    }
    if u.ratio(15, 16)? {
        object.insert("name".into(), Value::String(pick(u, SYSDIG_NAMES)?));
    }
    if u.ratio(15, 16)? {
        let mut policies = Vec::new();
        for _ in 0..u.int_in_range(0..=3)? {
            policies.push(match u.int_in_range(0..=7)? {
                0 => json!(0),
                1 => json!("7"),
                _ => json!(u.int_in_range(1..=9)?),
            });
        }
        object.insert("policies".into(), Value::Array(policies));
    }
    if u.ratio(1, 4)? {
        object.insert("tuning".into(), json!(u.ratio(7, 8)?));
    }
    if u.ratio(1, 4)? {
        if u.ratio(7, 8)? {
            object.insert("replaces".into(), Value::String(pick(u, SYSDIG_IDS)?));
        }
        if u.ratio(7, 8)? {
            object.insert(
                "replaces_name".into(),
                Value::String(pick(u, SYSDIG_NAMES)?),
            );
        }
        if u.ratio(1, 4)? {
            object.insert("replaces_tuning".into(), json!(u.ratio(7, 8)?));
        }
    }
    if u.ratio(1, 32)? {
        object.insert("note".into(), json!(1));
    }
    Ok(Value::Object(object))
}

/// A shard file from the bytes: its schema, its UUID, its platforms (a few
/// tenants each, with ids as strings, integers or something else), and keys
/// of its own that a version does not read.
fn shard_file(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    let mut platforms = Map::new();
    for _ in 0..u.int_in_range(0..=3)? {
        let mut tenants = Map::new();
        for _ in 0..u.int_in_range(0..=3)? {
            let id = match u.int_in_range(0..=9)? {
                // A Sysdig platform's bindings are objects (deployment-state
                // 1.13), drawn for any platform: only `sysdig` reads them.
                9 => sysdig_binding(u)?,
                0 => json!(u.arbitrary::<i64>()?),
                1 => Value::Null,
                2 => json!(u.arbitrary::<bool>()?),
                3 => json!([pick(u, IDS)?]),
                _ => Value::String(pick(u, IDS)?),
            };
            tenants.insert(pick(u, TENANTS)?, id);
        }
        let tenants = if u.ratio(1, 16)? {
            Value::Array(Vec::new())
        } else {
            Value::Object(tenants)
        };
        platforms.insert(pick(u, PLATFORMS)?, tenants);
    }
    let mut root = Map::new();
    if u.ratio(15, 16)? {
        root.insert("schema".into(), json!(SCHEMA_ID));
    }
    if u.ratio(15, 16)? {
        let uuid = if u.ratio(15, 16)? {
            UUID.to_owned()
        } else {
            pick(u, &[])?
        };
        root.insert("object_uuid".into(), Value::String(uuid));
    }
    if u.ratio(15, 16)? {
        root.insert("platforms".into(), Value::Object(platforms));
    }
    for _ in 0..u.int_in_range(0..=2)? {
        let key = pick(u, &["note", "extra", "schema_version"])?;
        root.insert(key, json!(u.arbitrary::<String>()?));
    }
    Ok(Value::Object(root).to_string())
}

// ---- The migration ----

/// The lines of `text`, each with its line break.
fn lines(text: &str) -> Vec<&str> {
    text.split_inclusive('\n').collect()
}

/// `inner` is `outer` with whole lines taken out: every line of `inner`
/// appears in `outer`, in order.
fn without_whole_lines(outer: &str, inner: &str) -> bool {
    let mut outer = lines(outer).into_iter();
    lines(inner)
        .into_iter()
        .all(|line| outer.any(|o| o == line))
}

/// `migrate::plan` on a rule file, then `run::migrate` on a workspace that
/// holds it. Returns whether it was read: `false` for a rule over [`MAX_TEXT`].
fn migration(rule: &str) -> bool {
    if rule.len() > MAX_TEXT {
        return false;
    }
    let (ids, edited) = migrate::plan(Path::new(RULE), rule);
    let mut pairs: Vec<(&str, &str)> = ids
        .bindings
        .iter()
        .map(|binding| (binding.platform.as_str(), binding.tenant.as_str()))
        .collect();
    let bound = pairs.len();
    pairs.sort_unstable();
    pairs.dedup();
    assert_eq!(pairs.len(), bound, "a tenant is bound twice: {ids:?}");
    let Some(edited) = edited else {
        // Nothing to move, or it cannot be edited and says why.
        if ids.errors.is_empty() {
            assert!(
                ids.removed.is_empty() || ids.bindings.is_empty() || !rule.contains("rule_id"),
                "ids found, no edit and no error: {ids:?}"
            );
        }
        return true;
    };
    assert!(ids.errors.is_empty(), "an edit and a failure: {ids:?}");
    assert!(!ids.removed.is_empty(), "an edit that removes nothing");
    assert_eq!(ids.spans.len(), ids.removed.len(), "{ids:?}");
    assert!(
        edited.len() < rule.len(),
        "the edit is not shorter than the rule"
    );
    assert!(
        without_whole_lines(rule, &edited),
        "the edit changed a line it did not remove:\n{rule:?}\n{edited:?}"
    );
    let (again, more) = migrate::plan(Path::new(RULE), &edited);
    assert!(
        again.removed.is_empty() && more.is_none(),
        "the stripped rule still holds ids: {again:?}"
    );
    // What it should move, read from the rule apart from the plan: the ids of
    // the platforms that keep them, by tenant.
    let mut planned: Vec<(String, String, String)> = ids
        .bindings
        .iter()
        .filter(|binding| MOVES_IDS.contains(&binding.platform.as_str()))
        .map(|b| (b.platform.clone(), b.tenant.clone(), b.stored.clone()))
        .collect();
    planned.sort();
    let mut wanted = expected_bindings(rule);
    wanted.sort();
    assert_eq!(
        planned, wanted,
        "the plan moves other ids than the rule holds:\n{rule:?}"
    );
    migrates(rule, &ids.bindings, &edited);
    true
}

/// The platforms whose ids move into a shard, written out here and not read
/// from the product (`migrated_platform`, the registry's platforms that keep
/// ids): the model must not share the list it checks. The fixed layout is the
/// migration's documented one (`docs/cli/deploy.md`: the eight platforms that
/// keep ids in shards, #4024).
const MOVES_IDS: [&str; 8] = [
    "sentinel_one",
    "crowdstrike",
    "sysdig",
    "bitdefender",
    "graylog",
    "exabeam",
    "google_secops",
    "datadog",
];

/// The ids a rule holds for the platforms that keep them in a shard: for each
/// `configurations.<platform>` of those, each `rule_id::<tenant>` key and each
/// tenant of a `rule_id` or `rule_id_bundle` mapping, with its id as the text
/// the shard stores (a string as it is, an integer as its decimal digits).
/// Only what the plan accepts is listed, so the caller compares them when the
/// plan found no failure.
fn expected_bindings(rule: &str) -> Vec<(String, String, String)> {
    use opentide_schema::node;
    use opentide_schema::tree::Value;
    let mut found = Vec::new();
    let Ok(document) = node::load_keeping_repeated_keys(rule) else {
        return found;
    };
    let Some(Value::Map(root)) = document.root_node().map(|root| root.value()) else {
        return found;
    };
    let scalar = |value: &Value<'_>| match value {
        Value::Str(text) => Some(text.to_string()),
        Value::Int(number) => Some(number.to_string()),
        _ => None,
    };
    for blocks in root
        .iter()
        .filter(|entry| entry.key.as_str() == Some("configurations"))
    {
        let Value::Map(platforms) = blocks.value.value() else {
            continue;
        };
        for platform in platforms {
            let name = platform.key.to_string();
            if !MOVES_IDS.contains(&name.as_str()) {
                continue;
            }
            let Value::Map(keys) = platform.value.value() else {
                continue;
            };
            for entry in keys {
                let Some(key) = entry.key.as_str() else {
                    continue;
                };
                if let Some(tenant) = key.strip_prefix("rule_id::") {
                    if let Some(id) = scalar(&entry.value.value()) {
                        found.push((name.clone(), tenant.trim().to_owned(), id));
                    }
                } else if matches!(key, "rule_id" | "rule_id_bundle")
                    && let Value::Map(tenants) = entry.value.value()
                {
                    for tenant in tenants {
                        if let (Some(tenant_name), Some(id)) =
                            (tenant.key.as_str(), scalar(&tenant.value.value()))
                        {
                            found.push((name.clone(), tenant_name.trim().to_owned(), id));
                        }
                    }
                }
            }
        }
    }
    found
}

/// Runs the migration over a workspace of that one rule.
fn migrates(rule: &str, bindings: &[Binding], edited: &str) -> usize {
    let fs = MemoryFs::new();
    fs.write(RULE, rule);
    migrates_in(&fs, rule, bindings, edited)
}

/// [`migrates`] over `fs`, which holds the rule at [`RULE`]. Returns how many
/// rules the run migrated.
fn migrates_in<F: WriteFs>(fs: &F, rule: &str, bindings: &[Binding], edited: &str) -> usize {
    let mut migrated = 0;
    let migration = run::migrate(fs as &dyn WriteFs, Path::new(WORKSPACE), Path::new(RULES));
    let after = fs.read(Path::new(RULE)).unwrap_or_default();
    for report in &migration.rules {
        match &report.outcome {
            RuleOutcome::Migrated {
                bindings: moved,
                shard,
                ..
            } => {
                migrated += 1;
                assert_eq!(after, edited.as_bytes(), "the rule is not the planned edit");
                assert!(
                    moved.is_empty() || shard.is_some(),
                    "ids moved to no shard: {report:?}"
                );
                let Some(uuid) = &report.uuid else {
                    continue;
                };
                let kept = Shard::load(fs, Path::new(WORKSPACE), uuid);
                for binding in moved {
                    let held = kept
                        .as_ref()
                        .ok()
                        .and_then(|shard| shard.get(&binding.platform, &binding.tenant));
                    assert_eq!(
                        held,
                        Some(binding.stored.as_str()),
                        "{binding:?} was removed from the rule and is not in the shard"
                    );
                    assert!(
                        bindings.contains(binding),
                        "{binding:?} was moved and never planned"
                    );
                }
            }
            RuleOutcome::Failed(_) => {
                assert_eq!(after, rule.as_bytes(), "a rule that failed was changed");
            }
            RuleOutcome::WriteFailed { message, .. } => {
                panic!("a write to memory failed: {message}");
            }
            _ => {}
        }
    }
    // A second run finds nothing more to move.
    let second = run::migrate(fs as &dyn WriteFs, Path::new(WORKSPACE), Path::new(RULES));
    assert!(
        second.ids == 0
            && second
                .rules
                .iter()
                .all(|report| !matches!(report.outcome, RuleOutcome::Migrated { .. })),
        "a second migration moved ids: {second:?}"
    );
    migrated
}

/// What a generated rule's lines are drawn from.
const RULE_PLATFORMS: &[&str] = &["sentinel_one", "crowdstrike", "sentinel", "splunk", "yes"];
const RULE_TENANTS: &[&str] = &["prod", "dev", "a b", "'quoted'", "\"dq\"", "1", ""];
const RULE_IDS: &[&str] = &[
    "12345",
    "'12345'",
    "\"678\"",
    "0",
    "-3",
    "a1b2c3d4e5f60718293a4b5c6d7e8f90",
    "abc",
    "null",
    "[1, 2]",
    "{a: 1}",
    "1.5",
    "true",
    "",
    "|\n        99\n",
];

/// A rule file with vendor ids written as the legacy forms: the one-tenant
/// key `rule_id::<tenant>`, the `rule_id` and `rule_id_bundle` maps, flow
/// style, comments, CRLF, in a few platform blocks.
fn rule_file(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    let eol = if u.ratio(1, 8)? { "\r\n" } else { "\n" };
    let uuid = match u.int_in_range(0..=5)? {
        0 => "12345".to_owned(),
        1 => "not-a-uuid".to_owned(),
        2 => UUID.to_uppercase(),
        _ => UUID.to_owned(),
    };
    let mut out =
        format!("name: Rule{eol}metadata:{eol}  uuid: {uuid}{eol}  schema: rule::1.1{eol}");
    if u.ratio(1, 8)? {
        out.push_str("# a comment before the blocks");
        out.push_str(eol);
    }
    out.push_str("configurations:");
    out.push_str(eol);
    for _ in 0..u.int_in_range(0..=3)? {
        let platform = pick_plain(u, RULE_PLATFORMS)?;
        out.push_str(&format!("  {platform}:{eol}"));
        for _ in 0..u.int_in_range(0..=4)? {
            let tenant = pick_plain(u, RULE_TENANTS)?;
            let id = pick_plain(u, RULE_IDS)?;
            match u.int_in_range(0..=6)? {
                0 | 1 => out.push_str(&format!("    rule_id::{tenant}: {id}{eol}")),
                2 => out.push_str(&format!("    rule_id:{eol}      {tenant}: {id}{eol}")),
                3 => out.push_str(&format!(
                    "    rule_id_bundle:{eol}      {tenant}: {id}{eol}      other: 7{eol}"
                )),
                4 => out.push_str(&format!("    rule_id: {{{tenant}: {id}}}{eol}")),
                5 => out.push_str(&format!("    # kept{eol}    query: q # trailing{eol}")),
                _ => out.push_str(&format!("    rule_id: {id}{eol}")),
            }
        }
    }
    if u.ratio(1, 4)? {
        out.push_str(&format!("detection_model: x{eol}"));
    }
    Ok(out)
}

/// One of `pool`, or a short drawn string.
fn pick_plain(u: &mut Unstructured<'_>, pool: &[&str]) -> arbitrary::Result<String> {
    Ok(if u.ratio(15, 16)? {
        (*u.choose(pool)?).to_owned()
    } else {
        let text: String = u.arbitrary()?;
        text.chars().take(12).collect()
    })
}

// ---- The review window ----

/// `Window::parse` on a text: a window that parses is positive, in days,
/// hours or minutes, and parses again from how its parts are written.
/// Returns whether it parsed.
fn window(text: &str) -> bool {
    let _ = window_text(text);
    match Window::parse(text) {
        Ok(window) => {
            assert!(window.count > 0, "a window of zero: {window:?}");
            assert!(matches!(window.unit, 'd' | 'h' | 'm'), "{window:?}");
            let written = format!("{}{}", window.count, window.unit);
            assert_eq!(Window::parse(&written), Ok(window), "{written:?}");
            let seconds: u64 = match window.unit {
                'h' => 3600,
                'm' => 60,
                _ => 86_400,
            };
            let expected = window
                .count
                .checked_mul(seconds)
                .and_then(|seconds| i64::try_from(seconds).ok());
            assert_eq!(
                window.duration().map(|duration| duration.as_secs()),
                expected,
                "{window:?}"
            );
            assert!(!window.text().is_empty());
            true
        }
        Err(message) => {
            assert!(
                message == WINDOW_SHAPE || message == WINDOW_POSITIVE,
                "{message:?}"
            );
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use opentide_workspace::fs::FileSystem;

    use super::*;

    /// A shard file with one Sysdig binding, as a deploy writes it.
    fn sysdig_shard(binding: &Value) -> Vec<u8> {
        json!({
            "schema": SCHEMA_ID,
            "object_uuid": UUID,
            "platforms": { "sysdig": { "eu3": binding } },
        })
        .to_string()
        .into_bytes()
    }

    #[test]
    fn a_sysdig_binding_loads_and_is_held_to_its_oracle() {
        let binding = json!({ "id": "42", "name": "R", "policies": [2, 1] });
        assert!(shard(&sysdig_shard(&binding)));
        let fs = MemoryFs::new();
        fs.write(shard_path(), sysdig_shard(&binding));
        let loaded = Shard::load(&fs, Path::new(WORKSPACE), UUID).expect("a shard");
        assert_eq!(
            loaded.sysdig_recorded("eu3").map(|r| r.policies),
            Some(vec![1, 2])
        );
    }

    #[test]
    fn a_bare_sysdig_id_is_no_binding() {
        let fs = MemoryFs::new();
        fs.write(shard_path(), sysdig_shard(&json!("42")));
        assert!(Shard::load(&fs, Path::new(WORKSPACE), UUID).is_err());
        assert!(shard(&sysdig_shard(&json!("42"))));
    }

    #[test]
    fn the_spread_draws_sysdig_bindings_that_load() {
        let mut loaded = 0;
        for seed in 0..600u32 {
            let bytes: Vec<u8> = (0..512u32)
                .map(|i| {
                    u8::try_from(
                        (seed
                            .wrapping_mul(2_654_435_761)
                            .wrapping_add(i.wrapping_mul(40_503))
                            >> 8)
                            & 0xff,
                    )
                    .unwrap_or(0)
                })
                .collect();
            let mut u = Unstructured::new(&bytes);
            let Ok(file) = shard_file(&mut u) else {
                continue;
            };
            let fs = MemoryFs::new();
            fs.write(shard_path(), file.as_bytes());
            if let Ok(shard) = Shard::load(&fs, Path::new(WORKSPACE), UUID)
                && shard.platforms.get("sysdig").is_some_and(|tenants| {
                    tenants.keys().any(|t| shard.sysdig_binding(t).is_some())
                })
            {
                loaded += 1;
            }
        }
        assert!(loaded > 0, "no generated shard held a Sysdig binding");
    }

    #[test]
    fn a_valid_rule_migrates_into_its_shard() {
        let rule = format!(
            "name: R\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.1\nconfigurations:\n  \
             sentinel_one:\n    rule_id::prod: 12345\n    query: q\n"
        );
        migration(&rule);
    }

    #[test]
    fn the_expected_bindings_are_read_from_each_key_form() {
        let rule = format!(
            "name: R\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.1\nconfigurations:\n  \
             sentinel_one:\n    rule_id::prod: 12345\n    rule_id_bundle:\n      eu: 7\n  \
             crowdstrike:\n    rule_id:\n      us: a1b2c3d4e5f60718293a4b5c6d7e8f90\n  \
             sentinel:\n    rule_id::x: 5\n"
        );
        let mut got = expected_bindings(&rule);
        got.sort();
        let want = [
            ("crowdstrike", "us", "a1b2c3d4e5f60718293a4b5c6d7e8f90"),
            ("sentinel_one", "eu", "7"),
            ("sentinel_one", "prod", "12345"),
        ];
        let want: Vec<(String, String, String)> = want
            .iter()
            .map(|(a, b, c)| ((*a).to_owned(), (*b).to_owned(), (*c).to_owned()))
            .collect();
        assert_eq!(got, want);
        migration(&rule);
    }

    #[test]
    fn the_window_forms_parse() {
        for text in [
            "90d",
            "12h",
            "30m",
            "90",
            " 7d ",
            "0",
            "d",
            "9999999999999999999d",
        ] {
            window(text);
        }
    }

    #[test]
    fn a_shard_that_is_not_json_is_refused() {
        shard(b"not json");
        shard(b"{}");
        shard(b"\xef\xbb\xbf{}");
        shard(b"{\"a\": \xff}");
    }

    /// Bytes for a target: its first byte is the mode, then a long run of one byte.
    fn input(mode: u8, fill: u8, len: usize) -> Vec<u8> {
        let mut data = vec![fill; len];
        data[0] = mode;
        data
    }

    /// How many bytes of `data` the target `state` left unread.
    fn left_unread(data: &[u8]) -> usize {
        let mut u = Unstructured::new(data);
        state(&mut u).expect("a long input is read");
        u.len()
    }

    #[test]
    fn the_modes_take_the_rest_or_draw_what_they_need() {
        // 0, 2 and 4 read the rest of the input as text: nothing is left. 1 and 3 draw a
        // shard file and a rule file from the bytes, and leave the rest of a long input.
        for mode in [0u8, 2, 4] {
            assert_eq!(left_unread(&input(mode, b'a', 4000)), 0, "mode {mode}");
        }
        for mode in [1u8, 3] {
            assert!(left_unread(&input(mode, 0x41, 4000)) > 0, "mode {mode}");
        }
        // The mode is the byte modulo 5: 5 is 0, 6 is 1, 8 is 3, 9 is 4.
        assert_eq!(left_unread(&input(5, b'a', 4000)), 0);
        assert!(left_unread(&input(6, 0x41, 4000)) > 0);
        assert!(left_unread(&input(8, 0x41, 4000)) > 0);
        assert_eq!(left_unread(&input(9, b'a', 4000)), 0);
        assert_eq!(left_unread(&input(255, b'a', 4000)), 0);
    }

    #[test]
    fn a_generated_shard_is_json_whose_platforms_and_ids_come_from_the_pools() {
        let (mut platforms, mut tenants, mut ids) =
            (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        for seed in 0..60u8 {
            let data: Vec<u8> = (0..400u32)
                .map(|at| u8::try_from((at * 31 + u32::from(seed) * 7919) % 256).unwrap_or(0))
                .collect();
            // A drawn UUID asks the bytes for a member of an empty pool: that input is
            // unreadable, not a shard.
            let Ok(file) = shard_file(&mut Unstructured::new(&data)) else {
                continue;
            };
            let value: Value = serde_json::from_str(&file).expect("a shard file is JSON");
            let Value::Object(root) = value else {
                panic!("not an object: {file}");
            };
            if let Some(Value::Object(found)) = root.get("platforms") {
                for (platform, tenant_map) in found {
                    platforms.insert(platform.clone());
                    if let Value::Object(tenant_map) = tenant_map {
                        for (tenant, id) in tenant_map {
                            tenants.insert(tenant.clone());
                            if let Value::String(id) = id {
                                ids.insert(id.clone());
                            }
                        }
                    }
                }
            }
        }
        for want in ["sentinel_one", "crowdstrike", "splunk"] {
            assert!(platforms.contains(want), "{platforms:?}");
        }
        for want in ["prod", "dev"] {
            assert!(tenants.contains(want), "{tenants:?}");
        }
        assert!(ids.contains("123456789012345678"), "{ids:?}");
    }

    #[test]
    fn pick_takes_from_the_pool_and_sometimes_from_the_bytes() {
        let pool = ["alpha", "beta"];
        // A byte that draws the pool (7 in 8) takes its member.
        let mut u = Unstructured::new(&[0, 0, 0, 0]);
        assert_eq!(pick(&mut u, &pool).unwrap(), "alpha");
        let mut u = Unstructured::new(&[0, 1, 0, 0]);
        assert_eq!(pick(&mut u, &pool).unwrap(), "beta");
        // A byte that draws from the bytes takes up to 24 characters of a string.
        let mut data = vec![255u8];
        data.extend(b"abcdefghij".repeat(6));
        let drawn = pick(&mut Unstructured::new(&data), &pool).unwrap();
        assert_eq!(drawn, "abcdefghijabcdefghijabcd", "cut at 24 characters");
    }

    #[test]
    fn a_shard_over_the_limit_is_not_read() {
        assert!(shard(b"{}"));
        assert!(shard(&vec![b' '; MAX_TEXT]));
        assert!(!shard(&vec![b' '; MAX_TEXT + 1]));
        // The limit is 16 KiB, not a product of other numbers.
        assert!(shard(&vec![b' '; 16_384]));
        assert!(!shard(&vec![b' '; 16_385]));
    }

    #[test]
    fn a_rule_over_the_limit_is_not_read() {
        let padded = |len: usize| format!("{}\n", "#".repeat(len - 1));
        assert!(migration(&padded(2)));
        assert!(migration(&padded(16_384)));
        assert!(!migration(&padded(16_385)));
        assert!(migration(&migratable_rule()));
    }

    #[test]
    fn each_mode_runs_what_its_byte_names() {
        let names = [
            (0u8, "shard"),
            (1, "generated shard"),
            (2, "migration"),
            (3, "generated migration"),
            (4, "window"),
            (5, "shard"),
            (7, "migration"),
            (254, "window"),
        ];
        for (byte, name) in names {
            let data = input(byte, 0x41, 4000);
            assert_eq!(mode(&mut Unstructured::new(&data)).unwrap(), name, "{byte}");
        }
    }

    #[test]
    fn the_window_check_says_whether_the_text_parsed() {
        assert!(window("90d"));
        assert!(window("12h"));
        assert!(!window("0"));
        assert!(!window("soon"));
    }

    #[test]
    fn lines_keep_their_breaks() {
        assert_eq!(lines("a\nbb\r\nccc"), ["a\n", "bb\r\n", "ccc"]);
        assert!(lines("").is_empty());
    }

    #[test]
    fn whole_lines_taken_out_are_found_in_order() {
        assert!(without_whole_lines("a\nb\nc\n", "a\nc\n"));
        assert!(without_whole_lines("a\nb\nc\n", ""));
        assert!(!without_whole_lines("a\nb\nc\n", "c\na\n"));
        assert!(!without_whole_lines("a\nb\n", "x\n"));
        assert!(!without_whole_lines("a\nb\n", "a\nb"));
    }

    #[test]
    fn a_migration_moves_the_ids_of_a_rule_once() {
        let rule = migratable_rule();
        let (ids, edited) = migrate::plan(Path::new(RULE), &rule);
        let edited = edited.expect("the rule has an id to move");
        assert_eq!(migrates(&rule, &ids.bindings, &edited), 1);
        // A rule with nothing to move migrates nothing.
        let bare = rule.replace("    rule_id::prod: 12345\n", "");
        assert_eq!(migrates(&bare, &[], &bare), 0);
    }

    #[test]
    fn a_render_is_returned_with_one_line_break_at_the_end() {
        let file = json!({
            "schema": SCHEMA_ID,
            "object_uuid": UUID,
            "platforms": {"crowdstrike": {"prod": "42"}},
        })
        .to_string();
        let fs = MemoryFs::new();
        let path = shard_path();
        fs.write(&path, file.as_str());
        let loaded = Shard::from_file(&fs, &path, Some(UUID)).expect("the shard loads");
        let rendered = renders_to_itself(&loaded);
        assert!(rendered.ends_with("}\n"), "{rendered:?}");
        assert!(rendered.contains("\"crowdstrike\""), "{rendered:?}");
        assert!(rendered.contains("\"42\""), "{rendered:?}");
    }

    /// Runs `draw` over many byte strings, keeping what each draw gives.
    fn drawn<T>(draw: impl Fn(&mut Unstructured<'_>) -> arbitrary::Result<T>) -> Vec<T> {
        (0..400u32)
            .filter_map(|seed| {
                let data: Vec<u8> = (0..900u32)
                    .map(|at| {
                        u8::try_from((at * 31 + seed * 7919 + (at * at) % 251) % 256).unwrap_or(0)
                    })
                    .collect();
                draw(&mut Unstructured::new(&data)).ok()
            })
            .collect()
    }

    #[test]
    fn a_generated_shard_holds_ids_of_every_kind() {
        let (mut numbers, mut nulls, mut bools, mut arrays) = (false, false, false, false);
        for file in drawn(shard_file) {
            let Ok(Value::Object(root)) = serde_json::from_str::<Value>(&file) else {
                panic!("not an object: {file}");
            };
            let Some(Value::Object(platforms)) = root.get("platforms") else {
                continue;
            };
            for tenants in platforms.values() {
                let Value::Object(tenants) = tenants else {
                    continue;
                };
                for id in tenants.values() {
                    match id {
                        Value::Number(_) => numbers = true,
                        Value::Null => nulls = true,
                        Value::Bool(_) => bools = true,
                        Value::Array(_) => arrays = true,
                        _ => {}
                    }
                }
            }
        }
        assert!(
            numbers && nulls && bools && arrays,
            "{numbers} {nulls} {bools} {arrays}"
        );
    }

    #[test]
    fn a_generated_rule_takes_every_legacy_form() {
        let rules = drawn(rule_file);
        assert!(rules.iter().all(|rule| rule.starts_with("name: Rule")));
        let any = |needle: &str| rules.iter().any(|rule| rule.contains(needle));
        for needle in [
            "  uuid: 12345\n",
            "  uuid: not-a-uuid\n",
            &format!("  uuid: {}\n", UUID.to_uppercase()),
            &format!("  uuid: {UUID}\n"),
            "    rule_id::",
            "    rule_id:\n      ",
            "    rule_id_bundle:\n      ",
            "      other: 7\n",
            "    rule_id: {prod: ",
            "    # kept\n    query: q # trailing\n",
            "    rule_id: 1",
        ] {
            assert!(any(needle), "no generated rule holds {needle:?}");
        }
    }

    #[test]
    fn pick_plain_takes_from_the_pool_and_sometimes_from_the_bytes() {
        let pool = ["alpha", "beta"];
        let mut u = Unstructured::new(&[0, 0, 0, 0]);
        assert_eq!(pick_plain(&mut u, &pool).unwrap(), "alpha");
        let mut u = Unstructured::new(&[0, 1, 0, 0]);
        assert_eq!(pick_plain(&mut u, &pool).unwrap(), "beta");
        let mut data = vec![255u8];
        data.extend(b"abcdefghij".repeat(6));
        let drawn = pick_plain(&mut Unstructured::new(&data), &pool).unwrap();
        assert_eq!(drawn, "abcdefghijab", "cut at 12 characters");
    }

    /// A filesystem that reads as the memory one does and refuses every write.
    struct Refusing(MemoryFs);

    impl FileSystem for Refusing {
        fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
            self.0.read(path)
        }
        fn kind(&self, path: &Path) -> std::io::Result<opentide_workspace::fs::EntryKind> {
            self.0.kind(path)
        }
        fn read_dir(&self, path: &Path) -> std::io::Result<Vec<opentide_workspace::fs::DirEntry>> {
            self.0.read_dir(path)
        }
        fn resolve(&self, path: &Path) -> std::path::PathBuf {
            self.0.resolve(path)
        }
    }

    impl WriteFs for Refusing {
        fn replace(
            &self,
            _: &Path,
            _: &[u8],
            _: &[u8],
        ) -> Result<(), opentide_workspace::fs::WriteError> {
            Err(opentide_workspace::fs::WriteError::Io(refused()))
        }
        fn write_durable(&self, _: &Path, _: &[u8]) -> std::io::Result<()> {
            Err(refused())
        }
        fn remove_durable(&self, _: &Path) -> std::io::Result<()> {
            Err(refused())
        }
        fn rename_file(&self, _: &Path, _: &Path) -> std::io::Result<()> {
            Err(refused())
        }
        fn same_file(&self, a: &Path, b: &Path) -> bool {
            a == b
        }
    }

    fn refused() -> std::io::Error {
        std::io::Error::other("refused")
    }

    fn migratable_rule() -> String {
        format!(
            "name: R\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.1\nconfigurations:\n  \
             sentinel_one:\n    rule_id::prod: 12345\n    query: q\n"
        )
    }

    #[test]
    #[should_panic(expected = "a write to memory failed")]
    fn a_migration_whose_write_fails_is_a_failure_of_the_check() {
        let rule = migratable_rule();
        let (ids, edited) = migrate::plan(Path::new(RULE), &rule);
        let edited = edited.expect("the rule has an id to move");
        let fs = Refusing(MemoryFs::new());
        fs.0.write(RULE, rule.as_str());
        migrates_in(&fs, &rule, &ids.bindings, &edited);
    }

    #[test]
    fn a_rule_that_failed_must_be_left_as_it_was() {
        let broken = "rule_id: [unclosed\n";
        let fs = MemoryFs::new();
        fs.write(RULE, broken);
        // The rule on disk differs from the one the check was given: flagged.
        let changed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            migrates_in(&fs, "name: other\n", &[], "")
        }));
        assert!(
            changed.is_err(),
            "a failed rule that changed passed the check"
        );
        // The same text on disk and as the rule: nothing changed, nothing to flag.
        assert_eq!(migrates_in(&fs, broken, &[], ""), 0);
    }

    #[test]
    fn a_migration_that_writes_passes_the_check() {
        let rule = migratable_rule();
        let (ids, edited) = migrate::plan(Path::new(RULE), &rule);
        let edited = edited.expect("the rule has an id to move");
        let fs = MemoryFs::new();
        fs.write(RULE, rule.as_str());
        migrates_in(&fs, &rule, &ids.bindings, &edited);
    }
}
