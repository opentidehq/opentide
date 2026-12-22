//! The check that keeps a reverse mapping honest at run time: the rule, with
//! the edit made, is compiled again for the tenant, and the field must hold
//! what the tenant holds (the reverse fixtures' contract, on the real rule).

use std::collections::BTreeSet;

use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;

use super::reverse::{self, Seg, split};
use super::{FileEdit, Intent, gate};
use crate::preview::{self, Inputs};
use crate::{Json, Owned, Rule};

/// What the compiled rule must hold at a field.
#[derive(Clone, Debug)]
pub(crate) struct Check {
    pub(crate) platform: String,
    pub(crate) tenant: String,
    pub(crate) uuid: String,
    pub(crate) field: &'static str,
    /// The patterns of the compiled rule's paths that hold the field.
    pub(crate) compiled: &'static [&'static str],
    /// The indexes the held path had, which `[@]` in a pattern takes in turn.
    pub(crate) indexes: Vec<usize>,
    pub(crate) held: Json,
    /// The field's reading of equal values written differently.
    pub(crate) canon: Option<fn(&Json) -> Json>,
}

/// A failure: the intent, the field, a code and the reason.
pub(crate) type Failure = (usize, Option<String>, &'static str, String);

/// A workspace's compile of a rule.
struct Compiler {
    owned: Owned,
    index: std::sync::Arc<opentide_workspace::Index>,
}

impl Compiler {
    fn new(ws: &Workspace) -> Result<Self, String> {
        let owned = Owned::new(&Vocabularies::bundled(), &ws.configuration().resolved)
            // The tenants' policy types, where a snapshot gives them, as the
            // validate compile check has them.
            .map(|owned| {
                owned.with_sysdig_policy_types(opentide_workspace::catalogs::sysdig::policy_types(
                    ws.fs().as_ref(),
                    ws.root(),
                ))
            })
            .map_err(|error| format!("the configuration does not load: {error}"))?;
        Ok(Self {
            owned,
            index: ws.index().clone(),
        })
    }

    fn compile(&self, check: &Check) -> Result<Json, String> {
        let cx = self.owned.context(&self.index);
        let object = self
            .index
            .get("rule", &check.uuid)
            .ok_or_else(|| "the rule no longer loads".to_owned())?;
        let root = object
            .root()
            .ok_or_else(|| "the rule is empty".to_owned())?;
        let rule = Rule::new(root, Some(object.path.to_string_lossy().into_owned()));
        let platform = PlatformId::parse(&check.platform)
            .ok_or_else(|| format!("{} is not a built-in platform", check.platform))?;
        preview::compile_tenant(&cx, platform, &rule, &check.tenant, &Inputs::dry_run(None))
            .map_err(|error| format!("the rule no longer compiles: {}", error.reason))
    }
}

/// Compiles each edited rule of `files` (the edits made to a copy of `ws`,
/// on `date`) and returns the findings whose field does not compile to what
/// the tenant holds, or whose edit changes the compiled rule anywhere else.
pub(crate) fn round_trips(
    ws: &Workspace,
    files: &[FileEdit],
    intents: &[Intent],
    skip: &BTreeSet<usize>,
    date: &str,
) -> Vec<Failure> {
    let checks: Vec<(&Intent, &Check)> = intents
        .iter()
        .filter(|intent| !skip.contains(&intent.id))
        .flat_map(|intent| intent.checks.iter().map(move |check| (intent, check)))
        .collect();
    if checks.is_empty() {
        return Vec::new();
    }
    let fail = |intent: &Intent, check: &Check, reason: String| -> Vec<Failure> {
        vec![(
            intent.id,
            Some(check.field.to_owned()),
            "round_trip",
            reason,
        )]
    };
    let copy = match gate::overlay_workspace(ws, files) {
        Ok(copy) => copy,
        Err(why) => {
            return checks
                .iter()
                .flat_map(|(intent, check)| fail(intent, check, why.clone()))
                .collect();
        }
    };
    let after = match Compiler::new(&copy) {
        Ok(compiler) => compiler,
        Err(why) => {
            return checks
                .iter()
                .flat_map(|(intent, check)| fail(intent, check, why.clone()))
                .collect();
        }
    };
    // The rule as it stands with its version bump alone, to tell what else the
    // edit changes: a compiled field that carries `metadata.modified` (a
    // HarfangLab Sigma document, a YARA rule's meta) changes with every
    // write-back, which is the bump's doing, not the edit's. A rule that does
    // not compile so has nothing to compare, and nothing is written to it.
    let before = baseline(ws, files, date).and_then(|copy| Compiler::new(&copy));
    let mut failures = Vec::new();
    for (intent, check) in &checks {
        // Every field the plan edits in this rule for this tenant is allowed
        // to change.
        let allowed: Vec<&Check> = intents
            .iter()
            .flat_map(|other| &other.checks)
            .filter(|other| {
                other.platform == check.platform
                    && other.tenant == check.tenant
                    && other.uuid == check.uuid
            })
            .collect();
        let before = before
            .as_ref()
            .map_err(Clone::clone)
            .and_then(|compiler| compiler.compile(check));
        let before = match before {
            Ok(before) => before,
            Err(reason) => {
                failures.push((
                    intent.id,
                    Some(check.field.to_owned()),
                    "baseline_failed",
                    format!("the rule as it stands does not compile for the tenant, so the edit cannot be compared with it: {reason}"),
                ));
                continue;
            }
        };
        if let Err((code, reason)) = verify(&after, &before, check, &allowed) {
            failures.push((intent.id, Some(check.field.to_owned()), code, reason));
        }
    }
    // An edit checked at several members (a HarfangLab action and the flags it compiles to)
    // fails once per field and code, not once per member.
    failures.dedup_by(|later, earlier| {
        later.0 == earlier.0 && later.1 == earlier.1 && later.2 == earlier.2
    });
    failures
}

/// `ws` with each edited object of `files` bumped and nothing else: the edit's
/// `metadata.modified` and `metadata.version`, on the text it was read as.
fn baseline(ws: &Workspace, files: &[FileEdit], date: &str) -> Result<Workspace, String> {
    let bumped = files
        .iter()
        .filter(|file| file.object.is_some())
        .map(|file| {
            let ops = super::bump(&file.before, date)?;
            let after =
                super::yaml::apply(&file.before, &ops).map_err(|error| error.to_string())?;
            Ok(FileEdit {
                after,
                ..file.clone()
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    gate::overlay_workspace(ws, &bumped)
}

fn verify(
    after: &Compiler,
    before: &Json,
    check: &Check,
    allowed: &[&Check],
) -> Result<(), (&'static str, String)> {
    let compiled = after
        .compile(check)
        .map_err(|reason| ("round_trip", reason))?;
    // The compiled entry at the index the held path had must be the held
    // value; a match at another index is another entry's.
    if !values(&compiled, check)
        .into_iter()
        .any(|value| match check.canon {
            Some(canon) => same(&canon(value), &canon(&check.held)),
            None => same(value, &check.held),
        })
    {
        return Err((
            "round_trip",
            format!(
                "compiling the written text does not give what the tenant holds for {}",
                check.field
            ),
        ));
    }
    let mut changed = Vec::new();
    differing(before, &compiled, &mut Vec::new(), &mut changed);
    let stray = changed.iter().find(|path| {
        !allowed.iter().any(|other| {
            other
                .compiled
                .iter()
                .filter_map(|pattern| split(pattern, true))
                .any(|pattern| covers(&pattern, path, &other.indexes))
        })
    });
    if stray.is_some() {
        return Err((
            "derived_field",
            format!(
                "writing {} also changes what the rule compiles to at another field, which the tenant is not reported to differ in",
                check.field
            ),
        ));
    }
    Ok(())
}

/// The compiled values the check's patterns name, at the held path's indexes.
pub(crate) fn values<'a>(compiled: &'a Json, check: &Check) -> Vec<&'a Json> {
    reverse::compiled_values(compiled, check.compiled, &check.indexes)
}

/// Whether `pattern` names `path`, or a place inside it, or the array the
/// field is an entry of (whose length changed): never the root or a key
/// above that array. `[@]` takes `bound` in turn.
fn covers(pattern: &[Seg], path: &[Seg], bound: &[usize]) -> bool {
    let mut bound = bound.iter();
    let agrees = pattern
        .iter()
        .zip(path)
        .all(|(pattern, step)| match pattern {
            Seg::Bound => bound
                .next()
                .is_some_and(|index| matches!(step, Seg::Index(at) if at == index)),
            Seg::AnyIndex => matches!(step, Seg::Index(_)),
            Seg::AnyKey => matches!(step, Seg::Key(_)),
            Seg::Key(name) => matches!(step, Seg::Key(key) if key == name),
            Seg::Index(index) => matches!(step, Seg::Index(at) if at == index),
        });
    if !agrees {
        return false;
    }
    path.len() >= pattern.len()
        // The field's own array: the path ends where the pattern steps into
        // an index, and is not the root.
        || (!path.is_empty() && matches!(pattern[path.len()], Seg::Bound | Seg::AnyIndex))
}

/// The paths at which `a` and `b` differ; an array of another length, or a
/// member present in one only, is a difference at that array or member.
fn differing(a: &Json, b: &Json, path: &mut Vec<Seg>, out: &mut Vec<Vec<Seg>>) {
    match (a, b) {
        (Json::Object(x), Json::Object(y)) => {
            let keys: BTreeSet<&String> = x.keys().chain(y.keys()).collect();
            for key in keys {
                path.push(Seg::Key(key.clone()));
                match (x.get(key.as_str()), y.get(key.as_str())) {
                    (Some(x), Some(y)) => differing(x, y, path, out),
                    _ => out.push(path.clone()),
                }
                path.pop();
            }
        }
        (Json::Array(x), Json::Array(y)) if x.len() == y.len() => {
            for (index, (x, y)) in x.iter().zip(y).enumerate() {
                path.push(Seg::Index(index));
                differing(x, y, path, out);
                path.pop();
            }
        }
        (x, y) => {
            if x != y {
                out.push(path.clone());
            }
        }
    }
}

#[cfg(test)]
fn render(path: &[Seg]) -> String {
    let mut out = String::new();
    for seg in path {
        match seg {
            Seg::Key(key) => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(key);
            }
            Seg::Index(index) => out.push_str(&format!("[{index}]")),
            Seg::AnyIndex | Seg::Bound => out.push_str("[]"),
            Seg::AnyKey => out.push('*'),
        }
    }
    out
}

/// Equal: a string exactly (a forward mapping that trims or rewrites text
/// makes the round trip fail, or the field's `forbid` refuse it first), a
/// number as the number it stands for (Splunk holds `"5"` where the rule
/// compiles `5`).
fn same(compiled: &Json, held: &Json) -> bool {
    match (compiled, held) {
        (Json::Str(a), Json::Str(b)) => a == b,
        (a, b) => a == b || reverse::whole(a).is_some_and(|a| reverse::whole(b) == Some(a)),
    }
}

#[cfg(test)]
mod tests {
    use super::super::reverse::candidates;
    use super::*;

    #[test]
    fn a_string_is_equal_to_its_held_text_exactly_and_a_number_as_the_number() {
        assert!(!same(&Json::Str("a\n".into()), &Json::Str("a".into())));
        assert!(same(&Json::Int(5), &Json::Str("5".into())));
        assert!(same(&Json::Str("5".into()), &Json::Float(5.0)));
        assert!(!same(&Json::Int(5), &Json::Str("+5".into())));
        assert!(!same(&Json::Int(5), &Json::Str("6".into())));
        assert!(!same(&Json::Str(" a".into()), &Json::Str("a".into())));
        assert!(same(&Json::Int(3), &Json::Int(3)));
        assert!(!same(&Json::Int(3), &Json::Int(4)));
    }

    #[test]
    fn an_any_index_step_reaches_each_member() {
        let json = Json::Array(vec![Json::Str("x".into()), Json::Str("y".into())]);
        let segs = split("[]", true).unwrap();
        assert_eq!(candidates(&json, &segs, &[]).len(), 2);
        let segs = split("[1]", true).unwrap();
        assert_eq!(candidates(&json, &segs, &[]), vec![&Json::Str("y".into())]);
        // `[@]` is the held path's own index.
        let segs = split("[@]", true).unwrap();
        assert_eq!(candidates(&json, &segs, &[0]), vec![&Json::Str("x".into())]);
        assert!(candidates(&json, &segs, &[]).is_empty());
    }

    fn at(indexes: &[usize]) -> Check {
        Check {
            platform: "datadog".to_owned(),
            tenant: "t".to_owned(),
            uuid: "u".to_owned(),
            field: "query",
            compiled: &["queries[@].query"],
            indexes: indexes.to_vec(),
            held: Json::Str("b".into()),
            canon: None,
        }
    }

    #[test]
    fn only_the_compiled_entry_at_the_held_index_counts() {
        let compiled = Json::parse(r#"{"queries":[{"query":"a"},{"query":"b"}]}"#).unwrap();
        // `b` is the second entry's: held at the first it is another entry's.
        assert_eq!(values(&compiled, &at(&[1])), vec![&Json::Str("b".into())]);
        assert_eq!(values(&compiled, &at(&[0])), vec![&Json::Str("a".into())]);
        assert!(values(&compiled, &at(&[])).is_empty());
    }

    #[test]
    fn a_change_outside_the_edited_field_is_found() {
        let before = Json::parse(r#"{"a":1,"b":[1,2],"c":{"d":"x"}}"#).unwrap();
        let after = Json::parse(r#"{"a":1,"b":[1,3],"c":{"d":"y"},"e":0}"#).unwrap();
        let mut out = Vec::new();
        differing(&before, &after, &mut Vec::new(), &mut out);
        let shown: Vec<String> = out.iter().map(|path| render(path)).collect();
        assert_eq!(shown, ["b[1]", "c.d", "e"]);
        let pattern = split("b[@]", true).unwrap();
        assert!(covers(&pattern, &out[0], &[1]));
        assert!(!covers(&pattern, &out[0], &[0]));
        assert!(!covers(&pattern, &out[1], &[1]));
    }

    #[test]
    fn a_difference_is_allowed_at_the_field_and_its_own_array_only() {
        let pattern = split("queries[@].query", true).unwrap();
        let at = |path: &str| split(path, false).unwrap();
        // The field, and inside it.
        assert!(covers(&pattern, &at("queries[1].query"), &[1]));
        assert!(covers(&pattern, &at("queries[1].query.x"), &[1]));
        // The field's own array growing or shrinking.
        assert!(covers(&pattern, &at("queries"), &[1]));
        // The root, another key, a sibling of the field and another entry are not.
        assert!(!covers(&pattern, &[], &[1]));
        assert!(!covers(&pattern, &at("cases"), &[1]));
        assert!(!covers(&pattern, &at("queries[1].name"), &[1]));
        assert!(!covers(&pattern, &at("queries[0].query"), &[1]));
        // A root array of wrappers is the root, whatever its length.
        let wrapped = split("[].body.search", true).unwrap();
        assert!(!covers(&wrapped, &[], &[]));
        assert!(covers(&wrapped, &at("[0].body.search"), &[]));
        assert!(!covers(&wrapped, &at("[0].body.name"), &[]));
    }

    const ELASTIC: &str = "/ws/objects/rules/rule-0009-elastic-kql.yaml";
    const ELASTIC_UUID: &str = "00000000-0000-4000-8003-000000000009";

    /// The tide corpus under `/ws`, and the Elastic rule's file with its alert
    /// severity lowered (an edit that changes the compiled `severity` and, with
    /// it, `risk_score`).
    fn lowered() -> (Workspace, FileEdit) {
        use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions};
        use std::path::{Path, PathBuf};
        use std::sync::Arc;

        fn read(dir: &Path, prefix: &Path, out: &mut Vec<(PathBuf, String)>) {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                let relative = prefix.join(path.file_name().unwrap());
                if path.is_dir() {
                    read(&path, &relative, out);
                } else {
                    out.push((relative, std::fs::read_to_string(&path).unwrap()));
                }
            }
        }
        let source =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/tide_corpus/current");
        let fs = Arc::new(MemoryFs::new());
        for top in [
            ".opentide/configurations",
            "objects/threats",
            "objects/objectives",
            "objects/rules",
        ] {
            let mut found = Vec::new();
            read(&source.join(top), Path::new(""), &mut found);
            let base = Path::new("/ws").join(top);
            fs.create_dir(&base);
            for (relative, text) in found {
                fs.write(base.join(relative), text);
            }
        }
        let before = String::from_utf8(fs.read(Path::new(ELASTIC)).unwrap()).unwrap();
        let after = before.replace(
            "response:\n  alert_severity: High",
            "response:\n  alert_severity: Low",
        );
        assert_ne!(before, after);
        let ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        let edit = FileEdit {
            path: PathBuf::from(ELASTIC),
            object: Some(ELASTIC_UUID.to_owned()),
            paths: vec!["response.alert_severity".to_owned()],
            findings: vec![0],
            before,
            after,
        };
        (ws, edit)
    }

    fn elastic(tenant: &str, uuid: &str, field: &'static str, held: &str) -> Check {
        Check {
            platform: "elastic".to_owned(),
            tenant: tenant.to_owned(),
            uuid: uuid.to_owned(),
            field,
            compiled: if field == "severity" {
                &["severity"]
            } else {
                &["risk_score"]
            },
            indexes: Vec::new(),
            held: Json::Str(held.to_owned()),
            canon: None,
        }
    }

    fn intent(id: usize, check: Check) -> Intent {
        Intent {
            id,
            findings: vec![id],
            file: std::path::PathBuf::from(ELASTIC),
            op: super::super::FileOp::Yaml(super::super::yaml::Op::Remove {
                path: vec![super::super::yaml::Seg::key("response")],
            }),
            checks: vec![check],
        }
    }

    /// The failures of intent `id` (the other intents only lend their checks).
    fn failures_of(failed: &[Failure], id: usize) -> Vec<(&'static str, Option<&str>)> {
        failed
            .iter()
            .filter(|(at, ..)| *at == id)
            .map(|(_, field, code, _)| (*code, field.as_deref()))
            .collect()
    }

    #[test]
    fn a_stray_change_is_allowed_only_by_a_check_of_the_same_rule_and_tenant() {
        let (ws, file) = lowered();
        let files = [file];
        let mine = || intent(0, elastic("staging", ELASTIC_UUID, "severity", "low"));
        let none = BTreeSet::new();
        // Alone, lowering the level also changes `risk_score`: a stray change.
        let failed = round_trips(&ws, &files, &[mine()], &none, "2026-12-22");
        assert_eq!(
            failures_of(&failed, 0),
            [("derived_field", Some("severity"))]
        );
        // The same rule and tenant also edits `risk_score`: it may change.
        let sibling = intent(1, elastic("staging", ELASTIC_UUID, "risk_score", "21"));
        let failed = round_trips(&ws, &files, &[mine(), sibling], &none, "2026-12-22");
        assert_eq!(failures_of(&failed, 0), []);
    }

    #[test]
    fn a_check_of_another_rule_or_another_tenant_does_not_allow_a_change() {
        let (ws, file) = lowered();
        let files = [file];
        let none = BTreeSet::new();
        let mine = || intent(0, elastic("staging", ELASTIC_UUID, "severity", "low"));
        // Another rule of the same platform and tenant edits `risk_score`.
        let other_rule = intent(1, elastic("staging", "other-rule", "risk_score", "21"));
        let failed = round_trips(&ws, &files, &[mine(), other_rule], &none, "2026-12-22");
        assert_eq!(
            failures_of(&failed, 0),
            [("derived_field", Some("severity"))]
        );
        // The same rule on another tenant edits `risk_score`.
        let other_tenant = intent(1, elastic("prod", ELASTIC_UUID, "risk_score", "21"));
        let failed = round_trips(&ws, &files, &[mine(), other_tenant], &none, "2026-12-22");
        assert_eq!(
            failures_of(&failed, 0),
            [("derived_field", Some("severity"))]
        );
    }
}
