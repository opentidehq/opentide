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

/// Compiles each edited rule of `files` (the edits made to a copy of `ws`)
/// and returns the findings whose field does not compile to what the tenant
/// holds, or whose edit changes the compiled rule anywhere else.
pub(crate) fn round_trips(
    ws: &Workspace,
    files: &[FileEdit],
    intents: &[Intent],
    skip: &BTreeSet<usize>,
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
    // The rule as it stands, to tell what else the edit changes; where it
    // does not load or compile, there is nothing to compare.
    let before = Compiler::new(ws).ok();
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
            .and_then(|compiler| compiler.compile(check).ok());
        if let Err((code, reason)) = verify(&after, before.as_ref(), check, &allowed) {
            failures.push((intent.id, Some(check.field.to_owned()), code, reason));
        }
    }
    failures
}

fn verify(
    after: &Compiler,
    before: Option<&Json>,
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
        .any(|value| same(value, &check.held))
    {
        return Err((
            "round_trip",
            format!(
                "compiling the written text does not give what the tenant holds for {}",
                check.field
            ),
        ));
    }
    if let Some(before) = before {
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
        if let Some(path) = stray {
            return Err((
                "derived_field",
                format!(
                    "writing {} also changes what the rule compiles to at `{}`, which the tenant is not reported to differ in",
                    check.field,
                    render(path)
                ),
            ));
        }
    }
    Ok(())
}

/// The compiled values the check's patterns name, at the held path's indexes.
pub(crate) fn values<'a>(compiled: &'a Json, check: &Check) -> Vec<&'a Json> {
    reverse::compiled_values(compiled, check.compiled, &check.indexes)
}

/// Whether `pattern` names `path` or a place above it, with `[@]` taking
/// `bound` in turn.
fn covers(pattern: &[Seg], path: &[Seg], bound: &[usize]) -> bool {
    let mut bound = bound.iter();
    // The path is the field itself or inside it, or is one the field is
    // inside of (an array whose length changed).
    pattern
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
        })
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

/// Equal, a string's trailing white space aside (what drift's profiles ignore
/// of a query).
fn same(compiled: &Json, held: &Json) -> bool {
    match (compiled, held) {
        (Json::Str(a), Json::Str(b)) => a.trim_end() == b.trim_end(),
        (a, b) => a == b,
    }
}

#[cfg(test)]
mod tests {
    use super::super::reverse::candidates;
    use super::*;

    #[test]
    fn a_string_is_equal_to_its_held_text_up_to_trailing_white_space() {
        assert!(same(&Json::Str("a\n".into()), &Json::Str("a".into())));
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
}
