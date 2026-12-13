//! The check that keeps a reverse mapping honest at run time: the rule, with
//! the edit made, is compiled again for the tenant, and the field must hold
//! what the tenant holds (the reverse fixtures' contract, on the real rule).

use std::collections::BTreeSet;

use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;

use super::reverse::{Seg, split};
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
    /// The patterns of the body's paths that hold the field.
    pub(crate) body: &'static [&'static str],
    pub(crate) held: Json,
}

/// A failure: the finding, the field, a code and the reason.
pub(crate) type Failure = (usize, Option<String>, &'static str, String);

/// Compiles each edited rule of `files` (the edits made to a copy of `ws`)
/// and returns the findings whose field does not compile to what the tenant
/// holds.
pub(crate) fn round_trips(
    ws: &Workspace,
    files: &[FileEdit],
    intents: &[Intent],
    skip: &BTreeSet<usize>,
) -> Vec<Failure> {
    let checks: Vec<(&Intent, &Check)> = intents
        .iter()
        .filter(|intent| {
            intent
                .findings
                .iter()
                .any(|finding| !skip.contains(finding))
        })
        .filter_map(|intent| intent.check.as_ref().map(|check| (intent, check)))
        .collect();
    if checks.is_empty() {
        return Vec::new();
    }
    let fail = |intent: &Intent, check: &Check, reason: String| -> Vec<Failure> {
        intent
            .findings
            .iter()
            .map(|finding| {
                (
                    *finding,
                    Some(check.field.to_owned()),
                    "round_trip",
                    reason.clone(),
                )
            })
            .collect()
    };
    let copy = match gate::copy_with(ws, files) {
        Ok(copy) => copy,
        Err(why) => {
            return checks
                .iter()
                .flat_map(|(intent, check)| fail(intent, check, why.clone()))
                .collect();
        }
    };
    let owned = match Owned::new(&Vocabularies::bundled(), &copy.configuration().resolved) {
        Ok(owned) => owned,
        Err(error) => {
            let why = format!("the configuration does not load: {error}");
            return checks
                .iter()
                .flat_map(|(intent, check)| fail(intent, check, why.clone()))
                .collect();
        }
    };
    let index = copy.index().clone();
    let cx = owned.context(&index);
    let mut failures = Vec::new();
    for (intent, check) in checks {
        let outcome = compile(&cx, &index, check);
        if let Err(reason) = outcome {
            failures.extend(fail(intent, check, reason));
        }
    }
    failures
}

fn compile(
    cx: &crate::Context<'_>,
    index: &opentide_workspace::Index,
    check: &Check,
) -> Result<(), String> {
    let object = index
        .get("rule", &check.uuid)
        .ok_or_else(|| "the edited rule no longer loads".to_owned())?;
    let root = object
        .root()
        .ok_or_else(|| "the edited rule is empty".to_owned())?;
    let rule = Rule::new(root, Some(object.path.to_string_lossy().into_owned()));
    let platform = PlatformId::parse(&check.platform)
        .ok_or_else(|| format!("{} is not a built-in platform", check.platform))?;
    let compiled =
        preview::compile_tenant(cx, platform, &rule, &check.tenant, &Inputs::dry_run(None))
            .map_err(|error| format!("the edited rule no longer compiles: {}", error.reason))?;
    let found = check
        .body
        .iter()
        .filter_map(|pattern| split(pattern, true))
        .flat_map(|segs| candidates(&compiled, &segs));
    if found.into_iter().any(|value| same(value, &check.held)) {
        Ok(())
    } else {
        Err(format!(
            "compiling the written text does not give what the tenant holds for {}",
            check.field
        ))
    }
}

/// The members of `json` the steps name, where `[]` stands for each index.
fn candidates<'a>(json: &'a Json, segs: &[Seg]) -> Vec<&'a Json> {
    let Some((first, rest)) = segs.split_first() else {
        return vec![json];
    };
    match first {
        Seg::Key(name) => json
            .get(name)
            .map(|next| candidates(next, rest))
            .unwrap_or_default(),
        Seg::Index(index) => json
            .as_array()
            .and_then(|items| items.get(*index))
            .map(|next| candidates(next, rest))
            .unwrap_or_default(),
        Seg::AnyIndex => json
            .as_array()
            .map(|items| {
                items
                    .iter()
                    .flat_map(|next| candidates(next, rest))
                    .collect()
            })
            .unwrap_or_default(),
    }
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
        assert_eq!(candidates(&json, &segs).len(), 2);
        let segs = split("[1]", true).unwrap();
        assert_eq!(candidates(&json, &segs), vec![&Json::Str("y".into())]);
    }
}
