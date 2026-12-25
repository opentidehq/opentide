//! The check on the lists of programs: which names do the authors of public
//! rules list together, and does a set hold both?
//!
//! Each query is lowered to the detection MIR, so one walk reads every
//! language. Only the pairs of names are kept, never a query.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use opentide_analysis::robustness::{Lists, Role, Schema};
use opentide_lower::language::{Elastic, Given, lower};
use regex::Regex;
use serde_json::Value;

/// Two program names, in lower case and in order.
pub type Pair = (String, String);

/// How many rules must list two names together before anyone is asked. With fewer, most pairs come
/// from long lists of unrelated programs.
pub const RULES: usize = 10;

/// One rule's query, as its author wrote it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Query {
    /// The corpus's field names.
    pub schema: Schema,
    /// The language's name, as opentide spells it.
    pub language: String,
    /// The query.
    pub text: String,
}

/// The pairs that at least [`RULES`] of the queries list together, and how many do.
#[must_use]
pub fn pairs(lists: &Lists, queries: &[Query]) -> BTreeMap<Pair, usize> {
    let roles: BTreeSet<(Schema, &str)> = lists
        .fields
        .iter()
        .filter(|field| field.role.is_some_and(names_a_program))
        .map(|field| (field.schema, field.name.as_str()))
        .collect();
    let mut counts: BTreeMap<Pair, usize> = BTreeMap::new();
    for query in queries {
        let given = Given {
            elastic: Elastic::default(),
            ..Given::default()
        };
        let lowered = lower(&query.language, &query.text, &given).ok();
        let module = lowered.and_then(|of| serde_json::from_str(&of.module.write()).ok());
        let Some(module) = module else {
            continue;
        };
        let mut groups = Vec::new();
        walk(&module, &mut groups);
        let mut found = BTreeSet::new();
        for (field, names) in groups {
            // A data model's fields keep its name in front: `Processes.process_name`.
            let last = field.rsplit('.').next().unwrap_or_default();
            if !roles.contains(&(query.schema, field.as_str()))
                && !roles.contains(&(query.schema, last))
            {
                continue;
            }
            for (a, b) in names.iter().flat_map(|a| names.iter().map(move |b| (a, b))) {
                if a < b {
                    found.insert((a.clone(), b.clone()));
                }
            }
        }
        for pair in found {
            *counts.entry(pair).or_default() += 1;
        }
    }
    counts.retain(|_, rules| *rules >= RULES);
    counts
}

fn names_a_program(role: Role) -> bool {
    matches!(
        role,
        Role::ProgramName
            | Role::ProgramPath
            | Role::ParentName
            | Role::ParentPath
            | Role::OriginalName
    )
}

/// The pairs that no set of `programs` holds.
#[must_use]
pub fn unknown(lists: &Lists, pairs: &BTreeMap<Pair, usize>) -> BTreeMap<Pair, usize> {
    let sets: Vec<BTreeSet<String>> = lists
        .programs
        .iter()
        .map(|set| {
            set.core
                .iter()
                .chain(&set.also)
                .map(|n| n.to_lowercase())
                .collect()
        })
        .collect();
    let mut left = pairs.clone();
    left.retain(|(a, b), _| !sets.iter().any(|set| set.contains(a) && set.contains(b)));
    left
}

/// Every field that is compared with names, and the names one condition compares it with: those
/// of one test, or of the tests of one `any`. What is below a `not` is left out: an exclusion
/// lists the programs that are quiet, and those do not stand in for each other.
fn walk(of: &Value, groups: &mut Vec<(String, BTreeSet<String>)>) {
    match of {
        Value::Array(items) => items.iter().for_each(|item| walk(item, groups)),
        Value::Object(members) => {
            if let Some((field, names)) = tested(of) {
                groups.push((field, names));
            }
            if let Some(Value::Array(any)) = members.get("any") {
                let mut by_field: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
                for (field, names) in any.iter().filter_map(tested) {
                    by_field.entry(field).or_default().extend(names);
                }
                groups.extend(by_field);
            }
            let rest = members.iter().filter(|(key, _)| *key != "not");
            rest.for_each(|(_, member)| walk(member, groups));
        }
        _ => {}
    }
}

/// The field and the names of a test that compares text with constants. Not of a `negated` one.
fn tested(of: &Value) -> Option<(String, BTreeSet<String>)> {
    if of.get("negated").and_then(Value::as_bool) == Some(true) {
        return None;
    }
    let field = field_of(of.get("test")?)?;
    if !matches!(
        of.get("op")?.as_str()?,
        "eq" | "glob" | "suffix" | "contains" | "word"
    ) {
        return None;
    }
    let values = of.get("values")?.as_array()?;
    let names = values
        .iter()
        .filter_map(|value| program(value.get("const")?.as_str()?))
        .collect();
    Some((field, names))
}

/// The one field whose text a term reads, through the functions around it.
///
/// KQL compares a field that can hold any type through a `choose`: its `else` is the plain text.
/// The type of a field (`type_of`) is not its text.
fn field_of(term: &Value) -> Option<String> {
    if let Some(field) = term.get("field").and_then(Value::as_str) {
        return Some(field.to_owned());
    }
    if let Some(plain) = term.get("else") {
        return field_of(plain);
    }
    if term.get("call").and_then(Value::as_str) == Some("type_of") {
        return None;
    }
    term.get("args")?.as_array()?.iter().find_map(field_of)
}

/// The program that a compared text names: what is after the last separator of a path, when that
/// is a whole file name.
fn program(text: &str) -> Option<String> {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern")]
    let pattern = PATTERN
        .get_or_init(|| Regex::new(r"^[a-z0-9][a-z0-9_.+-]+$").expect("the pattern compiles"));
    let name = text.rsplit(['/', '\\']).next()?.to_lowercase();
    let name = name.strip_prefix('*').unwrap_or(&name);
    pattern.is_match(name).then(|| name.to_owned())
}
