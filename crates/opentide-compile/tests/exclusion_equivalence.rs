//! RFC 0025, "Equivalence": over generated rows, the query with its
//! exclusions keeps exactly the rows of `R and not (E1 or … or En)`. The
//! compiled stage is read back by a reference evaluator of the filter's
//! grammar (quoted values with their escapes, `*`, `IN`, `AND`, `OR`), with
//! Splunk `search`'s comparison: without case, and a missing field matches no
//! term.

#![expect(
    clippy::unwrap_used,
    reason = "a golden file that does not read fails the test"
)]

use std::collections::BTreeMap;

use opentide_compile::exclusions::{Target, compile_written};
use opentide_compile::json::Json;
use opentide_schema::platforms::PlatformId;
use proptest::prelude::*;

const FIELDS: [&str; 3] = ["dest", "user", "CommandLine"];

type Row = BTreeMap<&'static str, String>;

/// One condition: a field, an operator and a value.
#[derive(Debug, Clone)]
struct Condition {
    field: &'static str,
    operator: &'static str,
    values: Vec<String>,
}

impl Condition {
    fn holds(&self, row: &Row) -> bool {
        let Some(found) = row.get(self.field).map(|v| v.to_lowercase()) else {
            return false;
        };
        self.values.iter().any(|value| {
            let value = value.to_lowercase();
            match self.operator {
                "is" => found == value,
                "contains" => found.contains(&value),
                "starts_with" => found.starts_with(&value),
                _ => found.ends_with(&value),
            }
        })
    }
}

/// A value with what a quoted string has to escape.
fn value() -> impl Strategy<Value = String> {
    "[aAb \"\\\\()]{1,4}"
}

fn condition() -> impl Strategy<Value = Condition> {
    (
        prop::sample::select(FIELDS.to_vec()),
        prop::sample::select(vec!["is", "contains", "starts_with", "ends_with"]),
        prop::collection::vec(value(), 1..3),
    )
        .prop_map(|(field, operator, mut values)| {
            if operator != "is" {
                values.truncate(1);
            }
            Condition {
                field,
                operator,
                values,
            }
        })
}

fn row() -> impl Strategy<Value = Row> {
    prop::collection::btree_map(prop::sample::select(FIELDS.to_vec()), value(), 0..=3)
}

fn written(entries: &[Vec<Condition>]) -> Json {
    let entries: Vec<serde_json::Value> = entries
        .iter()
        .enumerate()
        .map(|(at, conditions)| {
            let conditions: Vec<serde_json::Value> = conditions
                .iter()
                .map(|condition| {
                    let value = match condition.values.as_slice() {
                        [one] => serde_json::json!(one),
                        many => serde_json::json!(many),
                    };
                    let mut written = serde_json::json!({ "field": condition.field });
                    written[condition.operator] = value;
                    written
                })
                .collect();
            serde_json::json!({
                "name": format!("e{at}"), "reason": "r", "owner": "o", "match": conditions,
            })
        })
        .collect();
    Json::from(&serde_json::Value::Array(entries))
}

/// The reference evaluator of the filter inside `| search NOT (…)`.
struct Reader<'t> {
    rest: &'t str,
}

impl Reader<'_> {
    fn eat(&mut self, token: &str) -> bool {
        self.rest
            .strip_prefix(token)
            .map(|rest| self.rest = rest)
            .is_some()
    }

    fn any(&mut self, row: &Row) -> bool {
        let mut holds = self.all(row);
        while self.eat(" OR ") {
            holds |= self.all(row);
        }
        holds
    }

    fn all(&mut self, row: &Row) -> bool {
        let mut holds = self.term(row);
        while self.eat(" AND ") {
            holds &= self.term(row);
        }
        holds
    }

    fn term(&mut self, row: &Row) -> bool {
        if self.eat("(") {
            let holds = self.any(row);
            assert!(self.eat(")"), "unclosed at {}", self.rest);
            return holds;
        }
        let end = self.rest.find(['=', ' ']).unwrap();
        let (field, rest) = self.rest.split_at(end);
        self.rest = rest;
        let found = row.get(field);
        if self.eat(" IN (") {
            let mut holds = false;
            loop {
                holds |= matches(found, &self.quoted());
                if !self.eat(", ") {
                    break;
                }
            }
            assert!(self.eat(")"));
            return holds;
        }
        assert!(self.eat("="), "no operator at {}", self.rest);
        matches(found, &self.quoted())
    }

    /// The pattern a quoted string writes: its literal runs, split at `*`.
    fn quoted(&mut self) -> Vec<String> {
        assert!(self.eat("\""), "no string at {}", self.rest);
        let mut parts = vec![String::new()];
        let mut chars = self.rest.chars();
        while let Some(c) = chars.next() {
            match c {
                '"' => {
                    self.rest = chars.as_str();
                    return parts;
                }
                '*' => parts.push(String::new()),
                '\\' => parts.last_mut().unwrap().push(chars.next().unwrap()),
                c => parts.last_mut().unwrap().push(c),
            }
        }
        panic!("an unterminated string")
    }
}

fn matches(found: Option<&String>, parts: &[String]) -> bool {
    let Some(found) = found.map(|v| v.to_lowercase()) else {
        return false;
    };
    match parts {
        [one] => found == one.to_lowercase(),
        [before, middle, after] if before.is_empty() && after.is_empty() => {
            found.contains(&middle.to_lowercase())
        }
        [before, after] if before.is_empty() => found.ends_with(&after.to_lowercase()),
        [before, after] if after.is_empty() => found.starts_with(&before.to_lowercase()),
        other => panic!("not a pattern opentide writes: {other:?}"),
    }
}

proptest! {
    #[test]
    fn splunk_removes_exactly_the_excluded_rows(
        entries in prop::collection::vec(prop::collection::vec(condition(), 1..3), 1..3),
        rows in prop::collection::vec(row(), 1..8),
    ) {
        let base = "index=main";
        let compiled = compile_written(
            base,
            Some(&written(&entries)),
            &Target::of(PlatformId::Splunk, Some(&Json::object(Vec::<(String, Json)>::new())), "r"),
            "t",
            jiff::civil::date(2026, 1, 1),
        )
        .unwrap();
        let filter = compiled
            .strip_prefix("index=main\n| search NOT (")
            .and_then(|rest| rest.strip_suffix(')'))
            .unwrap();
        for row in &rows {
            let excluded = entries
                .iter()
                .any(|conditions| conditions.iter().all(|c| c.holds(row)));
            let mut reader = Reader { rest: filter };
            let found = reader.any(row);
            prop_assert_eq!(reader.rest, "");
            prop_assert_eq!(found, excluded, "{} over {:?}", compiled, row);
        }
    }
}
