//! What an Elastic rule takes: every entry where events have to exist, and
//! only an entry on a key where an `eql` sequence waits for a missing event, or
//! a `new_terms` rule learns from history ("An entry on a key").
//!
//! Verus: out of scope (rule 3): a finite table of rule forms, each held by the spec's forms.yaml

use opentide_core::json::Json;
use opentide_eql::{SyntaxKind as K, SyntaxNode};
use opentide_schema::objects::platform::Exclusion;

use super::{Reach, Row, Unsafe, quoted, scalar};

pub(super) fn elastic(block: &Json) -> Reach {
    let kind = block.get("type").and_then(Json::as_str);
    match kind {
        // `machine_learning` takes no exclusion, which its own finding says.
        Some("query" | "threshold" | "threat_match" | "esql" | "machine_learning") => Reach::Every,
        Some("new_terms") => new_terms(block),
        Some("eql") => match block.get("query").and_then(Json::as_str) {
            Some(query) => sequence(query),
            None => Reach::unjudged(&["query"], "", "the rule has no `query` to read".to_owned()),
        },
        Some(other) => Reach::unjudged(
            &["type"],
            other,
            format!("the rule has `type: {}`", quoted(other)),
        ),
        None => Reach::unjudged(&["type"], "", "the rule has no `type`".to_owned()),
    }
}

fn new_terms(block: &Json) -> Reach {
    let fields = match block.get("new_terms").and_then(|terms| terms.get("fields")) {
        Some(Json::Array(fields)) => fields.iter().map(scalar).collect(),
        _ => Vec::new(),
    };
    keys(
        fields,
        Unsafe::new(
            Row::NewTerms,
            &["type"],
            "new_terms",
            "the rule has `type: new_terms`".to_owned(),
        ),
    )
}

/// Whether ECS defines `field` with one value per event.
fn one_value(field: &str) -> bool {
    opentide_ecs::field(field).is_some_and(|known| !known.array)
}

/// The rule that takes only an entry on `fields`; its advice names those an
/// entry can be on.
fn keys(fields: Vec<String>, mut why: Unsafe) -> Reach {
    why.offers = fields
        .iter()
        .filter(|field| one_value(field))
        .cloned()
        .collect();
    Reach::Keys(fields, why)
}

/// `None` when every condition of `entry` is on one of `fields`, and ECS
/// defines each with one value per event: the entry then takes away everything
/// about the values it names.
pub(super) fn on_keys(fields: &[String], why: &Unsafe, entry: &Exclusion) -> Option<Unsafe> {
    let conditions = entry
        .r#match
        .as_deref()
        .filter(|conditions| !conditions.is_empty());
    let Some(conditions) =
        conditions.filter(|all| all.iter().all(|one| fields.contains(&one.field)))
    else {
        return Some(why.clone());
    };
    let many = conditions
        .iter()
        .map(|condition| condition.field.as_str())
        .find(|field| !one_value(field))?;
    let mut why = why.clone();
    why.has.push_str(&if opentide_ecs::field(many).is_some() {
        format!(", and `{many}` is a list in ECS, so one event can hold several of its values")
    } else {
        format!(
            ", and ECS does not define `{many}`, so it cannot be shown to hold one value per event"
        )
    });
    Some(why)
}

/// The text of `source` under `node`.
fn text<'s>(source: &'s str, node: &SyntaxNode) -> &'s str {
    let range = node.text_range();
    source
        .get(usize::from(range.start())..usize::from(range.end()))
        .unwrap_or_default()
        .trim()
}

/// What an `eql` rule takes.
fn sequence(query: &str) -> Reach {
    let parsed = opentide_eql::parser::parse(query);
    if !parsed.errors.is_empty() {
        return Reach::unjudged(
            &["query"],
            "",
            "the rule's EQL query does not parse".to_owned(),
        );
    }
    let root = SyntaxNode::new_root(parsed.green);
    if let Some(pipe) = root.descendants().find(|node| node.kind() == K::PIPE_STAGE) {
        let start = usize::from(pipe.text_range().start());
        let pipe = text(query, &pipe);
        return Reach::No(
            Unsafe::new(
                Row::Pipe,
                &["query"],
                pipe.lines().next().unwrap_or(pipe),
                format!("the rule's query has `{}`", quoted(pipe)),
            )
            .starting(query, start),
        );
    }
    let missing = root
        .descendants()
        .find(|node| node.kind() == K::MISSING_EVENT_OPEN)
        .and_then(|open| open.parent());
    let until = root
        .descendants_with_tokens()
        .filter_map(|element| element.into_token())
        .find(|token| token.kind() == K::UNTIL_KW);
    let why = if let Some(missing) = missing {
        let start = usize::from(missing.text_range().start());
        let missing = text(query, &missing);
        Unsafe::new(
            Row::Missing,
            &["query"],
            "![",
            format!(
                "the rule's query has `{}`, an event that must not happen",
                quoted(missing)
            ),
        )
        .starting(query, start)
    } else if let Some(until) = until {
        let start = usize::from(until.text_range().start());
        let end = until
            .parent()
            .map_or(query.len(), |node| usize::from(node.text_range().end()));
        let clause = query.get(start..end).unwrap_or_default().trim();
        Unsafe::new(
            Row::Missing,
            &["query"],
            "until",
            format!(
                "the rule's query has `{}`, an event that ends the sequence",
                quoted(clause)
            ),
        )
        .starting(query, start)
    } else {
        return Reach::Every;
    };
    // The keys every step shares: the `by` right after `sequence`.
    let shared = root
        .descendants()
        .find(|node| node.kind() == K::SEQUENCE)
        .and_then(|sequence| sequence.children().next())
        .filter(|first| first.kind() == K::JOIN_KEYS)
        .map(|by| {
            by.children()
                .filter(|key| key.kind() == K::FIELD)
                .map(|key| text(query, &key).to_owned())
                .collect()
        })
        .unwrap_or_default();
    keys(shared, why)
}
