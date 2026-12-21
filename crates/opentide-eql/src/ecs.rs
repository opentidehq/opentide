//! ECS checks for an EQL query that reads ECS indices (the caller decides,
//! with `opentide_ecs::indices_are_ecs`). The Verifier types each field from
//! the index mapping; on ECS indices that mapping is ECS, so the rules the
//! engine can only hint about without one become errors here. Each rule is a
//! verdict recorded against an ECS-mapped index on every release
//! (`crates/testdata/oracles/elasticsearch/eql-*`): `:`, `like`, and `regex` on a
//! non-string field, an `in` list of numbers on a string field, a function
//! argument or arithmetic operand of the wrong type, and an object used as a
//! value. `==` and `!=` convert their constant, so they are never reported.

use crate::ast;
use crate::check::range;
use crate::check::semantics::{Run, Want, function_name, parameters, strip_parens};
use crate::nav::{span, text};
use crate::parsed;
use crate::regex::string_value;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_core::{Diagnostic, codes};
use opentide_ecs::ValueType;
use opentide_parse::ast::AstNode;

/// The dotted name a field reads, and whether it is optional (`?x`). `None` for an array
/// element (`process.args[0]`).
fn field_name(field: &ast::Field, source: &str) -> Option<(String, bool)> {
    if field.indexes().next().is_some() {
        return None;
    }
    let parts: Vec<String> = field
        .name_parts()
        .map(|part| match part {
            ast::NamePart::Identifier(id) => text(id.syntax(), source).to_string(),
            ast::NamePart::QuotedIdentifier(q) => {
                // The lexer closes a quoted name: a backtick at both ends.
                let t = text(q.syntax(), source);
                let t = t.strip_prefix('`').unwrap_or(t);
                t.strip_suffix('`').unwrap_or(t).replace("``", "`")
            }
        })
        .collect();
    (!parts.is_empty()).then(|| (parts.join("."), field.optional_marker().is_some()))
}

/// The field an expression is, when it is one (through parentheses).
fn as_field(node: &SyntaxNode, source: &str) -> Option<String> {
    ast::Field::cast(strip_parens(node.clone()))
        .and_then(|f| field_name(&f, source))
        .map(|(name, _)| name)
}

/// A number, signed or not, through parentheses.
fn is_number(node: &SyntaxNode) -> bool {
    let mut node = strip_parens(node.clone());
    loop {
        match node.kind() {
            K::NUMBER => return true,
            K::UNARY_EXPRESSION => match node.first_child() {
                Some(operand) => node = strip_parens(operand),
                None => return false,
            },
            _ => return false,
        }
    }
}

/// A field whose ECS type `want` rejects, with that type.
fn mismatch(want: Want, name: &str) -> Option<&'static str> {
    let (value_type, type_name) = opentide_ecs::field_type(name)?;
    let accepted = match want {
        Want::Str => value_type == ValueType::String,
        Want::Int | Want::Numeric => value_type == ValueType::Numeric,
        Want::Bool => value_type == ValueType::Boolean,
        Want::Ip => value_type == ValueType::Ip,
        // A field is never a constant; the engine reports that already.
        Want::StrConst => true,
    };
    (!accepted).then_some(type_name)
}

/// `ecs_type_mismatch` and `ecs_unknown_field` for a query whose indices hold
/// ECS documents. A query that does not parse gets none. The findings'
/// ranges come from one line table ([`opentide_core::with_line_index`]).
pub fn ecs_diagnostics(source: &str) -> Vec<Diagnostic> {
    ecs_diagnostics_for(source, DEFAULT_CATEGORY_FIELD)
}

/// The event category field of an EQL search when the rule sets no
/// `event_category_override`.
const DEFAULT_CATEGORY_FIELD: &str = "event.category";

/// [`ecs_diagnostics`] for a query whose rule names its event category field
/// (`event_category_override`, `event.category` when not set): the category an
/// event query is written for (`info where …`) is a value of that field, so it
/// is checked against that field's allowed values, and it pins an
/// `event.category` only when the field is `event.category`.
pub fn ecs_diagnostics_for(source: &str, category_field: &str) -> Vec<Diagnostic> {
    opentide_core::with_line_index(source, || ecs_diagnostics_lines(source, category_field))
}

fn ecs_diagnostics_lines(source: &str, category_field: &str) -> Vec<Diagnostic> {
    let parsed = parsed::parse(source);
    if parsed.broken(span(&parsed.syntax)) {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut values = opentide_ecs::ValueChecks::default();
    for event in parsed.syntax.preorder() {
        if let rowan::WalkEvent::Enter(node) = event {
            check(&node, source, category_field, &mut values, &mut out);
        }
    }
    out.extend(values.finish());
    out
}

fn check(
    node: &SyntaxNode,
    source: &str,
    category_field: &str,
    values: &mut opentide_ecs::ValueChecks,
    out: &mut Vec<Diagnostic>,
) {
    match node.kind() {
        K::FIELD => check_field(node, source, out),
        K::PREDICATE_EXPRESSION => check_predicate(node, source, out),
        K::FUNCTION_CALL => check_call(node, source, out),
        K::EVENT_QUERY | K::SUBQUERY => {
            check_event_query(node, source, category_field, values, out);
        }
        // Each level of a run of arithmetic, the outermost first, as Elasticsearch's builder
        // nests it.
        K::BINARY_EXPRESSION => {
            let run = Run::of(node);
            for level in (0..run.len()).rev() {
                let operator = run.operator(level).map_or("", |o| o.text());
                for operand in run.operands(level).into_iter().flatten() {
                    arithmetic_operand(operand, operator, source, out);
                }
            }
        }
        K::UNARY_EXPRESSION => {
            let Some(unary) = ast::UnaryExpression::cast(node.clone()) else {
                return;
            };
            let operator = unary.operator().map(|o| o.text().to_owned());
            if let Some(operand) = unary.operand() {
                arithmetic_operand(
                    operand.syntax(),
                    operator.as_deref().unwrap_or(""),
                    source,
                    out,
                );
            }
        }
        _ => {}
    }
}

/// A string literal's value, through parentheses.
fn as_string(node: &SyntaxNode, source: &str) -> Option<String> {
    let node = strip_parens(node.clone());
    (node.kind() == K::STRING)
        .then(|| string_value(text(&node, source)))
        .flatten()
}

/// One comparison of a field with literals: the field, the literals with the
/// nodes they are written in, whether `:` or `in~` compares them without
/// case, and whether it selects them (`==`, `in`, `:`) or excludes them.
struct Literals {
    field: String,
    values: Vec<(String, SyntaxNode)>,
    case_insensitive: bool,
    positive: bool,
}

/// The literals `node` compares a field with: `field == "x"` (either side),
/// `field != "x"`, or `field [not] in|in~|: ("x", ...)`. `like` and `regex`
/// take patterns, which are no values; a list with a non-literal is not read.
fn literals_of(node: &SyntaxNode, source: &str) -> Option<Literals> {
    match node.kind() {
        K::COMPARISON => {
            let comparison = ast::Comparison::cast(node.clone())?;
            let positive = match comparison.operator()?.text() {
                "==" => true,
                "!=" => false,
                _ => return None,
            };
            let (left, right) = (comparison.left()?, comparison.right()?);
            let (field, literal) = match (
                as_field(left.syntax(), source),
                as_field(right.syntax(), source),
            ) {
                (Some(f), None) => (f, right),
                (None, Some(f)) => (f, left),
                _ => return None,
            };
            let value = as_string(literal.syntax(), source)?;
            Some(Literals {
                field,
                values: vec![(value, strip_parens(literal.syntax().clone()))],
                case_insensitive: false,
                positive,
            })
        }
        K::PREDICATE_EXPRESSION => {
            let predicate = ast::PredicateExpression::cast(node.clone())?;
            let operator = predicate.operator()?;
            let case_insensitive = match operator.text() {
                "in" => false,
                "in~" | ":" => true,
                _ => return None,
            };
            let mut exprs = predicate.exprs();
            let field = as_field(exprs.next()?.syntax(), source)?;
            let values = exprs
                .map(|e| {
                    Some((
                        as_string(e.syntax(), source)?,
                        strip_parens(e.syntax().clone()),
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(Literals {
                field,
                values,
                // `:` is the only one with no list form `not` negates.
                case_insensitive,
                positive: predicate.not_token().is_none(),
            })
        }
        _ => None,
    }
}

/// The `event.category` values and `event.type` literals one event query
/// (`process where ...`, `[process where ...]`) compares, and their checks:
/// `ecs_unknown_value` for a literal that is a near miss of an allowed one,
/// `ecs_unexpected_event_type` for an `event.type` the categories it pins do
/// not expect. The pins are the category the query is written for
/// (`process where`) and a positive `event.category` equality in the
/// condition's top-level `and` chain. With another event category field
/// (`category_field`, the rule's `event_category_override`), the header is a
/// value of that field and pins no `event.category`.
fn check_event_query(
    node: &SyntaxNode,
    source: &str,
    category_field: &str,
    values: &mut opentide_ecs::ValueChecks,
    out: &mut Vec<Diagnostic>,
) {
    let at = |n: &SyntaxNode| range(source, span(n));
    let mut pins: Vec<String> = Vec::new();
    let mut pins_case_insensitive = false;
    // `None` once a pin does not name its values outright.
    let mut pins_known = true;
    if let Some(name) = node
        .children()
        .find(|c| c.kind() == K::EVENT_CATEGORY)
        .and_then(|c| c.first_child())
    {
        let value = if name.kind() == K::STRING {
            string_value(text(&name, source))
        } else {
            Some(text(&name, source).to_string())
        };
        match value {
            Some(value) => {
                // An upper-case header is `eql_case_sensitive`'s finding
                // (`check_category_case`): here only a misspelling counts.
                let case_reported = value.chars().any(|c| c.is_ascii_uppercase());
                values.check(category_field, &value, case_reported, || at(&name));
                if category_field == DEFAULT_CATEGORY_FIELD {
                    pins.push(value);
                }
            }
            None => pins_known = false,
        }
    }
    let Some(condition) = node
        .children()
        .last()
        .filter(|c| c.kind() != K::EVENT_CATEGORY)
    else {
        return;
    };
    // The top-level `and` chain.
    let mut chain = vec![condition.clone()];
    while let Some(n) = chain.pop() {
        match n.kind() {
            K::AND_EXPRESSION | K::PARENTHESIZED_EXPRESSION => chain.extend(n.children()),
            K::COMPARISON | K::PREDICATE_EXPRESSION => {
                if let Some(l) = literals_of(&n, source).filter(|l| l.field == "event.category") {
                    if l.positive {
                        pins_case_insensitive |= l.case_insensitive;
                        pins.extend(l.values.into_iter().map(|(v, _)| v));
                    }
                } else if as_field_of_predicate(&n, source).is_some_and(|f| f == "event.category") {
                    // `event.category like "proc*"` and the like: open.
                    pins_known = false;
                }
            }
            _ => {}
        }
    }
    // Every comparison of this event query, not those of a subquery inside it.
    let mut stack = vec![(condition, false)];
    while let Some((n, negated)) = stack.pop() {
        if matches!(n.kind(), K::SUBQUERY | K::RELATIONSHIP) {
            continue;
        }
        if let Some(l) = literals_of(&n, source) {
            for (value, literal) in &l.values {
                if values.check(&l.field, value, l.case_insensitive, || at(literal)) {
                    // A near miss of an allowed value is no value to hint.
                } else if l.field == "event.type"
                    && l.positive
                    && !negated
                    && pins_known
                    && let Some(d) = opentide_ecs::unexpected_event_type_diagnostic(
                        &pins,
                        value,
                        l.case_insensitive || pins_case_insensitive,
                        || at(literal),
                    )
                {
                    out.push(d);
                }
            }
        }
        let negated = negated || n.kind() == K::NOT_EXPRESSION;
        stack.extend(n.children().map(|c| (c, negated)));
    }
}

/// The field a pattern predicate (`like`, `regex`, ...) is applied to.
fn as_field_of_predicate(node: &SyntaxNode, source: &str) -> Option<String> {
    let predicate = ast::PredicateExpression::cast(node.clone())?;
    as_field(predicate.exprs().next()?.syntax(), source)
}

/// A field ECS does not know, or one it maps as an object.
fn check_field(node: &SyntaxNode, source: &str, out: &mut Vec<Diagnostic>) {
    let at = |n: &SyntaxNode| range(source, span(n));
    let Some((name, optional)) =
        ast::Field::cast(node.clone()).and_then(|f| field_name(&f, source))
    else {
        return;
    };
    // `?x` is written for a field that may be missing: not a typo.
    if optional {
        return;
    }
    if let Some(d) = opentide_ecs::unknown_field_diagnostic(&name, || at(node)) {
        out.push(d);
    } else if opentide_ecs::is_object(&name) {
        out.push(Diagnostic::error(
            codes::ECS_TYPE_MISMATCH,
            format!(
                "`{name}` is an object in ECS {}: Elasticsearch EQL reads only its subfields",
                opentide_ecs::version()
            ),
            at(node),
        ));
    }
}

/// A predicate (`:`, `like`, `regex`, `in`) whose subject ECS types against its values.
fn check_predicate(node: &SyntaxNode, source: &str, out: &mut Vec<Diagnostic>) {
    let at = |n: &SyntaxNode| range(source, span(n));
    let Some(predicate) = ast::PredicateExpression::cast(node.clone()) else {
        return;
    };
    let operator = predicate
        .operator()
        .map(|o| o.text().to_owned())
        .unwrap_or_default();
    let mut exprs = predicate.exprs();
    let Some(subject) = exprs.next() else {
        return;
    };
    let Some(name) = as_field(subject.syntax(), source) else {
        return;
    };
    match operator.as_str() {
        ":" | "like" | "like~" | "regex" | "regex~" => {
            if let Some(type_name) = mismatch(Want::Str, &name) {
                out.push(opentide_ecs::type_mismatch(
                    &name,
                    type_name,
                    &format!("`{operator}`, which compares strings,"),
                    at(subject.syntax()),
                ));
            }
        }
        "in" => {
            let values: Vec<ast::Expr> = exprs.collect();
            let is_string =
                opentide_ecs::field_type(&name).is_some_and(|(t, _)| t == ValueType::String);
            if is_string && !values.is_empty() && values.iter().all(|v| is_number(v.syntax())) {
                let type_name = opentide_ecs::field_type(&name).map_or("", |(_, t)| t);
                out.push(opentide_ecs::type_mismatch(
                    &name,
                    type_name,
                    "an `in` list of numbers (quote them)",
                    at(node),
                ));
            }
        }
        _ => {}
    }
}

/// A function call whose field arguments ECS maps as the wrong type.
fn check_call(node: &SyntaxNode, source: &str, out: &mut Vec<Diagnostic>) {
    let at = |n: &SyntaxNode| range(source, span(n));
    let Some(call) = ast::FunctionCall::cast(node.clone()) else {
        return;
    };
    let name = function_name(&call, source);
    let Some((params, variadic)) = parameters(&name) else {
        return;
    };
    let display = call.name().map_or("", |n| text(n.syntax(), source));
    for (i, arg) in call.exprs().enumerate() {
        let want = match params.get(i) {
            Some(w) => *w,
            None if variadic => params[params.len() - 1],
            None => break,
        };
        let Some(field) = as_field(arg.syntax(), source) else {
            continue;
        };
        if let Some(type_name) = mismatch(want, &field) {
            out.push(opentide_ecs::type_mismatch(
                &field,
                type_name,
                &format!(
                    "it as an argument of `{display}`, which takes {}",
                    want_name(want)
                ),
                at(arg.syntax()),
            ));
        }
    }
}

/// An arithmetic operand that is a field ECS does not map as a number.
fn arithmetic_operand(
    operand: &SyntaxNode,
    operator: &str,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let Some(field) = as_field(operand, source) else {
        return;
    };
    if let Some(type_name) = mismatch(Want::Numeric, &field) {
        out.push(opentide_ecs::type_mismatch(
            &field,
            type_name,
            &format!("arithmetic (`{operator}`)"),
            range(source, span(operand)),
        ));
    }
}

fn want_name(want: Want) -> &'static str {
    match want {
        Want::Str | Want::StrConst => "a string",
        Want::Int => "an integer",
        Want::Numeric => "a number",
        Want::Bool => "a boolean",
        Want::Ip => "an ip field",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::Severity;

    fn mismatch_in(query: &str) -> bool {
        ecs_diagnostics(query)
            .iter()
            .any(|d| d.code == codes::ECS_TYPE_MISMATCH && d.severity == Severity::Error)
    }

    #[test]
    fn rejected_on_an_ecs_mapping() {
        // crates/testdata/oracles/elasticsearch/eql-*: ERR on every release.
        for query in [
            "process where process.name + 1 == 1",
            "network where cidrMatch(source.address, \"10.0.0.0/8\")",
            "process where process.pid : \"4624\"",
            "process where event.code in (4624, 4625)",
            "process where length(process.pid) > 0",
            "process where process.pid like \"4*\"",
            "process where number(process.pid) == 1",
            "process where startsWith(process.pid, \"1\")",
            "any where host : \"x\"",
            "network where source.ip : \"10.*\"",
            "network where source.ip regex~ \"10\\\\..*\"",
        ] {
            assert!(mismatch_in(query), "{query}: {:?}", ecs_diagnostics(query));
        }
    }

    #[test]
    fn accepted_on_an_ecs_mapping() {
        for query in [
            // `==` converts the constant (eq_string_long_field: OK).
            "process where process.pid == \"4624\"",
            "process where event.code == 4624",
            "process where process.name : \"cmd.exe\" and process.pid > 4",
            "network where cidrmatch(destination.ip, \"10.0.0.0/8\")",
            "process where process.args[0] : \"x\"",
            "process where ?process.Ext.api.name : \"x\" and process.parent.name like~ \"a*\"",
            "sequence by host.id, source.ip [authentication where true] [process where true]",
            "process where winlog.event_id : \"4688\" and process.command_line.text : \"x\"",
            "process where length(process.name) > 3 and process.pid + 1 > 2",
        ] {
            assert!(
                ecs_diagnostics(query).is_empty(),
                "{query}: {:?}",
                ecs_diagnostics(query)
            );
        }
    }

    #[test]
    fn near_misses_warn() {
        let d = ecs_diagnostics("process where process.nmae == \"x\"");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_FIELD);
        assert_eq!(d[0].suggestion.as_deref(), Some("process.name"));
        // An optional field may be missing on purpose.
        assert!(ecs_diagnostics("process where ?process.nmae == \"x\"").is_empty());
    }

    fn values_of(query: &str) -> Vec<Diagnostic> {
        ecs_diagnostics(query)
            .into_iter()
            .filter(|d| {
                d.code == codes::ECS_UNKNOWN_VALUE || d.code == codes::ECS_UNEXPECTED_EVENT_TYPE
            })
            .collect()
    }

    #[test]
    fn a_near_miss_of_an_allowed_value_warns() {
        let d = values_of("process where event.type == \"strat\"");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_VALUE);
        assert_eq!(d[0].severity, Severity::Warning);
        assert_eq!(d[0].suggestion.as_deref(), Some("start"));
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (28, 35)
        );
        for query in [
            // The event category the query is written for, bare or quoted;
            // the category is matched exactly.
            "proces where true",
            "\"proces\" where true",
            "sequence by host.id [proces where true] [file where true]",
            "process where event.outcome != \"sucess\"",
            "process where \"sucess\" == event.outcome",
            "process where event.outcome in (\"success\", \"faliure\")",
            "process where event.outcome not in (\"sucess\")",
            // `==` and `in` are exact.
            "process where event.type == \"Start\"",
            "process where event.type in (\"START\")",
            "any where event.category == \"proces\"",
            // `:` and `in~` ignore case, and still catch a typo.
            "process where event.type : \"strat\"",
            "process where event.type in~ (\"strat\")",
            "process where event.type : (\"start\", \"strat\")",
        ] {
            let d = values_of(query);
            assert_eq!(d.len(), 1, "{query}: {d:?}");
            assert_eq!(d[0].code, codes::ECS_UNKNOWN_VALUE, "{query}");
        }
    }

    #[test]
    fn allowed_literals_and_patterns_are_not_values() {
        for query in [
            "process where event.type == \"start\" and event.outcome in (\"success\", \"failure\")",
            // `:` and `in~` ignore case: the same value.
            "process where event.type : \"START\"",
            "process where event.type in~ (\"Start\", \"END\")",
            // Custom categories, wildcards, patterns, non-literals.
            "dns where true",
            "any where true",
            "process where event.type : \"star*\"",
            "process where event.type like \"strat\"",
            "process where event.type like~ \"strat\"",
            "process where event.type regex \"strat\"",
            "process where event.type == other.field",
            "process where event.type in (\"strat\", other.field)",
            "process where event.type > \"strat\"",
            "process where length(event.type) == 5",
            "process where process.name == \"strat\"",
            "process where event.type[0] == \"strat\"",
        ] {
            assert!(
                values_of(query).is_empty(),
                "{query}: {:?}",
                values_of(query)
            );
        }
    }

    #[test]
    fn a_declared_field_is_not_checked_for_values() {
        let _scope = opentide_core::datasets::scope_thread(Some(
            opentide_core::datasets::DeclaredDatasets::from_visibility(
                r#"
[[logsources]]
name = "logs-custom.*"
description = "Custom."
system = "elastic"

[logsources.columns]
"event.category" = { type = "keyword" }
"event.type" = { type = "keyword" }
"#,
            )
            .unwrap(),
        ));
        let query = "proces where event.type == \"strat\"";
        opentide_ecs::with_declared_fields(&["logs-custom.*"], || {
            assert!(values_of(query).is_empty());
            assert!(values_of("process where event.type == \"connection\"").is_empty());
        });
        assert_eq!(values_of(query).len(), 2);
    }

    #[test]
    fn an_event_type_the_pinned_category_does_not_expect_is_a_hint() {
        let d = values_of("process where event.type == \"connection\"");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNEXPECTED_EVENT_TYPE);
        assert_eq!(d[0].severity, Severity::Hint);
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (28, 40)
        );
        for query in [
            "\"process\" where event.type == \"connection\"",
            "process where event.type in (\"start\", \"connection\")",
            "process where event.type : \"Connection\"",
            "process where event.type in~ (\"CONNECTION\")",
            "process where process.name == \"a\" and (event.type == \"x\" or event.type == \"connection\")",
            "any where event.category == \"process\" and event.type == \"connection\"",
            "any where event.type == \"connection\" and event.category in (\"process\", \"file\")",
            "any where event.category : \"Process\" and event.type == \"connection\"",
            "process where event.category == \"file\" and event.type == \"connection\"",
            "sequence by host.id [process where event.type == \"connection\"] [network where event.type == \"connection\"]",
            "process where event.type == \"connection\" | head 5",
        ] {
            let d = values_of(query);
            assert_eq!(d.len(), 1, "{query}: {d:?}");
            assert_eq!(d[0].code, codes::ECS_UNEXPECTED_EVENT_TYPE, "{query}");
        }
        // Each event of a sequence has its own category.
        let d = values_of(
            "sequence [process where event.type == \"connection\"] [process where event.type == \"connection\"]",
        );
        assert_eq!(d.len(), 2, "{d:?}");
    }

    #[test]
    fn an_event_type_is_not_hinted_without_a_certain_pin() {
        for query in [
            // Expected with the category.
            "process where event.type == \"start\"",
            "network where event.type == \"connection\"",
            "any where event.category in (\"process\", \"network\") and event.type == \"connection\"",
            // No pin: `any`, a custom category, an `or`, a negation, a pattern.
            "any where event.type == \"connection\"",
            "dns where event.type == \"connection\"",
            "any where event.category == \"process\" or event.type == \"connection\"",
            "any where not event.category == \"process\" and event.type == \"connection\"",
            "any where event.category != \"process\" and event.type == \"connection\"",
            "any where event.category not in (\"process\") and event.type == \"connection\"",
            "any where event.category like \"proc*\" and event.type == \"connection\"",
            "any where event.category : \"proc*\" and event.type == \"connection\"",
            // A pattern on the category opens the header's pin too.
            "process where event.category like \"net*\" and event.type == \"connection\"",
            "process where event.category : \"net*\" and event.type == \"connection\"",
            "any where event.category == \"process\" and event.type == other",
            // The type is excluded, or open.
            "process where event.type != \"connection\"",
            "process where not event.type == \"connection\"",
            "process where event.type not in (\"connection\")",
            "process where event.type like \"conn*\"",
            "process where event.type : \"conn*\"",
            // Not an ECS event type: a custom one is the value check's business.
            "process where event.type == \"process_started\"",
        ] {
            let found = values_of(query);
            assert!(found.is_empty(), "{query}: {found:?}");
        }
        // A lineage's subquery has its own category, and its own event types.
        let nested =
            values_of("process where descendant of [network where event.type == \"connection\"]");
        assert!(nested.is_empty(), "{nested:?}");
    }

    #[test]
    fn an_upper_case_header_is_left_to_eql_case_sensitive() {
        let codes =
            |q: &str| -> Vec<String> { ecs_diagnostics(q).into_iter().map(|d| d.code).collect() };
        assert!(codes("PROCESS where true").is_empty());
        // A misspelling in any case is still a value finding.
        assert_eq!(
            codes("PROCES where true"),
            vec!["ecs_unknown_value".to_string()]
        );
    }

    #[test]
    fn an_event_category_override_moves_the_header_to_its_field() {
        let with = |query: &str, field: &str| -> Vec<Diagnostic> {
            ecs_diagnostics_for(query, field)
                .into_iter()
                .filter(|d| {
                    d.code == codes::ECS_UNKNOWN_VALUE || d.code == codes::ECS_UNEXPECTED_EVENT_TYPE
                })
                .collect()
        };
        // `event_category_override: event.type` (Elastic's AWS rules): the
        // header is an `event.type`, so `info` is allowed and pins no category.
        assert!(with("info where event.type == \"connection\"", "event.type").is_empty());
        assert!(with("process where event.type == \"connection\"", "event.type").is_empty());
        let d = with("inf0 where true", "event.type");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].suggestion.as_deref(), Some("info"));
        // A field without allowed values checks no header.
        assert!(with("proces where true", "event.action").is_empty());
        // An explicit `event.category` equality still pins.
        assert_eq!(
            with(
                "any where event.category == \"process\" and event.type == \"connection\"",
                "event.action"
            )
            .len(),
            1
        );
        // The default field is `event.category`.
        assert_eq!(
            with("proces where true", "event.category"),
            values_of("proces where true")
        );
        assert_eq!(values_of("proces where true").len(), 1);
    }

    #[test]
    fn both_spellings_of_a_value_are_a_known_difference() {
        for query in [
            "any where event.outcome in (\"success\", \"Success\")",
            "any where event.outcome == \"Success\" or event.outcome == \"success\"",
        ] {
            assert!(values_of(query).is_empty(), "{query}");
        }
        assert_eq!(values_of("any where event.outcome == \"Success\"").len(), 1);
    }
}
