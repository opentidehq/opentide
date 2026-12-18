//! What a backtest reads off a YARA-L rule: the events each event variable is
//! bound to (the rule's source) and the window of its `match` section. Read
//! off the syntax tree, never the text, as the other engines' `inspect`
//! modules are (`opentide_kql::inspect`). The one consumer is
//! `opentide-analysis`'s backtest module.

use crate::syntax::{SyntaxKind, SyntaxNode};

/// The syntax tree of `source`, a rule file: `None` when it has a syntax error
/// (a tree with an error says nothing sure about what the rule reads).
#[must_use]
pub fn syntax_tree(source: &str) -> Option<SyntaxNode> {
    let parsed = crate::parser::parse(source);
    if !parsed.errors.is_empty() {
        return None;
    }
    Some(SyntaxNode::new_root(parsed.green))
}

/// What one event variable (`$e`) of the `events` section is bound to by
/// literal comparisons (`=`), each value as written (`"USER_LOGIN"`, with its
/// quotes, and ` nocase` when the comparison has it).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventSource {
    /// The variable, with its `$`.
    pub variable: String,
    /// The `metadata.event_type` values: alternatives of one another.
    pub event_types: Vec<String>,
    /// The `metadata.log_type` values: alternatives of one another.
    pub log_types: Vec<String>,
}

impl EventSource {
    /// Whether the variable is bound to neither field: its source is every
    /// event, which no count can say.
    #[must_use]
    pub fn is_open(&self) -> bool {
        self.event_types.is_empty() && self.log_types.is_empty()
    }
}

/// The event variables of the first rule's `events` section and what each is
/// bound to, in the order they first appear; `None` when the text is not a
/// rule that parses, or its `events` section is missing.
///
/// A binding is a top-level statement (an `and` chain and parentheses are
/// opened) `$e.metadata.event_type = "X"` or `$e.metadata.log_type = "X"`, or
/// an `or` of such comparisons on one variable and one field. Any other
/// statement binds nothing (it only narrows the events), but a variable it
/// names is still listed, open: a source that is not known is never read as
/// a narrower one.
#[must_use]
pub fn event_sources(source: &str) -> Option<Vec<EventSource>> {
    let root = syntax_tree(source)?;
    let rule = find(&root, SyntaxKind::RULE_DECLARATION)?;
    let events = find(&rule, SyntaxKind::EVENTS_SECTION)?;
    let mut variables: Vec<EventSource> = Vec::new();
    for statement in events.children() {
        for expr in conjuncts(&statement) {
            collect(&expr, &mut variables);
        }
    }
    Some(variables)
}

/// The window of a rule's `match` section.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatchWindow {
    /// The rule has no `match` section: each event is judged alone.
    Absent,
    /// The window as `<n>s`, `<n>m`, `<n>h` or `<n>d`.
    Written(String),
    /// The rule has a `match` section whose window cannot be read (`over
    /// every`, `by first`, a unit that is not a time).
    Unreadable,
}

/// The `match` window of the first rule of `source`; `None` when the text is
/// not a rule that parses.
#[must_use]
pub fn match_window(source: &str) -> Option<MatchWindow> {
    let root = syntax_tree(source)?;
    let rule = find(&root, SyntaxKind::RULE_DECLARATION)?;
    let Some(section) = find(&rule, SyntaxKind::MATCH_SECTION) else {
        return Some(MatchWindow::Absent);
    };
    let Some(window) = find(&section, SyntaxKind::MATCH_WINDOW) else {
        // A `match:` with no window at all.
        return Some(if find(&section, SyntaxKind::MATCH_CLAUSE).is_some() {
            MatchWindow::Unreadable
        } else {
            MatchWindow::Absent
        });
    };
    let tokens: Vec<_> = window
        .children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .collect();
    if let Some(duration) = tokens.iter().find(|t| t.kind() == SyntaxKind::DURATION) {
        return Some(MatchWindow::Written(duration.text().to_ascii_lowercase()));
    }
    let count = tokens
        .iter()
        .find(|t| t.kind() == SyntaxKind::INTEGER)
        .map(|t| t.text().to_owned());
    let unit = find(&window, SyntaxKind::TIME_UNIT).map(|node| node.text().to_string());
    Some(match (count, unit) {
        (Some(count), Some(unit)) => {
            let letter = match unit.to_ascii_lowercase().trim_end_matches('s') {
                "second" => Some('s'),
                "minute" => Some('m'),
                "hour" => Some('h'),
                "day" => Some('d'),
                _ => None,
            };
            letter.map_or(MatchWindow::Unreadable, |letter| {
                MatchWindow::Written(format!("{count}{letter}"))
            })
        }
        _ => MatchWindow::Unreadable,
    })
}

fn find(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxNode> {
    node.descendants()
        .find(|descendant| descendant.kind() == kind)
}

/// The operands of an `and` chain, parentheses opened; any other node alone.
fn conjuncts(node: &SyntaxNode) -> Vec<SyntaxNode> {
    match node.kind() {
        SyntaxKind::AND_EXPR | SyntaxKind::PAREN_EXPR => node
            .children()
            .flat_map(|child| conjuncts(&child))
            .collect(),
        _ => vec![node.clone()],
    }
}

/// `(variable, field path, value)` of `$e.field = "value"`, the value with its
/// quotes and a trailing ` nocase` when the comparison has it.
fn binding(node: &SyntaxNode) -> Option<(String, String, String)> {
    if node.kind() != SyntaxKind::COMPARISON {
        return None;
    }
    let mut operands = node.children();
    let (left, right) = (operands.next()?, operands.next()?);
    let tokens: Vec<_> = node
        .children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .collect();
    let is_equal = tokens.iter().any(|token| token.text() == "=");
    if left.kind() != SyntaxKind::UDM_FIELD || right.kind() != SyntaxKind::LITERAL || !is_equal {
        return None;
    }
    let variable = find_child(&left, SyntaxKind::VARIABLE)?.text().to_string();
    let path: Vec<String> = left
        .children()
        .filter(|child| child.kind() == SyntaxKind::MEMBER)
        .filter_map(|member| {
            member
                .children_with_tokens()
                .filter_map(rowan::NodeOrToken::into_token)
                .find(|token| token.kind() == SyntaxKind::FIELD_NAME)
                .map(|token| token.text().to_owned())
        })
        .collect();
    let literal = right.text().to_string();
    if !literal.starts_with('"') {
        return None;
    }
    let nocase = tokens
        .iter()
        .any(|token| token.text().eq_ignore_ascii_case("nocase"));
    let value = if nocase {
        format!("{literal} nocase")
    } else {
        literal
    };
    Some((variable, path.join("."), value))
}

fn find_child(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxNode> {
    node.children().find(|child| child.kind() == kind)
}

/// The variable `name`'s entry, added open when there is none.
fn entry<'a>(variables: &'a mut Vec<EventSource>, name: &str) -> &'a mut EventSource {
    let index = variables
        .iter()
        .position(|source| source.variable == name)
        .unwrap_or_else(|| {
            variables.push(EventSource {
                variable: name.to_owned(),
                event_types: Vec::new(),
                log_types: Vec::new(),
            });
            variables.len() - 1
        });
    &mut variables[index]
}

/// Records what `node` binds, then lists every variable it names.
fn collect(node: &SyntaxNode, variables: &mut Vec<EventSource>) {
    let mut record = |variable: &str, path: &str, values: Vec<String>| {
        let source = entry(variables, variable);
        match path {
            "metadata.event_type" => source.event_types.extend(values),
            "metadata.log_type" => source.log_types.extend(values),
            _ => {}
        }
    };
    if let Some((variable, path, value)) = binding(node) {
        record(&variable, &path, vec![value]);
    } else if node.kind() == SyntaxKind::OR_EXPR {
        let alternatives: Vec<_> = node.children().map(|child| binding(&child)).collect();
        if let Some(Some((variable, path, _))) = alternatives.first()
            && alternatives.iter().all(|found| {
                found
                    .as_ref()
                    .is_some_and(|(v, p, _)| v == variable && p == path)
            })
        {
            let values = alternatives
                .iter()
                .flatten()
                .map(|(_, _, value)| value.clone())
                .collect();
            record(variable, path, values);
        }
    }
    for field in node
        .descendants()
        .filter(|descendant| descendant.kind() == SyntaxKind::UDM_FIELD)
    {
        if let Some(variable) = find_child(&field, SyntaxKind::VARIABLE) {
            entry(variables, &variable.text().to_string());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(events: &str, tail: &str) -> String {
        format!("rule r {{\n  events:\n{events}\n{tail}\n  condition:\n    $e\n}}\n")
    }

    fn sources(events: &str) -> Option<Vec<EventSource>> {
        event_sources(&rule(events, ""))
    }

    fn one(variable: &str, event_types: &[&str], log_types: &[&str]) -> EventSource {
        EventSource {
            variable: variable.to_owned(),
            event_types: event_types.iter().map(|v| (*v).to_owned()).collect(),
            log_types: log_types.iter().map(|v| (*v).to_owned()).collect(),
        }
    }

    #[test]
    fn a_literal_event_type_binds_its_variable() {
        assert_eq!(
            sources(
                "    $e.metadata.event_type = \"USER_LOGIN\"\n    $e.principal.user.userid = $user"
            ),
            Some(vec![one("$e", &["\"USER_LOGIN\""], &[])])
        );
    }

    #[test]
    fn an_or_on_one_field_is_a_list_and_a_log_type_is_beside_it() {
        assert_eq!(
            sources(
                "    ($e.metadata.event_type = \"A\" or $e.metadata.event_type = \"B\")\n    $e.metadata.log_type = \"OKTA\""
            ),
            Some(vec![one("$e", &["\"A\"", "\"B\""], &["\"OKTA\""])])
        );
    }

    #[test]
    fn an_and_chain_is_opened_and_nocase_is_kept() {
        assert_eq!(
            sources("    $e.metadata.log_type = \"okta\" nocase and $e.target.ip != \"\""),
            Some(vec![one("$e", &[], &["\"okta\" nocase"])])
        );
    }

    #[test]
    fn two_variables_are_two_entries_in_order() {
        assert_eq!(
            sources(
                "    $a.metadata.event_type = \"A\"\n    $b.metadata.log_type = \"B\"\n    $a.principal.hostname = $b.principal.hostname"
            ),
            Some(vec![one("$a", &["\"A\""], &[]), one("$b", &[], &["\"B\""])])
        );
    }

    #[test]
    fn what_binds_nothing_leaves_the_variable_open() {
        for events in [
            "    $e.principal.user.userid = \"x\"",
            "    $e.metadata.event_type = $type",
            "    $e.metadata.event_type = /LOGIN/",
            "    $e.metadata.event_type != \"A\"",
            "    not $e.metadata.event_type = \"A\"",
            "    $e.metadata.event_type = \"A\" or $e.metadata.log_type = \"B\"",
            "    $e.metadata.event_type = `A`",
            "    $e.metadata.event_type in %types",
        ] {
            let found = sources(events).unwrap();
            assert!(
                found.iter().any(EventSource::is_open),
                "{events}: {found:?}"
            );
        }
        // A variable only read beside a bound one is open.
        let found =
            sources("    $e.metadata.event_type = \"A\"\n    $f.target.ip = $e.principal.ip")
                .unwrap();
        assert_eq!(found.len(), 2);
        assert!(found[1].is_open());
    }

    /// A comparison binds only a field to a literal: a right side that is an
    /// expression beginning with a string is not that literal.
    #[test]
    fn a_string_expression_on_the_right_binds_nothing() {
        assert_eq!(
            sources("    $e.metadata.event_type = \"A\" + \"B\""),
            Some(vec![one("$e", &[], &[])])
        );
        assert!(one("$e", &[], &[]).is_open());
    }

    #[test]
    fn text_that_is_not_a_rule_or_does_not_parse_has_no_sources() {
        assert_eq!(event_sources("not a rule"), None);
        assert_eq!(event_sources(""), None);
        assert_eq!(
            event_sources("rule r { events: $e.metadata.event_type = \"A\" condition: $e "),
            None
        );
        assert_eq!(event_sources("rule r { condition: true }"), None);
    }

    fn window(tail: &str) -> Option<MatchWindow> {
        match_window(&rule("    $e.metadata.event_type = \"A\"", tail))
    }

    #[test]
    fn the_match_window_is_read_in_each_written_form() {
        assert_eq!(window(""), Some(MatchWindow::Absent));
        assert_eq!(
            window("  match:\n    $e.principal.hostname over 5m"),
            Some(MatchWindow::Written("5m".into()))
        );
        assert_eq!(
            window("  match:\n    $e.principal.hostname over 48h"),
            Some(MatchWindow::Written("48h".into()))
        );
        assert_eq!(
            window("  match:\n    $e.principal.hostname by 2 hours"),
            Some(MatchWindow::Written("2h".into()))
        );
        assert_eq!(
            window("  match:\n    $e.principal.hostname by 1 day"),
            Some(MatchWindow::Written("1d".into()))
        );
        assert_eq!(
            window("  match:\n    $e.principal.hostname over 30s before $e"),
            Some(MatchWindow::Written("30s".into()))
        );
        // Each unit written as a word, singular or plural, in any case.
        for (tail, written) in [
            ("by 45 seconds", "45s"),
            ("by 1 second", "1s"),
            ("by 10 minutes", "10m"),
            ("by 1 minute", "1m"),
            ("by 15 MINUTES", "15m"),
            ("by 3 hour", "3h"),
            ("by 2 days", "2d"),
        ] {
            assert_eq!(
                window(&format!("  match:\n    $e.principal.hostname {tail}")),
                Some(MatchWindow::Written(written.into())),
                "{tail}"
            );
        }
    }

    #[test]
    fn a_match_window_that_cannot_be_read_is_not_a_window_and_never_absent() {
        // `every` is a search's word, with the duration after it.
        assert_eq!(
            window("  match:\n    $e.principal.hostname over every 5m"),
            Some(MatchWindow::Written("5m".into()))
        );
        // A match with no window is unreadable, never "no match section"; a
        // search's `by first` is not a rule that parses.
        assert_eq!(window("  match:\n    $e.principal.hostname by first"), None);
        assert_eq!(
            window("  match:\n    $e.principal.hostname"),
            Some(MatchWindow::Unreadable)
        );
        assert_eq!(match_window("not a rule"), None);
    }
}
