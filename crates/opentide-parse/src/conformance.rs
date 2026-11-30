//! Checks a syntax tree against its language's `.ungram`: the test helper
//! that keeps a parser and its documented grammar from drifting apart.
//!
//! `cargo xtask codegen` writes, beside the typed AST, a `RULES` table of
//! [`NodeRule`]s: for each node kind, the ungrammar rule its children must
//! match, as data, so this crate depends on no grammar reader. [`check`]
//! walks a tree and reports every node whose children (trivia aside) do not
//! match, each with its range.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

use rowan::{Language, NodeOrToken, SyntaxNode, SyntaxToken, TextRange};

use crate::Grammar;
use crate::ast::AstNode;

/// An ungrammar rule over raw syntax kinds (labels erased, enum nodes
/// expanded into the alternatives they stand for).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rule {
    /// One child, node or token, of this raw kind.
    Kind(u16),
    /// The rules one after the other.
    Seq(&'static [Rule]),
    /// Any one of the rules.
    Alt(&'static [Rule]),
    /// The rule or nothing.
    Opt(&'static Rule),
    /// The rule any number of times.
    Rep(&'static Rule),
}

/// What the children of one node kind must match.
#[derive(Debug, Clone, Copy)]
pub struct NodeRule {
    /// The raw kind of the nodes this rule is for.
    pub kind: u16,
    /// The node's name in the grammar.
    pub name: &'static str,
    /// The rule as written in the `.ungram`, for messages.
    pub text: &'static str,
    /// The rule the node's children are checked against.
    pub rule: Rule,
}

/// A node whose children do not match its rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mismatch {
    /// The node's range in the source.
    pub range: TextRange,
    /// The node's kind, as the language names it.
    pub kind: String,
    /// What is wrong.
    pub message: String,
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at {:?}: {}", self.kind, self.range, self.message)
    }
}

/// Every node of the tree under `root` (itself included) whose children do
/// not match its rule in `rules`, in source order. `grammar.trivia` kinds are
/// ignored; a node of `grammar.error`, or of a kind with no rule, is a
/// mismatch.
pub fn check<L: Language>(
    root: &SyntaxNode<L>,
    rules: &[NodeRule],
    grammar: Grammar,
) -> Vec<Mismatch> {
    let by_kind: HashMap<u16, &NodeRule> = rules.iter().map(|r| (r.kind, r)).collect();
    let mut found = Vec::new();
    for node in root.descendants() {
        let raw = L::kind_to_raw(node.kind()).0;
        let mut mismatch = |message: String| {
            found.push(Mismatch {
                range: node.text_range(),
                kind: format!("{:?}", node.kind()),
                message,
            });
        };
        if raw == grammar.error.0 {
            mismatch("a syntax error node".to_owned());
            continue;
        }
        let Some(rule) = by_kind.get(&raw) else {
            mismatch("the grammar has no rule for this node kind".to_owned());
            continue;
        };
        let children: Vec<u16> = node
            .children_with_tokens()
            .map(|child| match child {
                NodeOrToken::Node(n) => L::kind_to_raw(n.kind()).0,
                NodeOrToken::Token(t) => L::kind_to_raw(t.kind()).0,
            })
            .filter(|&kind| !grammar.trivia.contains(rowan::SyntaxKind(kind)))
            .collect();
        let mut reached = 0;
        let ends = advance(&rule.rule, &children, &BTreeSet::from([0]), &mut reached);
        if ends.contains(&children.len()) {
            continue;
        }
        let name =
            |index: usize| format!("{:?}", L::kind_from_raw(rowan::SyntaxKind(children[index])));
        let problem = if reached < children.len() {
            format!("child {reached} ({}) is not allowed here", name(reached))
        } else {
            "the children end before the rule does".to_owned()
        };
        mismatch(format!("{problem}; `{} = {}`", rule.name, rule.text));
    }
    found
}

/// Panics, listing every mismatch, unless the tree conforms to `rules`.
///
/// # Panics
///
/// When [`check`] finds a mismatch.
#[track_caller]
pub fn assert_conforms<L: Language>(root: &SyntaxNode<L>, rules: &[NodeRule], grammar: Grammar) {
    let found = check(root, rules, grammar);
    assert!(
        found.is_empty(),
        "the tree does not conform to its grammar:\n{}",
        found
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n")
    );
}

/// The positions in `input` a match of `rule` can end at, from each of the
/// positions in `from`; `reached` is raised to the furthest position any
/// partial match got to.
fn advance(
    rule: &Rule,
    input: &[u16],
    from: &BTreeSet<usize>,
    reached: &mut usize,
) -> BTreeSet<usize> {
    if let Some(&last) = from.last() {
        *reached = (*reached).max(last);
    }
    match rule {
        Rule::Kind(kind) => from
            .iter()
            .filter(|&&at| input.get(at) == Some(kind))
            .map(|at| at + 1)
            .inspect(|&at| *reached = (*reached).max(at))
            .collect(),
        Rule::Seq(rules) => rules
            .iter()
            .fold(from.clone(), |at, rule| advance(rule, input, &at, reached)),
        Rule::Alt(rules) => rules
            .iter()
            .flat_map(|rule| advance(rule, input, from, reached))
            .collect(),
        Rule::Opt(rule) => {
            let mut ends = advance(rule, input, from, reached);
            ends.extend(from);
            ends
        }
        Rule::Rep(rule) => {
            let mut ends = from.clone();
            let mut frontier = from.clone();
            while !frontier.is_empty() {
                let next = advance(rule, input, &frontier, reached);
                frontier = next.difference(&ends).copied().collect();
                ends.extend(&frontier);
            }
            ends
        }
    }
}

/// What reading every accessor of a typed AST over trees found: how often
/// each node kind was visited, and every accessor result that disagrees with
/// the grammar. `cargo xtask codegen` writes the `exercise` function that
/// fills it (a test-support item of each generated module, hidden like the
/// module); [`assert_accessors`] holds the result to the grammar.
#[derive(Debug, Default)]
pub struct Visits {
    /// Per node kind (its name in the grammar), the nodes visited.
    pub kinds: BTreeMap<&'static str, usize>,
    /// Every accessor result that is not what the grammar declares.
    pub problems: Vec<String>,
}

impl Visits {
    /// Adds what `other` found (the next tree's).
    pub fn merge(&mut self, other: Self) {
        for (kind, count) in other.kinds {
            *self.kinds.entry(kind).or_default() += count;
        }
        self.problems.extend(other.problems);
    }
}

/// Panics unless every accessor of `visits` agreed with the grammar and every
/// node kind of `rules` was visited, bar the kinds in `unreachable`: each a
/// kind and the reason no tree can have it. An entry that was visited or is
/// not a kind of the grammar fails too, so the list cannot go stale.
///
/// # Panics
///
/// On any of those, naming each.
#[track_caller]
pub fn assert_accessors(visits: &Visits, rules: &[NodeRule], unreachable: &[(&str, &str)]) {
    let mut failures: Vec<String> = visits.problems.iter().take(20).cloned().collect();
    for rule in rules {
        let seen = visits.kinds.get(rule.name).copied().unwrap_or(0);
        let allowed = unreachable.iter().find(|(kind, _)| *kind == rule.name);
        match (seen, allowed) {
            (0, None) => failures.push(format!("no tree has a `{}` node", rule.name)),
            (1.., Some((kind, why))) => {
                failures.push(format!(
                    "`{kind}` is listed unreachable ({why}) but was visited"
                ));
            }
            _ => {}
        }
    }
    for (kind, _) in unreachable {
        if !rules.iter().any(|rule| rule.name == *kind) {
            failures.push(format!(
                "`{kind}` is listed unreachable but is no node kind"
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "the generated accessors disagree with the grammar:\n{}",
        failures.join("\n")
    );
}

/// Reads the accessors of one node for the generated `exercise`: each
/// accessor's result is checked against the kinds the grammar declares for
/// it, against the node it came from (its parent) and against the tree (a
/// child of that node, a repeated accessor's in source order); [`finish`]
/// then checks that the accessors, together, returned every child node the
/// parser made (trivia and error nodes aside).
///
/// [`finish`]: Probe::finish
pub struct Probe<L: Language> {
    node: SyntaxNode<L>,
    name: &'static str,
    grammar: Grammar,
    /// The index among the node's children of each child node some accessor
    /// returned.
    read: BTreeSet<usize>,
    problems: Vec<String>,
}

impl<L: Language> Probe<L> {
    /// A probe of `node`, a node of the kind the grammar calls `name`.
    #[must_use]
    pub fn new(node: &SyntaxNode<L>, name: &'static str, grammar: Grammar) -> Self {
        Self {
            node: node.clone(),
            name,
            grammar,
            read: BTreeSet::new(),
            problems: Vec::new(),
        }
    }

    fn kind_name(raw: u16) -> String {
        format!("{:?}", L::kind_from_raw(rowan::SyntaxKind(raw)))
    }

    /// Checks one child, node or token, that `accessor` returned: its kind is
    /// one of `declared`, its parent is the node, and it comes after `after`
    /// (the index of the previous result of a repeated accessor). Returns its
    /// index among the node's children.
    fn check(
        &mut self,
        accessor: &str,
        (raw, parent, index): (u16, Option<SyntaxNode<L>>, usize),
        declared: &[u16],
        after: Option<usize>,
    ) -> usize {
        let mut problems = Vec::new();
        if !declared.contains(&raw) {
            let allowed: Vec<String> = declared.iter().map(|k| Self::kind_name(*k)).collect();
            problems.push(format!(
                "returned a {}, the grammar declares {}",
                Self::kind_name(raw),
                allowed.join(" | ")
            ));
        }
        if parent.as_ref() != Some(&self.node) {
            problems.push("the child's parent is not the node it was read from".to_owned());
        }
        if after.is_some_and(|previous| previous >= index) {
            problems.push("the children are not in source order".to_owned());
        }
        let name = self.name;
        self.problems.extend(
            problems
                .into_iter()
                .map(|problem| format!("{name}::{accessor}: {problem}")),
        );
        index
    }

    /// An accessor returning one node.
    pub fn node<N: AstNode<Language = L>>(
        &mut self,
        accessor: &str,
        child: Option<N>,
        declared: &[u16],
    ) {
        self.nodes(accessor, child, declared);
    }

    /// An accessor returning nodes, in order.
    pub fn nodes<N: AstNode<Language = L>>(
        &mut self,
        accessor: &str,
        children: impl IntoIterator<Item = N>,
        declared: &[u16],
    ) {
        let mut after = None;
        for child in children {
            let syntax = child.syntax();
            let found = (
                L::kind_to_raw(syntax.kind()).0,
                syntax.parent(),
                syntax.index(),
            );
            let index = self.check(accessor, found, declared, after);
            self.read.insert(index);
            after = Some(index);
        }
    }

    /// An accessor returning one token.
    pub fn token(&mut self, accessor: &str, token: Option<SyntaxToken<L>>, declared: &[u16]) {
        self.tokens(accessor, token, declared);
    }

    /// An accessor returning tokens, in order.
    pub fn tokens(
        &mut self,
        accessor: &str,
        tokens: impl IntoIterator<Item = SyntaxToken<L>>,
        declared: &[u16],
    ) {
        let mut after = None;
        for token in tokens {
            let found = (
                L::kind_to_raw(token.kind()).0,
                token.parent(),
                token.index(),
            );
            after = Some(self.check(accessor, found, declared, after));
        }
    }

    /// Ends the probe: the accessors must account for every child node
    /// (trivia and error nodes aside). Records the visit and the problems in
    /// `visits`.
    pub fn finish(mut self, visits: &mut Visits) {
        for child in self.node.children() {
            let raw = L::kind_to_raw(child.kind()).0;
            if raw != self.grammar.error.0
                && !self.grammar.trivia.contains(rowan::SyntaxKind(raw))
                && !self.read.contains(&child.index())
            {
                self.problems.push(format!(
                    "{}: the {} child at {:?} is returned by no accessor",
                    self.name,
                    Self::kind_name(raw),
                    child.text_range()
                ));
            }
        }
        *visits.kinds.entry(self.name).or_default() += 1;
        visits.problems.extend(self.problems);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ends(rule: &Rule, input: &[u16]) -> (Vec<usize>, usize) {
        let mut reached = 0;
        let ends = advance(rule, input, &BTreeSet::from([0]), &mut reached);
        (ends.into_iter().collect(), reached)
    }

    #[test]
    fn a_repeated_rule_that_can_match_nothing_terminates() {
        let (ends, _) = ends(&Rule::Rep(&Rule::Opt(&Rule::Kind(1))), &[1, 1, 2]);
        assert_eq!(ends, [0, 1, 2]);
    }

    #[test]
    fn the_furthest_partial_match_is_reported() {
        let rule = Rule::Seq(&[Rule::Kind(1), Rule::Kind(2), Rule::Kind(3)]);
        assert_eq!(ends(&rule, &[1, 2, 9]), (vec![], 2));
        assert_eq!(ends(&rule, &[1, 2]), (vec![], 2));
        assert_eq!(ends(&rule, &[1, 2, 3]), (vec![3], 3));
        let choice = Rule::Alt(&[Rule::Seq(&[Rule::Kind(1), Rule::Kind(2)]), Rule::Kind(1)]);
        assert_eq!(ends(&choice, &[1, 2]), (vec![1, 2], 2));
    }
}
