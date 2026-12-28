//! The types of `eval` and `where`: `spl_type_mismatch`, `spl_function_arguments` and
//! `spl_unknown_function`.
//!
//! Splunk checks the types of an expression before the search runs, and refuses the search. It
//! reads no field for that: a field is a number or a text, never a condition, and an operator's or
//! a function's result has the type it always has (`strftime(_time, "%H") > 5` compares a text
//! with a number). The rules here are measured on Splunk 10.6.1: every function with every mix of
//! up to three argument types, and every operator with every pair (#5109). `tests/eval_types.rs`
//! holds the functions to those answers.
//!
//! What is not known is never reported: a macro, a subsearch, a `$token$`, and what is made of
//! one.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree, and a wrong rule is a wrong belief about
//! Splunk, which `scripts/engine/oracles/short.py` finds

use std::borrow::Cow;

use opentide_core::{Diagnostic, LineIndex, Range, codes, suggest};
use opentide_parse::rowan::{GreenNodeData, Language as _, NodeOrToken, TextRange};

use crate::arguments::{calls_eval, command_word, is_aggregate_eval};
use crate::catalog::one_typo;
use crate::check::{quoted, shown};
use crate::operands::{Operands, is_number};
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode, SyntaxToken};

/// What Splunk knows of a value before the search runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A field, or a value that is a number or a text by the row.
    Value,
    Number,
    Text,
    /// True or false.
    Condition,
    /// `null()`.
    Null,
    /// What `json_extract` returns: any type, also a condition, but `where` does not take it.
    Open,
    /// Nobody can say: never reported.
    Unknown,
}

impl Kind {
    const fn noun(self) -> &'static str {
        match self {
            Self::Number => "a number",
            Self::Text => "a text",
            Self::Condition => "a condition (true or false)",
            Self::Null => "null",
            Self::Value | Self::Open | Self::Unknown => "a value",
        }
    }

    /// The type of what is one of the two by the row (`if(c, 1, "s")`).
    fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::Null, kind) | (kind, Self::Null) => kind,
            (a, b) if a == b => a,
            // A condition with another value: what Splunk makes of it depends on the order.
            (Self::Number | Self::Text | Self::Value, Self::Number | Self::Text | Self::Value) => {
                Self::Value
            }
            _ => Self::Unknown,
        }
    }
}

/// What a function returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Returns {
    One(Kind),
    /// One of its arguments, from this one on, every so many.
    OneOf(usize, usize),
    /// The first of its arguments that is not null: one of them, and no condition for certain.
    First,
    /// Its first argument, or null.
    Nullable,
}

/// An `eval` function's name, its parameters and its result.
///
/// A parameter is `n` a number, `t` a text, `v` either, `b` a condition or `*` anything. Those
/// after `?` may be left out, and the ones in `(…)`, which end the list, repeat, none or more
/// times.
type Signature = (&'static str, &'static str, Returns);

const NUMBER: Returns = Returns::One(Kind::Number);
const TEXT: Returns = Returns::One(Kind::Text);
const CONDITION: Returns = Returns::One(Kind::Condition);
const VALUE: Returns = Returns::One(Kind::Value);
const OPEN: Returns = Returns::One(Kind::Open);
const UNKNOWN: Returns = Returns::One(Kind::Unknown);

/// Every `eval` function of Splunk 10.6.1, sorted by name.
const SIGNATURES: &[Signature] = &[
    ("abs", "n", NUMBER),
    ("acos", "n", NUMBER),
    ("acosh", "n", NUMBER),
    ("asin", "n", NUMBER),
    ("asinh", "n", NUMBER),
    ("atan", "n", NUMBER),
    ("atan2", "nn", NUMBER),
    ("atanh", "n", NUMBER),
    // Splunk takes a text that a function makes, and no quoted one.
    ("avg", "v(v)", NUMBER),
    ("bit_and", "nn(n)", NUMBER),
    ("bit_not", "n?n", NUMBER),
    ("bit_or", "nn(n)", NUMBER),
    ("bit_shift_left", "nn", NUMBER),
    ("bit_shift_right", "nn", NUMBER),
    ("bit_xor", "nn(n)", NUMBER),
    ("case", "b*(b*)", Returns::OneOf(1, 2)),
    ("ceil", "n", NUMBER),
    ("ceiling", "n", NUMBER),
    ("cidrmatch", "tt", CONDITION),
    ("coalesce", "**(*)", Returns::First),
    ("commands", "t?n", TEXT),
    ("cos", "n", NUMBER),
    ("cosh", "n", NUMBER),
    ("exact", "n", NUMBER),
    ("exp", "n", NUMBER),
    ("extract", "**(*)", OPEN),
    ("false", "", CONDITION),
    ("floor", "n", NUMBER),
    ("geohex", "nnn", TEXT),
    ("hypot", "nn", NUMBER),
    ("if", "b**", Returns::OneOf(1, 1)),
    ("ifnull", "**(*)", Returns::First),
    ("in", "*(*)", CONDITION),
    ("ipmask", "tt", TEXT),
    ("isarray", "*", CONDITION),
    ("isbool", "*", CONDITION),
    ("isdouble", "*", CONDITION),
    ("isint", "*", CONDITION),
    ("isjson", "*", CONDITION),
    ("ismv", "*", CONDITION),
    ("isnotnull", "*", CONDITION),
    ("isnull", "*", CONDITION),
    ("isnum", "*", CONDITION),
    ("isobject", "*", CONDITION),
    ("isstr", "*", CONDITION),
    ("json", "t", TEXT),
    ("json_append", "tt*(t*)", OPEN),
    ("json_array", "(*)", TEXT),
    ("json_array_to_mv", "t?b", TEXT),
    ("json_delete", "tt(t)", OPEN),
    ("json_entries", "t", TEXT),
    ("json_extend", "ttt(tt)", OPEN),
    ("json_extract", "t(t)", OPEN),
    ("json_extract_exact", "t(t)", OPEN),
    ("json_has_key_exact", "tt", CONDITION),
    ("json_keys", "t", TEXT),
    ("json_object", "(**)", TEXT),
    ("json_set", "tt*(t*)", OPEN),
    ("json_set_exact", "tt*(t*)", OPEN),
    ("json_valid", "t", CONDITION),
    ("len", "t", NUMBER),
    ("length", "t", NUMBER),
    ("like", "tt", CONDITION),
    ("ln", "n", NUMBER),
    ("log", "n?n", NUMBER),
    ("lookup", "t**", TEXT),
    ("lower", "t", TEXT),
    ("ltrim", "v?t", TEXT),
    ("match", "tt", CONDITION),
    ("max", "v(v)", Returns::OneOf(0, 1)),
    ("md5", "t", TEXT),
    ("min", "v(v)", Returns::OneOf(0, 1)),
    ("mv_to_json_array", "t?b", TEXT),
    ("mvappend", "tt(t)", TEXT),
    ("mvcount", "t", NUMBER),
    ("mvdedup", "t", TEXT),
    ("mvfilter", "b", TEXT),
    ("mvfind", "tt", NUMBER),
    ("mvindex", "tn?n", TEXT),
    ("mvjoin", "tt", TEXT),
    ("mvmap", "tv?v", TEXT),
    ("mvrange", "nn?v", TEXT),
    ("mvreverse", "t", TEXT),
    ("mvsort", "t", TEXT),
    ("mvzip", "tt?t", TEXT),
    ("now", "", NUMBER),
    ("null", "", Returns::One(Kind::Null)),
    ("nullif", "**", Returns::Nullable),
    ("pi", "", NUMBER),
    ("pow", "nn", NUMBER),
    ("printf", "t(*)", TEXT),
    ("random", "", NUMBER),
    ("relative_time", "vt", VALUE),
    ("replace", "ttt", TEXT),
    ("round", "n?n", NUMBER),
    ("rtrim", "v?t", TEXT),
    ("searchmatch", "t", CONDITION),
    ("sha1", "t", TEXT),
    ("sha256", "t", TEXT),
    ("sha512", "t", TEXT),
    ("sigfig", "n", NUMBER),
    ("sin", "n", NUMBER),
    ("sinh", "n", NUMBER),
    ("spath", "tt", TEXT),
    ("split", "tt", TEXT),
    ("sqrt", "n", NUMBER),
    ("strftime", "vt", TEXT),
    ("strptime", "tt", VALUE),
    ("substr", "tn?n", TEXT),
    ("sum", "v(v)", NUMBER),
    ("tan", "n", NUMBER),
    ("tanh", "n", NUMBER),
    ("time", "", VALUE),
    ("toarray", "*", UNKNOWN),
    ("tobool", "*", CONDITION),
    ("todouble", "*?*", NUMBER),
    ("toint", "*?*", NUMBER),
    ("tomv", "*", UNKNOWN),
    ("tonumber", "v?n", NUMBER),
    ("toobject", "*", UNKNOWN),
    ("tostring", "*?*", TEXT),
    ("trim", "v?t", TEXT),
    ("true", "", CONDITION),
    ("typeof", "*?*", UNKNOWN),
    ("upper", "t", TEXT),
    ("urldecode", "t", TEXT),
    ("validate", "bt(bt)", TEXT),
];

/// Aggregates of `stats` that people write in `eval`, where Splunk has no such function.
const AGGREGATES: &[&str] = &[
    "c",
    "count",
    "dc",
    "distinct_count",
    "earliest",
    "estdc",
    "first",
    "last",
    "latest",
    "list",
    "mean",
    "median",
    "mode",
    "range",
    "stdev",
    "stdevp",
    "values",
    "var",
    "varp",
];

fn signature(name: &str) -> Option<&'static Signature> {
    let lower = || name.bytes().map(|b| b.to_ascii_lowercase());
    SIGNATURES
        .binary_search_by(|(known, ..)| known.bytes().cmp(lower()))
        .ok()
        .and_then(|at| SIGNATURES.get(at))
}

/// A signature's parameters: the ones a call must have, how many more may follow, and the group
/// that repeats.
struct Parameters {
    fixed: &'static [u8],
    required: usize,
    group: &'static [u8],
}

impl Parameters {
    fn of(written: &'static str) -> Self {
        let (head, group) = written
            .split_once('(')
            .map_or((written, ""), |(head, rest)| {
                (head, rest.trim_end_matches(')'))
            });
        let (required, optional) = head.split_once('?').unwrap_or((head, ""));
        // The `?` is one byte before the only optional parameter: `fixed` is read around it.
        Self {
            fixed: head.as_bytes(),
            required: required.len(),
            group: if optional.is_empty() {
                group.as_bytes()
            } else {
                b""
            },
        }
    }

    fn most(&self) -> Option<usize> {
        let fixed = self.fixed.iter().filter(|p| **p != b'?').count();
        self.group.is_empty().then_some(fixed)
    }

    /// Whether a call may have this many arguments.
    fn takes(&self, count: usize) -> bool {
        match self.most() {
            Some(most) => (self.required..=most).contains(&count),
            None => count
                .checked_sub(self.required)
                .is_some_and(|more| more % self.group.len() == 0),
        }
    }

    /// The parameter an argument is for.
    fn at(&self, argument: usize) -> Option<u8> {
        let mut fixed = self.fixed.iter().filter(|p| **p != b'?');
        fixed.nth(argument).copied().or_else(|| {
            let more = argument.checked_sub(self.required)?;
            self.group.get(more.checked_rem(self.group.len())?).copied()
        })
    }

    /// `2 or 3 arguments`.
    fn count(&self) -> String {
        let plural = |n: usize| if n == 1 { "" } else { "s" };
        match self.most() {
            Some(0) => "no arguments".to_owned(),
            Some(most) if most == self.required => format!("{most} argument{}", plural(most)),
            Some(most) => format!("{} or {most} arguments", self.required),
            None if self.group.len() == 2 && self.required.is_multiple_of(2) => {
                "arguments in pairs".to_owned()
            }
            None => format!(
                "at least {} argument{}",
                self.required,
                plural(self.required)
            ),
        }
    }
}

/// Whether a parameter takes a value, and what it wants where it does not.
fn wanted(parameter: u8, kind: Kind) -> Option<&'static str> {
    let (takes, noun) = match parameter {
        b'n' => (
            matches!(kind, Kind::Number | Kind::Value),
            Kind::Number.noun(),
        ),
        b't' => (matches!(kind, Kind::Text | Kind::Value), Kind::Text.noun()),
        b'v' => (
            matches!(kind, Kind::Number | Kind::Text | Kind::Value),
            "a number or a text",
        ),
        b'b' => (kind == Kind::Condition, Kind::Condition.noun()),
        _ => (true, ""),
    };
    // `max(null(), 1)` is taken, `len(null())` is not: nobody writes either.
    (!takes && !matches!(kind, Kind::Open | Kind::Unknown | Kind::Null)).then_some(noun)
}

/// A value of the walk: what it is and where.
struct Made<'n> {
    kind: Kind,
    /// Of a name with a point outside quotes, its first part. `.` binds looser than `*` and a
    /// sign, so `a.b * 2` is `a . (b * 2)`: an operator beside it takes `a` or `b`, no text.
    lead: Option<Kind>,
    node: &'n SyntaxNode,
}

impl Made<'_> {
    fn text(&self) -> String {
        quoted(&self.node.text().to_string())
    }

    /// `` `a.b` is a text ``.
    fn is(&self) -> String {
        format!("`{}` is {}", self.text(), self.kind.noun())
    }

    /// What an operator that binds tighter than `.` takes of it.
    fn part(&self) -> Kind {
        if self.lead.is_some() {
            Kind::Value
        } else {
            self.kind
        }
    }

    /// Why it is a text, and what to write for a field, where a name in it has a point.
    fn hint(&self) -> Option<String> {
        self.lead?;
        let dotted = self
            .node
            .descendants()
            .find(|n| n.kind() == K::IDENTIFIER && name(n) == Kind::Text)?;
        let name = quoted(&dotted.text().to_string());
        Some(format!(
            "; outside single quotes `.` joins two values: write `'{name}'` for the field `{name}`"
        ))
    }
}

/// Reports what Splunk's type check refuses in the expressions of `nodes`, a tree's nodes in
/// preorder. One pass, with no recursion: the last node first, so that a node's parts are done
/// before it is.
// unproved(pending #5394)
pub(crate) fn collect<'n>(
    nodes: &'n [SyntaxNode],
    lines: &LineIndex<'_>,
    operands: &mut Operands<'_, 'n>,
    out: &mut Vec<Diagnostic>,
) {
    // Each with whether it is in a reset's condition.
    let mut inside: Vec<(&SyntaxNode, bool)> = Vec::new();
    let mut until = None;
    let mut in_reset = false;
    for node in nodes {
        let range = node.text_range();
        let covered = until.is_some_and(|end| range.end() <= end);
        let kind = node.kind();
        operands.see(node, kind, range);
        let checked = match kind {
            // `fieldformat`'s assignment: one of `eval` is in its command.
            K::WHERE_COMMAND
            | K::EVAL_COMMAND
            | K::HEAD_COMMAND
            | K::ASSIGNMENT
            | K::FORMAT_ASSIGNMENT => true,
            K::FUNCTION_CALL => is_aggregate_eval(node) || is_filter_eval(node),
            K::COMMAND_OPTION => is_reset(node),
            _ => false,
        };
        if !covered && checked {
            until = Some(range.end());
            in_reset = kind == K::COMMAND_OPTION;
        } else if !covered {
            continue;
        }
        if !range.is_empty() {
            inside.push((node, in_reset));
        }
    }
    let first = out.len();
    let mut walk = Walk {
        lines,
        malformed: operands.malformed,
        in_reset: false,
        done: Vec::new(),
        found: Vec::new(),
    };
    // One buffer for the parts of every node.
    let mut parts = Vec::new();
    for (node, in_reset) in inside.into_iter().rev() {
        walk.in_reset = in_reset;
        let start = node.text_range().start();
        let end = node.text_range().end();
        parts.clear();
        while let Some(made) = walk.done.pop_if(|made| {
            made.node.text_range().start() >= start && made.node.text_range().end() <= end
        }) {
            parts.push(made);
        }
        let kind = walk.kind(node, &parts);
        walk.done.push(Made {
            kind,
            lead: lead(node, kind, &parts),
            node,
        });
    }
    out.append(&mut walk.found);
    if let Some(found) = out.get_mut(first..) {
        found.reverse();
    }
}

struct Walk<'a, 'n> {
    lines: &'a LineIndex<'a>,
    /// Whether a number of the tree may be none (`crate::operands`).
    malformed: bool,
    /// Whether the node is in a reset's condition.
    in_reset: bool,
    /// What is done and has no parent yet, the first of the text on top.
    done: Vec<Made<'n>>,
    found: Vec<Diagnostic>,
}

/// The operators of an expression.
const OPERATORS: &[K] = &[
    K::OR_KW,
    K::OR_LOWER_KW,
    K::XOR_KW,
    K::AND_KW,
    K::AND_LOWER_KW,
    K::LIKE_KW,
    K::LIKE_LOWER_KW,
    K::IN_KW,
    K::EQ,
    K::EQ2,
    K::NE,
    K::LT,
    K::GT,
    K::LE,
    K::GE,
    K::PLUS,
    K::MINUS,
    K::DOT,
    K::STAR,
    K::SLASH,
    K::PERCENT,
];

impl Walk<'_, '_> {
    fn report(&mut self, code: &'static str, message: String, range: TextRange) {
        self.found.push(Diagnostic::error(
            code,
            message,
            self.lines.range(shown(range)),
        ));
    }

    /// A node's type, from its parts in the order of the text.
    // unproved(pending #5394)
    fn kind(&mut self, node: &SyntaxNode, parts: &[Made<'_>]) -> Kind {
        let unread = parts
            .iter()
            .any(|p| matches!(p.node.kind(), K::ERROR | K::MACRO_CALL | K::SUBSEARCH));
        match node.kind() {
            // One that is none is `crate::operands`'s to report, and has no type.
            K::NUMBER if self.malformed && !is_number(node) => Kind::Unknown,
            K::NUMBER => Kind::Number,
            K::BOOLEAN => Kind::Value,
            // A reset takes a text it is given as a field's value: `1="x"`, `abs("x")`.
            K::STR if self.in_reset => Kind::Value,
            K::STR => {
                if node.text().char_at(0.into()) == Some('"') {
                    Kind::Text
                } else {
                    Kind::Value
                }
            }
            K::IDENTIFIER => name(node),
            // A quoted condition is read as it is written.
            K::COMMAND_OPTION if is_reset(node) => {
                if let Some(value) = parts.last()
                    && !unread
                    && !matches!(value.node.kind(), K::STR | K::IDENTIFIER)
                    && !matches!(value.kind, Kind::Condition | Kind::Unknown)
                {
                    let message = format!(
                        "a reset needs a condition, and {}: Splunk refuses the search",
                        value.is()
                    );
                    self.report(codes::SPL_TYPE_MISMATCH, message, value.node.text_range());
                }
                Kind::Unknown
            }
            K::WHERE_COMMAND => {
                if let Some(predicate) = parts.first()
                    && !unread
                    && !matches!(predicate.kind, Kind::Condition | Kind::Unknown)
                {
                    let message = format!(
                        "`where` needs a condition, and {}: Splunk refuses the search",
                        predicate.is()
                    );
                    self.report(
                        codes::SPL_TYPE_MISMATCH,
                        message,
                        predicate.node.text_range(),
                    );
                }
                Kind::Unknown
            }
            // `head 5` has a number, and `head (x>5)` a condition.
            K::HEAD_COMMAND => {
                if let Some(argument) = parts
                    .iter()
                    .find(|p| !matches!(p.node.kind(), K::NUMBER | K::COMMAND_OPTION))
                    && !unread
                    && !matches!(argument.kind, Kind::Condition | Kind::Unknown)
                {
                    let message = format!(
                        "`head` needs a number of results from 1 or a condition, and {}: Splunk refuses the search",
                        argument.is()
                    );
                    self.report(
                        codes::SPL_TYPE_MISMATCH,
                        message,
                        argument.node.text_range(),
                    );
                }
                Kind::Unknown
            }
            K::ASSIGNMENT => {
                // `fieldformat` shows a condition as `True` or `False`.
                if let [target, value] = parts
                    && value.kind == Kind::Condition
                    && node.parent().is_none_or(|n| n.kind() == K::EVAL_COMMAND)
                {
                    let message = format!(
                        "`eval` cannot give `{}` a condition's result (true or false): Splunk refuses the search; write `if({}, 1, 0)`",
                        target.text(),
                        value.text()
                    );
                    self.report(codes::SPL_TYPE_MISMATCH, message, value.node.text_range());
                }
                Kind::Unknown
            }
            K::PAREN_EXPR => match parts {
                [one] => one.kind,
                _ => Kind::Unknown,
            },
            K::UNARY_EXPR if !unread => self.unary(node, parts),
            K::BIN_EXPR if !unread => self.binary(node, parts),
            // `count(eval(...))`: what the aggregate is over may be of any type.
            K::FUNCTION_CALL if is_aggregate_eval(node) => Kind::Unknown,
            K::FUNCTION_CALL if is_filter_eval(node) => {
                if !unread {
                    self.filter_eval(node, parts);
                }
                Kind::Unknown
            }
            K::FUNCTION_CALL => self.joined_call(node, parts, unread),
            _ => Kind::Unknown,
        }
    }

    /// The `eval(...)` of a filter of `transaction`: it needs one condition.
    // unproved(pending #5394)
    fn filter_eval(&mut self, node: &SyntaxNode, parts: &[Made<'_>]) {
        let arguments = parts.get(1..).unwrap_or_default();
        let fault = match arguments {
            [one] if matches!(one.kind, Kind::Condition | Kind::Unknown) => return,
            [one] => format!("and {}", one.is()),
            _ => format!("and it has {} arguments", arguments.len()),
        };
        self.report(
            codes::SPL_TYPE_MISMATCH,
            format!(
                "`eval(...)` in a filter of `transaction` needs one condition, {fault}: Splunk refuses the search"
            ),
            node.text_range(),
        );
    }

    fn unary(&mut self, node: &SyntaxNode, parts: &[Made<'_>]) -> Kind {
        let [of] = parts else {
            return Kind::Unknown;
        };
        let mut tokens = node
            .children_with_tokens()
            .filter_map(NodeOrToken::into_token);
        let Some(sign) = tokens.next() else {
            return Kind::Unknown;
        };
        if matches!(sign.kind(), K::MINUS | K::PLUS) {
            if sign.text_range().end() != of.node.text_range().start() {
                let message = format!(
                    "a space follows the sign `{0}`: Splunk refuses the search (\"The unary op is invalid\"); write `{0}{1}`",
                    sign.text(),
                    of.text()
                );
                self.report(codes::SPL_PARSE_ERROR, message, sign.text_range());
                return Kind::Unknown;
            }
            return match of.kind {
                // Splunk takes a `+` before anything, and it changes nothing.
                kind if sign.kind() == K::PLUS => kind,
                Kind::Unknown => Kind::Unknown,
                Kind::Text if of.lead.is_some() => Kind::Text,
                Kind::Number | Kind::Value | Kind::Open => Kind::Number,
                _ => {
                    let message = format!(
                        "`{}` takes a number, and {}: Splunk refuses the search{}",
                        sign.text(),
                        of.is(),
                        of.hint().unwrap_or_default()
                    );
                    self.report(codes::SPL_TYPE_MISMATCH, message, of.node.text_range());
                    Kind::Unknown
                }
            };
        }
        if of.node.kind() == K::UNARY_EXPR && negates(of.node) {
            let message = format!(
                "Splunk takes no negation right after another: put the second in parentheses, `{} ({})`",
                sign.text(),
                of.text()
            );
            self.report(codes::SPL_PARSE_ERROR, message, node.text_range());
            return Kind::Unknown;
        }
        self.condition(sign.text(), of);
        Kind::Condition
    }

    /// Reports a side of `AND`, `OR`, `XOR` or `NOT` that is no condition.
    fn condition(&mut self, operator: &str, of: &Made<'_>) {
        if no_condition(of) {
            let message = format!(
                "`{operator}` takes conditions, and {}: Splunk refuses the search",
                of.is()
            );
            self.report(codes::SPL_TYPE_MISMATCH, message, of.node.text_range());
        }
    }

    fn binary(&mut self, node: &SyntaxNode, parts: &[Made<'_>]) -> Kind {
        // From the green tree, which makes no cursor for a token: the token itself is only needed
        // for a message.
        let green = node.green();
        let operators: Vec<K> = green
            .children()
            .filter_map(|part| part.into_token())
            .map(|token| Lang::kind_from_raw(token.kind()))
            .filter(|kind| OPERATORS.contains(kind))
            .collect();
        let Some((first, rest)) = parts.split_first() else {
            return Kind::Unknown;
        };
        if operators.len() != rest.len() {
            return Kind::Unknown;
        }
        let Some(level) = operators.first().copied() else {
            return Kind::Unknown;
        };
        if matches!(
            level,
            K::OR_KW | K::OR_LOWER_KW | K::XOR_KW | K::AND_KW | K::AND_LOWER_KW
        ) {
            // The operator a side is named with: the one after the first, the one before the rest.
            for (at, side) in parts.iter().enumerate() {
                if no_condition(side)
                    && let Some(operator) = operator_at(node, at.saturating_sub(1))
                {
                    self.condition(operator.text(), side);
                }
            }
            return Kind::Condition;
        }
        if let Some(negation) = rest
            .iter()
            .find(|side| side.node.kind() == K::UNARY_EXPR && negates(side.node))
        {
            let message = format!(
                "Splunk takes no negation as a side of this operator: put it in parentheses, `({})`",
                negation.text()
            );
            self.report(codes::SPL_PARSE_ERROR, message, negation.node.text_range());
            return Kind::Unknown;
        }
        let product = matches!(level, K::STAR | K::SLASH | K::PERCENT);
        let part = |of: &Made<'_>| if product { of.part() } else { of.kind };
        let mut left = Side {
            kind: part(first),
            made: first,
            alone: true,
        };
        for (at, (operator, right)) in operators.iter().copied().zip(rest).enumerate() {
            // `1 - a.b` is `(1 - a) . b`.
            let made = match right.lead {
                Some(lead) if matches!(operator, K::PLUS | K::MINUS) => {
                    operate(operator, left.kind, lead)
                        .and_then(|joined| operate(K::DOT, joined, right.kind))
                }
                _ => operate(operator, left.kind, part(right)),
            };
            let Some(kind) = made else {
                let token = operator_at(node, at);
                let hint = [left.alone.then_some(left.made), Some(right)]
                    .into_iter()
                    .flatten()
                    .find_map(Made::hint)
                    .unwrap_or_default();
                let left_is = if left.alone {
                    left.made.is()
                } else {
                    format!("what is before it is {}", left.kind.noun())
                };
                let message = format!(
                    "{}, but {left_is} and {}: Splunk refuses the search{hint}",
                    rule(operator, token.as_ref().map_or("", |t| t.text())),
                    right.is()
                );
                let from = if left.alone {
                    left.made.node.text_range()
                } else {
                    token.map_or_else(|| right.node.text_range(), |t| t.text_range())
                };
                self.report(
                    codes::SPL_TYPE_MISMATCH,
                    message,
                    from.cover(right.node.text_range()),
                );
                // A comparison is a condition whatever it compares.
                return match operate(operator, Kind::Unknown, Kind::Unknown) {
                    Some(Kind::Condition) => Kind::Condition,
                    _ => Kind::Unknown,
                };
            };
            left = Side {
                kind,
                made: right,
                alone: false,
            };
        }
        if product && parts.iter().any(|p| p.lead.is_some()) {
            return Kind::Text;
        }
        left.kind
    }

    /// A call, or one that a name is joined to: `a.len(b)` is `a . len(b)`, where the tree has a
    /// call of `a.len`.
    fn joined_call(&mut self, node: &SyntaxNode, parts: &[Made<'_>], unread: bool) -> Kind {
        let Some((callee, arguments)) = parts.split_first() else {
            return Kind::Unknown;
        };
        let green = callee.node.green();
        let written = written(green);
        if callee.kind != Kind::Text {
            return self.call(node, callee.node, &written, arguments, unread);
        }
        let function = written.rsplit('.').next().unwrap_or("");
        let kind = self.call(node, callee.node, function, arguments, unread);
        if kind == Kind::Condition {
            let message = format!(
                "`.` joins texts and numbers, but `{function}` returns {}: Splunk refuses the search",
                kind.noun()
            );
            self.report(codes::SPL_TYPE_MISMATCH, message, node.text_range());
            return Kind::Unknown;
        }
        Kind::Text
    }

    fn call(
        &mut self,
        node: &SyntaxNode,
        callee: &SyntaxNode,
        name: &str,
        arguments: &[Made<'_>],
        unread: bool,
    ) -> Kind {
        if !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Kind::Unknown;
        }
        let Some((known, parameters, returns)) = signature(name) else {
            let range = self.lines.range(shown(callee.text_range()));
            self.found.push(unknown_function(name, range));
            return Kind::Unknown;
        };
        // A macro may stand for several arguments, or for none.
        if !unread {
            let parameters = Parameters::of(parameters);
            if !parameters.takes(arguments.len()) {
                let message = format!(
                    "`{known}` takes {}, and this call has {}: Splunk refuses the search",
                    parameters.count(),
                    arguments.len()
                );
                self.report(codes::SPL_FUNCTION_ARGUMENTS, message, node.text_range());
                return Kind::Unknown;
            }
            for (at, argument) in arguments.iter().enumerate() {
                let Some(noun) = parameters.at(at).and_then(|p| wanted(p, argument.kind)) else {
                    continue;
                };
                let message = format!(
                    "argument {} of `{known}` must be {noun}, and {}: Splunk refuses the search{}",
                    at + 1,
                    argument.is(),
                    argument.hint().unwrap_or_default()
                );
                self.report(
                    codes::SPL_TYPE_MISMATCH,
                    message,
                    argument.node.text_range(),
                );
                // Splunk stops at the first.
                return Kind::Unknown;
            }
        }
        match returns {
            // What it sets may be a condition, so that the whole may be one.
            Returns::One(Kind::Open) if arguments.iter().any(|a| a.kind == Kind::Unknown) => {
                Kind::Unknown
            }
            Returns::One(kind) => *kind,
            _ if unread => Kind::Unknown,
            Returns::OneOf(from, every) => arguments
                .iter()
                .skip(*from)
                .step_by(*every)
                .map(|a| a.kind)
                .fold(Kind::Null, Kind::or),
            // Of a field it may be anything: Splunk takes `NOT nullif(a, b)`.
            Returns::Nullable => match arguments.first().map(|a| a.kind) {
                Some(kind @ (Kind::Number | Kind::Text)) => kind,
                Some(Kind::Value | Kind::Open) => Kind::Open,
                _ => Kind::Unknown,
            },
            Returns::First => match arguments.iter().map(|a| a.kind).fold(Kind::Null, Kind::or) {
                Kind::Condition => Kind::Unknown,
                kind => kind,
            },
        }
    }
}

/// The first part of a name with a point, of a sign before one, and of a product with one
/// ([`Made::lead`]).
fn lead(node: &SyntaxNode, kind: Kind, parts: &[Made<'_>]) -> Option<Kind> {
    if kind != Kind::Text {
        return None;
    }
    match node.kind() {
        K::IDENTIFIER => Some(Kind::Value),
        K::FUNCTION_CALL if parts.first().is_some_and(|name| name.lead.is_some()) => {
            Some(Kind::Value)
        }
        K::UNARY_EXPR if node.first_token().is_some_and(|t| t.kind() == K::PLUS) => {
            parts.first().and_then(|of| of.lead)
        }
        K::UNARY_EXPR => Some(Kind::Number),
        K::BIN_EXPR if parts.iter().any(|p| p.lead.is_some()) && multiplies(node) => parts
            .first()
            .map(|first| first.lead.unwrap_or(Kind::Number)),
        _ => None,
    }
}

/// Whether the operators of an expression are `*`, `/` and `%`.
fn multiplies(node: &SyntaxNode) -> bool {
    node.children_with_tokens()
        .any(|part| matches!(part.kind(), K::STAR | K::SLASH | K::PERCENT))
}

/// The left of an operator: a part of the text, or the result of the operators before.
struct Side<'a> {
    kind: Kind,
    made: &'a Made<'a>,
    alone: bool,
}

/// Whether `node` is `streamstats`' `reset_before` or `reset_after`.
// unproved(pending #5394)
fn is_reset(node: &SyntaxNode) -> bool {
    // Read from the green tree: this is asked of every option.
    node.kind() == K::COMMAND_OPTION
        && node
            .green()
            .children()
            .find_map(NodeOrToken::into_node)
            .and_then(|name| name.children().next())
            .and_then(NodeOrToken::into_token)
            .is_some_and(|name| {
                let name = name.text();
                name.eq_ignore_ascii_case("reset_before")
                    || name.eq_ignore_ascii_case("reset_after")
            })
}

/// Whether `node` is the `eval(...)` of a `startswith=` or an `endswith=` of `transaction`. In
/// capitals, or with a blank before its parenthesis, it is a text to Splunk.
fn is_filter_eval(node: &SyntaxNode) -> bool {
    // The first two are read from the green tree: this is asked of every call.
    calls_eval(node)
        && matches!(
            node.green().children().nth(1),
            Some(NodeOrToken::Token(token)) if token.text() == "("
        )
        && node.parent().is_some_and(|option| {
            option.kind() == K::COMMAND_OPTION
                && option.first_child().is_some_and(|name| {
                    let name = name.text().to_string();
                    name.eq_ignore_ascii_case("startswith") || name.eq_ignore_ascii_case("endswith")
                })
                && option
                    .ancestors()
                    .find(|a| a.kind() == K::CATALOG_COMMAND)
                    .is_some_and(|command| command_word(&command) == "transaction")
        })
}

/// Whether it is a value that `AND`, `OR`, `XOR` and `NOT` refuse.
fn no_condition(of: &Made<'_>) -> bool {
    matches!(of.kind, Kind::Value | Kind::Number | Kind::Text)
}

/// An expression's operator, by its place among them.
fn operator_at(node: &SyntaxNode, at: usize) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| OPERATORS.contains(&t.kind()))
        .nth(at)
}

/// A node's text: of a node with one token, as a name is, that token's own.
fn written(node: &GreenNodeData) -> Cow<'_, str> {
    let mut parts = node.children();
    match (parts.next(), parts.next()) {
        (Some(NodeOrToken::Token(only)), None) => Cow::Borrowed(only.text()),
        _ => Cow::Owned(node.to_string()),
    }
}

/// Whether a unary expression is a negation, and no sign.
fn negates(node: &SyntaxNode) -> bool {
    node.first_token()
        .is_some_and(|t| !matches!(t.kind(), K::MINUS | K::PLUS))
}

/// A name's type. Outside quotes a point joins two values, so `a.b` is a text.
fn name(node: &SyntaxNode) -> Kind {
    let green = node.green();
    let text = written(green);
    if text.contains(['$', '<', '{', '@', ':', '\'', '#']) {
        Kind::Unknown
    } else if text.contains('.') {
        if text.split('.').all(|part| !part.is_empty()) {
            Kind::Text
        } else {
            Kind::Unknown
        }
    } else {
        Kind::Value
    }
}

/// The result of an operator, or `None` where Splunk refuses its sides.
fn operate(operator: K, left: Kind, right: Kind) -> Option<Kind> {
    use Kind::{Condition, Null, Number, Open, Text, Unknown, Value};
    let both = [left, right];
    let has = |kind: Kind| both.contains(&kind);
    let unlike = has(Number) && has(Text);
    match operator {
        // Its values may be of any type.
        K::IN_KW => Some(Condition),
        K::LIKE_KW | K::LIKE_LOWER_KW => {
            (!has(Number) && !has(Condition) && !has(Null)).then_some(Condition)
        }
        K::EQ | K::EQ2 | K::NE => {
            let conditions = both
                .iter()
                .all(|kind| matches!(kind, Condition | Open | Unknown));
            (!unlike && !has(Null) && (conditions || !has(Condition))).then_some(Condition)
        }
        K::LT | K::GT | K::LE | K::GE => {
            (!unlike && !has(Null) && !has(Condition)).then_some(Condition)
        }
        _ if has(Null) || has(Condition) => None,
        K::DOT => Some(Text),
        K::PLUS if unlike => None,
        K::PLUS if has(Unknown) => Some(Unknown),
        K::PLUS if has(Number) => Some(Number),
        K::PLUS if has(Text) => Some(Text),
        K::PLUS => Some(Value),
        _ => (!has(Text)).then_some(Number),
    }
}

/// What an operator asks of its sides.
fn rule(operator: K, text: &str) -> String {
    match operator {
        K::PLUS => "`+` takes two numbers or two texts".to_owned(),
        K::DOT => "`.` joins texts and numbers".to_owned(),
        K::MINUS | K::STAR | K::SLASH | K::PERCENT => format!("`{text}` takes numbers"),
        K::LIKE_KW | K::LIKE_LOWER_KW => format!("`{text}` takes texts"),
        _ => format!("`{text}` compares two values of one type"),
    }
}

/// `spl_unknown_function`: an error for a typo and for an aggregate, which Splunk's `eval` never
/// has, and for a `not` that touches its parenthesis; else a warning, since a later Splunk may have
/// it.
fn unknown_function(name: &str, range: Range) -> Diagnostic {
    let lower = name.to_ascii_lowercase();
    if lower == "not" {
        return Diagnostic::error(
            codes::SPL_UNKNOWN_FUNCTION,
            format!(
                "`{name}(` calls a function `not`, which Splunk does not have: it refuses the search; put a space after `{name}` to negate"
            ),
            range,
        );
    }
    if AGGREGATES.binary_search(&lower.as_str()).is_ok() {
        return Diagnostic::error(
            codes::SPL_UNKNOWN_FUNCTION,
            format!(
                "`{name}` is an aggregate of `stats`, not a function of `eval` and `where`: Splunk refuses the search; compute it with `stats` or `eventstats` first"
            ),
            range,
        );
    }
    let typos: Vec<&str> = SIGNATURES
        .iter()
        .map(|(known, ..)| *known)
        .filter(|known| known.len() > 2 && known.len().abs_diff(lower.len()) <= 1)
        .filter(|known| one_typo(known, &lower))
        .collect();
    if let Some(meant) = suggest::best(&lower, typos) {
        return Diagnostic::error(
            codes::SPL_UNKNOWN_FUNCTION,
            format!("`{name}` is not a function of `eval` and `where`; did you mean `{meant}`?"),
            range,
        )
        .with_suggestion(meant.to_owned());
    }
    Diagnostic::warning(
        codes::SPL_UNKNOWN_FUNCTION,
        format!(
            "`{name}` is not a function of `eval` and `where` that opentide knows: Splunk refuses a search with a function it does not have"
        ),
        range,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_tables_are_sorted_and_well_formed() {
        assert!(SIGNATURES.is_sorted_by_key(|(name, ..)| *name));
        assert!(AGGREGATES.is_sorted());
        for (name, written, _) in SIGNATURES {
            let parameters = Parameters::of(written);
            assert!(parameters.takes(parameters.required), "{name}");
            assert!(
                written.bytes().all(|b| b"ntvb*?()".contains(&b)),
                "{name}: {written}"
            );
            // One optional parameter at most, and none beside a group.
            assert!(written.split_once('?').is_none_or(|(_, o)| o.len() == 1));
        }
    }
}
