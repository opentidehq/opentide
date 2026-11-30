//! HarfangLab's Sigma form (`sigma`, harfanglab-1.0): the two checks a scan
//! of the block decides without a Sigma engine (#1703).
//!
//! - [`condition_problems`]: every selection the `condition` names is one the
//!   block defines (`harfanglab_sigma_condition`, an error the model reports
//!   at `condition`: HarfangLab refuses such a rule at deploy);
//! - [`advisories`]: every `modifiers` entry is a modifier the Sigma
//!   specification defines (`harfanglab_sigma_modifier`, a warning: no
//!   HarfangLab document lists its modifiers, so an entry outside the
//!   specification's list may still be one HarfangLab takes).
//!
//! The condition is read by [`references`], a small tokenizer, not a Sigma
//! parser: it takes the words and parentheses, stops at an aggregation's `|`,
//! and decides only which selection names and patterns the condition
//! mentions. It never fails and never panics on its input: text it cannot
//! read as a name or a pattern is left alone, so nothing HarfangLab accepts
//! is reported.

use crate::node::{Node, Value};
use crate::objects::platform::Advisory;
use crate::vocab::quote;

/// The codes this module reports.
pub mod codes {
    /// A `condition` that names a selection the block does not define.
    pub const CONDITION: &str = "harfanglab_sigma_condition";
    /// A `modifiers` entry the Sigma specification does not define.
    pub const MODIFIER: &str = "harfanglab_sigma_modifier";
}

/// The codes the model reports as errors typed by their own code.
pub const CONSTRAINT_CODES: [&str; 1] = [codes::CONDITION];

/// The codes [`advisories`] reports: warnings that never reject a rule.
pub const ADVISORY_CODES: [&str; 1] = [codes::MODIFIER];

/// The field modifiers of the Sigma specification (Sigma rules
/// specification v2, "Value modifiers" and "Regular expression" with its
/// flags `i`, `m` and `s`, and the time part modifiers): the list the
/// modifier advisory checks against, because the repository holds no
/// HarfangLab list. Case-sensitive, as the specification writes them.
pub const SIGMA_MODIFIERS: &[&str] = &[
    "all",
    "base64",
    "base64offset",
    "cased",
    "cidr",
    "contains",
    "day",
    "endswith",
    "exists",
    "expand",
    "fieldref",
    "gt",
    "gte",
    "hour",
    "i",
    "lt",
    "lte",
    "m",
    "minute",
    "month",
    "neq",
    "re",
    "s",
    "startswith",
    "utf16",
    "utf16be",
    "utf16le",
    "wide",
    "week",
    "windash",
    "year",
];

/// The longest word, in characters, [`closest`] compares: a longer one is
/// not a typo of a name.
const SUGGESTION_LIMIT: usize = 64;

/// What a condition names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reference<'a> {
    /// A selection by name (`selection`), alone or after `1 of`/`all of`
    /// when the word has no wildcard.
    Name(&'a str),
    /// A pattern after `1 of` or `all of` (`selection_*`).
    Pattern(&'a str),
    /// `them`, after `1 of` or `all of`: every selection.
    Them,
}

/// One token of a condition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Token<'a> {
    Open,
    Close,
    Word(&'a str),
}

/// Ends the word that started at `start`, if one did, before byte `end`.
fn flush<'a>(
    condition: &'a str,
    found: &mut Vec<Token<'a>>,
    start: &mut Option<usize>,
    end: usize,
) {
    if let Some(from) = start.take()
        && let Some(word) = condition.get(from..end)
    {
        found.push(Token::Word(word));
    }
}

/// The tokens of `condition` up to an aggregation's `|`: parentheses, and
/// words, which are runs of anything else but blanks.
fn tokens(condition: &str) -> Vec<Token<'_>> {
    let mut found = Vec::new();
    let mut word_start: Option<usize> = None;
    for (at, c) in condition.char_indices() {
        match c {
            '|' => {
                flush(condition, &mut found, &mut word_start, at);
                return found;
            }
            '(' | ')' => {
                flush(condition, &mut found, &mut word_start, at);
                found.push(if c == '(' { Token::Open } else { Token::Close });
            }
            c if c.is_whitespace() => flush(condition, &mut found, &mut word_start, at),
            _ => {
                word_start.get_or_insert(at);
            }
        }
    }
    flush(condition, &mut found, &mut word_start, condition.len());
    found
}

/// Whether `word` is `keyword`, whatever its case.
fn is_keyword(word: &str, keyword: &str) -> bool {
    word.eq_ignore_ascii_case(keyword)
}

/// Whether `word` is `1`, `2`, ... or `all`: what `of` follows.
fn is_quantifier(word: &str) -> bool {
    is_keyword(word, "all") || (!word.is_empty() && word.bytes().all(|byte| byte.is_ascii_digit()))
}

/// What `condition` mentions, in order: selection names and the patterns
/// after `1 of` and `all of`, with `and`, `or`, `not` and parentheses left
/// out. The text after an aggregation's `|` is not read.
#[must_use]
pub fn references(condition: &str) -> Vec<Reference<'_>> {
    let tokens = tokens(condition);
    let mut found = Vec::new();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        at += 1;
        let Token::Word(word) = *token else {
            continue;
        };
        if ["and", "or", "not"].iter().any(|k| is_keyword(word, k)) {
            continue;
        }
        if is_quantifier(word)
            && let Some(Token::Word(of)) = tokens.get(at)
            && is_keyword(of, "of")
            && let Some(Token::Word(target)) = tokens.get(at + 1)
        {
            at += 2;
            found.push(if is_keyword(target, "them") {
                Reference::Them
            } else if target.contains(['*', '?']) {
                Reference::Pattern(target)
            } else {
                Reference::Name(target)
            });
            continue;
        }
        found.push(Reference::Name(word));
    }
    found
}

/// Whether `name` matches `pattern`, where `*` is any run of characters and
/// `?` one character. Case-sensitive, as selection names are.
#[must_use]
pub fn matches_pattern(pattern: &str, name: &str) -> bool {
    let pattern: Vec<char> = pattern.chars().collect();
    let name: Vec<char> = name.chars().collect();
    let (mut p, mut n) = (0, 0);
    // Where the last `*` stood in the pattern, and how much of the name it
    // has taken so far.
    let mut star: Option<(usize, usize)> = None;
    while n < name.len() {
        match pattern.get(p) {
            Some('*') => {
                star = Some((p, n));
                p += 1;
            }
            Some(c) if *c == '?' || Some(c) == name.get(n) => {
                p += 1;
                n += 1;
            }
            _ => {
                let Some((star_at, taken)) = star else {
                    return false;
                };
                p = star_at + 1;
                n = taken + 1;
                star = Some((star_at, taken + 1));
            }
        }
    }
    pattern
        .get(p..)
        .is_some_and(|rest| rest.iter().all(|c| *c == '*'))
}

/// The edit distance between `a` and `b`, in characters.
fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut diagonal = row.first().copied().unwrap_or(0);
        if let Some(first) = row.first_mut() {
            *first = i + 1;
        }
        for (j, cb) in b.iter().enumerate() {
            let above = row.get(j + 1).copied().unwrap_or(0);
            let left = row.get(j).copied().unwrap_or(0);
            let cost = usize::from(ca != *cb);
            if let Some(cell) = row.get_mut(j + 1) {
                *cell = (diagonal + cost).min(above + 1).min(left + 1);
            }
            diagonal = above;
        }
    }
    row.last().copied().unwrap_or(0)
}

/// The candidate nearest to `word`: the same letters in another case, or
/// within two edits. `None` when there is none, or `word` is too long to be
/// a typo.
fn closest<'a>(word: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    if word.chars().count() > SUGGESTION_LIMIT {
        return None;
    }
    candidates
        .into_iter()
        .filter(|candidate| candidate.chars().count() <= SUGGESTION_LIMIT)
        .map(|candidate| {
            let near = if candidate.eq_ignore_ascii_case(word) {
                0
            } else {
                distance(word, candidate)
            };
            (near, candidate)
        })
        // A word of a character or two is within two edits of any short
        // candidate: it must be nearer than its own length.
        .filter(|(near, candidate)| {
            *near <= 2 && *near < word.chars().count().min(candidate.chars().count())
        })
        .min_by_key(|(near, _)| *near)
        .map(|(_, candidate)| candidate)
}

/// The defined names, once each and in order.
fn defined<'a>(selections: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
    let mut names: Vec<&str> = Vec::new();
    for name in selections {
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

/// What is wrong with `condition` against the selections the block defines
/// (`harfanglab_sigma_condition`): one message for each selection name it
/// uses that the block does not define, and for each `1 of`/`all of`
/// pattern that matches none (or `them`, with no selection). Each is said
/// once.
#[must_use]
pub fn condition_problems<'a>(
    selections: impl IntoIterator<Item = &'a str>,
    condition: &str,
) -> Vec<String> {
    let names = defined(selections);
    let mut problems: Vec<String> = Vec::new();
    let mut said: Vec<String> = Vec::new();
    for reference in references(condition) {
        let message = match reference {
            Reference::Name(name) if !names.contains(&name) => {
                let hint = closest(name, names.iter().copied())
                    .map(|near| format!("; did you mean {}?", quote(near)))
                    .unwrap_or_default();
                format!(
                    "the condition names the selection {}, which sigma.selections does not \
                     define{hint}{}",
                    quote(name),
                    defined_text(&names)
                )
            }
            Reference::Pattern(pattern)
                if !names.iter().any(|name| matches_pattern(pattern, name)) =>
            {
                format!(
                    "the condition's pattern {} matches no selection of sigma.selections{}",
                    quote(pattern),
                    defined_text(&names)
                )
            }
            Reference::Them if names.is_empty() => {
                "the condition uses `of them`, but sigma.selections defines no selection".to_owned()
            }
            _ => continue,
        };
        if !said.contains(&message) {
            said.push(message.clone());
            problems.push(message);
        }
    }
    problems
}

/// ` (defined: a, b)`, or nothing when no selection is defined.
fn defined_text(names: &[&str]) -> String {
    if names.is_empty() {
        return String::new();
    }
    let listed: Vec<String> = names.iter().map(|name| quote(name)).collect();
    format!(" (defined: {})", listed.join(", "))
}

/// The modifiers of one `modifiers` entry: the entry is one modifier, but
/// `contains|all` (the form the field key takes) is two.
fn parts(entry: &str) -> impl Iterator<Item = &str> {
    entry.split('|')
}

/// The modifiers the Sigma specification does not define, in `modifiers`
/// (an empty one included), each with the specification's modifier it is
/// nearest to, when one is.
#[must_use]
pub fn unknown_modifiers<'a>(
    modifiers: impl IntoIterator<Item = &'a str>,
) -> Vec<(&'a str, Option<&'static str>)> {
    modifiers
        .into_iter()
        .flat_map(parts)
        .filter(|modifier| !SIGMA_MODIFIERS.contains(modifier))
        .map(|modifier| (modifier, closest(modifier, SIGMA_MODIFIERS.iter().copied())))
        .collect()
}

/// The message of one unknown modifier.
fn modifier_message(field: Option<&str>, modifier: &str, near: Option<&str>) -> String {
    let on = field.map_or_else(String::new, |field| format!(" on field {}", quote(field)));
    let hint = near
        .map(|near| format!("; did you mean {}?", quote(near)))
        .unwrap_or_default();
    format!(
        "the modifier {}{on} is not one the Sigma specification defines{hint}; HarfangLab may \
         refuse the rule",
        quote(modifier)
    )
}

/// The path from a rule's root to its `sigma` block.
const SIGMA_PATH: [&str; 3] = ["configurations", "harfanglab", "sigma"];

/// The advisories a rule's `harfanglab.sigma` block, as written, earns:
/// `harfanglab_sigma_modifier` for each `modifiers` entry outside
/// [`SIGMA_MODIFIERS`], at the entry. A block that is not a table, a
/// `selections` that is not a list and an entry that is not a string are the
/// schema check's findings, not read here.
#[must_use]
pub fn advisories(rule: &Node) -> Vec<Advisory> {
    let Some(selections) = SIGMA_PATH
        .iter()
        .try_fold(rule, |node, key| node.get(key).map(AsRef::as_ref))
        .filter(|sigma| matches!(sigma.value, Value::Map(_)))
        .and_then(|sigma| sigma.get("selections"))
    else {
        return Vec::new();
    };
    let Value::Seq(selections) = &selections.value else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (index, selection) in selections.iter().enumerate() {
        let Some(Value::Seq(modifiers)) = selection.get("modifiers").map(|node| &node.value) else {
            continue;
        };
        let field = selection.get("field").and_then(|node| node.value.as_str());
        for (position, modifier) in modifiers.iter().enumerate() {
            let Some(text) = modifier.value.as_str() else {
                continue;
            };
            for (unknown, near) in unknown_modifiers([text]) {
                let mut path: Vec<String> =
                    SIGMA_PATH.iter().map(|key| (*key).to_owned()).collect();
                path.extend([
                    "selections".to_owned(),
                    index.to_string(),
                    "modifiers".to_owned(),
                    position.to_string(),
                ]);
                found.push(Advisory {
                    code: codes::MODIFIER,
                    field_path: path,
                    message: modifier_message(field, unknown, near),
                });
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use garde::Validate;

    use super::super::HarfangLabSigma;
    use super::*;
    use crate::FromNode;
    use crate::from_node::Context;
    use crate::pins::Pins;

    fn names(condition: &str) -> Vec<String> {
        references(condition)
            .into_iter()
            .map(|reference| match reference {
                Reference::Name(name) => format!("name:{name}"),
                Reference::Pattern(pattern) => format!("pattern:{pattern}"),
                Reference::Them => "them".to_owned(),
            })
            .collect()
    }

    fn problems(defined: &[&str], condition: &str) -> Vec<String> {
        condition_problems(defined.iter().copied(), condition)
    }

    #[test]
    fn references_read_names_patterns_and_them() {
        assert_eq!(names("selection"), ["name:selection"]);
        assert_eq!(
            names("selection and not filter"),
            ["name:selection", "name:filter"]
        );
        assert_eq!(
            names("(a or b) and not (c and d)"),
            ["name:a", "name:b", "name:c", "name:d"]
        );
        assert_eq!(names("1 of selection_*"), ["pattern:selection_*"]);
        assert_eq!(names("all of selection_*"), ["pattern:selection_*"]);
        assert_eq!(names("2 of sel?"), ["pattern:sel?"]);
        assert_eq!(names("1 of them"), ["them"]);
        assert_eq!(names("all of them"), ["them"]);
        assert_eq!(
            names("selection and not 1 of filter_*"),
            ["name:selection", "pattern:filter_*"]
        );
        // `1 of name` without a wildcard is a name.
        assert_eq!(names("1 of selection"), ["name:selection"]);
        // Keywords in any case; parentheses stuck to words.
        assert_eq!(names("A AND NOT(B)"), ["name:A", "name:B"]);
        assert_eq!(names("ALL OF Them"), ["them"]);
    }

    #[test]
    fn references_stop_at_an_aggregation() {
        assert_eq!(names("selection | count() by User > 5"), ["name:selection"]);
        assert_eq!(names("sel|count(x) > 1"), ["name:sel"]);
        assert!(names("| count() > 1").is_empty());
    }

    #[test]
    fn references_survive_odd_input() {
        for text in [
            "",
            "   ",
            "(",
            ")",
            "((((",
            "))))",
            "and",
            "not not not",
            "1 of",
            "1 of (",
            "of them",
            "1 of 1 of them",
            "all",
            "é and 日本 or 😀*",
            "\u{0}\u{1} a",
            "a\u{2028}b",
        ] {
            let _ = references(text);
            let _ = problems(&["a"], text);
        }
        let long = "a and ".repeat(50_000);
        assert!(problems(&["a"], &long).is_empty());
        assert_eq!(
            names("é and 日本 or 😀*"),
            ["name:é", "name:日本", "name:😀*"]
        );
        // A stray `of` or number is a name, and so is reported as one.
        assert_eq!(names("of them"), ["name:of", "name:them"]);
        assert_eq!(names("1 of"), ["name:1", "name:of"]);
    }

    #[test]
    fn a_defined_condition_has_no_problem() {
        let defined = ["selection", "selection_img", "filter_main", "filter_other"];
        for condition in [
            "selection",
            "selection and not filter_main",
            "selection_img or (selection and not filter_main)",
            "1 of selection*",
            "all of selection*",
            "1 of them",
            "all of them",
            "selection and not 1 of filter_*",
            "selection and not all of filter_*",
            "1 of filter_main",
            "selection | count() by User > 2",
        ] {
            let found = problems(&defined, condition);
            assert!(found.is_empty(), "{condition}: {found:?}");
        }
    }

    #[test]
    fn an_undefined_selection_is_reported_once() {
        assert_eq!(
            problems(&["selection"], "selection and not filter and filter"),
            [
                "the condition names the selection \"filter\", which sigma.selections does not \
                 define (defined: \"selection\")"
            ]
        );
        // The nearest defined name is offered.
        assert_eq!(
            problems(&["selection"], "selecton"),
            [
                "the condition names the selection \"selecton\", which sigma.selections does \
                 not define; did you mean \"selection\"? (defined: \"selection\")"
            ]
        );
        assert_eq!(
            problems(&["selection"], "Selection")[0],
            "the condition names the selection \"Selection\", which sigma.selections does not \
             define; did you mean \"selection\"? (defined: \"selection\")"
        );
        // No selection at all.
        assert_eq!(
            problems(&[], "selection"),
            [
                "the condition names the selection \"selection\", which sigma.selections does not define"
            ]
        );
    }

    #[test]
    fn a_pattern_that_matches_nothing_is_reported() {
        assert_eq!(
            problems(&["selection"], "selection and not 1 of filter*"),
            [
                "the condition's pattern \"filter*\" matches no selection of sigma.selections \
                 (defined: \"selection\")"
            ]
        );
        assert_eq!(
            problems(&[], "all of them"),
            ["the condition uses `of them`, but sigma.selections defines no selection"]
        );
        assert_eq!(
            problems(&["a"], "1 of b"),
            [
                "the condition names the selection \"b\", which sigma.selections does not define \
              (defined: \"a\")"
            ]
        );
    }

    #[test]
    fn patterns_match_as_wildcards() {
        for (pattern, name, expected) in [
            ("*", "", true),
            ("*", "anything", true),
            ("sel*", "selection", true),
            ("sel*", "sel", true),
            ("*ion", "selection", true),
            ("s*n", "selection", true),
            ("s*t*n", "selection", true),
            ("sel?ction", "selection", true),
            ("sel?", "sel", false),
            ("sel", "selection", false),
            ("Sel*", "selection", false),
            ("a*b*c", "aXbXbXc", true),
            ("a*b*c", "aXbXbX", false),
            ("**", "x", true),
            ("é*", "éa", true),
            ("?", "日", true),
            ("", "", true),
            ("", "a", false),
        ] {
            assert_eq!(matches_pattern(pattern, name), expected, "{pattern} {name}");
        }
        // Many stars against a long name finish at once.
        let name = "a".repeat(5_000);
        assert!(!matches_pattern(&"*a".repeat(200), &format!("{name}b")));
        assert!(matches_pattern(&"*a".repeat(200), &name));
    }

    #[test]
    fn unknown_modifiers_follow_the_specification() {
        for modifier in SIGMA_MODIFIERS {
            assert!(unknown_modifiers([*modifier]).is_empty(), "{modifier}");
        }
        assert!(unknown_modifiers(["contains", "all"]).is_empty());
        assert!(unknown_modifiers(["contains|all"]).is_empty());
        assert!(unknown_modifiers(["re", "i"]).is_empty());
        assert_eq!(
            unknown_modifiers(["contians"]),
            [("contians", Some("contains"))]
        );
        assert_eq!(
            unknown_modifiers(["Contains"]),
            [("Contains", Some("contains"))]
        );
        assert_eq!(unknown_modifiers(["contains|bogus"]), [("bogus", None)]);
        assert_eq!(unknown_modifiers([""]), [("", None)]);
        assert_eq!(
            unknown_modifiers(["endswith", "startwith"]),
            [("startwith", Some("startswith"))]
        );
        // Long and multi-byte input is not a panic.
        let _ = unknown_modifiers(["é".repeat(10_000).as_str(), "日本語", "😀|😀"]);
    }

    fn sigma_block(selections: &str, condition: &str) -> String {
        format!(
            "logsource:\n  category: process_creation\n  product: windows\nselections:\n{selections}\
             condition: {condition}\n"
        )
    }

    /// The conversion's errors on a `sigma` block: `(kind, path)`.
    fn conversion_errors(
        yaml: &str,
    ) -> (
        Option<HarfangLabSigma>,
        Vec<(crate::error::ErrorKind, Vec<crate::error::PathSegment>)>,
    ) {
        let document = crate::node::load(yaml).unwrap();
        let mut cx = Context::new();
        let built = HarfangLabSigma::from_node(document.root().unwrap(), &mut cx);
        let errors = cx
            .into_errors()
            .into_iter()
            .map(|error| (error.kind, error.path))
            .collect();
        (built, errors)
    }

    const TWO: &str = "  - name: selection\n    field: Image\n    value: cmd.exe\n    modifiers: [endswith]\n  - name: filter\n    field: ParentImage\n    value: explorer.exe\n";

    /// A condition that names an undefined selection is an error typed by
    /// its code, at `condition`: in the conversion, and in garde on a value
    /// built in memory.
    #[test]
    fn an_undefined_selection_fails_the_model() {
        let yaml = sigma_block(TWO, "selection and not filtr");
        let (built, errors) = conversion_errors(&yaml);
        assert!(built.is_none());
        assert_eq!(
            errors,
            [(
                crate::error::ErrorKind::Constraint(codes::CONDITION),
                vec![crate::error::PathSegment::Key("condition".into())]
            )]
        );
        let (built, _) = conversion_errors(&sigma_block(TWO, "selection and not filter"));
        let mut built = built.unwrap();
        assert!(built.validate_with(&Pins::default()).is_ok());
        built.condition = "selection and not filtr".to_owned();
        let error = built.validate_with(&Pins::default()).unwrap_err();
        assert!(error.to_string().contains(codes::CONDITION), "{error}");
        assert!(
            error.to_string().contains("did you mean \"filter\""),
            "{error}"
        );
    }

    /// One error for each problem, each at `condition`, so a rule with two
    /// is told both.
    #[test]
    fn each_problem_is_its_own_error() {
        let yaml = sigma_block(TWO, "selection and not (filtr or 1 of other_*)");
        let (_, errors) = conversion_errors(&yaml);
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors.iter().all(|(kind, path)| {
            *kind == crate::error::ErrorKind::Constraint(codes::CONDITION)
                && *path == [crate::error::PathSegment::Key("condition".into())]
        }));
    }

    /// What HarfangLab accepts is not reported: a set of Sigma blocks that
    /// are valid, with their conditions and modifiers, converts clean.
    #[test]
    fn valid_sigma_blocks_are_not_flagged() {
        let many = "  - name: selection_img\n    field: Image\n    value: a\n  - name: selection_cmd\n    field: CommandLine\n    value: b\n    modifiers: [contains, all]\n  - name: selection_cmd\n    field: CommandLine\n    value: [c, d]\n    modifiers: [contains]\n  - name: filter_main\n    field: User\n    value: SYSTEM\n  - name: filter_x\n    field: Hashes\n    value: 1\n    modifiers: [re, i]\n";
        for condition in [
            "selection_img",
            "selection_img and selection_cmd",
            "selection_img and not filter_main",
            "selection_img or (selection_cmd and not filter_main)",
            "1 of selection_*",
            "all of selection_*",
            "1 of them",
            "all of them",
            "2 of selection_*",
            "selection_img and not 1 of filter_*",
            "selection_img and not all of filter_*",
            "1 of selection_* and not 1 of filter_*",
            "(1 of selection_*) and not (1 of filter_*)",
            "selection_img AND NOT filter_main",
            "selection_img\n  and not filter_main",
            "selection_img | count() by User > 5",
            "selection_img|count() > 1",
            "1 of selection_img",
        ] {
            let (built, errors) = conversion_errors(&sigma_block(many, condition));
            assert!(errors.is_empty(), "{condition}: {errors:?}");
            assert!(built.is_some(), "{condition}");
        }
    }

    #[test]
    fn the_advisory_is_placed_at_the_entry() {
        let document = crate::node::load(
            "configurations:\n  harfanglab:\n    sigma:\n      selections:\n        - name: a\n          \
             field: Image\n          value: x\n          modifiers: [endswith]\n        - name: b\n          \
             field: CommandLine\n          value: y\n          modifiers: [contains, contians]\n",
        )
        .unwrap();
        let found = advisories(document.root().unwrap());
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].code, codes::MODIFIER);
        assert_eq!(
            found[0].field_path,
            [
                "configurations",
                "harfanglab",
                "sigma",
                "selections",
                "1",
                "modifiers",
                "1"
            ]
        );
        assert_eq!(
            found[0].message,
            "the modifier \"contians\" on field \"CommandLine\" is not one the Sigma \
             specification defines; did you mean \"contains\"?; HarfangLab may refuse the rule"
        );
    }

    #[test]
    fn the_advisory_reads_only_what_is_there() {
        for yaml in [
            "configurations: {}\n",
            "configurations:\n  harfanglab: null\n",
            "configurations:\n  harfanglab:\n    sigma: text\n",
            "configurations:\n  harfanglab:\n    sigma:\n      selections: text\n",
            "configurations:\n  harfanglab:\n    sigma:\n      selections:\n        - text\n        - modifiers: text\n        - modifiers: [1, null, {a: b}]\n",
        ] {
            let document = crate::node::load(yaml).unwrap();
            assert!(advisories(document.root().unwrap()).is_empty(), "{yaml}");
        }
    }
}
