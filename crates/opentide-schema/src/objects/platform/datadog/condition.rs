//! A case's condition (RFC `rfc-datadog-cloud-siem.md` §5.8): comparisons of
//! query names with numbers or with other query names, joined by `&&` and
//! `||`, grouped by parentheses, and at most one upper-case `THEN` between two
//! whole conditions (Datadog's own rules use it: `failed > 4 THEN success > 0`).
//!
//! ```text
//! condition  = expr ( "THEN" expr )?
//! expr       = and_expr ( "||" and_expr )*
//! and_expr   = operand ( "&&" operand )*
//! operand    = comparison | "(" expr ")"
//! comparison = query_name ( ">" | ">=" | "<" | "<=" ) ( number | query_name )
//! query_name = [a-z][a-z0-9_]*
//! number     = [0-9]+ ( "." [0-9]+ )?
//! ```
//!
//! What Datadog refuses and the grammar has no room for: `=`, `==`, `!=`,
//! `!`, `and`/`AND`, a lower-case `then`, two `THEN`s, a sign, an exponent,
//! arithmetic, a number before the query name (#1918's probes). Which numbers
//! a method takes (whole counts, anomaly's percentiles) is the model's check,
//! not the grammar's.
//!
//! The parser is a state machine over the tokens with a stack of the open
//! parentheses: it never recurses, whatever the condition's length or depth.
//! Which of `&&` and `||` binds tighter is undocumented for conditions (open
//! question 3), so [`Condition::mixed`] says when one group (the text between
//! a pair of parentheses, or either side of `THEN`) mixes them without
//! parentheses, which the model reports as a warning
//! (`datadog_condition_mixed`).

use crate::configuration::repr::quote;

/// The comparisons, longest first.
pub const OPERATORS: [&str; 4] = [">=", ">", "<=", "<"];

/// The word that orders two conditions: the first holds, then the second.
pub const THEN: &str = "THEN";

/// Whether `text` is a query name: `[a-z][a-z0-9_]*`.
pub fn query_name(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|first| first.is_ascii_lowercase())
        && chars.all(|ch| ch.is_ascii_lowercase() || ch.is_ascii_digit() || ch == '_')
}

/// A number as written: `[0-9]+ ( "." [0-9]+ )?`.
fn number(text: &str) -> bool {
    let (whole, fraction) = match text.split_once('.') {
        Some((whole, fraction)) => (whole, Some(fraction)),
        None => (text, None),
    };
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit());
    digits(whole) && fraction.is_none_or(digits)
}

/// What a query is compared with.
#[derive(Debug, Clone, PartialEq)]
pub enum Operand {
    /// A number: its text, as written, and its value.
    Number {
        /// As written.
        text: String,
        /// Its value.
        value: f64,
    },
    /// Another query, by name (`catchup_exit > catchup_enter`).
    Query(String),
}

/// One comparison: `failed > 10`, or `exits > enters`.
#[derive(Debug, Clone, PartialEq)]
pub struct Comparison {
    /// The query name.
    pub query: String,
    /// `>`, `>=`, `<` or `<=`.
    pub op: &'static str,
    /// What the query is compared with.
    pub right: Operand,
    /// The byte range of the comparison in the condition.
    pub start: usize,
    /// The byte after the comparison.
    pub end: usize,
}

impl Comparison {
    /// The query names the comparison reads: its own, and the right side's
    /// when that is a query.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        let right = match &self.right {
            Operand::Query(name) => Some(name.as_str()),
            Operand::Number { .. } => None,
        };
        std::iter::once(self.query.as_str()).chain(right)
    }
}

/// A logical operator between two comparisons.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Logic {
    /// `&&`.
    And,
    /// `||`.
    Or,
    /// `THEN`: the condition before it holds, then the one after it.
    Then,
}

/// A parsed condition: its comparisons in order, and the operator after each
/// but the last (parentheses aside).
#[derive(Debug, Clone, PartialEq)]
pub struct Condition {
    /// The comparisons.
    pub comparisons: Vec<Comparison>,
    /// `operators[i]` joins `comparisons[i]` and `comparisons[i + 1]`.
    pub operators: Vec<Logic>,
    /// Whether one group mixes `&&` and `||` without parentheses.
    mixed: bool,
}

impl Condition {
    /// Whether one group of the condition (the text between a pair of
    /// parentheses, or either side of `THEN`) uses both `&&` and `||`
    /// without parentheses to order them: their precedence in a condition is
    /// undocumented. `(a > 1 || b > 1) && c > 1` is not mixed.
    pub const fn mixed(&self) -> bool {
        self.mixed
    }

    /// Whether the condition orders two conditions with `THEN`.
    pub fn has_then(&self) -> bool {
        self.operators.contains(&Logic::Then)
    }
}

/// Why a condition does not parse, and where: a byte range of the text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConditionError {
    /// What is wrong.
    pub message: String,
    /// The first byte the error is about.
    pub start: usize,
    /// The byte after the last one.
    pub end: usize,
}

impl std::fmt::Display for ConditionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for ConditionError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Word,
    Number,
    Compare,
    Logic,
    Then,
    Open,
    Close,
}

#[derive(Debug, Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    kind: Kind,
    start: usize,
}

impl Token<'_> {
    const fn end(&self) -> usize {
        self.start + self.text.len()
    }
}

fn error(message: String, start: usize, end: usize) -> ConditionError {
    ConditionError {
        message,
        start,
        end,
    }
}

/// The condition's tokens. A character no token starts with is skipped, and the first one is
/// the error: [`tokenize`] fails on it, [`lex`] colours what is around it.
fn scan(text: &str) -> (Vec<Token<'_>>, Option<ConditionError>) {
    let mut tokens = Vec::new();
    let mut first_error = None;
    let mut at = 0;
    while let Some(rest) = text.get(at..) {
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch.is_whitespace() {
            at += ch.len_utf8();
            continue;
        }
        let (len, kind) = if rest.starts_with("&&") || rest.starts_with("||") {
            (2, Kind::Logic)
        } else if rest.starts_with(">=") || rest.starts_with("<=") {
            (2, Kind::Compare)
        } else if matches!(ch, '>' | '<') {
            (1, Kind::Compare)
        } else if ch == '(' {
            (1, Kind::Open)
        } else if ch == ')' {
            (1, Kind::Close)
        } else if ch.is_ascii_digit() {
            let len = rest
                .find(|c: char| !(c.is_ascii_digit() || c == '.'))
                .unwrap_or(rest.len());
            (len, Kind::Number)
        } else if ch.is_ascii_alphanumeric() || ch == '_' {
            let len = rest
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            let kind = if rest.get(..len) == Some(THEN) {
                Kind::Then
            } else {
                Kind::Word
            };
            (len, kind)
        } else {
            if first_error.is_some() {
                at += ch.len_utf8();
                continue;
            }
            let shown: String = rest.chars().take(12).collect();
            let message = match ch {
                '=' => format!(
                    "{} is not a comparison a condition takes: >, >=, < or <=",
                    quote(&shown.chars().take(2).collect::<String>())
                ),
                '!' if rest.starts_with("!=") => {
                    "\"!=\" is not a comparison a condition takes: >, >=, < or <=".to_owned()
                }
                '!' => "a condition has no negation (!): compare the other way, or use \
                        another case"
                    .to_owned(),
                _ => format!("unexpected {}", quote(&shown)),
            };
            first_error = Some(error(message, at, at + ch.len_utf8()));
            at += ch.len_utf8();
            continue;
        };
        // Every length above ends a run of ASCII characters.
        let Some((token, _)) = rest.split_at_checked(len) else {
            break;
        };
        tokens.push(Token {
            text: token,
            kind,
            start: at,
        });
        at += len;
    }
    (tokens, first_error)
}

fn tokenize(text: &str) -> Result<Vec<Token<'_>>, ConditionError> {
    match scan(text) {
        (_, Some(error)) => Err(error),
        (tokens, None) => Ok(tokens),
    }
}

/// What a token of a condition is, for the editor's colours.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenClass {
    /// A query name (`failed`): a word of the grammar's query-name form.
    QueryName,
    /// A word that is no query name (`Failed`): the parser rejects it.
    BadName,
    /// A number.
    Number,
    /// `>`, `>=`, `<`, `<=`.
    Comparison,
    /// `&&`, `||`, `THEN`.
    Logic,
    /// `(` or `)`.
    Paren,
}

/// A token's byte range in the condition, and what it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LexToken {
    /// The first byte.
    pub start: usize,
    /// The byte after the last one.
    pub end: usize,
    /// What it is.
    pub class: TokenClass,
}

/// The classified tokens of `text`, for a condition that may not parse: a character no token
/// starts with (`==`, `!`) is skipped.
pub fn lex(text: &str) -> Vec<LexToken> {
    scan(text)
        .0
        .into_iter()
        .map(|token| LexToken {
            start: token.start,
            end: token.end(),
            class: match token.kind {
                Kind::Word if query_name(token.text) => TokenClass::QueryName,
                Kind::Word => TokenClass::BadName,
                Kind::Number => TokenClass::Number,
                Kind::Compare => TokenClass::Comparison,
                Kind::Logic | Kind::Then => TokenClass::Logic,
                Kind::Open | Kind::Close => TokenClass::Paren,
            },
        })
        .collect()
}

/// The comparison whose query name is the token at `index`: the name, then
/// a comparison operator, then a number or another query's name.
fn comparison(tokens: &[Token<'_>], index: usize) -> Result<Comparison, ConditionError> {
    let Some(name) = tokens.get(index) else {
        return Err(error("a comparison is missing".to_owned(), 0, 0));
    };
    match name.kind {
        Kind::Word if query_name(name.text) => {}
        Kind::Word => {
            return Err(error(
                format!("{} is not a query name: [a-z][a-z0-9_]*", quote(name.text)),
                name.start,
                name.end(),
            ));
        }
        Kind::Number => {
            return Err(error(
                "the query name comes first: Datadog allows `a > 3`, not `3 < a`".to_owned(),
                name.start,
                name.end(),
            ));
        }
        Kind::Compare | Kind::Logic | Kind::Then | Kind::Open | Kind::Close => {
            return Err(error(
                format!("{} where a query name belongs", quote(name.text)),
                name.start,
                name.end(),
            ));
        }
    }
    let Some(op) = tokens
        .get(index + 1)
        .filter(|token| token.kind == Kind::Compare)
    else {
        let (start, end) = tokens
            .get(index + 1)
            .map_or((name.end(), name.end()), |token| (token.start, token.end()));
        return Err(error(
            format!(
                "{} is compared with a number or a query: >, >=, < or <=",
                quote(name.text)
            ),
            start,
            end,
        ));
    };
    let right = tokens.get(index + 2).and_then(|token| match token.kind {
        Kind::Number if number(token.text) => Some((
            Operand::Number {
                text: token.text.to_owned(),
                value: token.text.parse().unwrap_or(f64::NAN),
            },
            token.end(),
        )),
        Kind::Word if query_name(token.text) => {
            Some((Operand::Query(token.text.to_owned()), token.end()))
        }
        _ => None,
    });
    let Some((right, end)) = right else {
        let (start, end) = tokens
            .get(index + 2)
            .map_or((op.end(), op.end()), |token| (token.start, token.end()));
        return Err(error(
            format!(
                "{} {} takes a number (digits, with an optional fraction: 10, 0.995) or a \
                 query's name",
                name.text, op.text
            ),
            start,
            end,
        ));
    };
    let op_text = OPERATORS
        .iter()
        .find(|known| **known == op.text)
        .copied()
        .unwrap_or(">");
    Ok(Comparison {
        query: name.text.to_owned(),
        op: op_text,
        right,
        start: name.start,
        end,
    })
}

/// The error for a token that follows a comparison where only `&&`, `||`,
/// `THEN`, `)` or the end belong.
fn after_comparison(token: &Token<'_>) -> ConditionError {
    let message = if token.text.eq_ignore_ascii_case(THEN) {
        format!(
            "{} is written THEN, in upper case: Datadog refuses any other",
            quote(token.text)
        )
    } else if token.text.eq_ignore_ascii_case("and") || token.text.eq_ignore_ascii_case("or") {
        format!(
            "{} is not an operator of a condition: join comparisons with && or ||",
            quote(token.text)
        )
    } else {
        format!(
            "{} after a comparison: join comparisons with &&, || or THEN",
            quote(token.text)
        )
    };
    error(message, token.start, token.end())
}

/// Checks a `THEN` where it stands: the condition's first, outside every
/// parenthesis. Closes the group before it, returning whether that group
/// mixed `&&` and `||`; the group after it starts afresh.
fn then(
    token: &Token<'_>,
    operators: &[Logic],
    groups: &mut [(Option<usize>, bool, bool)],
) -> Result<bool, ConditionError> {
    if operators.contains(&Logic::Then) {
        return Err(error(
            "a condition takes one THEN: Datadog refuses a second".to_owned(),
            token.start,
            token.end(),
        ));
    }
    if groups.len() > 1 {
        return Err(error(
            "THEN joins two whole conditions, outside parentheses: (a > 4) THEN (b > 0)".to_owned(),
            token.start,
            token.end(),
        ));
    }
    let mut mixed = false;
    if let Some(group) = groups.last_mut() {
        mixed = group.1 && group.2;
        *group = (None, false, false);
    }
    Ok(mixed)
}

/// Parses a condition (RFC §5.8). A blank condition, a number before the
/// query name (`3 < a`), a dangling operator, an unbalanced parenthesis, a
/// second `THEN` or one inside parentheses, and an unknown character are
/// errors that name where they are.
pub fn parse(text: &str) -> Result<Condition, ConditionError> {
    let tokens = tokenize(text)?;
    if tokens.is_empty() {
        return Err(error("the condition is empty".to_owned(), 0, text.len()));
    }
    let mut comparisons = Vec::new();
    let mut operators = Vec::new();
    // One entry per open group: the byte its `(` is at (none for the whole
    // condition), and whether it holds `&&` and `||` at its own level.
    let mut groups: Vec<(Option<usize>, bool, bool)> = vec![(None, false, false)];
    let mut mixed = false;
    let mut index = 0;
    let mut operand = true;
    loop {
        let token = tokens.get(index);
        if operand {
            match token {
                None => {
                    let end = text.len();
                    return Err(error(
                        "the condition ends after an operator: a comparison follows it".to_owned(),
                        end,
                        end,
                    ));
                }
                Some(open) if open.kind == Kind::Open => {
                    groups.push((Some(open.start), false, false));
                    index += 1;
                }
                Some(_) => {
                    comparisons.push(comparison(&tokens, index)?);
                    index += 3;
                    operand = false;
                }
            }
            continue;
        }
        let Some(token) = token else {
            break;
        };
        match token.kind {
            Kind::Close => {
                let Some((Some(_), and, or)) = groups.pop() else {
                    return Err(error(
                        "\")\" closes no \"(\"".to_owned(),
                        token.start,
                        token.end(),
                    ));
                };
                mixed |= and && or;
                index += 1;
            }
            Kind::Logic => {
                let and = token.text == "&&";
                if let Some(group) = groups.last_mut() {
                    if and {
                        group.1 = true;
                    } else {
                        group.2 = true;
                    }
                }
                operators.push(if and { Logic::And } else { Logic::Or });
                index += 1;
                operand = true;
            }
            Kind::Then => {
                mixed |= then(token, &operators, &mut groups)?;
                operators.push(Logic::Then);
                index += 1;
                operand = true;
            }
            _ => return Err(after_comparison(token)),
        }
    }
    if let Some((Some(open), _, _)) = groups.last() {
        return Err(error(
            "this \"(\" is never closed".to_owned(),
            *open,
            open + 1,
        ));
    }
    if let Some(&(_, and, or)) = groups.last() {
        mixed |= and && or;
    }
    Ok(Condition {
        comparisons,
        operators,
        mixed,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number_of(comparison: &Comparison) -> &str {
        match &comparison.right {
            Operand::Number { text, .. } => text,
            Operand::Query(_) => "",
        }
    }

    /// The tolerant tokenizer keeps the first error as the strict one gave it, whatever follows.
    #[test]
    fn an_unexpected_character_is_still_the_error_with_its_span() {
        let error = parse("a > 1 && (b < 2) || c == 3").unwrap_err();
        assert!(error.message.contains("\"==\""), "{error}");
        assert_eq!((error.start, error.end), (22, 23));
        let error = parse("a > 1 ! 2 (").unwrap_err();
        assert_eq!((error.start, error.end), (6, 7));
        assert!(error.message.contains("negation"), "{error}");
    }

    #[test]
    fn lex_classifies_the_tokens_and_skips_what_no_token_starts_with() {
        use TokenClass::*;
        let text = "failed > 10 && (Bad >= 0.5) || x < y THEN z = 3";
        let lexed: Vec<_> = lex(text)
            .into_iter()
            .map(|t| (text.get(t.start..t.end).unwrap_or(""), t.class))
            .collect();
        assert_eq!(
            lexed,
            [
                ("failed", QueryName),
                (">", Comparison),
                ("10", Number),
                ("&&", Logic),
                ("(", Paren),
                ("Bad", BadName),
                (">=", Comparison),
                ("0.5", Number),
                (")", Paren),
                ("||", Logic),
                ("x", QueryName),
                ("<", Comparison),
                ("y", QueryName),
                ("THEN", Logic),
                ("z", QueryName),
                ("3", Number),
            ]
        );
        assert!(parse(text).is_err());
    }

    #[test]
    fn a_condition_is_comparisons_joined_by_operators() {
        let parsed = parse("failed > 10 && success > 0").unwrap();
        assert_eq!(parsed.comparisons.len(), 2);
        assert_eq!(parsed.comparisons[0].query, "failed");
        assert_eq!(parsed.comparisons[0].op, ">");
        assert_eq!(number_of(&parsed.comparisons[1]), "0");
        assert_eq!(parsed.operators, vec![Logic::And]);
        assert!(!parsed.mixed());
        assert!(!parsed.has_then());
        let anomaly = parse("denied>=0.995").unwrap();
        assert!(matches!(
            anomaly.comparisons[0].right,
            Operand::Number { value, .. } if (value - 0.995).abs() < f64::EPSILON
        ));
        assert_eq!(anomaly.comparisons[0].op, ">=");
        assert_eq!(
            (anomaly.comparisons[0].start, anomaly.comparisons[0].end),
            (0, 13)
        );
        assert!(parse("a > 1 || b > 1 && c > 1").unwrap().mixed());
        assert!(!parse("first > 3 || second > 10").unwrap().mixed());
    }

    /// What Datadog accepted on `POST /rules/validation` (#1918): parentheses,
    /// a query on the right, no spaces, and one THEN between two conditions.
    #[test]
    fn what_datadog_accepts_parses() {
        for good in [
            "(a > 1 || b > 1) && a > 2",
            "(a >= 5 || b >= 5) && (c >= 1 || d >= 1)",
            "a > b",
            "catchup_exit > catchup_enter",
            "a>1&&b>1",
            "a >= 1",
            "a > 4 THEN b > 0",
            "a > 4 THEN b > 0 && a > 5",
            "(a > 4) THEN (b > 0)",
            "((a > 1))",
            "a>4THEN b>0",
        ] {
            assert!(parse(good).is_ok(), "{good}: {:?}", parse(good));
        }
        let parsed = parse("a > 4 THEN b > 0 && a > 5").unwrap();
        assert_eq!(parsed.operators, vec![Logic::Then, Logic::And]);
        assert!(parsed.has_then());
        let against = parse("exits > enters").unwrap();
        assert_eq!(
            against.comparisons[0].right,
            Operand::Query("enters".to_owned())
        );
        assert_eq!(
            against.comparisons[0].names().collect::<Vec<_>>(),
            ["exits", "enters"]
        );
        assert_eq!(against.comparisons[0].end, 14);
    }

    /// `&&` and `||` mixed in one group: parentheses or THEN split the groups.
    #[test]
    fn mixed_is_per_group() {
        for (text, mixed) in [
            ("a > 1 || b > 1 && c > 1", true),
            ("(a > 1 || b > 1) && c > 1", false),
            ("(a > 1 || b > 1 && c > 1)", true),
            ("(a > 1 || b > 1) && (c > 1 || a > 2)", false),
            ("a > 1 || b > 1 THEN c > 1 && a > 2", false),
            ("a > 1 THEN c > 1 && a > 2 || b > 1", true),
            ("a > 1 && (b > 1 || c > 1) || a > 3", true),
            ("((a > 1 || b > 1)) && c > 1", false),
            // The mix before THEN counts, whether at the top level or in a
            // group closed before it.
            ("a > 1 || b > 1 && c > 1 THEN a > 2", true),
            ("(a > 1 || b > 1 && c > 1) THEN a > 2", true),
        ] {
            assert_eq!(parse(text).unwrap().mixed(), mixed, "{text}");
        }
    }

    #[test]
    fn what_a_condition_refuses() {
        for (bad, says) in [
            ("", "empty"),
            ("   ", "empty"),
            ("3 < a", "comes first"),
            ("a > ", "takes a number"),
            ("a > B", "takes a number"),
            ("a > 1.", "takes a number"),
            ("a > 1 &&", "ends after an operator"),
            ("a", "compared with a number"),
            ("a == 1", "not a comparison"),
            ("a = 1", "not a comparison"),
            ("a != 1", "\"!=\" is not a comparison"),
            ("!(a > 1)", "negation"),
            ("Failed > 1", "not a query name"),
            ("1a > 1", "comes first"),
            ("a > 1 b > 2", "join comparisons"),
            ("a > 1 AND b > 2", "&& or ||"),
            ("a > 1 and b > 2", "&& or ||"),
            ("a > 1 then b > 2", "upper case"),
            ("a > 1 Then b > 2", "upper case"),
            ("a > 1 THEN b > 2 THEN a > 3", "one THEN"),
            ("(a > 1 THEN b > 2)", "outside parentheses"),
            ("THEN a > 1", "where a query name belongs"),
            ("a > 1 THEN", "ends after an operator"),
            ("&& a > 1", "where a query name belongs"),
            ("(a > 1", "never closed"),
            ("a > 1)", "closes no"),
            ("()", "where a query name belongs"),
            ("a > -1", "unexpected"),
            ("a > 1e3", "join comparisons"),
            ("a + b > 3", "unexpected"),
            ("a ~ 1", "unexpected"),
        ] {
            let found = parse(bad).expect_err(bad);
            assert!(found.message.contains(says), "{bad}: {}", found.message);
            assert!(found.start <= found.end && found.end <= bad.len(), "{bad}");
        }
        let unclosed = parse("a > 1 && (b > 1 && (c > 1)").unwrap_err();
        assert_eq!((unclosed.start, unclosed.end), (9, 10));
    }

    #[test]
    fn a_long_or_deep_condition_does_not_recurse() {
        let long = vec!["a > 1"; 20_000].join(" || ");
        assert_eq!(parse(&long).unwrap().comparisons.len(), 20_000);
        let deep = format!("{}a > 1{}", "(".repeat(100_000), ")".repeat(100_000));
        assert_eq!(parse(&deep).unwrap().comparisons.len(), 1);
    }

    #[test]
    fn query_names() {
        assert!(query_name("a"));
        assert!(query_name("my_query2"));
        assert!(!query_name("Failed-Logins"));
        assert!(!query_name("_a"));
        assert!(!query_name(""));
    }

    #[test]
    fn a_multi_byte_character_is_an_error_at_its_bytes() {
        // #1946: the tokenizer never slices inside a character.
        let error = parse("é > 1").unwrap_err();
        assert_eq!((error.start, error.end), (0, 2));
        let error = parse("failed > 1 && 😀").unwrap_err();
        assert_eq!((error.start, error.end), (14, 18));
        assert!(error.message.contains('😀'), "{}", error.message);
        // Non-ASCII whitespace separates tokens.
        assert_eq!(
            parse("failed\u{3000}> 1").unwrap().comparisons[0].query,
            "failed"
        );
    }
}
