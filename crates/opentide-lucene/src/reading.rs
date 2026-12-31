//! What a query's tree says, for the lowering to the detection MIR (`opentide-lower`): the
//! clauses of [`crate::analyze`]'s own tree, each with what it is to its list and its values read.
//!
//! A list of clauses is Lucene's: `AND` and `OR` say of the clauses beside them whether they are
//! required, and neither binds more tightly (`QueryParserBase.addClause`).
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::Dialect;
use crate::parser;
use crate::syntax::{SyntaxKind as K, SyntaxNode};

/// What a clause is to its list.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// Required.
    Must,
    /// One of these is enough, where none is required.
    Should,
    /// Not wanted.
    Not,
}

/// A clause of a list.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Clause {
    /// What it is to the list.
    pub role: Role,
    /// Where the query writes it, with its modifier.
    pub whole: ByteSpan,
    /// It, without its modifier.
    pub part: Part,
}

/// A part of a query, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What a part says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Says {
    /// Clauses, in the order of the query.
    List {
        /// The clauses.
        of: Vec<Clause>,
        /// Whether both `AND`, or no operator, and `OR` stand between them.
        mixed: bool,
    },
    /// `field:query`, or a query alone.
    Asks(Option<Name>, Query),
}

/// The name of a field.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    /// It, with its escapes read.
    pub text: String,
    /// Whether it is a pattern of names: it has a `*`, also an escaped one.
    pub pattern: bool,
}

/// What is asked of a field.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Query {
    /// A text.
    Text {
        /// It, with its escapes read.
        text: String,
        /// Whether it is between quotes.
        quoted: bool,
        /// What follows its `~`: a distance.
        near: Option<String>,
    },
    /// A term with wildcards.
    Like(Vec<Bit>),
    /// A regular expression, as written between its slashes.
    Regexp(String),
    /// `[low TO high]`.
    Range(Bound, Bound),
}

/// A part of a term with wildcards.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Bit {
    /// A text.
    Is(String),
    /// `*`.
    Run,
    /// `?`.
    One,
}

/// An end of a range.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bound {
    /// The value, where there is one.
    pub text: Option<String>,
    /// Whether the value itself is in the range.
    pub within: bool,
}

/// Where a query stops to parse, and what the parser says there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unread {
    /// The place.
    pub at: ByteSpan,
    /// The message.
    pub says: String,
}

/// What a query is; `None` for one without a clause.
///
/// # Errors
///
/// When the query does not parse.
pub fn read(source: &str, dialect: Dialect) -> Result<Option<Part>, Unread> {
    // Deploy sends Carbon Black a query's lines as one.
    let joined = (dialect == Dialect::CarbonBlack).then(|| source.replace(['\n', '\r'], " "));
    let source = joined.as_deref().unwrap_or(source);
    let (root, parse) = parser::parse_in(source, dialect);
    if let Some(error) = parse.errors.first() {
        let at = error.gap;
        return Err(Unread {
            at: ByteSpan::new(usize::from(at.start()), usize::from(at.end())),
            says: error.message.clone(),
        });
    }
    let reader = Reader {
        source,
        all: dialect == Dialect::CarbonBlack,
    };
    Ok(root
        .children()
        .next()
        .map(|n| alone(reader.part(&n, None)).part))
}

fn at(node: &SyntaxNode) -> ByteSpan {
    let of = node.text_range();
    ByteSpan::new(usize::from(of.start()), usize::from(of.end()))
}

/// The modifier before a clause.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sign {
    None,
    Required,
    Not,
}

struct Read {
    sign: Sign,
    whole: ByteSpan,
    part: Part,
}

/// A clause with nothing beside it: `NOT a` is a list of one.
fn alone(read: Read) -> Read {
    let says = if read.sign == Sign::Not {
        Says::List {
            of: vec![Clause {
                role: Role::Not,
                whole: read.whole,
                part: read.part,
            }],
            mixed: false,
        }
    } else {
        return Read {
            sign: Sign::None,
            ..read
        };
    };
    Read {
        sign: Sign::None,
        whole: read.whole,
        part: Part {
            at: read.whole,
            says,
        },
    }
}

struct Reader<'s> {
    source: &'s str,
    /// Whether every clause is required where nothing says so, and terms side by
    /// side are apart: Solr's reading with `AND` as its default.
    all: bool,
}

impl Reader<'_> {
    fn text(&self, node: &SyntaxNode) -> &str {
        let at = at(node);
        self.source.get(at.start..at.end).unwrap_or_default()
    }

    fn part(&self, node: &SyntaxNode, field: Option<&Name>) -> Read {
        let whole = at(node);
        let plain = |says| Read {
            sign: Sign::None,
            whole,
            part: Part { at: whole, says },
        };
        let inside = || node.children().last();
        match node.kind() {
            K::ModifiedClause => {
                let not = |n: &SyntaxNode| matches!(n.kind(), K::Prohibited | K::Not);
                let not = node.first_child().is_some_and(|n| not(&n));
                let Some(of) = inside() else {
                    return plain(self.asks(node, field));
                };
                let part = self.part(&of, field).part;
                Read {
                    sign: if not { Sign::Not } else { Sign::Required },
                    whole: if not { whole } else { part.at },
                    part,
                }
            }
            K::FieldQuery => {
                let name = node.first_child().map(|n| name(self.text(&n)));
                match inside() {
                    // The place is the field's too.
                    Some(of) if of.kind() != K::Group => plain(self.asks(&of, name.as_ref())),
                    Some(of) => self.part(&of, name.as_ref()),
                    None => plain(self.asks(node, name.as_ref())),
                }
            }
            K::Group => match inside() {
                Some(of) => {
                    let read = self.part(&of, field);
                    alone(read)
                }
                None => plain(self.asks(node, field)),
            },
            K::BooleanQuery => {
                let mut says = self.list(node, field);
                if let Says::List { of, .. } = &mut says
                    && of.len() == 1
                    && let Some(only) = of.pop_if(|only| only.role != Role::Not)
                {
                    // Terms side by side, and nothing else.
                    return Read {
                        sign: Sign::None,
                        whole: only.whole,
                        part: only.part,
                    };
                }
                plain(says)
            }
            _ => plain(self.asks(node, field)),
        }
    }

    fn list(&self, node: &SyntaxNode, field: Option<&Name>) -> Says {
        let nodes: Vec<SyntaxNode> = node.children().collect();
        let kind = |n: usize| nodes.get(n).map(SyntaxNode::kind);
        let mut of: Vec<Clause> = Vec::new();
        let (mut ands, mut ors) = (false, false);
        let mut n = 0;
        while let Some(first) = nodes.get(n) {
            let operator = matches!(first.kind(), K::And | K::Or).then(|| first.kind());
            if operator.is_some() {
                n += 1;
            }
            match operator {
                Some(K::Or) => ors = true,
                _ if n > 0 => ands = true,
                _ => {}
            }
            let Some(node) = nodes.get(n) else { break };
            // Terms side by side are one text, but for the last where an operator
            // or a suffix follows it.
            let mut last = n;
            if operator.is_none() && !self.all && bare(node) {
                while nodes.get(last + 1).is_some_and(bare)
                    && !matches!(kind(last + 2), Some(K::And | K::Or))
                    && !nodes.get(last + 2).is_some_and(star)
                {
                    last += 1;
                }
            }
            n = last + 1;
            let read = if let Some(end) = nodes.get(last).filter(|end| at(end) != at(node)) {
                let texts: Vec<String> = nodes
                    .iter()
                    .take(last + 1)
                    .skip_while(|n| at(n) != at(node))
                    .map(|n| plainly(self.text(n)))
                    .collect();
                let whole = ByteSpan::new(at(node).start, at(end).end);
                let query = Query::Text {
                    text: texts.join(" "),
                    quoted: false,
                    near: None,
                };
                Read {
                    sign: Sign::None,
                    whole,
                    part: Part {
                        at: whole,
                        says: Says::Asks(field.cloned(), query),
                    },
                }
            } else {
                self.part(node, field)
            };
            if let Some(before) = of.last_mut().filter(|c| c.role != Role::Not) {
                match operator {
                    Some(K::And) => before.role = Role::Must,
                    Some(_) if self.all => before.role = Role::Should,
                    _ => {}
                }
            }
            let role = match read.sign {
                Sign::Not => Role::Not,
                _ if operator == Some(K::And) => Role::Must,
                _ if self.all && operator.is_none() => Role::Must,
                Sign::Required if !self.all => Role::Must,
                _ => Role::Should,
            };
            of.push(Clause {
                role,
                whole: read.whole,
                part: read.part,
            });
        }
        Says::List {
            of,
            mixed: ands && ors,
        }
    }

    /// A term, a phrase, a range or a regular expression.
    fn asks(&self, node: &SyntaxNode, field: Option<&Name>) -> Says {
        let mut near = None;
        let mut bounds = Vec::new();
        let mut within = (true, true);
        let mut query = Query::Text {
            text: String::new(),
            quoted: false,
            near: None,
        };
        for token in node.children_with_tokens().filter_map(|t| t.into_token()) {
            let raw = token.text();
            match token.kind() {
                K::Fuzzy => near = Some(raw.trim_start_matches('~').to_owned()),
                K::Phrase if node.kind() == K::RangeQuery => bounds.push(plainly(unquoted(raw))),
                K::RangeTerm => bounds.push(plainly(raw)),
                K::LBrace => within.0 = false,
                K::RBrace => within.1 = false,
                K::Phrase => {
                    query = Query::Text {
                        text: plainly(unquoted(raw)),
                        quoted: true,
                        near: None,
                    }
                }
                K::Regexp => query = Query::Regexp(unquoted(raw).to_owned()),
                K::Star | K::WildcardTerm => query = Query::Like(bits(raw)),
                K::Term | K::BareOperator | K::AmpAmp | K::PipePipe => {
                    query = Query::Text {
                        text: plainly(trimmed(raw)),
                        quoted: false,
                        near: None,
                    }
                }
                _ => {}
            }
        }
        if let Query::Text { near: of, .. } = &mut query {
            *of = near;
        }
        if node.kind() == K::RangeQuery {
            // A `*` is no end, also between quotes or escaped.
            let mut bounds = bounds
                .into_iter()
                .map(|text| Some(text).filter(|t| t != "*"));
            let mut bound = |within| Bound {
                text: bounds.next().flatten(),
                within,
            };
            query = Query::Range(bound(within.0), bound(within.1));
        }
        Says::Asks(field.cloned(), query)
    }
}

/// Whether a clause is a term with nothing around it.
fn bare(node: &SyntaxNode) -> bool {
    let mut tokens = node.children_with_tokens();
    node.kind() == K::TermQuery
        && tokens.next().is_some_and(|t| t.kind() == K::Term)
        && !tokens.any(|t| t.kind() != K::Whitespace)
}

/// Whether a clause begins with a lone `*`.
fn star(node: &SyntaxNode) -> bool {
    node.first_token().is_some_and(|t| t.kind() == K::Star)
}

fn name(raw: &str) -> Name {
    let text = plainly(raw);
    Name {
        pattern: text.contains('*'),
        text,
    }
}

/// A term without the blanks after it, but for one that is escaped.
fn trimmed(raw: &str) -> &str {
    let text = raw.trim_end();
    let slashes = text.len() - text.trim_end_matches('\\').len();
    let blank = raw.get(text.len()..).and_then(|rest| rest.chars().next());
    match blank.filter(|_| slashes % 2 == 1) {
        Some(blank) => raw.get(..text.len() + blank.len_utf8()).unwrap_or(raw),
        None => text,
    }
}

/// What is between the first character and the last.
fn unquoted(raw: &str) -> &str {
    raw.get(1..raw.len().saturating_sub(1)).unwrap_or_default()
}

/// The parts of a term with wildcards.
fn bits(raw: &str) -> Vec<Bit> {
    let mut bits = Vec::new();
    let mut from = 0;
    let mut escaped = false;
    let close = |from: usize, to: usize, bits: &mut Vec<Bit>| {
        let text = plainly(raw.get(from..to).unwrap_or_default());
        if !text.is_empty() {
            bits.push(Bit::Is(text));
        }
    };
    for (at, c) in raw.char_indices() {
        if !escaped && matches!(c, '*' | '?') {
            close(from, at, &mut bits);
            bits.push(if c == '*' { Bit::Run } else { Bit::One });
            from = at + 1;
        }
        escaped = c == '\\' && !escaped;
    }
    close(from, raw.len(), &mut bits);
    bits
}

/// A text with its escapes read: `\x` is `x`, and `\u0041` is `A`.
fn plainly(raw: &str) -> String {
    let mut units: Vec<u16> = Vec::new();
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        let c = if c == '\\' {
            let Some(next) = chars.next() else { break };
            let ahead = chars.as_str();
            let four = ahead.get(..4).filter(|_| next == 'u');
            if let Some(unit) = four.and_then(|hex| u16::from_str_radix(hex, 16).ok()) {
                units.push(unit);
                chars = ahead.get(4..).unwrap_or_default().chars();
                continue;
            }
            next
        } else {
            c
        };
        units.extend_from_slice(c.encode_utf16(&mut [0; 2]));
    }
    String::from_utf16_lossy(&units)
}

#[cfg(test)]
mod tests {
    use super::{Bit, Part, Query, Role, Says, read};
    use crate::Dialect;

    /// A part as one line.
    fn line(part: &Part) -> String {
        match &part.says {
            Says::List { of, .. } => {
                let each: Vec<String> = of
                    .iter()
                    .map(|c| {
                        let sign = match c.role {
                            Role::Must => "+",
                            Role::Should => "",
                            Role::Not => "-",
                        };
                        format!("{sign}{}", line(&c.part))
                    })
                    .collect();
                format!("({})", each.join(" "))
            }
            Says::Asks(field, query) => {
                let query = match query {
                    Query::Text { text, near, .. } => {
                        let near = near.as_ref().map_or(String::new(), |n| format!("~{n}"));
                        format!("<{text}>{near}")
                    }
                    Query::Like(bits) => bits
                        .iter()
                        .map(|bit| match bit {
                            Bit::Is(text) => format!("<{text}>"),
                            Bit::Run => "*".to_owned(),
                            Bit::One => "?".to_owned(),
                        })
                        .collect(),
                    Query::Regexp(body) => format!("/{body}/"),
                    Query::Range(low, high) => {
                        let of = |text: &Option<String>| text.clone().unwrap_or("*".to_owned());
                        let (open, close) = (["{", "["], ["}", "]"]);
                        format!(
                            "{}{} {}{}",
                            open[usize::from(low.within)],
                            of(&low.text),
                            of(&high.text),
                            close[usize::from(high.within)]
                        )
                    }
                };
                let field = field
                    .as_ref()
                    .map_or(String::new(), |f| f.text.clone() + ":");
                field + &query
            }
        }
    }

    fn says(query: &str, dialect: Dialect) -> String {
        let part = read(query, dialect).unwrap_or_else(|e| panic!("{query}: {e:?}"));
        part.as_ref().map_or_else(String::new, line)
    }

    /// As Elasticsearch 9.5.6 answers each of them.
    #[test]
    fn a_query_is_its_clauses() {
        for (query, is) in [
            ("", ""),
            ("a:1", "a:<1>"),
            ("a:x OR b:y AND c:z", "(a:<x> +b:<y> +c:<z>)"),
            ("NOT a:x", "(-a:<x>)"),
            ("a:x b:y", "(a:<x> b:<y>)"),
            ("+a:x -b:y", "(+a:<x> -b:<y>)"),
            ("NOT a:x AND b:y", "(-a:<x> +b:<y>)"),
            ("a:(x OR (NOT y))", "(a:<x> (-a:<y>))"),
            ("a:(b:x y)", "(b:<x> a:<y>)"),
            // Terms side by side.
            ("a:(x y)", "a:<x y>"),
            ("a:(x y z)", "a:<x y z>"),
            ("a:x y z", "(a:<x> <y z>)"),
            ("a:(x y*)", "(a:<x> a:<y>*)"),
            ("a:(x y^2)", "(a:<x> a:<y>)"),
            ("a:(x y AND z)", "(a:<x> +a:<y> +a:<z>)"),
            ("a:(x OR y z)", "(a:<x> a:<y> a:<z>)"),
            ("a:(x y -z)", "(a:<x y> -a:<z>)"),
            (r"a:(x\ y z)", "a:<x y z>"),
            // Values.
            (r"a:f\*o*b?", "a:<f*o>*<b>?"),
            (r"\a:\u0066oo\\", r"a:<foo\>"),
            (r#"a:"x \"y*"~2"#, r#"a:<x "y*>~2"#),
            (r"a:/x\/.*/", r"a:/x\/.*/"),
            (r#"a:{"x y" TO *]"#, "a:{x y *]"),
        ] {
            assert_eq!(says(query, Dialect::Elastic), is, "{query}");
        }
        assert!(read("a:", Dialect::Elastic).is_err());
    }

    #[test]
    fn carbon_black_requires_each_clause() {
        for (query, is) in [
            ("a:x b:y", "(+a:<x> +b:<y>)"),
            ("a:(x y)", "(+a:<x> +a:<y>)"),
            ("a:x OR b:y", "(a:<x> b:<y>)"),
            ("a:x -b:y", "(+a:<x> -b:<y>)"),
        ] {
            assert_eq!(says(query, Dialect::CarbonBlack), is, "{query}");
        }
    }

    /// Each clause with what it is to its list, and whether the list is mixed.
    fn roles(query: &str, dialect: Dialect) -> (Vec<Role>, bool) {
        match read(query, dialect).unwrap().unwrap().says {
            Says::List { of, mixed } => (of.iter().map(|c| c.role).collect(), mixed),
            asks @ Says::Asks(..) => panic!("{query}: {asks:?}"),
        }
    }

    #[test]
    fn a_list_is_mixed_only_where_it_has_both_operators() {
        use Role::{Must, Should};
        for (query, is) in [
            ("a:x b:y", (vec![Should, Should], false)),
            ("a:x AND b:y", (vec![Must, Must], false)),
            ("a:x OR b:y", (vec![Should, Should], false)),
            ("a:x OR b:y c:z", (vec![Should, Should, Should], true)),
            ("a:x b:y OR c:z", (vec![Should, Should, Should], true)),
        ] {
            assert_eq!(roles(query, Dialect::Elastic), is, "{query}");
        }
    }

    #[test]
    fn a_range_ends_as_its_brackets_say() {
        for (query, is) in [("a:[x TO y}", "a:[x y}"), ("a:{x TO y]", "a:{x y]")] {
            assert_eq!(says(query, Dialect::Elastic), is, "{query}");
        }
    }

    #[test]
    fn a_required_modifier_alone_in_a_group_does_not_reach_the_list_around_it() {
        assert_eq!(
            roles("(+a:x) b:y", Dialect::Elastic).0,
            [Role::Should, Role::Should]
        );
    }

    #[test]
    fn terms_side_by_side_end_before_an_operator_or_a_star() {
        for (query, is) in [
            ("a:(v w x y AND z)", "(a:<v w x> +a:<y> +a:<z>)"),
            ("a:(x y *)", "(a:<x> a:<y> a:*)"),
            ("a:(x y z *)", "(a:<x y> a:<z> a:*)"),
        ] {
            assert_eq!(says(query, Dialect::Elastic), is, "{query}");
        }
    }

    #[test]
    fn an_escaped_blank_at_the_end_of_a_term_is_part_of_it() {
        assert_eq!(says("a:x\\ ", Dialect::Elastic), "a:<x >");
        assert_eq!(says("a:xyz\\ ", Dialect::Elastic), "a:<xyz >");
        assert_eq!(says("a:x\\\\ ", Dialect::Elastic), "a:<x\\>");
    }

    /// Carbon Black reads a query's lines as one; no other dialect joins them.
    #[test]
    fn only_carbon_black_joins_the_lines_of_a_query() {
        assert_eq!(says("a:\"x\ny\"", Dialect::CarbonBlack), "a:<x y>");
        assert_eq!(says("a:\"x\ny\"", Dialect::Elastic), "a:<x\ny>");
    }

    /// `OR` takes back no requirement where the default is `OR`, and a `+`
    /// after it requires nothing where the default is `AND`.
    #[test]
    fn a_requirement_is_each_dialects_own() {
        use Role::{Must, Should};
        assert_eq!(roles("+a:x OR b:y", Dialect::Elastic).0, [Must, Should]);
        assert_eq!(
            roles("a:x OR +b:y", Dialect::CarbonBlack).0,
            [Should, Should]
        );
    }
}
