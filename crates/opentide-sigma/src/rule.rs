//! A Sigma file as what it says: its rules, correlations and filters, each part with where it is
//! written. What a consumer that gives the rules a meaning reads (`opentide-lower`), instead of the
//! tree: YAML is gone from it (quotes, escapes, block scalars, a key written twice, of which YAML
//! keeps the last), and a condition is its operators over its names.
//!
//! Nothing is judged or resolved here. A part that the checks call an error, or that has no reading
//! (an alias, a value of a kind Sigma does not take), is there as [`Of::Unread`],
//! [`Expr::Unread`], [`Scalar::Unread`] or a [`Field::fault`], so that whoever reads the file knows
//! that something stands there.
//!
//! Verus: out of scope (rule 4): it reads the `rowan` tree, whose types no proof reaches

use crate::attributes::{Top, classify, find, is_reserved};
use crate::catalog::Document as Kind;
use crate::model::{self, FieldKey, Shape, Type, key_of, span};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::{Dialect, Finding, ast, check, condition, errors, parser};
use foldhash::{HashMap, HashSet};
use opentide_core::{ByteSpan, Severity, codes};
use opentide_parse::ast::AstNode as _;
use vstd::prelude::*;

/// How deep lists of maps, or the operators of a condition, are read. No rule comes near it.
const DEEP: usize = 40;

/// A text and where it is written.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Word {
    /// The text, without its quotes.
    pub text: String,
    /// Where it is.
    pub at: ByteSpan,
}

/// The documents of a file, in order.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub struct File {
    /// The documents that hold something.
    pub documents: Vec<Document>,
    /// The entries whose key the same mapping has again further down: YAML keeps the last.
    pub replaced: Vec<ByteSpan>,
}

/// One document.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Document {
    /// From its first key to the end of its last value.
    pub at: ByteSpan,
    /// `title`.
    pub title: Option<Word>,
    /// `id`.
    pub id: Option<Word>,
    /// `name`.
    pub name: Option<Word>,
    /// `action`, which only Sigma 1's collections have.
    pub action: Option<Word>,
    /// What it is.
    pub what: What,
}

/// What a document is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub enum What {
    /// A detection rule.
    Detection(Detection),
    /// A correlation rule.
    Correlation(Correlation),
    /// A filter.
    Filter(Filter),
}

/// A `logsource`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub struct Logsource {
    /// Where the entry is, where there is one.
    pub at: Option<ByteSpan>,
    /// `product`.
    pub product: Option<Word>,
    /// `category`.
    pub category: Option<Word>,
    /// `service`.
    pub service: Option<Word>,
    /// `definition`: what must be configured for the log to exist, in words.
    pub definition: Option<ByteSpan>,
}

/// What a detection rule searches for.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Detection {
    /// Its log source.
    pub logsource: Logsource,
    /// Its search identifiers, in order.
    pub searches: Vec<Search>,
    /// Its conditions: a list of them is an OR.
    pub conditions: Conditions,
    /// `timeframe`, which only a Sigma 1 aggregation reads.
    pub timeframe: Option<ByteSpan>,
}

/// The conditions of a rule.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Conditions {
    /// Where the value of `condition` is, where there is one.
    pub at: Option<ByteSpan>,
    /// Each condition.
    pub of: Vec<Condition>,
}

/// One condition.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Condition {
    /// Where it is, with its aggregation.
    pub at: ByteSpan,
    /// Its expression.
    pub expr: Expr,
    /// The Sigma 1 aggregation after it.
    pub aggregation: Option<ByteSpan>,
}

/// The expression of a condition. A chain of one operator is one, whatever its parentheses.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    /// `or`.
    Or(ByteSpan, Vec<Expr>),
    /// `and`.
    And(ByteSpan, Vec<Expr>),
    /// `not`.
    Not(ByteSpan, Box<Expr>),
    /// `1 of x*`, `all of them`.
    Selector {
        /// Where it is.
        at: ByteSpan,
        /// Whether it is `all of`.
        every: bool,
        /// The pattern; `None` for `them`.
        pattern: Option<String>,
    },
    /// A search identifier.
    Name(Word),
    /// What has no reading.
    Unread(ByteSpan),
}

impl Expr {
    /// Where it is, without the parentheses around it.
    #[must_use]
    pub fn at(&self) -> ByteSpan {
        match self {
            Self::Or(at, _) | Self::And(at, _) | Self::Not(at, _) | Self::Unread(at) => *at,
            Self::Selector { at, .. } => *at,
            Self::Name(word) => word.at,
        }
    }

    /// The first `all of` in it that takes the search identifier `name`, as it is written:
    /// `all of them`, `all of sel*`. An identifier that starts with `_` is only a pattern's that
    /// does too.
    #[must_use]
    pub fn every_with(&self, name: &str) -> Option<String> {
        match self {
            Self::Or(_, all) | Self::And(_, all) => all.iter().find_map(|e| e.every_with(name)),
            Self::Not(_, of) => of.every_with(name),
            Self::Selector {
                every: true,
                pattern,
                ..
            } => {
                let written = pattern.as_deref().unwrap_or("them");
                let wanted = pattern.as_deref().unwrap_or("*");
                (condition::glob(wanted, name)
                    && (wanted.starts_with('_') || !name.starts_with('_')))
                .then(|| format!("all of {written}"))
            }
            Self::Selector { .. } | Self::Name(_) | Self::Unread(_) => None,
        }
    }
}

/// A search identifier.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Search {
    /// Its name.
    pub name: Word,
    /// What it searches for.
    pub of: Of,
}

/// What a search identifier, or an item of its list, searches for.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub enum Of {
    /// A map: every entry.
    Every(ByteSpan, Vec<Field>),
    /// A list of maps: one of them.
    Either(ByteSpan, Vec<Of>),
    /// Texts searched for in the whole event: one of them.
    Keywords(ByteSpan, Vec<Value>),
    /// What has no reading.
    Unread(ByteSpan),
}

impl Of {
    /// Where it is.
    #[must_use]
    pub fn at(&self) -> ByteSpan {
        match self {
            Self::Every(at, _) | Self::Either(at, _) | Self::Keywords(at, _) | Self::Unread(at) => {
                *at
            }
        }
    }
}

/// An entry of a search: `Image|endswith: ['\a.exe', '\b.exe']`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Field {
    /// From its key to the end of its value.
    pub at: ByteSpan,
    /// Its field; `None` for `'|all'`, a list of keywords.
    pub name: Option<Word>,
    /// Its modifiers, in order.
    pub modifiers: Vec<Word>,
    /// Its values.
    pub values: Vec<Value>,
    /// Whether the values are written as a list.
    pub list: bool,
    /// What the checks say is an error in it.
    pub fault: Option<String>,
}

/// A value and where it is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Value {
    /// The value.
    pub of: Scalar,
    /// Where it is.
    pub at: ByteSpan,
}

/// A scalar, as YAML 1.1 types it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Scalar {
    /// `null`, `~` or nothing.
    Null,
    /// A boolean.
    Bool(bool),
    /// A whole number that fits 64 bits.
    Int(i64),
    /// Any other number.
    Real(f64),
    /// A text.
    Text(String),
    /// A value Sigma has no reading for: a date, a list, an alias.
    Unread,
}

/// What a correlation rule asks for. An attribute that is not there, or has a value it cannot, is
/// `None`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Correlation {
    /// Where the entry is.
    pub at: ByteSpan,
    /// `type`.
    pub kind: Option<Word>,
    /// `rules`, by id or name. Where a `condition` written as a text can be read, the rules it
    /// names, each once and in its order.
    pub rules: Vec<Word>,
    /// `group-by`.
    pub group_by: Vec<Word>,
    /// `timespan`.
    pub timespan: Option<Timespan>,
    /// `aliases`.
    pub aliases: Vec<Alias>,
    /// `condition`. A text that asks for every rule (`a and b`) is as none, which asks the same.
    pub condition: Option<Threshold>,
    /// Whether the rules it names raise alerts of their own as well.
    pub generate: bool,
    /// Where something in it has no reading.
    pub unread: Option<ByteSpan>,
}

/// A `timespan`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Timespan {
    /// How many.
    pub count: i64,
    /// Of what: `s`, `m`, `h`, `d`, `w`, `M` or `y`.
    pub unit: char,
    /// Where it is.
    pub at: ByteSpan,
}

/// A name for a field that differs by rule.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Alias {
    /// The name.
    pub name: Word,
    /// Each rule, and its field.
    pub fields: Vec<(Word, Word)>,
}

/// The `condition` of a correlation.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Threshold {
    /// Where it is.
    pub at: ByteSpan,
    /// Its comparisons: `gte` and its number.
    pub compare: Vec<(Word, Value)>,
    /// `field`.
    pub fields: Vec<Word>,
    /// `percentile`.
    pub percentile: Option<Value>,
}

/// What a filter adds to rules.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Filter {
    /// Where the entry is.
    pub at: ByteSpan,
    /// The log source whose rules it is for.
    pub logsource: Logsource,
    /// The rules, by id or name; `None` for `any`.
    pub rules: Option<Vec<Word>>,
    /// Its search identifiers.
    pub searches: Vec<Search>,
    /// Its condition.
    pub conditions: Conditions,
}

/// What a Sigma file says.
///
/// # Errors
///
/// The file's first syntax error: where it is, and what is wrong.
pub fn read(source: &str, dialect: Dialect) -> Result<File, (ByteSpan, String)> {
    let (root, parse) = parser::parse(source);
    if let Some(error) = parse.errors.first() {
        let (message, at) = errors::describe(&root, error, source);
        return Err((at, message));
    }
    let findings = check::walk(&root, Some((dialect, &[])), |_, _| {});
    // An upper-case keyword that the dialect does not take is found by the checks.
    if let Some(broken) = findings
        .iter()
        .find(|f| f.code == codes::SIGMA_PARSE_ERROR && f.severity == Severity::Error)
    {
        return Err((broken.span, broken.message.clone()));
    }
    let mut faults: Vec<Finding> = findings
        .into_iter()
        .filter(|f| f.severity == Severity::Error)
        // These say that a platform lacks a name, not what the rule means.
        .filter(|f| {
            f.code != codes::SIGMA_UNKNOWN_FIELD && f.code != codes::SIGMA_UNKNOWN_LOGSOURCE
        })
        .collect();
    faults.sort_by_key(|f| f.span.start);
    let mut reader = Reader {
        faults,
        file: File::default(),
    };
    if let Some(file) = ast::SourceFile::cast(root) {
        for document in file.documents() {
            reader.document(&document);
        }
    }
    Ok(reader.file)
}

struct Reader {
    /// The errors, by where they start.
    faults: Vec<Finding>,
    file: File,
}

/// An entry of a mapping: its key, and all of it.
struct Entry {
    name: String,
    key: ByteSpan,
    of: ast::MappingEntry,
}

impl Entry {
    fn shape(&self) -> Shape {
        Shape::of(self.of.value())
    }

    /// From its key to the end of its value.
    fn at(&self, shape: &Shape) -> ByteSpan {
        let end = shape.span().map_or(self.key.end, |at| at.end);
        ByteSpan::new(self.key.start, end.max(self.key.end))
    }
}

impl Reader {
    /// The entries of a mapping, each key once: a repeated key's value is its last one's.
    fn entries(&mut self, map: &SyntaxNode) -> Vec<Entry> {
        let mut all: Vec<Entry> = Vec::new();
        let mut seen: HashMap<String, usize> = HashMap::default();
        for of in model::entries(map) {
            let Some((name, key)) = key_of(&of) else {
                continue;
            };
            let entry = Entry { name, key, of };
            if let Some(before) = seen.get(&entry.name).and_then(|&n| all.get_mut(n)) {
                let old = std::mem::replace(before, entry);
                self.file.replaced.push(old.at(&old.shape()));
            } else {
                seen.insert(entry.name.clone(), all.len());
                all.push(entry);
            }
        }
        all
    }

    fn document(&mut self, document: &ast::Document) {
        let Shape::Map(map) = Shape::of(document.value()) else {
            return;
        };
        let entries = self.entries(&map);
        // A key written twice has the place of its first in the list, and the text of its last.
        let starts = entries.iter().map(|e| e.key.start).min();
        let ends = entries.iter().map(|e| e.at(&e.shape()).end.max(e.key.end));
        let (Some(start), Some(end)) = (starts, ends.max()) else {
            return;
        };
        let at = ByteSpan::new(start, end);
        let word = |name: &str| {
            entries
                .iter()
                .find(|e| e.name == name)
                .and_then(|e| word(&e.shape()))
        };
        let (title, id, name, action) = (word("title"), word("id"), word("name"), word("action"));
        let generate = entries
            .iter()
            .any(|e| e.name == "generate" && is_true(&e.shape()));
        let logsource = entries.iter().find(|e| e.name == "logsource").map(|e| {
            let shape = e.shape();
            (e.at(&shape), shape)
        });
        let logsource = self.logsource(logsource);
        let top: Vec<Top> = entries
            .into_iter()
            .map(|e| Top {
                name: e.name,
                span: e.key,
                entry: e.of,
            })
            .collect();
        let kind = classify(&top);
        let section = |name| {
            find(&top, name).map(|t| {
                let shape = t.shape();
                let end = shape.span().map_or(t.span.end, |at| at.end);
                (ByteSpan::new(t.span.start, end.max(t.span.end)), shape)
            })
        };
        let what = match kind {
            Kind::Detection => {
                let Some((at, shape)) = section("detection") else {
                    // A document of something else, which has nothing to search for.
                    self.push(at, [title, id, name, action], None);
                    return;
                };
                let (searches, conditions, timeframe, _) = self.searches(kind, at, shape);
                What::Detection(Detection {
                    logsource,
                    searches,
                    conditions,
                    timeframe,
                })
            }
            Kind::Filter => {
                let Some((at, shape)) = section("filter") else {
                    return;
                };
                let (searches, conditions, _, rules) = self.searches(kind, at, shape);
                What::Filter(Filter {
                    at,
                    logsource,
                    rules,
                    searches,
                    conditions,
                })
            }
            Kind::Correlation => {
                let Some((at, shape)) = section("correlation") else {
                    return;
                };
                What::Correlation(self.correlation(at, &shape, generate))
            }
        };
        self.push(at, [title, id, name, action], Some(what));
    }

    /// Adds a document. One that is no rule is a detection rule without a condition.
    fn push(&mut self, at: ByteSpan, words: [Option<Word>; 4], what: Option<What>) {
        let [title, id, name, action] = words;
        let what = what.unwrap_or_else(|| {
            What::Detection(Detection {
                logsource: Logsource::default(),
                searches: Vec::new(),
                conditions: Conditions {
                    at: None,
                    of: Vec::new(),
                },
                timeframe: None,
            })
        });
        self.file.documents.push(Document {
            at,
            title,
            id,
            name,
            action,
            what,
        });
    }

    fn logsource(&mut self, of: Option<(ByteSpan, Shape)>) -> Logsource {
        let Some((at, shape)) = of else {
            return Logsource::default();
        };
        let mut logsource = Logsource {
            at: Some(at),
            ..Logsource::default()
        };
        if let Shape::Map(map) = shape {
            for entry in self.entries(&map) {
                let shape = entry.shape();
                match entry.name.as_str() {
                    "product" => logsource.product = word(&shape),
                    "category" => logsource.category = word(&shape),
                    "service" => logsource.service = word(&shape),
                    "definition" => logsource.definition = Some(entry.at(&shape)),
                    _ => {}
                }
            }
        }
        logsource
    }

    /// What a `detection` or a `filter` holds: its search identifiers, its condition, a
    /// detection's `timeframe` and a filter's `rules`.
    fn searches(
        &mut self,
        kind: Kind,
        at: ByteSpan,
        shape: Shape,
    ) -> (Vec<Search>, Conditions, Option<ByteSpan>, Option<Vec<Word>>) {
        let mut searches = Vec::new();
        let mut conditions = Conditions {
            at: None,
            of: Vec::new(),
        };
        let mut timeframe = None;
        // Nothing said of the rules is no rule.
        let mut rules = Some(Vec::new());
        let Shape::Map(map) = shape else {
            conditions.at = Some(at);
            return (searches, conditions, timeframe, rules);
        };
        for entry in self.entries(&map) {
            let shape = entry.shape();
            let whole = entry.at(&shape);
            if !is_reserved(kind, &entry.name) {
                let of = self.of(&shape, entry.key, 0);
                searches.push(Search {
                    name: Word {
                        text: entry.name,
                        at: entry.key,
                    },
                    of,
                });
            } else if entry.name == "condition" {
                conditions = condition_list(&shape, whole);
            } else if entry.name == "timeframe" {
                timeframe = Some(whole);
            } else {
                rules = match &shape {
                    Shape::Scalar(s) if s.text.eq_ignore_ascii_case("any") => None,
                    // pySigma reads an empty list as `any`.
                    Shape::Seq(list) if model::items(list).is_empty() => None,
                    other => Some(words(other)),
                };
            }
        }
        (searches, conditions, timeframe, rules)
    }

    /// What a search identifier's value, or an item of its list, searches for.
    fn of(&mut self, shape: &Shape, key: ByteSpan, depth: usize) -> Of {
        let at = shape.span().unwrap_or(key);
        match shape {
            _ if depth > DEEP => Of::Unread(at),
            Shape::Map(map) => {
                let fields: Vec<Field> = self
                    .entries(map)
                    .into_iter()
                    .map(|entry| self.field(&entry))
                    .collect();
                if fields.is_empty() {
                    Of::Unread(at)
                } else {
                    Of::Every(at, fields)
                }
            }
            Shape::Seq(list) => {
                let items = model::items_at(list, |item, node| (item, span(node.text_range())));
                if items.is_empty() {
                    return Of::Unread(at);
                }
                if items
                    .iter()
                    .all(|(item, _)| matches!(item, Shape::Scalar(_) | Shape::Missing))
                {
                    let values = items.iter().map(|(item, all)| value(item, *all)).collect();
                    return Of::Keywords(at, values);
                }
                let of = items
                    .iter()
                    .map(|(item, all)| self.of(item, *all, depth + 1))
                    .collect();
                Of::Either(at, of)
            }
            Shape::Scalar(_) => Of::Keywords(at, vec![value(shape, at)]),
            Shape::Missing | Shape::Alias(_) | Shape::Condition(_) => Of::Unread(at),
        }
    }

    fn field(&mut self, entry: &Entry) -> Field {
        let (name, modifiers) = match entry.of.key() {
            Some(ast::EntryKey::FieldKey(key)) => {
                let key = FieldKey::of(&key);
                let word = |(text, at): (String, ByteSpan)| Word { text, at };
                (
                    key.name.map(word),
                    key.modifiers.into_iter().map(word).collect(),
                )
            }
            // A key that the grammar did not cut has no modifiers.
            _ => (
                Some(Word {
                    text: entry.name.clone(),
                    at: entry.key,
                }),
                Vec::new(),
            ),
        };
        let shape = entry.shape();
        let at = entry.at(&shape);
        let (values, list) = match &shape {
            Shape::Seq(seq) => (
                model::items_at(seq, |item, node| value(&item, span(node.text_range()))),
                true,
            ),
            other => (vec![value(other, entry.key)], false),
        };
        Field {
            at,
            name,
            modifiers,
            values,
            list,
            fault: self.fault(at),
        }
    }

    /// The first error the checks report inside a part.
    fn fault(&self, at: ByteSpan) -> Option<String> {
        let from = self.faults.partition_point(|f| f.span.start < at.start);
        self.faults
            .get(from..)?
            .iter()
            .take_while(|f| f.span.start < at.end)
            .find(|f| f.span.end <= at.end)
            .map(|f| f.message.clone())
    }

    fn correlation(&mut self, at: ByteSpan, shape: &Shape, generate: bool) -> Correlation {
        let mut of = Correlation {
            at,
            kind: None,
            rules: Vec::new(),
            group_by: Vec::new(),
            timespan: None,
            aliases: Vec::new(),
            condition: None,
            generate,
            unread: None,
        };
        let Shape::Map(map) = shape else {
            of.unread = Some(at);
            return of;
        };
        // What is read once all entries are: `rules` without any, and a condition that is a text.
        let mut bare = None;
        let mut said = None;
        for entry in self.entries(map) {
            let shape = entry.shape();
            let whole = entry.at(&shape);
            let read = match entry.name.as_str() {
                "type" => {
                    of.kind = word(&shape);
                    of.kind.is_some()
                }
                "rules" => {
                    of.rules = words(&shape);
                    if of.rules.is_empty() {
                        bare = Some(whole);
                    }
                    all_words(&shape)
                }
                "group-by" => {
                    of.group_by = words(&shape);
                    all_words(&shape)
                }
                "timespan" => {
                    of.timespan = timespan(&shape);
                    of.timespan.is_some()
                }
                "aliases" => {
                    let (aliases, read) = self.aliases(&shape);
                    of.aliases = aliases;
                    read
                }
                "condition" => {
                    if let Shape::Scalar(text) = shape {
                        said = Some((whole, text));
                        true
                    } else {
                        of.condition = self.threshold(whole, &shape);
                        of.condition.is_some()
                    }
                }
                "generate" => {
                    of.generate |= is_true(&shape);
                    true
                }
                _ => true,
            };
            if !read {
                of.unread.get_or_insert(whole);
            }
        }
        if let Some((whole, text)) = said
            && !in_words(&mut of, whole, &text)
        {
            of.unread.get_or_insert(whole);
        }
        if let Some(whole) = bare.filter(|_| of.rules.is_empty()) {
            of.unread.get_or_insert(whole);
        }
        of
    }

    fn aliases(&mut self, shape: &Shape) -> (Vec<Alias>, bool) {
        let Shape::Map(map) = shape else {
            return (Vec::new(), !shape.is_set());
        };
        let mut read = true;
        let mut all = Vec::new();
        for entry in self.entries(map) {
            let mut fields = Vec::new();
            if let Shape::Map(map) = entry.shape() {
                for rule in self.entries(&map) {
                    let field = word(&rule.shape());
                    read &= field.is_some();
                    let named = Word {
                        text: rule.name,
                        at: rule.key,
                    };
                    fields.extend(field.map(|field| (named, field)));
                }
            } else {
                read = false;
            }
            all.push(Alias {
                name: Word {
                    text: entry.name,
                    at: entry.key,
                },
                fields,
            });
        }
        (all, read)
    }

    fn threshold(&mut self, at: ByteSpan, shape: &Shape) -> Option<Threshold> {
        let Shape::Map(map) = shape else {
            return None;
        };
        let mut of = Threshold {
            at,
            compare: Vec::new(),
            fields: Vec::new(),
            percentile: None,
        };
        for entry in self.entries(map) {
            let shape = entry.shape();
            match entry.name.as_str() {
                "field" => {
                    of.fields = words(&shape);
                    if !all_words(&shape) {
                        return None;
                    }
                }
                "percentile" => {
                    of.percentile = Some(in_digits(value(&shape, entry.key), percentile));
                }
                "gt" | "gte" | "lt" | "lte" | "eq" | "neq" => of.compare.push((
                    Word {
                        text: entry.name.clone(),
                        at: entry.key,
                    },
                    in_digits(value(&shape, entry.key), count),
                )),
                _ => return None,
            }
        }
        Some(of)
    }
}

/// Reads the condition of a correlation that is a text over the names of rules, as pySigma does
/// (`SigmaExtendedCorrelationCondition`): for the two temporal types alone. The rules are those it
/// names, in its order, which is the one that counts for `temporal_ordered`. Whether it says
/// something that a [`Correlation`] can: that every rule matches, or that any does.
fn in_words(of: &mut Correlation, whole: ByteSpan, text: &model::Scalar) -> bool {
    let ordered = match of.kind.as_ref().map(|kind| kind.text.as_str()) {
        Some("temporal") => false,
        Some("temporal_ordered") => true,
        _ => return false,
    };
    let Some((expr, mut names)) = over_rules(text) else {
        return false;
    };
    let said = names.len();
    let mut seen = HashSet::default();
    names.retain(|name| seen.insert(name.text.clone()));
    // pySigma refuses a text that leaves out one of the `rules`, or names another.
    let listed: HashSet<String> = of.rules.iter().map(|rule| rule.text.clone()).collect();
    if !listed.is_empty() && listed != seen {
        return false;
    }
    // In order, `a and b and a` is three events, which a list of rules has no way to say.
    let again = ordered && said > names.len();
    let one = names.len() == 1;
    of.rules = names;
    let plain = |parts: &[Expr]| parts.iter().all(|part| matches!(part, Expr::Name(_)));
    match &expr {
        Expr::Name(_) => true,
        Expr::And(_, parts) => plain(parts) && !again,
        Expr::Or(_, parts) if plain(parts) => {
            if !one {
                of.condition = Some(Threshold {
                    at: whole,
                    compare: vec![(
                        Word {
                            text: "gte".to_owned(),
                            at: whole,
                        },
                        Value {
                            of: Scalar::Int(1),
                            at: whole,
                        },
                    )],
                    fields: Vec::new(),
                    percentile: None,
                });
            }
            true
        }
        _ => false,
    }
}

/// The expression of such a text and each name in it: ASCII letters, digits and `_`, parentheses,
/// and `and`, `or` and `not` in lower case. Read with the grammar of a rule's condition, which has
/// the same operators in the same order, and more besides.
fn over_rules(text: &model::Scalar) -> Option<(Expr, Vec<Word>)> {
    const BEFORE: &str = "detection:\n  condition: ";
    if text.ty != Type::Str {
        return None;
    }
    let blank = |c: char| matches!(c, ' ' | '\t' | '\r' | '\n');
    let taken = text
        .text
        .split(|c| blank(c) || matches!(c, '(' | ')'))
        .all(|word| {
            word.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && !word.starts_with(|c: char| c.is_ascii_digit())
                && !matches!(word, "AND" | "OR")
        });
    if !taken {
        return None;
    }
    let (root, parse) = parser::parse(&format!("{BEFORE}{}\n", text.text.replace(blank, " ")));
    if !parse.errors.is_empty() {
        return None;
    }
    let node = root.descendants().find_map(ast::Condition::cast)?;
    let expr = expr(&node.expr()?, 0);
    let mut names = Vec::new();
    if !names_in(&expr, &mut names) {
        return None;
    }
    // Where the text is written as it reads, each name has its own place.
    let written = text.span.end - text.span.start == text.text.len();
    for name in &mut names {
        name.at = if written {
            let from = text.span.start + name.at.start - BEFORE.len();
            ByteSpan::new(from, from + name.text.len())
        } else {
            text.span
        };
    }
    Some((expr, names))
}

/// Adds the names of an expression, in order. Whether it has nothing but names.
fn names_in(of: &Expr, names: &mut Vec<Word>) -> bool {
    match of {
        Expr::Name(name) => {
            names.push(name.clone());
            true
        }
        Expr::And(_, parts) | Expr::Or(_, parts) => parts.iter().all(|p| names_in(p, names)),
        Expr::Not(_, part) => names_in(part, names),
        Expr::Selector { .. } | Expr::Unread(_) => false,
    }
}

/// A value that may be a number in a text (`'3'`), which pySigma reads in a correlation's
/// condition. A text that is none stays one.
fn in_digits(value: Value, read: impl Fn(&str) -> Option<Scalar>) -> Value {
    let of = match &value.of {
        Scalar::Text(text) => digits(text).and_then(|text| read(&text)),
        _ => None,
    };
    Value {
        of: of.unwrap_or(value.of),
        at: value.at,
    }
}

/// A number's text without what pySigma leaves out of it: blanks around it, and a `_` between two
/// digits.
fn digits(text: &str) -> Option<String> {
    let text = text.trim();
    let digit = |c: Option<char>| c.is_some_and(|c| c.is_ascii_digit());
    text.match_indices('_')
        .all(|(n, _)| {
            digit(text.get(..n).and_then(|t| t.chars().next_back()))
                && digit(text.get(n + 1..).and_then(|t| t.chars().next()))
        })
        .then(|| text.replace('_', ""))
}

/// The number that a text compares with: a float, and one without a fraction is an integer.
fn count(text: &str) -> Option<Scalar> {
    let x = text.parse::<f64>().ok().filter(|x| x.is_finite())?;
    // Without a precision, the digits past those that tell it from its neighbours are zeros.
    let whole = (x.fract() == 0.0).then(|| format!("{x:.0}").parse());
    Some(
        whole
            .and_then(Result::ok)
            .map_or(Scalar::Real(x), Scalar::Int),
    )
}

/// The percentile that a text gives: an integer, written as one.
fn percentile(text: &str) -> Option<Scalar> {
    text.parse().ok().map(Scalar::Int)
}

/// A scalar's text, where it has one.
fn word(shape: &Shape) -> Option<Word> {
    match shape {
        Shape::Scalar(s) if s.ty != Type::Null => Some(Word {
            text: s.text.clone(),
            at: s.span,
        }),
        _ => None,
    }
}

/// The texts of a scalar or a list of them.
fn words(shape: &Shape) -> Vec<Word> {
    match shape {
        Shape::Seq(list) => model::items(list).iter().filter_map(word).collect(),
        other => word(other).into_iter().collect(),
    }
}

/// Whether a value is a text or a list of texts, with nothing else in it.
fn all_words(shape: &Shape) -> bool {
    match shape {
        Shape::Seq(list) => model::items(list).iter().all(|item| word(item).is_some()),
        Shape::Scalar(_) | Shape::Missing => true,
        _ => false,
    }
}

fn is_true(shape: &Shape) -> bool {
    matches!(shape, Shape::Scalar(s) if s.ty == Type::Bool && truth(&s.text))
}

/// Whether YAML 1.1 reads a boolean as true.
fn truth(text: &str) -> bool {
    ["true", "yes", "on"]
        .iter()
        .any(|yes| text.trim_end().eq_ignore_ascii_case(yes))
}

/// A value, at its own place, or at `whole` where it has none.
fn value(shape: &Shape, whole: ByteSpan) -> Value {
    let at = shape.span().unwrap_or(whole);
    let of = match shape {
        Shape::Missing => Scalar::Null,
        Shape::Scalar(s) => match s.ty {
            Type::Null => Scalar::Null,
            Type::Bool => Scalar::Bool(truth(&s.text)),
            Type::Int => int(&s.text),
            Type::Float => real(&s.text),
            Type::Str | Type::Duration => Scalar::Text(s.text.clone()),
            Type::Timestamp | Type::Binary => Scalar::Unread,
        },
        _ => Scalar::Unread,
    };
    Value { of, at }
}

/// A whole number as PyYAML constructs it: decimal, `0b`, `0x`, octal after a `0`, or in base 60
/// (`1:30`), with a `_` anywhere.
fn int(text: &str) -> Scalar {
    let text = text.trim().replace('_', "");
    let (negative, body) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.strip_prefix('+').unwrap_or(&text)),
    };
    let size = if let Some(digits) = body.strip_prefix("0b") {
        i128::from_str_radix(digits, 2).ok()
    } else if let Some(digits) = body.strip_prefix("0x") {
        i128::from_str_radix(digits, 16).ok()
    } else if body.len() > 1 && body.starts_with('0') && !body.contains(':') {
        i128::from_str_radix(body, 8).ok()
    } else {
        body.split(':').try_fold(0_i128, |sum, group| {
            sum.checked_mul(60)?
                .checked_add(group.parse::<i128>().ok()?)
        })
    };
    size.map(|n| if negative { -n } else { n })
        .and_then(|n| i64::try_from(n).ok())
        .map_or(Scalar::Unread, Scalar::Int)
}

/// Any other number, as PyYAML constructs it. One in base 60 has no reading here: no rule has one.
fn real(text: &str) -> Scalar {
    text.trim()
        .replace('_', "")
        .parse::<f64>()
        .ok()
        .filter(|x| x.is_finite())
        .map_or(Scalar::Unread, Scalar::Real)
}

fn timespan(shape: &Shape) -> Option<Timespan> {
    let word = word(shape)?;
    let unit = word.text.chars().next_back()?;
    if !matches!(unit, 's' | 'm' | 'h' | 'd' | 'w' | 'M' | 'y') {
        return None;
    }
    let count = word.text.strip_suffix(unit)?.parse::<i64>().ok()?;
    (count > 0).then_some(Timespan {
        count,
        unit,
        at: word.at,
    })
}

fn condition_list(shape: &Shape, whole: ByteSpan) -> Conditions {
    let of = match shape {
        Shape::Seq(list) => {
            model::items_at(list, |item, node| condition(&item, span(node.text_range())))
        }
        other => vec![condition(other, whole)],
    };
    Conditions {
        at: Some(shape.span().unwrap_or(whole)),
        of,
    }
}

fn condition(shape: &Shape, whole: ByteSpan) -> Condition {
    let at = shape.span().unwrap_or(whole);
    let node = match shape {
        Shape::Condition(node) => ast::Condition::cast(node.clone()),
        _ => None,
    };
    let aggregation = node
        .as_ref()
        .and_then(ast::Condition::aggregation)
        .map(|a| span(a.syntax().text_range()));
    let expr = node
        .and_then(|c| c.expr())
        .map_or(Expr::Unread(at), |e| expr(&e, 0));
    Condition {
        at,
        expr,
        aggregation,
    }
}

fn expr(of: &ast::CondExpr, depth: usize) -> Expr {
    let at = span(of.syntax().text_range());
    if depth > DEEP {
        return Expr::Unread(at);
    }
    match of {
        ast::CondExpr::OrExpr(e) => {
            let mut parts = Vec::new();
            for part in e.cond_exprs() {
                match expr(&part, depth + 1) {
                    Expr::Or(_, inner) => parts.extend(inner),
                    other => parts.push(other),
                }
            }
            Expr::Or(at, parts)
        }
        ast::CondExpr::AndExpr(e) => {
            let mut parts = Vec::new();
            for part in e.cond_exprs() {
                match expr(&part, depth + 1) {
                    Expr::And(_, inner) => parts.extend(inner),
                    other => parts.push(other),
                }
            }
            Expr::And(at, parts)
        }
        ast::CondExpr::NotExpr(e) => match e.operand() {
            Some(operand) => Expr::Not(at, Box::new(expr(&operand, depth + 1))),
            None => Expr::Unread(at),
        },
        ast::CondExpr::ParenExpr(e) => e
            .cond_expr()
            .map_or(Expr::Unread(at), |e| expr(&e, depth + 1)),
        ast::CondExpr::NameRef(e) => e.name_token().map_or(Expr::Unread(at), |name| {
            Expr::Name(Word {
                text: text(&name),
                at,
            })
        }),
        ast::CondExpr::OfExpr(e) => {
            let every = match e.quantifier() {
                Some(q) if q.kind() != K::NUMBER => text(&q).eq_ignore_ascii_case("all"),
                Some(q) if q.text() == "1" => false,
                _ => return Expr::Unread(at),
            };
            let Some(target) = e.target() else {
                return Expr::Unread(at);
            };
            let pattern = (target.kind() == K::NAME).then(|| text(&target));
            Expr::Selector { at, every, pattern }
        }
    }
}

fn text(token: &SyntaxToken) -> String {
    model::word(token.text()).into_owned()
}

#[cfg(test)]
#[expect(
    clippy::string_slice,
    reason = "a span of the reader is on characters; a panic fails the test"
)]
mod tests {
    use super::{Correlation, Expr, Of, Scalar, What, read};
    use crate::Dialect;

    fn rule(detection: &str) -> String {
        format!("title: t\nlogsource:\n  product: windows\ndetection:\n{detection}")
    }

    fn shown(source: &str, expr: &Expr) -> String {
        let all = |of: &[Expr], by: &str| {
            let of: Vec<String> = of.iter().map(|e| shown(source, e)).collect();
            format!("({})", of.join(by))
        };
        match expr {
            Expr::Or(_, of) => all(of, " | "),
            Expr::And(_, of) => all(of, " & "),
            Expr::Not(_, of) => format!("!{}", shown(source, of)),
            Expr::Name(word) => word.text.clone(),
            Expr::Selector { every, pattern, .. } => format!(
                "{}:{}",
                if *every { "all" } else { "one" },
                pattern.as_deref().unwrap_or("them")
            ),
            Expr::Unread(at) => format!("?{}", &source[at.start..at.end]),
        }
    }

    fn condition(text: &str) -> String {
        let source = rule(&format!(
            "  a:\n    x: 1\n  b:\n    x: 2\n  condition: {text}\n"
        ));
        let file = read(&source, Dialect::Standard).unwrap();
        let What::Detection(of) = &file.documents[0].what else {
            panic!("a detection");
        };
        shown(&source, &of.conditions.of[0].expr)
    }

    #[test]
    fn a_chain_of_one_operator_is_one_whatever_its_parentheses() {
        assert_eq!(condition("a or (b or (a or b))"), "(a | b | a | b)");
        assert_eq!(condition("(a and b) and a or b"), "((a & b & a) | b)");
        assert_eq!(condition("not (a or b) and a"), "(!(a | b) & a)");
        assert_eq!(condition("not (not a)"), "!!a");
    }

    #[test]
    fn a_selector_says_which_and_of_what() {
        assert_eq!(condition("1 of a* and all of them"), "(one:a* & all:them)");
        assert_eq!(condition("any of them"), "one:them");
    }

    #[test]
    fn a_value_is_what_yaml_loads() {
        let source = rule(
            "  a:\n    F|contains: [10, 0x10, 010, 1.50, yes, ~, 'it''s', \"\\x41\", '']\n    G:\n  condition: a\n",
        );
        let file = read(&source, Dialect::Standard).unwrap();
        let What::Detection(of) = &file.documents[0].what else {
            panic!("a detection");
        };
        let Of::Every(_, fields) = &of.searches[0].of else {
            panic!("a map");
        };
        let values: Vec<Scalar> = fields[0].values.iter().map(|v| v.of.clone()).collect();
        let text = |t: &str| Scalar::Text(t.to_owned());
        assert_eq!(
            values,
            [
                Scalar::Int(10),
                Scalar::Int(16),
                Scalar::Int(8),
                Scalar::Real(1.5),
                Scalar::Bool(true),
                Scalar::Null,
                text("it's"),
                text("A"),
                text(""),
            ]
        );
        assert_eq!(fields[1].values[0].of, Scalar::Null);
        assert_eq!(&source[fields[1].at.start..fields[1].at.end], "G");
        assert!(fields[1].fault.is_none());
    }

    #[test]
    fn a_repeated_key_is_its_last_value_and_the_other_is_said() {
        let source = rule("  a:\n    x: 1\n    y: 2\n    x: 3\n  condition: a\n");
        let file = read(&source, Dialect::Standard).unwrap();
        let What::Detection(of) = &file.documents[0].what else {
            panic!("a detection");
        };
        let Of::Every(_, fields) = &of.searches[0].of else {
            panic!("a map");
        };
        assert_eq!(fields.len(), 2);
        assert_eq!(fields[0].values[0].of, Scalar::Int(3));
        let gone = file.replaced[0];
        assert_eq!(&source[gone.start..gone.end], "x: 1");
    }

    #[test]
    fn a_document_reaches_over_a_repeated_key() {
        let source = "detection:\ntitle: t\ndetection:\n  s:\n    f: a\n  condition: s\n";
        let at = read(source, Dialect::Standard).unwrap().documents[0].at;
        assert_eq!(&source[at.start..at.end], source[11..].trim_end());
    }

    #[test]
    fn an_error_of_the_checks_is_on_the_entry_it_is_in() {
        let source = rule("  a:\n    x|re: '('\n    y: 2\n  condition: a\n");
        let file = read(&source, Dialect::Standard).unwrap();
        let What::Detection(of) = &file.documents[0].what else {
            panic!("a detection");
        };
        let Of::Every(_, fields) = &of.searches[0].of else {
            panic!("a map");
        };
        assert!(fields[0].fault.is_some());
        assert!(fields[1].fault.is_none());
    }

    #[test]
    fn a_text_that_does_not_parse_says_where() {
        let source = rule("  a:\n    x: 1\n  condition: a and\n");
        assert!(read(&source, Dialect::Standard).is_err());
        let upper = rule("  a:\n    x: 1\n  condition: a AND a\n");
        assert!(read(&upper, Dialect::Standard).is_err());
        assert!(read(&upper, Dialect::HarfangLab).is_ok());
    }

    #[test]
    fn a_correlation_is_read_whole() {
        let source = "title: c\nname: c\ncorrelation:\n  type: value_count\n  rules: [a, b]\n  group-by: user\n  timespan: 15m\n  aliases:\n    user:\n      a: User\n      b: Account\n  condition:\n    field: host\n    gte: 10\n    lt: 20\n";
        let file = read(source, Dialect::Standard).unwrap();
        let What::Correlation(of) = &file.documents[0].what else {
            panic!("a correlation");
        };
        assert!(of.unread.is_none());
        assert_eq!(of.rules.len(), 2);
        assert_eq!(of.group_by[0].text, "user");
        assert_eq!(of.timespan.map(|t| (t.count, t.unit)), Some((15, 'm')));
        assert_eq!(of.aliases[0].fields[1].1.text, "Account");
        let condition = of.condition.as_ref().unwrap();
        assert_eq!(condition.compare.len(), 2);
        assert_eq!(condition.fields[0].text, "host");
    }

    /// The correlation of this type and these entries, and its source.
    fn correlated(kind: &str, rest: &str) -> (Correlation, String) {
        let source = format!("title: c\ncorrelation:\n  type: {kind}\n  timespan: 5m\n{rest}");
        let file = read(&source, Dialect::Standard).unwrap();
        let Some(What::Correlation(of)) = file.documents.into_iter().next().map(|d| d.what) else {
            panic!("a correlation");
        };
        (of, source)
    }

    /// Its rules, each as the text at its place, and what its condition asks: every rule, any, or
    /// what has no reading.
    fn asked(kind: &str, rest: &str) -> (Vec<String>, &'static str) {
        let (of, source) = correlated(kind, rest);
        let rules = of.rules.iter().map(|rule| {
            let at = &source[rule.at.start..rule.at.end];
            assert!(at.contains(&rule.text), "{at}");
            at.to_owned()
        });
        let what = match (&of.condition, of.unread) {
            (_, Some(_)) => "unread",
            (None, None) => "every",
            (Some(any), None) => {
                let [(op, one)] = any.compare.as_slice() else {
                    panic!("one comparison");
                };
                assert_eq!((op.text.as_str(), &one.of), ("gte", &Scalar::Int(1)));
                assert!(source[any.at.start..any.at.end].starts_with("condition: "));
                "any"
            }
        };
        (rules.collect(), what)
    }

    #[test]
    fn a_condition_in_words_names_the_rules_where_no_other_entry_does() {
        let of = |text: &str| asked("temporal", &format!("  condition: {text}\n"));
        let ab = || vec!["a".to_owned(), "b".to_owned()];
        assert_eq!(of("a and b"), (ab(), "every"));
        assert_eq!(of("a or b"), (ab(), "any"));
        assert_eq!(of("(a) and (b and a)"), (ab(), "every"));
        assert_eq!(
            of("a\n    and b"),
            (vec!["a\n    and b".to_owned(); 2], "every")
        );
        assert_eq!(of("'a and b'"), (vec!["'a and b'".to_owned(); 2], "every"));
        assert_eq!(of("'a\tand b'").1, "every");
        assert_eq!(of("_a1"), (vec!["_a1".to_owned()], "every"));
        assert_eq!(of("a or (a)"), (vec!["a".to_owned()], "every"));
        // The rules are known, so they raise no alerts of their own, and the rest is asked.
        assert_eq!(of("a and not b"), (ab(), "unread"));
        assert_eq!(of("not a"), (vec!["a".to_owned()], "unread"));
        assert_eq!(of("a and (b or a)"), (ab(), "unread"));
        assert_eq!(of("a or b and a"), (ab(), "unread"));
        for bare in ["  rules: []\n", "  rules:\n"] {
            let rest = format!("{bare}  condition: a and b\n");
            assert_eq!(asked("temporal", &rest), (ab(), "every"), "{bare}");
        }
        assert_eq!(
            asked("temporal_ordered", "  condition: b and a\n").1,
            "every"
        );
        assert_eq!(
            asked("temporal_ordered", "  condition: b and a\n").0,
            ["b", "a"]
        );
    }

    #[test]
    fn a_condition_in_words_is_about_the_rules_of_the_correlation() {
        let of = |kind: &str, rules: &str, text: &str| {
            asked(kind, &format!("  rules: {rules}\n  condition: {text}\n")).1
        };
        assert_eq!(of("temporal", "[a, b]", "a and b"), "every");
        assert_eq!(of("temporal", "[a, b]", "b and a"), "every");
        assert_eq!(of("temporal", "[a, b, a]", "a and b"), "every");
        assert_eq!(of("temporal", "a", "a"), "every");
        assert_eq!(of("temporal", "[b, a]", "a or b"), "any");
        assert_eq!(of("temporal", "[a, b]", "a"), "unread");
        assert_eq!(of("temporal", "[a]", "a and b"), "unread");
        assert_eq!(of("temporal", "[a, b]", "a and c"), "unread");
        assert_eq!(of("temporal", "[a, {x: b}]", "a"), "unread");
        assert_eq!(of("temporal_ordered", "[a, b]", "a and b"), "every");
        assert_eq!(of("temporal_ordered", "[a, b]", "a or b"), "any");
        assert_eq!(of("temporal_ordered", "[a]", "a or a"), "every");
        assert_eq!(of("temporal_ordered", "[a, b]", "a and b and a"), "unread");
        assert_eq!(of("event_count", "[a, b]", "a and b"), "unread");
        // The rules are in the order of the text, each once.
        for (rules, text) in [("[a, b]", "b and a"), ("[a, b, a]", "b and a")] {
            let rest = format!("  rules: {rules}\n  condition: {text}\n");
            let of = asked("temporal_ordered", &rest);
            assert_eq!(of, (vec!["b".to_owned(), "a".to_owned()], "every"));
        }
        let (of, source) = correlated("temporal", "  rules: [a, b]\n  condition: a\n");
        let at = of.unread.unwrap();
        assert_eq!(&source[at.start..at.end], "condition: a");
        assert_eq!(of.rules.len(), 2);
    }

    #[test]
    fn a_condition_that_pysigma_does_not_read_names_no_rules() {
        // The last two nest deeper than anything here is read.
        let deep = format!("{}a{}", "(".repeat(300), ")".repeat(300));
        let some = format!("{}a{}", "(".repeat(60), ")".repeat(60));
        for text in [
            "a AND b",
            "a OR b",
            "a-b",
            "1a",
            "a b",
            "a and",
            "a.b",
            "a and é",
            "1 of a",
            "all of them",
            "all of a",
            "''",
            "5",
            "yes",
            "[a, b]",
            "'a: b'",
            "a | count() > 1",
            &deep,
            &some,
        ] {
            let rest = format!("  condition: {text}\n");
            assert_eq!(asked("temporal", &rest), (Vec::new(), "unread"), "{text}");
        }
        assert_eq!(asked("event_count", "  condition: a and b\n").0.len(), 0);
        let (of, source) = correlated("temporal", "  rules: []\n");
        let at = of.unread.unwrap();
        assert_eq!(&source[at.start..at.end], "rules: []");
        assert!(correlated("temporal", "  rules: [a]\n").0.unread.is_none());
        // Its last value counts, whatever the first was.
        let twice = "  rules: [a, b]\n  condition: a and\n  condition: a and b\n";
        assert_eq!(asked("temporal", twice).1, "every");
    }

    #[test]
    fn a_number_in_a_text_compares_as_pysigma_reads_it() {
        let of = |text: &str| {
            let rest =
                format!("  rules: [a]\n  condition:\n    gte: {text}\n    percentile: {text}\n");
            let (of, source) = correlated("value_percentile", &rest);
            assert!(of.unread.is_none());
            let of = of.condition.unwrap();
            let percentile = of.percentile.unwrap();
            for at in [of.compare[0].1.at, percentile.at] {
                assert_eq!(&source[at.start..at.end], text);
            }
            (of.compare[0].1.of.clone(), percentile.of)
        };
        let both = |n| (Scalar::Int(n), Scalar::Int(n));
        assert_eq!(of("'3'"), both(3));
        assert_eq!(of("\" +0_95 \""), both(95));
        assert_eq!(of("'-3'"), both(-3));
        assert_eq!(of("3"), both(3));
        let count = |text: &str, n: Scalar| {
            let text_of = text.trim_matches('\'').to_owned();
            assert_eq!(of(text), (n, Scalar::Text(text_of)), "{text}");
        };
        count("'3.0'", Scalar::Int(3));
        count("'3.5'", Scalar::Real(3.5));
        count("1e3", Scalar::Int(1000));
        count("'1e30'", Scalar::Real(1e30));
        assert_eq!(
            of("'309007199254740993'").0,
            Scalar::Int(309_007_199_254_740_992)
        );
        for text in [
            "'1__0'", "'_1'", "'1_'", "'1_.5'", "'0x10'", "'inf'", "'nan'", "'1e400'", "''", "'3m'",
        ] {
            count(text, Scalar::Text(text.trim_matches('\'').to_owned()));
        }
        assert_eq!(of("yes"), (Scalar::Bool(true), Scalar::Bool(true)));
    }

    #[test]
    fn a_filter_is_for_every_rule_or_the_ones_it_names() {
        let filter = |rules: &str| {
            let source = format!(
                "title: f\nlogsource:\n  product: windows\nfilter:\n  rules: {rules}\n  s:\n    x: 1\n  condition: not s\n"
            );
            let file = read(&source, Dialect::Standard).unwrap();
            let What::Filter(of) = &file.documents[0].what else {
                panic!("a filter");
            };
            of.rules.as_ref().map(Vec::len)
        };
        assert_eq!(filter("any"), None);
        assert_eq!(filter("[a, b]"), Some(2));
        assert_eq!(filter("a"), Some(1));
    }
}
