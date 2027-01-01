//! Functions that take a text apart: `shannonEntropy()`, `parseCsv()`, and the
//! date and time patterns with the name of a month.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{Constant, Op, Predicate, Term};
use crate::words::{Case, Dialect, Span, Truth};

use super::filter::RAW;
use super::filter::text_test;
use super::names::Names;
use super::{Flow, Lowerer, wide};
use opentide_cql::reading::Call;

/// The most columns a `parseCsv()` names.
const COLUMNS: usize = 64;

/// The column the values of a line are in while `parseCsv()` sets its columns.
const PARTS: &str = "$parts";

/// A key of `kvParse()` as a text writes it.
const KEY: &str = r#"(?:"[^"\\=]+"|'[^'\\=]+'|[^\s,="'\\()\[\]{}<>;|&]+)"#;

/// The characters of a value without quotes. The vendor's own queries have a
/// `|` in one.
const PLAIN: &str = r#"[^\s,="'\\()\[\]{}<>;&]"#;

/// How a text of `kvParse()` writes a pair.
struct Pairs {
    /// One part of a text: a pair, or a word.
    part: String,
    /// A text whose parts are all in the forms that leave no doubt: words and
    /// pairs, apart by spaces or commas.
    text: String,
    /// What must hold where a key starts.
    start: &'static str,
    /// What stands after a key, in a group for each way a value is written.
    value: String,
    groups: u32,
}

impl Pairs {
    /// `spaced` is whether `key = value` is a pair, or else a key with an
    /// empty value. With `no_empty` a pair with an empty value is none: the key
    /// is taken where it has a value, also behind or before that pair.
    fn new(spaced: bool, no_empty: bool) -> Self {
        // An `=` in a value is of the value. A mark at its end may be the
        // sentence's.
        let plain = format!("{PLAIN}+(?:={PLAIN}+)*(?<![.:!?])");
        let (start, sign, bare, empty) = if spaced {
            // What stands after ` = ` is a value.
            ("(?<! = )", "(?: = |=)", "", "")
        } else {
            ("", "=", "| =(?= [^\\s,=])", "| =(?= [^\\s,=])()")
        };
        let quoted = r#""[^"\\]*"|'[^'\\]*'"#;
        let part = format!(r#"(?:{KEY}(?:{sign}(?:{quoted}|{plain}){bare})|[^\s,="'\\]+)"#);
        let text = format!(r#"(?s)^[\s,]*(?:{part}(?:[\s,]+|$))*$"#);
        let (many, empty) = if no_empty { ("+", "") } else { ("*", empty) };
        let value =
            format!(r#"(?:{sign}(?:"([^"]{many})"|'([^']{many})'|({plain}))(?=[\s,]|$){empty})"#);
        let groups = if empty.is_empty() { 3 } else { 4 };
        Self {
            part,
            text,
            start,
            value,
            groups,
        }
    }
}

impl Lowerer<'_> {
    /// Whether a part of a text matches an expression.
    pub(super) fn found(&self, value: Term, pattern: &str, at: ByteSpan) -> Predicate {
        let test = text_test(
            value,
            Op::Regex(Case::Exact.into(), Dialect::Java, "", Span::Part),
            vec![self.at(Term::text(pattern), at)],
            Truth::False,
        );
        self.at(test, at)
    }

    /// `parseCsv()`: a column for each part of a line. Whether it is lowered.
    pub(super) fn parse_csv(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let columns: Option<Vec<String>> = call
            .get("columns")
            .and_then(|of| of.elements().iter().map(|a| a.literal()).collect());
        let delimiter = match call.get("delimiter") {
            Some(delimiter) => delimiter.literal(),
            None => Some(",".to_owned()),
        };
        let field = match call.get("field") {
            Some(field) => field.literal(),
            None => Some(RAW.to_owned()),
        };
        let (Some(columns), Some(delimiter), Some(field), Some(no_empty), Some(trim), true) = (
            columns,
            delimiter,
            field,
            call.flag("excludeEmpty", false),
            call.flag("trim", false),
            call.only(&["columns", "delimiter", "field", "excludeEmpty", "trim"]),
        ) else {
            return false;
        };
        let mut seen = std::collections::BTreeSet::new();
        if columns.is_empty()
            || columns.len() > COLUMNS
            || delimiter.chars().count() != 1
            || delimiter == "\""
            || !columns.iter().all(|c| seen.insert(c) && !c.contains('*'))
        {
            return false;
        }
        let read = self.read(&field, &flow.cols, at).0;
        let text = self.at(Term::call("cast", vec![read]).with("to", "string"), at);
        // It gives one event or none for each, and not which gives none.
        let there = self.at(Predicate::present(text.again()), at);
        let any = self.at(Predicate::literal(Truth::True), at);
        let passes = Predicate::open(&self.profile.unknown("csv_zero"), any, there);
        let passes = self.at(passes, at);
        self.node(flow, at, |plan| plan.filter(passes));
        let parts = self.csv_parts(&text, &delimiter, trim, at);
        self.node(flow, at, |plan| plan.map(vec![(PARTS.to_owned(), parts)]));
        let parts = self.at(Term::field(PARTS, None), at);
        let set = (0_i64..)
            .zip(&columns)
            .map(|(i, column)| {
                let index = self.at(Term::constant(Constant::Int(i)), at);
                let mut part = self.at(Term::call("get", vec![parts.again(), index]), at);
                if trim {
                    part = self.at(Term::call("trim", vec![part]), at);
                }
                // The page shows a quoted value with its quotes.
                let inside = Term::call("capture", vec![part.again()])
                    .with("pattern", r#"(?s)^"(.*)"$"#)
                    .with("dialect", "java")
                    .with("group", 1_u32)
                    .with("case", "exact");
                let inside = self.at(inside, at);
                let shown = Term::open(&self.profile.unknown("csv_quoted"), inside, part.again());
                let in_quotes = self.found(part.again(), "^\"", at);
                let value = Term::choose(vec![(in_quotes, self.at(shown, at))], Some(part));
                let value = self.at(value, at);
                let there = self.at(Predicate::present(text.again()), at);
                let taken = self.at(Predicate::present(parts.again()), at);
                let not_taken = self.at(Predicate::not(taken), at);
                let mut cases = vec![(
                    self.at(Predicate::all(vec![there, not_taken]), at),
                    self.at(Term::any(&self.profile.unknown("csv_quote")), at),
                )];
                if no_empty {
                    let empty = self.at(Term::text(""), at);
                    let blank =
                        Predicate::test(value.again(), Op::Eq(None), vec![empty], Truth::False);
                    let missing = self.at(Term::constant(Constant::Missing), at);
                    cases.push((self.at(blank, at), missing));
                }
                let value = self.at(Term::choose(cases, Some(value)), at);
                // A column that gets nothing keeps what it has.
                let old = self.read(column, &flow.cols, at).0;
                let value = Term::call("coalesce", vec![value, old]);
                (column.clone(), self.at(value, at))
            })
            .collect();
        self.node(flow, at, |plan| plan.map(set));
        self.node(flow, at, |plan| plan.without(vec![PARTS.to_owned()]));
        for column in &columns {
            flow.cols.set(column, false);
        }
        true
    }

    /// The values of a line of `parseCsv()`, missing where a quote in it is not
    /// one that the page explains.
    fn csv_parts(&self, text: &Term, delimiter: &str, trim: bool, at: ByteSpan) -> Term {
        // A quote stands for one where a value starts, with `trim` also after
        // spaces. A line like that is taken apart by its values, any other at
        // its delimiters.
        let mark = literal(delimiter);
        let space = if trim && !delimiter.contains(char::is_whitespace) {
            r"\s*"
        } else {
            ""
        };
        let quoted = format!(r#"{space}"[^"]*"{space}"#);
        let bare = if trim {
            format!(r#"[^{mark}"]*"#)
        } else {
            format!(r#"(?:[^{mark}"][^{mark}]*)?"#)
        };
        let piece = format!("(?:{quoted}|{bare})");
        let delimiter = self.at(Term::text(delimiter), at);
        let any_quote = self.found(text.again(), "\"", at);
        let no_quote = self.at(Predicate::not(any_quote), at);
        let whole = format!("^{piece}(?:{mark}{piece})*$");
        let well_formed = self.found(text.again(), &whole, at);
        let split = Term::call("split", vec![text.again(), delimiter.again()]);
        // With a delimiter before the first value too, no match is empty.
        let line = self.at(Term::call("concat", vec![delimiter, text.again()]), at);
        let taken = Term::call("capture", vec![line])
            .with("pattern", format!("{mark}({piece})(?={mark}|$)").as_str())
            .with("dialect", "java")
            .with("group", 1_u32)
            .with("case", "exact")
            .with("all", true);
        let cases = vec![
            (no_quote, self.at(split, at)),
            (well_formed, self.at(taken, at)),
        ];
        self.at(Term::choose(cases, None), at)
    }

    /// `kvParse()`, where the columns that the query reads later are known.
    /// Whether it is lowered.
    pub(super) fn kv_parse(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let field = match call.get("field") {
            Some(field) => field.literal(),
            None => Some(RAW.to_owned()),
        };
        // Two names of one parameter. A dot follows the prefix, and no page
        // says whether also one that ends with a dot.
        let prefix = match (call.get("as"), call.get("prefix")) {
            (None, None) => Some(String::new()),
            (Some(prefix), None) | (None, Some(prefix)) => prefix
                .literal()
                .filter(|p| !p.is_empty() && !p.ends_with('.'))
                .map(|p| p + "."),
            _ => None,
        };
        let first = match call.literal("onDuplicate").as_deref() {
            None if call.get("onDuplicate").is_none() => Some(false),
            Some("keepLast") => Some(false),
            Some("keepFirst") => Some(true),
            _ => None,
        };
        let spaced = match call.get("separatorPadding") {
            None => Some(true),
            Some(padding) => match padding.literal().as_deref() {
                Some("unknown") => Some(true),
                Some("no") => Some(false),
                _ => None,
            },
        };
        let (Some(field), Some(prefix), Some(first), Some(over), Some(empty), Some(spaced), true) = (
            field,
            prefix,
            first,
            call.flag("override", false),
            call.flag("excludeEmpty", false),
            spaced,
            call.only(&[
                "field",
                "as",
                "prefix",
                "onDuplicate",
                "override",
                "excludeEmpty",
                "separatorPadding",
            ]),
        ) else {
            return false;
        };
        let Some(columns) = self.file_columns(self.stage_key(at)) else {
            return false;
        };
        // Every event has its `@` and `#` fields, which keep their values.
        if over && columns.iter().any(|c| c.starts_with(['@', '#'])) {
            return false;
        }
        let keys: Vec<(String, String)> = columns
            .into_iter()
            .filter(|column| !column.starts_with(['@', '#']))
            .filter_map(|column| {
                let key = column.strip_prefix(prefix.as_str())?.to_owned();
                Some((column, key))
            })
            .collect();
        let odd = |key: &String| {
            key.is_empty() || key.contains(|c: char| c.is_whitespace() || "=,\"'[]\\".contains(c))
        };
        if keys.iter().any(|(_, key)| odd(key)) {
            return false;
        }

        let pairs = Pairs::new(spaced, empty);
        let read = self.read(&field, &flow.cols, at).0;
        let text = self.at(Term::call("cast", vec![read]).with("to", "string"), at);
        // It gives one event or none for each, and not which gives none.
        let there = self.at(Predicate::present(text.again()), at);
        let any = self.at(Predicate::literal(Truth::True), at);
        let passes = Predicate::open(&self.profile.unknown("kv_zero"), any, there);
        let passes = self.at(passes, at);
        self.node(flow, at, |plan| plan.filter(passes));
        let set = keys
            .iter()
            .map(|(column, key)| {
                let value = self.kv_value(&text, key, first, empty, &pairs, at);
                // A field of the event keeps its value unless told.
                let old = self.read(column, &flow.cols, at).0;
                let both = if over {
                    vec![value, old]
                } else {
                    vec![old, value]
                };
                (column.clone(), self.at(Term::call("coalesce", both), at))
            })
            .collect::<Vec<_>>();
        if set.is_empty() {
            self.s
                .leave_out(at, "no later stage reads a field that it writes");
        } else {
            self.node(flow, at, |plan| plan.map(set));
        }
        for (column, _) in &keys {
            flow.cols.set(column, false);
        }
        wide::open(&mut flow.cols.open, self.stage_key(at), Names::new());
        true
    }

    /// What `kvParse()` gives for one key of a text, open where the text is
    /// not of the forms that leave no doubt.
    fn kv_value(
        &self,
        text: &Term,
        key: &str,
        first: bool,
        no_empty: bool,
        pairs: &Pairs,
        at: ByteSpan,
    ) -> Term {
        // What stands before the key: as few parts as can be for the first of
        // it, and as many for the last. A key is taken where a part starts, so
        // never inside a value in quotes.
        let skip = if first { "*?" } else { "*" };
        let key = literal(key);
        let Pairs {
            part, start, value, ..
        } = pairs;
        let pattern =
            format!(r#"(?s)^[\s,]*(?:{part}[\s,]+){skip}{start}(?:{key}|"{key}"|'{key}'){value}"#);
        let groups = (1..=pairs.groups)
            .map(|group| {
                let taken = Term::call("capture", vec![text.again()])
                    .with("pattern", pattern.as_str())
                    .with("dialect", "java")
                    .with("group", group)
                    .with("case", "exact");
                self.at(taken, at)
            })
            .collect();
        let mut parsed = Term::call("coalesce", groups);
        if no_empty {
            parsed = parsed.with("empty", true);
        }
        let plain = self.found(text.again(), &pairs.text, at);
        let other = self.at(Predicate::present(text.again()), at);
        let unsaid = self.at(Term::any(&self.profile.unknown("kv_form")), at);
        let cases = vec![(plain, self.at(parsed, at)), (other, unsaid)];
        self.at(Term::choose(cases, None), at)
    }
}

/// A text as an expression that matches it and nothing else, also in a class.
/// `<` and `>` have no meaning of their own where a text stands here, and a
/// module reads no `\` before them.
fn literal(of: &str) -> String {
    let mut out = String::with_capacity(of.len());
    for c in of.chars() {
        if c.is_ascii_punctuation() && c != '<' && c != '>' {
            out.push('\\');
        }
        out.push(c);
    }
    out
}
