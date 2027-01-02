//! Functions that take a text apart: `shannonEntropy()`, `parseCsv()`, and the
//! date and time patterns with the name of a month.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::esql::value::stored;

use crate::form::{Argument, Constant, Op, Predicate, Term};
use crate::words::Truth;

use super::filter::RAW;
use super::kv_build::{Pairs, literal};
use super::names::Names;
use super::{Flow, Lowerer, wide};
use opentide_cql::reading::Call;

/// The most columns a `parseCsv()` names.
const COLUMNS: usize = 64;

/// The column the values of a line are in while `parseCsv()` sets its columns.
const PARTS: &str = "$parts";

impl Lowerer<'_> {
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
                    self.csv_asked(&text, i, &delimiter, trim, no_empty, at),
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

    /// What `parseCsv()` gives one column for a line: the part of the line, or
    /// LogScale's answer where no page says the parts.
    pub(super) fn csv_part(
        &self,
        text: &Term,
        column: i64,
        delimiter: &str,
        trim: bool,
        no_empty: bool,
        at: ByteSpan,
    ) -> Term {
        let parts = self.csv_parts(text, delimiter, trim, at);
        let index = self.at(Term::constant(Constant::Int(column)), at);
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
            self.csv_asked(text, column, delimiter, trim, no_empty, at),
        )];
        if no_empty {
            let empty = self.at(Term::text(""), at);
            let blank = Predicate::test(value.again(), Op::Eq(None), vec![empty], Truth::False);
            let missing = self.at(Term::constant(Constant::Missing), at);
            cases.push((self.at(blank, at), missing));
        }
        self.at(Term::choose(cases, Some(value)), at)
    }

    /// What `parseCsv()` gives a column for a line with a quote that no page
    /// explains, asked for the line and the column.
    fn csv_asked(
        &self,
        text: &Term,
        column: i64,
        delimiter: &str,
        trim: bool,
        no_empty: bool,
        at: ByteSpan,
    ) -> Term {
        let of = |name: &str, term: Term| Argument::Named(name.to_owned(), term);
        let args = vec![
            of("text", text.again()),
            of("column", self.at(Term::constant(Constant::Int(column)), at)),
            of("delimiter", self.at(Term::text(delimiter), at)),
            of("trim", self.at(Term::constant(Constant::Bool(trim)), at)),
            of(
                "excludeEmpty",
                self.at(Term::constant(Constant::Bool(no_empty)), at),
            ),
        ];
        self.asked_box("parseCsv() value", args, at)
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
                (stored(column), self.at(Term::call("coalesce", both), at))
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
}
