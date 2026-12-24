//! A check reaches every place a query can hold the same fault: each code is
//! reported for a plain query, then looked for again with that query nested
//! (subquery, parentheses, let or function body, join side), with comments
//! and CRLF at every break, and in the letter cases the language accepts.
//!
//! The languages are `LanguageId::QUERY_LANGUAGES` and the codes are
//! `codes::ALL`: a new language, or a new code of a covered language, fails
//! here until it has rows or a stated reason.
//!
//! A finding that the form's own text draws does not count, nor does one
//! beside a syntax error that the plain query does not have.
//!
//! A form that loses a finding is a fault unless it is in the language's
//! `exceptions`. An exception whose finding comes back fails too.

use opentide_analysis::{
    Diagnostic, LanguageId, QueryPosition, QueryRequest, analyze_query_at, codes,
};

mod cql;
mod datadog;
mod eql;
mod esql;
mod exabeam;
mod falco;
mod kql;
mod kuery;
mod lucene;
mod s1ql;
mod sigma;
mod spl;
mod yara;
mod yaral;

/// One check: the plain query that draws `code` is `source | tail`, or
/// `source` alone when `tail` is empty.
pub struct Row {
    code: &'static str,
    platform: Option<&'static str>,
    rule: bool,
    source: String,
    tail: String,
}

/// A row checked as a search with no platform.
pub fn row(code: &'static str, source: &str, tail: &str) -> Row {
    Row {
        code,
        platform: None,
        rule: false,
        source: source.to_owned(),
        tail: tail.to_owned(),
    }
}

impl Row {
    /// The platform whose dialect reads the query.
    pub const fn on(mut self, platform: &'static str) -> Self {
        self.platform = Some(platform);
        self
    }

    /// Checked as a rule's query.
    pub const fn as_rule(mut self) -> Self {
        self.rule = true;
        self
    }

    fn plain(&self) -> String {
        joined(&self.source, &self.tail)
    }
}

/// The query `source | tail`; a tail alone starts with its pipe.
pub fn joined(source: &str, tail: &str) -> String {
    match (source, tail) {
        (s, "") => s.to_owned(),
        ("", t) => format!("| {t}"),
        (s, t) => format!("{s} | {t}"),
    }
}

/// A way to write the same query: `None` when it cannot hold this one.
pub struct Form {
    name: &'static str,
    write: fn(&str, &str) -> Option<String>,
}

/// A language's rows, the forms that rewrite them and what is excused.
pub struct Language {
    id: LanguageId,
    /// Prefixes of the other codes that its checks report (`ecs_`).
    also: &'static [&'static str],
    rows: Vec<Row>,
    forms: Vec<Form>,
    /// A query with no fault, as `(source, tail)`: no form of it may draw a
    /// parse error, which holds the forms to the language's syntax.
    clean: (&'static str, &'static str),
    /// Codes with no row, and why.
    unrowed: &'static [(&'static str, &'static str)],
    /// `(code, form, why)`: the form does not draw the code. `why` starts
    /// with `fault #<issue>:` (to fix) or `not there:` (the language's own reason).
    exceptions: &'static [(&'static str, &'static str, &'static str)],
}

/// Each space outside a string literal replaced by `with`.
pub fn at_spaces(text: &str, with: &str) -> String {
    let mut out = String::new();
    let mut quote = None;
    let mut escaped = false;
    for c in text.chars() {
        match quote {
            Some(q) => {
                if !escaped && c == q {
                    quote = None;
                }
                escaped = !escaped && c == '\\';
                out.push(c);
            }
            None if c == '"' || c == '\'' => {
                quote = Some(c);
                out.push(c);
            }
            None if c == ' ' => out.push_str(with),
            None => out.push(c),
        }
    }
    out
}

/// Each word outside a string literal, through `change`, which also gets the
/// text before the word and the text after it.
pub fn words(text: &str, change: impl Fn(&str, &str, &str) -> String) -> String {
    let mut out = String::new();
    let mut quote = None;
    let mut start = None;
    for (at, c) in text.char_indices().chain([(text.len(), '\n')]) {
        let word = quote.is_none() && (c.is_alphanumeric() || c == '_');
        if word {
            start.get_or_insert(at);
            continue;
        }
        if let Some(from) = start.take() {
            let part = |range: std::ops::Range<usize>| text.get(range).unwrap_or_default();
            out.push_str(&change(part(0..from), part(from..at), part(at..text.len())));
        }
        match quote {
            Some(q) if c == q => quote = None,
            None if c == '"' || c == '\'' => quote = Some(c),
            _ => {}
        }
        if at < text.len() {
            out.push(c);
        }
    }
    out
}

fn diagnostics(id: LanguageId, row: &Row, text: &str) -> Vec<Diagnostic> {
    let request = QueryRequest::new(id, text).with_platform(row.platform);
    let position = if row.rule {
        QueryPosition::Rule
    } else {
        QueryPosition::Search
    };
    analyze_query_at(&request, position)
}

fn broken(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.code.ends_with("_parse_error"))
}

fn count(diagnostics: &[Diagnostic], code: &str) -> usize {
    diagnostics.iter().filter(|d| d.code == code).count()
}

/// Every code of the language has a row or a reason.
fn code_problems(language: &Language, problems: &mut Vec<String>) {
    let id = language.id;
    let prefix = format!("{id}_");
    let of_language: Vec<&str> = codes::ALL
        .iter()
        .copied()
        .filter(|code| {
            code.starts_with(&prefix) || language.also.iter().any(|also| code.starts_with(also))
        })
        .collect();
    assert!(
        !of_language.is_empty(),
        "{id}: no code starts with {prefix}"
    );
    for code in &of_language {
        let rowed = language.rows.iter().any(|r| r.code == *code);
        let excused = language.unrowed.iter().any(|(c, _)| c == code);
        if rowed == excused {
            problems.push(format!("{code}: needs a row or a reason, and not both"));
        }
    }

    for (code, _) in language.unrowed {
        if !of_language.contains(code) {
            problems.push(format!("{code}: excused, and no code of the language"));
        }
    }
}

fn check(language: &Language) {
    let id = language.id;
    let mut problems = Vec::new();

    code_problems(language, &mut problems);

    let (source, tail) = language.clean;
    let clean = row("", source, tail);
    for form in &language.forms {
        let Some(text) = (form.write)(source, tail) else {
            problems.push(format!("form `{}` cannot write the clean query", form.name));
            continue;
        };
        for d in diagnostics(id, &clean, &text) {
            if d.code.ends_with("_parse_error") {
                problems.push(format!(
                    "clean query, form `{}`: {} {} in {text:?}",
                    form.name, d.code, d.message
                ));
            }
        }
    }

    let mut used = vec![false; language.exceptions.len()];
    let mut written = vec![0_usize; language.forms.len()];
    for r in &language.rows {
        let plain = r.plain();
        let plain_got = diagnostics(id, r, &plain);
        if count(&plain_got, r.code) == 0 {
            let got: Vec<&str> = plain_got.iter().map(|d| d.code.as_str()).collect();
            problems.push(format!("{}: not reported for {plain:?}: {got:?}", r.code));
            continue;
        }
        for (at, form) in language.forms.iter().enumerate() {
            let Some(text) = (form.write)(&r.source, &r.tail) else {
                continue;
            };
            if text == plain {
                continue;
            }
            written[at] += 1;
            let got = diagnostics(id, r, &text);
            let exception = language
                .exceptions
                .iter()
                .position(|(c, f, _)| *c == r.code && *f == form.name);
            // What the form's own text draws, seen around the clean query.
            let in_clean = |text: &str| count(&diagnostics(id, r, text), r.code);
            let around = (form.write)(source, tail)
                .map_or(0, |t| in_clean(&t).saturating_sub(in_clean(&clean.plain())));
            // If the plain query parses, so must its form.
            let reported = count(&got, r.code) > around && (!broken(&got) || broken(&plain_got));
            match (reported, exception) {
                (true, None) => {}
                (false, Some(e)) => used[e] = true,
                (true, Some(e)) => {
                    used[e] = true;
                    problems.push(format!(
                        "{}, form `{}`: reported now, remove the exception",
                        r.code, form.name
                    ));
                }
                (false, None) => {
                    let got: Vec<&str> = got.iter().map(|d| d.code.as_str()).collect();
                    problems.push(format!(
                        "MISSED {}, form `{}`: {text:?} (plain {plain:?}) draws {got:?}",
                        r.code, form.name
                    ));
                }
            }
        }
    }
    for (form, count) in language.forms.iter().zip(written) {
        if count == 0 {
            problems.push(format!("form `{}` wrote no row", form.name));
        }
    }
    for ((code, form, why), used) in language.exceptions.iter().zip(used) {
        let named = why.starts_with("not there: ")
            || why.strip_prefix("fault #").is_some_and(|why| {
                why.split_once(": ")
                    .is_some_and(|(issue, _)| issue.parse::<u32>().is_ok())
            });
        if !named {
            problems.push(format!(
                "exception ({code}, {form}) names no issue or reason: {why}"
            ));
        }
        if !used {
            problems.push(format!(
                "exception ({code}, {form}) matches no row and form"
            ));
        }
    }
    assert!(problems.is_empty(), "{id}:\n{}", problems.join("\n"));
}

#[test]
fn every_query_language_has_rows() {
    let covered = [
        cql::language().id,
        datadog::language().id,
        eql::language().id,
        esql::language().id,
        exabeam::language().id,
        falco::language().id,
        kql::language().id,
        kuery::language().id,
        lucene::language().id,
        s1ql::language().id,
        sigma::language().id,
        spl::language().id,
        yara::language().id,
        yaral::language().id,
    ];
    for language in LanguageId::QUERY_LANGUAGES {
        assert!(covered.contains(language), "{language}: add rows here");
    }
}

#[test]
fn kql_checks_reach_every_form() {
    check(&kql::language());
}

#[test]
fn spl_checks_reach_every_form() {
    check(&spl::language());
}

#[test]
fn esql_checks_reach_every_form() {
    check(&esql::language());
}

#[test]
fn eql_checks_reach_every_form() {
    check(&eql::language());
}

#[test]
fn kuery_checks_reach_every_form() {
    check(&kuery::language());
}

#[test]
fn lucene_checks_reach_every_form() {
    check(&lucene::language());
}

#[test]
fn s1ql_checks_reach_every_form() {
    check(&s1ql::language());
}

#[test]
fn cql_checks_reach_every_form() {
    check(&cql::language());
}

#[test]
fn yaral_checks_reach_every_form() {
    check(&yaral::language());
}

#[test]
fn datadog_checks_reach_every_form() {
    check(&datadog::language());
}

#[test]
fn exabeam_checks_reach_every_form() {
    check(&exabeam::language());
}

#[test]
fn falco_checks_reach_every_form() {
    check(&falco::language());
}

#[test]
fn yara_checks_reach_every_form() {
    check(&yara::language());
}

#[test]
fn sigma_checks_reach_every_form() {
    check(&sigma::language());
}
