//! Calls: the profile's rows for functions, the ones made here, and the
//! aggregates of `outcome`.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_yaral::SyntaxKind as K;
use opentide_yaral::ast::{self, Expr};

use super::expr::{regex_literal, unparen};
use super::fields::Source;
use super::kinds::{Typed, put_case};
use super::{Ctx, Lowering, NEST, decode, span};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Duration, From, Json, Limit, Order,
    Predicate, Term, Value, Why,
};
use crate::profile::{Given, Lowers, asks};
use crate::words::{Dir, Method, OfOne, Over, Place, Truth};

/// The functions that make one value of many rows.
pub(super) const AGGREGATES: &[&str] = &[
    "array",
    "array_distinct",
    "avg",
    "count",
    "count_distinct",
    "earliest",
    "latest",
    "max",
    "min",
    "stddev",
    "sum",
    "window.avg",
    "window.first",
    "window.last",
    "window.median",
    "window.range",
    "window.stddev",
    "window.variance",
];

/// Whether the first argument of a function is a whole list.
fn takes_list(name: &str) -> bool {
    name.starts_with("arrays.")
}

/// The name of a call, as the catalogue writes it.
pub(super) fn call_name(call: &ast::FunctionCall) -> String {
    let Some(name) = call.function_name() else {
        return String::new();
    };
    let mut out = name
        .ident_token()
        .map(|t| t.text().to_ascii_lowercase())
        .unwrap_or_default();
    if let Some(field) = name.field_name_token() {
        out.push('.');
        out.push_str(&field.text().to_ascii_lowercase());
    }
    out
}

/// The arguments of a call, with the names of the named ones.
pub(super) fn arguments(call: &ast::FunctionCall) -> Vec<(Option<String>, Expr)> {
    let Some(all) = call.arguments() else {
        return Vec::new();
    };
    all.arguments()
        .filter_map(|a| match a {
            ast::Argument::Expr(e) => Some((None, e)),
            ast::Argument::NamedArgument(n) => {
                let name = n.name().map(|x| x.syntax().text().to_string());
                n.value().map(|v| (name, v))
            }
        })
        .collect()
}

/// The text of a string literal.
pub(super) fn string_of(expr: &Expr) -> Option<String> {
    let Expr::Literal(literal) = unparen(expr.clone()) else {
        return None;
    };
    let t = literal
        .string_token()
        .or_else(|| literal.raw_string_token())?;
    decode(t.kind(), t.text())
}

/// A pattern, written as a string or between slashes.
fn pattern_of(expr: &Expr) -> Option<String> {
    regex_literal(expr).or_else(|| string_of(expr))
}

/// How many capture groups a RE2 pattern has.
fn groups(pattern: &str) -> usize {
    let mut chars = pattern.chars().peekable();
    let (mut count, mut class) = (0, false);
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '[' => class = true,
            ']' => class = false,
            '(' if !class => {
                // `(?:`, `(?i)` capture nothing; `(?P<name>` and `(?<name>` do.
                let rest: String = chars.clone().take(3).collect();
                if !rest.starts_with('?') || rest == "?P<" || rest.starts_with("?<") {
                    count += 1;
                }
            }
            _ => {}
        }
    }
    count
}

/// Whether GoogleSQL and `strftime` read each element of a format alike.
fn plain_format(format: &str) -> bool {
    let mut chars = format.chars();
    while let Some(c) = chars.next() {
        if c == '%'
            && !chars
                .next()
                .is_some_and(|c| "aAbBdeFHIjmMpRSTuUwWyY%".contains(c))
        {
            return false;
        }
    }
    true
}

/// A YARA-L replacement as the core's: `\1` is `${1}`, and `$` is itself.
fn replacement(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '$' => out.push_str("$$"),
            '\\' => match chars.next() {
                Some(d) if d.is_ascii_digit() => {
                    out.push_str("${");
                    out.push(d);
                    out.push('}');
                }
                Some(other) => out.push(other),
                None => out.push('\\'),
            },
            c => out.push(c),
        }
    }
    out
}

impl Lowering<'_, '_> {
    /// The number of different events or values a `#` variable stands for.
    pub(super) fn count_of(&mut self, name: &str, at: ByteSpan, ctx: Ctx) -> Term {
        let place = self.session.place(at);
        if !matches!(ctx, Ctx::Grouped) {
            let of = Boxed::new(
                "yaral.count",
                Why::Unsupported,
                vec![Argument::Of(Term::text(name).at(place, self.session.via()))],
            );
            return Term::boxed(of).at(place, self.session.via());
        }
        let column = format!("$count.{name}");
        if !self.counts.iter().any(|(n, _)| n == name) {
            let input = self.input_counted(name);
            let of = if let Some(input) = input {
                self.there(input).at(place, self.session.via())
            } else if let Some(found) = self.placeholders.get(name) {
                let input = found.inputs.first().copied().unwrap_or(0);
                let value = format!("$ph.{name}");
                self.named(input, &value, Ctx::Above)
                    .at(place, self.session.via())
            } else {
                Term::constant(Constant::Missing).at(place, self.session.via())
            };
            // A row that is there has a marker and no id: such rows are only
            // ever counted as none or some.
            let of = if input.is_some_and(|i| self.has_no_id(i)) {
                Agg::Count(of)
            } else {
                Agg::Distinct(of)
            };
            let mut made = Aggregate::new(&column, of).at(place, self.session.via());
            let sharing = match (input, self.placeholders.get(name)) {
                (None, Some(found)) => found.inputs.iter().copied().collect(),
                _ => BTreeSet::new(),
            };
            if let Some(there) = self.all_there(&sharing, place) {
                made = made.only(Predicate::open(
                    &self.profile.unknown("absent_shared"),
                    there,
                    Predicate::literal(Truth::True).at(place, &[]),
                ));
            }
            self.counts.push((name.to_owned(), made));
        }
        Term::field(&column, None).at(place, self.session.via())
    }

    /// A call as a value.
    pub(super) fn call_value(
        &mut self,
        expr: &Expr,
        call: &ast::FunctionCall,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let name = call_name(call);
        let at = span(expr.syntax());
        if AGGREGATES.contains(&name.as_str()) {
            return self.aggregate(expr, &name, call, depth);
        }
        let Some(row) = self.profile.row("function", &name) else {
            return self.boxed_call(expr, &name, call, Why::Unresolved, ctx, depth);
        };
        match &row.lowers {
            Lowers::Box(signature) => {
                let args = self.box_arguments(call, ctx, depth);
                let of = signature.of(&name, args);
                Term::boxed(of).at(self.session.place(at), self.session.via())
            }
            Lowers::Test(_) => match self.test_row(expr, &name, call, ctx, depth) {
                Some(test) => Term::bool(test).at(self.session.place(at), self.session.via()),
                None => self.boxed_call(expr, &name, call, Why::Unsupported, ctx, depth),
            },
            Lowers::Term(template) => {
                let given = self.givens(call, &name, &asks(template).tests, ctx, depth);
                match row.fill(&given) {
                    Some(filled) => {
                        Term::from_json(filled).at(self.session.place(at), self.session.via())
                    }
                    None => self.boxed_call(expr, &name, call, Why::Unsupported, ctx, depth),
                }
            }
            Lowers::Code(_) => match self.coded(expr, &name, call, ctx, depth) {
                Some(term) => term.at(self.session.place(at), self.session.via()),
                None => self.boxed_call(expr, &name, call, Why::Unsupported, ctx, depth),
            },
            Lowers::Nothing(_) => self.boxed_call(expr, &name, call, Why::Unsupported, ctx, depth),
        }
    }

    /// A call as a test.
    pub(super) fn call_truth_of(
        &mut self,
        expr: &Expr,
        call: &ast::FunctionCall,
        ctx: Ctx,
        depth: u32,
    ) -> Predicate {
        let name = call_name(call);
        let at = span(expr.syntax());
        if let Some(test) = self.test_row(expr, &name, call, ctx, depth) {
            return test;
        }
        let value = self.call_value(expr, call, ctx, depth);
        Predicate::truth(value).at(self.session.place(at), self.session.via())
    }

    /// The test a row writes for a call, where it writes one.
    fn test_row(
        &mut self,
        expr: &Expr,
        name: &str,
        call: &ast::FunctionCall,
        ctx: Ctx,
        depth: u32,
    ) -> Option<Predicate> {
        let row = self.profile.row("function", name)?;
        let Lowers::Test(template) = &row.lowers else {
            return None;
        };
        let at = span(expr.syntax());
        let nocase = call.nocase_token().is_some();
        let args = arguments(call);
        if name == "re.regex"
            && let [(_, of), (_, pattern)] = args.as_slice()
            && let Some(pattern) = pattern_of(pattern)
        {
            let of = self.value(of, ctx, depth + 1);
            let made = self.pattern(of, &pattern, nocase, at);
            return Some(made.at(self.session.place(at), self.session.via()));
        }
        let given = self.givens(call, name, &asks(template).tests, ctx, depth);
        let mut filled = row.fill(&given)?;
        let with = args.get(1).and_then(|(_, a)| string_of(a));
        if let Some(case) = self.case_of(nocase, with.as_deref()) {
            filled = put_case(filled, &case.json());
        }
        let made = Predicate::from_json(filled);
        Some(made.at(self.session.place(at), self.session.via()))
    }

    /// The arguments as terms, with the tests a row asks for.
    fn givens(
        &mut self,
        call: &ast::FunctionCall,
        name: &str,
        tests: &[usize],
        ctx: Ctx,
        depth: u32,
    ) -> Vec<Given> {
        arguments(call)
            .iter()
            .take(32)
            .enumerate()
            .map(|(n, (_, arg))| {
                // Both sides of `arrays.concat` are lists; of the others
                // only the first.
                let lists = takes_list(name) && (n == 0 || name == "arrays.concat");
                let term = if lists {
                    self.listed(arg, ctx, depth)
                } else {
                    self.value(arg, ctx, depth + 1)
                };
                let test = tests.contains(&n).then(|| self.truth(arg, ctx, depth + 1));
                Given { term, test }
            })
            .collect()
    }

    /// A list argument: a repeated field as one value.
    fn listed(&mut self, arg: &Expr, ctx: Ctx, depth: u32) -> Term {
        let arg = unparen(arg.clone());
        if matches!(arg, Expr::UdmField(_) | Expr::BareField(_)) {
            self.field(&arg, ctx, true)
        } else {
            self.value(&arg, ctx, depth + 1)
        }
    }

    fn box_arguments(&mut self, call: &ast::FunctionCall, ctx: Ctx, depth: u32) -> Vec<Argument> {
        arguments(call)
            .iter()
            .take(32)
            .map(|(name, arg)| {
                // These arguments of a metric are words of the language, not
                // values of an event.
                let term = if matches!(
                    name.as_deref(),
                    Some("period" | "window" | "metric" | "agg" | "filter")
                ) {
                    let at = span(arg.syntax());
                    let text = arg.syntax().text().to_string();
                    Term::text(text.trim()).at(self.session.place(at), &[])
                } else {
                    self.value(arg, ctx, depth.max(NEST - 2) + 1)
                };
                match name {
                    Some(name) => Argument::Named(name.clone(), term),
                    None => Argument::Of(term),
                }
            })
            .collect()
    }

    pub(super) fn boxed_call(
        &mut self,
        expr: &Expr,
        name: &str,
        call: &ast::FunctionCall,
        why: Why,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = span(expr.syntax());
        let args = self.box_arguments(call, ctx, depth);
        let of = Boxed::new(name, why, args);
        Term::boxed(of).at(self.session.place(at), self.session.via())
    }

    /// The functions that are not one expression with holes.
    #[expect(clippy::too_many_lines, reason = "one arm for each function")]
    fn coded(
        &mut self,
        expr: &Expr,
        name: &str,
        call: &ast::FunctionCall,
        ctx: Ctx,
        depth: u32,
    ) -> Option<Term> {
        let args = arguments(call);
        let at = span(expr.syntax());
        let place = self.session.place(at);
        let values = |this: &mut Self| -> Vec<Term> {
            args.iter()
                .take(32)
                .map(|(_, a)| this.value(a, ctx, depth + 1))
                .collect()
        };
        let text = |t: &str| Term::text(t).at(place, &[]);
        let int = |n: i64| Term::constant(Constant::Int(n)).at(place, &[]);
        let call_of = |name: &str, args: Vec<Term>| Term::call(name, args).at(place, &[]);
        let ne_empty = |t: Term| {
            Predicate::test(t, crate::form::Op::Eq(None), vec![text("")], Truth::False)
                .negated()
                .at(place, &[])
        };
        Some(match name {
            "re.capture" | "re.capture_all" => {
                let [(_, of), (_, pattern)] = args.as_slice() else {
                    return None;
                };
                let pattern = pattern_of(pattern)?;
                let count = groups(&pattern);
                if count > 1 {
                    return None;
                }
                let of = self.value(of, ctx, depth + 1);
                let (pattern, case) = self.case_of_pattern(&pattern, call.nocase_token().is_some());
                let found = call_of("capture", vec![of])
                    .with("pattern", pattern)
                    .with("dialect", "re2")
                    .with("case", case)
                    .with("group", u32::try_from(count).unwrap_or(0))
                    .with("no_match", "empty");
                if name == "re.capture_all" {
                    found.with("all", true)
                } else {
                    found
                }
            }
            "re.replace" => {
                let [(_, of), (_, pattern), (_, with)] = args.as_slice() else {
                    return None;
                };
                let pattern = pattern_of(pattern)?;
                let with = replacement(&string_of(with)?);
                let of = self.value(of, ctx, depth + 1);
                let (pattern, case) = self.case_of_pattern(&pattern, call.nocase_token().is_some());
                call_of("replace", vec![of, text(pattern), text(&with)])
                    .with("dialect", "re2")
                    .with("case", case)
            }
            "arrays.length" => {
                let [(_, of)] = args.as_slice() else {
                    return None;
                };
                // The page: the elements of all the levels of the path.
                let levels = self
                    .locate(&unparen(of.clone()))
                    .filter(|(_, path)| path.list)
                    .and_then(|(input, path)| self.levels(input, &path, place, ctx))
                    .map(|made| made.levels);
                let Some(mut levels) = levels else {
                    let of = self.listed(of, ctx, depth);
                    return Some(call_of("coalesce", vec![call_of("size", vec![of]), int(0)]));
                };
                let mut count = call_of("size", vec![levels.pop()?.0]);
                while let Some((list, element)) = levels.pop() {
                    count = call_of("list_map", vec![list])
                        .with("as", element.as_str())
                        .with("do", count);
                    count = call_of("list_sum", vec![count]);
                }
                count
            }
            "strings.trim" | "strings.ltrim" | "strings.rtrim" => {
                let [(_, of), (_, cut)] = args.as_slice() else {
                    return None;
                };
                let cut = string_of(cut)?;
                let of = self.value(of, ctx, depth + 1);
                let side = match name {
                    "strings.trim" => "both",
                    "strings.ltrim" => "start",
                    _ => "end",
                };
                let without = |chars: &str| {
                    if chars.is_empty() {
                        return of.again();
                    }
                    call_of("trim", vec![of.again()])
                        .with("chars", chars)
                        .with("side", side)
                };
                let spaces = " \t\r\n";
                if spaces.chars().all(|c| cut.contains(c)) {
                    without(&cut)
                } else {
                    Term::open(
                        &self.profile.unknown("trimmed_space"),
                        without(&cut),
                        without(&format!("{cut}{spaces}")),
                    )
                }
            }
            "strings.concat" => {
                let parts = args
                    .iter()
                    .take(32)
                    .map(|(_, a)| {
                        let number = self.typed(a) == Typed::Plain;
                        let value = self.value(a, ctx, depth + 1);
                        if number {
                            call_of("cast", vec![value]).with("to", "string")
                        } else {
                            value
                        }
                    })
                    .collect();
                call_of("concat", parts)
            }
            "strings.coalesce" => {
                let mut cases = Vec::new();
                for value in values(self) {
                    cases.push((ne_empty(value.again()), value));
                }
                Term::choose(cases, Some(text("")))
            }
            "strings.split" => {
                let (of, delimiter) = match args.as_slice() {
                    [(_, of)] => (of, ",".to_owned()),
                    [(_, of), (_, d)] => (of, string_of(d)?),
                    _ => return None,
                };
                let of = self.value(of, ctx, depth + 1);
                if delimiter.is_empty() {
                    call_of("capture", vec![of])
                        .with("pattern", "(?s).")
                        .with("dialect", "re2")
                        .with("case", "exact")
                        .with("group", 0u32)
                        .with("all", true)
                        .with("no_match", "empty")
                } else {
                    call_of("split", vec![of, text(&delimiter)])
                }
            }
            "cast.as_string" => {
                let mut all = values(self).into_iter();
                let of = all.next()?;
                let default = all.next().unwrap_or_else(|| text(""));
                call_of(
                    "coalesce",
                    vec![call_of("cast", vec![of]).with("to", "string"), default],
                )
            }
            "arrays.join_string" => {
                let (of, delimiter) = match args.as_slice() {
                    [(_, of)] => (of, None),
                    [(_, of), (_, d)] => (of, Some(d)),
                    _ => return None,
                };
                let of = self.listed(of, ctx, depth);
                let delimiter = match delimiter {
                    Some(d) => self.value(d, ctx, depth + 1),
                    None => text(""),
                };
                call_of("join", vec![of, delimiter])
            }
            "arrays.min" => {
                let (of, ignore) = match args.as_slice() {
                    [(_, of)] => (of, false),
                    [(_, of), (_, flag)] => {
                        let Expr::Literal(l) = unparen(flag.clone()) else {
                            return None;
                        };
                        (of, l.true_token().is_some())
                    }
                    _ => return None,
                };
                let mut of = self.listed(of, ctx, depth);
                if ignore {
                    let element = Term::element("$x").at(place, &[]);
                    let keep = Predicate::test(
                        element,
                        crate::form::Op::Eq(None),
                        vec![int(0)],
                        Truth::False,
                    )
                    .negated()
                    .at(place, &[]);
                    of = call_of("list_filter", vec![of])
                        .with("as", "$x")
                        .with("where", keep);
                }
                let first = call_of("get", vec![call_of("list_sort", vec![of]), int(0)]);
                call_of("coalesce", vec![first, int(0)])
            }
            "math.round" => {
                let mut all = values(self).into_iter();
                let of = all.next()?;
                let digits = all.next();
                let mut made = call_of("round", vec![of.again()]).with(
                    "half",
                    Choice::open(&self.profile.unknown("round_half"), Half::Away, Half::Even),
                );
                if let Some(digits) = digits {
                    let (value, _) = digits.as_constant()?;
                    let opentide_mir::Kind::Int(places @ 0..=15) = value.kind else {
                        return None;
                    };
                    made = made.with("digits", crate::form::copy(value));
                    // The page's example gives 1.25 for two digits of 1.2567.
                    let tens = (0..places).fold(1.0, |tens, _| tens * 10.0);
                    let tens = || Term::constant(Constant::Real(tens)).at(place, &[]);
                    let whole = call_of("multiply", vec![of, tens()]);
                    let whole = call_of("cast", vec![whole])
                        .with("to", "int")
                        .with("fraction", "cut");
                    let cut = call_of("divide", vec![whole, tens()]).with("result", "real");
                    made =
                        Term::open(&self.profile.unknown("round_digits"), made, cut).at(place, &[]);
                }
                call_of("coalesce", vec![made, int(0)])
            }
            "timestamp.get_date"
            | "timestamp.get_day_of_week"
            | "timestamp.get_hour"
            | "timestamp.get_minute"
            | "timestamp.get_week"
            | "timestamp.get_timestamp" => return self.of_time(name, &args, ctx, depth, place),
            "timestamp.as_unix_seconds" => {
                let (of, zone) = match args.as_slice() {
                    [(_, of)] => (of, "UTC".to_owned()),
                    [(_, of), (_, z)] => (of, string_of(z)?),
                    _ => return None,
                };
                let of = self.value(of, ctx, depth + 1);
                let time = call_of("parse_time", vec![of])
                    .with("format", "%Y-%m-%d %H:%M:%S")
                    .with("zone", zone.as_str());
                let seconds = call_of("cast", vec![time])
                    .with("to", "int")
                    .with("unit", "1s");
                let bad = Term::any(&self.profile.unknown("bad_time")).at(place, &[]);
                call_of("coalesce", vec![seconds, bad])
            }
            _ => return None,
        })
    }

    /// The part, or the text, of a time given in seconds.
    fn of_time(
        &mut self,
        name: &str,
        args: &[(Option<String>, Expr)],
        ctx: Ctx,
        depth: u32,
        place: ByteSpan,
    ) -> Option<Term> {
        let call_of = |name: &str, args: Vec<Term>| Term::call(name, args).at(place, &[]);
        let int = |n: i64| Term::constant(Constant::Int(n)).at(place, &[]);
        let (of, rest) = args.split_first()?;
        let mut rest = rest.iter().map(|(_, a)| string_of(a));
        let format = if name == "timestamp.get_timestamp" {
            match rest.next() {
                Some(format) => Some(format?),
                None => Some("%F %T".to_owned()),
            }
        } else {
            None
        };
        let zone = match rest.next() {
            Some(zone) => zone?,
            None => "UTC".to_owned(),
        };
        let of = self.value(&of.1, ctx, depth + 1);
        let time = call_of("cast", vec![of])
            .with("to", "time")
            .with("unit", "1s");
        let part = |part: &str| {
            call_of("date_part", vec![time.again()])
                .with("part", part)
                .with("zone", zone.as_str())
        };
        let written = |format: &str| {
            call_of("format_time", vec![time.again()])
                .with("format", format)
                .with("zone", zone.as_str())
        };
        Some(match name {
            "timestamp.get_date" => written("%Y-%m-%d"),
            "timestamp.get_hour" => part("hour"),
            "timestamp.get_minute" => part("minute"),
            // Sunday is 1; the core's Monday is 1.
            "timestamp.get_day_of_week" => call_of(
                "add",
                vec![
                    call_of("modulo", vec![part("weekday"), int(7)]).with("result", "truncate"),
                    int(1),
                ],
            ),
            // Weeks begin on Sunday, and days before the first are in week 0.
            "timestamp.get_week" => call_of("cast", vec![written("%U")]).with("to", "int"),
            _ => match format?.as_str() {
                "DATE" => written("%F"),
                "YEAR" => written("%Y"),
                "SECOND" => written("%F %T"),
                "MINUTE" => written("%F %H:%M"),
                "HOUR" => written("%F %H"),
                "MONTH" => written("%Y-%m"),
                // The Sunday its week starts on, by the zone's own calendar.
                "WEEK" => {
                    if !matches!(zone.as_str(), "UTC" | "GMT") {
                        return None;
                    }
                    let day = Term::constant(Constant::Duration(Duration::seconds(86_400)));
                    let days =
                        call_of("modulo", vec![part("weekday"), int(7)]).with("result", "truncate");
                    let past = call_of("multiply", vec![days, day.at(place, &[])]);
                    call_of("format_time", vec![call_of("subtract", vec![time, past])])
                        .with("format", "%F")
                        .with("zone", zone.as_str())
                }
                other if plain_format(other) => written(other),
                _ => return None,
            },
        })
    }

    /// A function of many rows, which only `outcome` has.
    fn aggregate(&mut self, expr: &Expr, name: &str, call: &ast::FunctionCall, depth: u32) -> Term {
        let at = span(expr.syntax());
        let place = self.session.place(at);
        if self.aggregating.is_none() {
            return self.boxed_call(expr, name, call, Why::Unsupported, Ctx::Above, depth);
        }
        let args = arguments(call);
        // What is aggregated is read over the joined rows, and aggregates do
        // not nest.
        let held = self.aggregating.take();
        let values: Vec<Term> = args
            .iter()
            .take(4)
            .map(|(_, a)| self.value(a, Ctx::Above, depth + 1))
            .collect();
        self.aggregating = held;
        let made = self.aggregate_of(name, &args, values);
        let Some(agg) = made else {
            return self.boxed_call(expr, name, call, Why::Unsupported, Ctx::Above, depth);
        };
        let column = format!("$agg.{}", self.made);
        self.made += 1;
        let mut aggregate = Aggregate::new(&column, agg).at(place, self.session.via());
        match name {
            "array" | "array_distinct" => {
                let max = if self.search { 1_000 } else { 25 };
                aggregate = aggregate.with("max", Limit::by(From::Engine, max));
            }
            "stddev" | "window.stddev" | "window.variance" => {
                // The examples of the window functions are a sample's.
                if name == "stddev" {
                    aggregate = aggregate.with(
                        "over",
                        Choice::open(
                            &self.profile.unknown("stdev_over"),
                            Over::Sample,
                            Over::Population,
                        ),
                    );
                }
                aggregate = aggregate.with(
                    "one",
                    Choice::open(
                        &self.profile.unknown("stdev_one"),
                        OfOne::Missing,
                        OfOne::Zero,
                    ),
                );
            }
            _ => {}
        }
        let skips = self.ignoring_zeros(name, &args, place);
        let ignores = skips.is_some();
        if let Some(where_) = skips {
            aggregate = aggregate.only(where_);
        } else if name != "sum"
            && let Some((_, of)) = args.first()
            && let reads = self.reads_of(of)
            && let Some(there) = self.all_there(&reads, place)
        {
            let of = &self.inputs;
            let table = |i: &usize| matches!(of.get(*i).map(|x| &x.source), Some(Source::Table(_)));
            aggregate = aggregate.only(if reads.iter().any(table) {
                there
            } else {
                Predicate::open(
                    &self.profile.unknown("absent_values"),
                    Predicate::literal(Truth::True).at(place, &[]),
                    there,
                )
            });
        }
        if let Some(all) = &mut self.aggregating {
            all.push(aggregate);
        }
        // `window.range` answers with the least and the greatest.
        let greatest = (name == "window.range")
            .then(|| self.greatest(&args, place, depth))
            .flatten();
        let mut made = Term::field(&column, None).at(place, self.session.via());
        if name == "window.median"
            && let Some(upper) = self.upper_median(&args, place, depth)
        {
            let one = self.profile.unknown("median_pick");
            made = Term::open(&one, made, upper).at(place, self.session.via());
        }
        let zeroed = |this: &Self, made: Term| {
            if !ignores {
                return made;
            }
            // What is left of a group of zeros alone is zero.
            let zero = Term::constant(Constant::Int(0)).at(place, this.session.via());
            Term::call("coalesce", vec![made, zero]).at(place, this.session.via())
        };
        made = zeroed(self, made);
        if let Some(greatest) = greatest {
            made = Term::call("list", vec![made, zeroed(self, greatest)])
                .at(place, self.session.via());
        }
        made
    }

    /// That a joined row has an event of each of these inputs that may have none,
    /// or nothing where all of them always have one.
    fn all_there(&self, inputs: &BTreeSet<usize>, place: ByteSpan) -> Option<Predicate> {
        let mut there: Vec<Predicate> = inputs
            .intersection(&self.optional)
            .map(|i| Predicate::present(self.there(*i).at(place, &[])).at(place, &[]))
            .collect();
        match there.len() {
            0 => None,
            1 => there.pop(),
            _ => Some(Predicate::all(there).at(place, &[])),
        }
    }

    /// The greatest value, beside the least one.
    fn greatest(
        &mut self,
        args: &[(Option<String>, Expr)],
        place: ByteSpan,
        depth: u32,
    ) -> Option<Term> {
        let (_, of) = args.first()?;
        let held = self.aggregating.take();
        let of = self.value(of, Ctx::Above, depth + 1);
        self.aggregating = held;
        let column = format!("$agg.{}", self.made);
        self.made += 1;
        let mut aggregate = Aggregate::new(&column, Agg::Max(of)).at(place, self.session.via());
        if let Some(where_) = self.ignoring_zeros("window.range", args, place) {
            aggregate = aggregate.only(where_);
        }
        self.aggregating.as_mut()?.push(aggregate);
        Some(Term::field(&column, None).at(place, self.session.via()))
    }

    /// The other of the two middle values: the first past the half.
    fn upper_median(
        &mut self,
        args: &[(Option<String>, Expr)],
        place: ByteSpan,
        depth: u32,
    ) -> Option<Term> {
        let (_, of) = args.first()?;
        let held = self.aggregating.take();
        let of = self.value(of, Ctx::Above, depth + 1);
        self.aggregating = held;
        let past_half = Json {
            at: 0,
            kind: opentide_mir::Kind::Real(50.000_001_f64.to_bits()),
        };
        let column = format!("$agg.{}", self.made);
        self.made += 1;
        let agg = Agg::Percentile(of, past_half, Choice::of(Method::Nearest));
        let mut aggregate = Aggregate::new(&column, agg).at(place, self.session.via());
        if let Some(where_) = self.ignoring_zeros("window.median", args, place) {
            aggregate = aggregate.only(where_);
        }
        self.aggregating.as_mut()?.push(aggregate);
        Some(Term::field(&column, None).at(place, self.session.via()))
    }

    /// `window.avg(x, true)` and `window.median(x, true)` skip zeros.
    fn ignoring_zeros(
        &mut self,
        name: &str,
        args: &[(Option<String>, Expr)],
        place: ByteSpan,
    ) -> Option<Predicate> {
        if !matches!(name, "window.avg" | "window.median" | "window.range") {
            return None;
        }
        let [(_, of), (_, flag)] = args else {
            return None;
        };
        let Expr::Literal(flag) = unparen(flag.clone()) else {
            return None;
        };
        flag.true_token()?;
        let held = self.aggregating.take();
        let of = self.value(of, Ctx::Above, NEST - 8);
        self.aggregating = held;
        let zero = Term::constant(Constant::Int(0)).at(place, &[]);
        Some(
            Predicate::test(of, crate::form::Op::Eq(None), vec![zero], Truth::False)
                .negated()
                .at(place, &[]),
        )
    }

    fn aggregate_of(
        &mut self,
        name: &str,
        args: &[(Option<String>, Expr)],
        values: Vec<Term>,
    ) -> Option<Agg> {
        let count = args.len();
        let mut values = values.into_iter();
        let first = values.next()?;
        Some(match name {
            "array" => Agg::List(first),
            "array_distinct" => Agg::Set(first),
            "count" => Agg::Count(first),
            "count_distinct" => Agg::Distinct(first),
            "sum" => Agg::Sum(first),
            "avg" | "window.avg" => Agg::Avg(first),
            "min" | "earliest" | "window.range" => Agg::Min(first),
            "max" | "latest" => Agg::Max(first),
            "stddev" | "window.stddev" => Agg::Stdev(first, Over::Sample, OfOne::Missing),
            "window.variance" => Agg::Variance(first, Over::Sample, OfOne::Missing),
            // The value at half the rank: one of the two middle ones.
            "window.median" => {
                Agg::Percentile(first, crate::form::int(50), Choice::of(Method::Nearest))
            }
            "window.first" | "window.last" => {
                if count != 2 {
                    return None;
                }
                let value = values.next()?;
                let order = Order(vec![(first, Choice::of(Dir::Asc), Choice::of(Place::Last))]);
                if name == "window.first" {
                    Agg::First(value, order.into())
                } else {
                    Agg::Last(value, order.into())
                }
            }
            _ => return None,
        })
    }

    /// Whether an expression calls a function of many rows.
    pub(super) fn aggregates_in(expr: &Expr) -> bool {
        expr.syntax()
            .descendants()
            .filter(|n| n.kind() == K::FUNCTION_CALL)
            .filter_map(ast::FunctionCall::cast)
            .any(|c| AGGREGATES.contains(&call_name(&c).as_str()))
    }
}

/// How a half is rounded.
#[derive(Clone, Copy)]
enum Half {
    Away,
    Even,
}

impl crate::form::Value for Half {
    fn json(self) -> crate::form::Json {
        crate::form::text(match self {
            Self::Away => "away",
            Self::Even => "even",
        })
    }
}

/// A window's duration.
pub(super) fn duration(seconds: i64) -> Duration {
    Duration::seconds(seconds)
}
