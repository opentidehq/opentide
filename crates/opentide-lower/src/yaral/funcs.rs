//! Calls: the profile's rows for functions, and the ones made here.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_yaral::ast::{self, Expr};

use super::aggs::AGGREGATES;
use super::expr::{regex_literal, unparen};
use super::fields::Source;
use super::kinds::{Typed, put_case};
use super::{Ctx, Lowering, NEST, decode, readings, span};
use crate::form::{Argument, Boxed, Choice, Constant, Duration, Predicate, Term, Value, Why};
use crate::profile::{Given, Lowers, asks};
use crate::words::Truth;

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

/// Whether a call names an argument, which only a metric's does.
fn names_arguments(call: &ast::FunctionCall) -> bool {
    call.arguments().is_some_and(|all| {
        all.arguments()
            .any(|a| matches!(a, ast::Argument::NamedArgument(_)))
    })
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

/// The texts a pattern may be, written as a string or between slashes.
fn patterns_of(expr: &Expr) -> Option<Vec<String>> {
    if let Some(pattern) = regex_literal(expr) {
        return Some(vec![pattern]);
    }
    let Expr::Literal(literal) = unparen(expr.clone()) else {
        return None;
    };
    let t = literal
        .string_token()
        .or_else(|| literal.raw_string_token())?;
    Some(readings(t.kind(), t.text())).filter(|texts| !texts.is_empty())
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
        if AGGREGATES.contains(&name.as_str()) && !names_arguments(call) {
            return self.aggregate(expr, &name, call, depth);
        }
        let Some(row) = self.profile.row("function", &name) else {
            return self.boxed_call(expr, &name, call, Why::Unresolved, ctx, depth);
        };
        match &row.lowers {
            of if names_arguments(call) && !matches!(of, Lowers::Box(_)) => {
                self.boxed_call(expr, &name, call, Why::Unsupported, ctx, depth)
            }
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
        if names_arguments(call) {
            return None;
        }
        let at = span(expr.syntax());
        let nocase = call.nocase_token().is_some();
        let args = arguments(call);
        if name == "re.regex"
            && let [(_, of), (_, pattern)] = args.as_slice()
            && let Some(patterns) = patterns_of(pattern)
        {
            let of = self.value(of, ctx, depth + 1);
            let made = self.pattern(of, &patterns, nocase, at);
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
        let low = depth.max(NEST - 2) + 1;
        let written = call.arguments().into_iter().flat_map(|all| {
            let all: Vec<ast::Argument> = all.arguments().collect();
            all
        });
        written
            .take(32)
            .map(|argument| {
                let (name, arg) = match argument {
                    ast::Argument::Expr(e) => return Argument::Of(self.value(&e, ctx, low)),
                    ast::Argument::NamedArgument(n) => {
                        let name = n.name().map(|x| x.syntax().text().to_string());
                        let whole = n.syntax().clone();
                        (name.unwrap_or_default(), n.value().ok_or(whole))
                    }
                };
                // These arguments of a metric are words of the language, not
                // values of an event, and `*` is any value.
                let term = match &arg {
                    Ok(arg)
                        if !matches!(
                            name.as_str(),
                            "period" | "window" | "metric" | "agg" | "filter"
                        ) =>
                    {
                        self.value(arg, ctx, low)
                    }
                    Ok(arg) => {
                        let at = self.session.place(span(arg.syntax()));
                        Term::text(arg.syntax().text().to_string().trim()).at(at, &[])
                    }
                    Err(whole) => Term::text("*").at(self.session.place(span(whole)), &[]),
                };
                Argument::Named(name, term)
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
                let patterns = patterns_of(pattern)?;
                if patterns.iter().any(|p| groups(p) > 1) {
                    return None;
                }
                let of = self.value(of, ctx, depth + 1);
                let mut made: Vec<Term> = patterns
                    .iter()
                    .map(|pattern| {
                        let count = groups(pattern);
                        let (pattern, case) =
                            self.case_of_pattern(pattern, call.nocase_token().is_some());
                        let found = call_of("capture", vec![of.again()])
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
                    })
                    .collect();
                let last = made.pop()?;
                match made.pop() {
                    Some(first) => Term::open(&self.profile.unknown("string_escape"), first, last),
                    None => last,
                }
            }
            "re.replace" => {
                let [(_, of), (_, pattern), (_, with)] = args.as_slice() else {
                    return None;
                };
                let patterns = patterns_of(pattern)?;
                let with = replacement(&string_of(with)?);
                let of = self.value(of, ctx, depth + 1);
                let nocase = call.nocase_token().is_some();
                let (_, case) = self.case_of_pattern(patterns.first()?, nocase);
                let texts: Vec<String> = patterns
                    .iter()
                    .map(|p| self.case_of_pattern(p, nocase).0.to_owned())
                    .collect();
                let pattern = self.text_of(&texts, span(args.get(1)?.1.syntax()));
                call_of("replace", vec![of, pattern, text(&with)])
                    .with("dialect", "re2")
                    .with("case", case)
            }
            "group" => {
                let mut of = None;
                let mut paths = Vec::new();
                for (named, arg) in &args {
                    let (input, path) = self.locate(&unparen(arg.clone()))?;
                    if named.is_some() || *of.get_or_insert(input) != input {
                        return None;
                    }
                    paths.push(path);
                }
                let input = of.filter(|_| self.search)?;
                let read = self
                    .inputs
                    .get(input)
                    .is_some_and(|i| matches!(i.source, Source::Events | Source::Detections));
                if !read {
                    return None;
                }
                let column = self.inputs[input].gathered(self.profile, &paths, place);
                self.named(input, &column, ctx)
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
                    [(_, of), (_, z)] => (of, zone_of(&string_of(z)?)?),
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
            Some(zone) => zone_of(&zone?)?,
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
                    crate::zone::ahead(&zone)?;
                    let day = Term::constant(Constant::Duration(Duration::seconds(86_400)));
                    let days =
                        call_of("modulo", vec![part("weekday"), int(7)]).with("result", "truncate");
                    let whole_days = call_of("multiply", vec![days, day.at(place, &[])]);
                    call_of(
                        "format_time",
                        vec![call_of("subtract", vec![time, whole_days])],
                    )
                    .with("format", "%F")
                    .with("zone", zone.as_str())
                }
                other if plain_format(other) => written(other),
                _ => return None,
            },
        })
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

/// A time zone as the MIR writes it: a name of the IANA database, or an offset
/// from UTC, `(+|-)H[H][:M[M]]`. Google says that `EST` and `PST` are none
/// (<https://cloud.google.com/chronicle/docs/yara-l/functions>).
fn zone_of(written: &str) -> Option<String> {
    let named = crate::zone::is_name(written) && written != "EST";
    crate::zone::offset(written).or_else(|| named.then(|| written.to_owned()))
}

/// A window's duration.
pub(super) fn duration(seconds: i64) -> Duration {
    Duration::seconds(seconds)
}

#[cfg(test)]
mod tests {
    use super::zone_of;

    #[test]
    fn a_zone_is_written_as_the_mir_has_it() {
        assert_eq!(zone_of("-8").as_deref(), Some("-08:00"));
        assert_eq!(zone_of("+5:30").as_deref(), Some("+05:30"));
        assert_eq!(zone_of("GMT").as_deref(), Some("GMT"));
        assert_eq!(zone_of("Europe/London").as_deref(), Some("Europe/London"));
        for of in ["PST", "EST", "GMT-8", ""] {
            assert_eq!(zone_of(of), None, "{of}");
        }
    }
}
