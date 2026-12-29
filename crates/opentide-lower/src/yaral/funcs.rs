//! Calls: which way a call goes, by the profile's row for its function, and
//! the functions that are made here.
//!
//! Verus: pending #5246

#[cfg(verus_keep_ghost)]
use super::expr::gives_truth;
#[cfg(verus_keep_ghost)]
use super::expr::gives_value;
#[cfg(verus_keep_ghost)]
use vstd::prelude::{final_, nat, old};
use vstd::prelude::{verus, verus_spec, verus_verify};

use opentide_yaral::reading::{Call, Kind, Part};

use super::aggs::AGGREGATES;
use super::expr::is_literal;
use super::fields::Source;
use super::kinds::put_case;
use super::numbers::Half;
use super::parts::takes_list;
use super::patterns::{groups, patterns_of, replacement};
use super::times::zone_of;
use super::{Ctx, Lowering, NEST};
use crate::form::{Argument, Boxed, Choice, Constant, Duration, Predicate, Term, Value, Why};
use crate::profile::{Given, Lowers, asks};
use crate::words::Truth;

/// The most arguments of a call that is lowered. One with more is a box as a
/// whole, with its text: never a call of the first of them.
pub(super) const ARGUMENTS: usize = 32;

/// The arguments of a call that have a value, with the names of the named ones.
// unproved(pending #5246)
pub(super) fn arguments(call: &Call) -> Vec<(Option<&str>, &Part)> {
    call.args
        .iter()
        .filter_map(|a| Some((a.name.as_deref(), a.value.as_ref()?)))
        .collect()
}

/// Whether a call names an argument, which only a metric's does.
// unproved(pending #5246)
pub(super) fn names_arguments(call: &Call) -> bool {
    call.args.iter().any(|a| a.name.is_some())
}

/// The text of a string literal, where the pages say what each escape of it is.
// unproved(pending #5246)
pub(super) fn string_of(part: &Part) -> Option<String> {
    let Kind::Text(readings) = &part.is else {
        return None;
    };
    match readings.as_slice() {
        [text] => Some(text.clone()),
        _ => None,
    }
}

impl Lowering<'_, '_> {
    /// A call as a value.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            covered(*expr, depth as nat) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    pub(super) fn call_value(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Term {
        let name = call.name.as_str();
        let at = expr.at;
        if call.args.len() > ARGUMENTS {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        if AGGREGATES.contains(&name) && !names_arguments(call) {
            return self.aggregate(expr, name, call, depth);
        }
        let Some(row) = self.profile.row("function", name) else {
            return self.boxed_call(expr, name, call, Why::Unresolved, ctx, depth);
        };
        match &row.lowers {
            of if names_arguments(call) && !matches!(of, Lowers::Box(_)) => {
                self.boxed_call(expr, name, call, Why::Unsupported, ctx, depth)
            }
            Lowers::Box(signature) => {
                let args = self.box_arguments(call, ctx, depth);
                let of = signature.of(name, args);
                Term::boxed(of).at(self.session.place(at), self.session.via())
            }
            Lowers::Test(_) => match self.test_row(expr, name, call, ctx, depth) {
                Some(test) => Term::bool(test).at(self.session.place(at), self.session.via()),
                None => self.boxed_call(expr, name, call, Why::Unsupported, ctx, depth),
            },
            Lowers::Term(template) => {
                let given = self.givens(call, name, &asks(template).tests, ctx, depth);
                match row.fill(&given) {
                    Some(filled) => {
                        Term::from_json(filled).at(self.session.place(at), self.session.via())
                    }
                    None => self.boxed_call(expr, name, call, Why::Unsupported, ctx, depth),
                }
            }
            Lowers::Code(_) => match self.coded(expr, name, call, ctx, depth) {
                Some(term) => term.at(self.session.place(at), self.session.via()),
                None => self.boxed_call(expr, name, call, Why::Unsupported, ctx, depth),
            },
            Lowers::Nothing(_) => self.boxed_call(expr, name, call, Why::Unsupported, ctx, depth),
        }
    }

    /// A call as a test.
    // unproved(pending #5246)
    pub(super) fn call_truth_of(
        &mut self,
        expr: &Part,
        call: &Call,
        ctx: Ctx,
        depth: u32,
    ) -> Predicate {
        let at = expr.at;
        if let Some(test) = self.test_row(expr, &call.name, call, ctx, depth) {
            return test;
        }
        let value = self.call_value(expr, call, ctx, depth);
        Predicate::truth(value).at(self.session.place(at), self.session.via())
    }

    /// The test a row writes for a call, where it writes one.
    // unproved(pending #5246)
    fn test_row(
        &mut self,
        expr: &Part,
        name: &str,
        call: &Call,
        ctx: Ctx,
        depth: u32,
    ) -> Option<Predicate> {
        let row = self.profile.row("function", name)?;
        let Lowers::Test(template) = &row.lowers else {
            return None;
        };
        if names_arguments(call) || call.args.len() > ARGUMENTS {
            return None;
        }
        let at = expr.at;
        let nocase = call.nocase;
        let args = arguments(call);
        if name == "re.regex"
            && let [(_, of), (_, pattern)] = args.as_slice()
            && let Some(patterns) = patterns_of(pattern)
        {
            let of = self.value(of, ctx, depth + 1);
            let made = self.pattern(of, &patterns, nocase, at, Truth::False);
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
    // unproved(pending #5246)
    fn givens(
        &mut self,
        call: &Call,
        name: &str,
        tests: &[usize],
        ctx: Ctx,
        depth: u32,
    ) -> Vec<Given> {
        arguments(call)
            .iter()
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
    // unproved(pending #5246)
    fn listed(&mut self, arg: &Part, ctx: Ctx, depth: u32) -> Term {
        if matches!(arg.is, Kind::Field(_)) {
            if let Some(values) = self.values_below(arg, ctx) {
                return values;
            }
            self.field(arg, ctx, true)
        } else {
            self.value(arg, ctx, depth + 1)
        }
    }

    /// The whole list of a field below a repeated one, without unnesting.
    // unproved(pending #5246)
    fn values_below(&mut self, arg: &Part, ctx: Ctx) -> Option<Term> {
        if ctx == Ctx::Grouped {
            return None;
        }
        let (input, path) = self.locate(arg)?;
        let place = self.session.place(arg.at);
        let one = self.inputs.get_mut(input)?;
        // A column of a stage or a table is no list of an event.
        if matches!(one.source, Source::Stage(_) | Source::Table(_)) {
            return None;
        }
        let column = one.values_below(self.profile, &path, place)?;
        Some(
            self.named(input, &column, ctx)
                .at(place, self.session.via()),
        )
    }

    // unproved(pending #5246)
    fn box_arguments(&mut self, call: &Call, ctx: Ctx, depth: u32) -> Vec<Argument> {
        let low = depth.max(NEST - 2) + 1;
        call.args
            .iter()
            .map(|argument| {
                let value = argument.value.as_ref();
                let (name, arg) = match (&argument.name, value) {
                    (None, Some(e)) => return Argument::Of(self.value(e, ctx, low)),
                    // The value with where it is written, or else the whole
                    // argument, whose value is `*`.
                    (name, value) => (
                        name.clone().unwrap_or_default(),
                        value.zip(argument.value_at).ok_or(argument.at),
                    ),
                };
                // These arguments of a metric are words of the language, not
                // values of an event, and `*` is any value.
                let term = match arg {
                    Ok((arg, _))
                        if !matches!(
                            name.as_str(),
                            "period" | "window" | "metric" | "agg" | "filter"
                        ) =>
                    {
                        self.value(arg, ctx, low)
                    }
                    Ok((_, written)) => {
                        let at = self.session.place(written);
                        Term::text(self.session.written(written).trim()).at(at, &[])
                    }
                    Err(whole) => Term::text("*").at(self.session.place(whole), &[]),
                };
                Argument::Named(name, term)
            })
            .collect()
    }

    // unproved(pending #5246)
    pub(super) fn boxed_call(
        &mut self,
        expr: &Part,
        name: &str,
        call: &Call,
        why: Why,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        let args = self.box_arguments(call, ctx, depth);
        let of = Boxed::new(name, why, args);
        Term::boxed(of).at(self.session.place(at), self.session.via())
    }

    /// The functions that are not one expression with holes.
    // unproved(pending #5246)
    #[expect(clippy::too_many_lines, reason = "one arm for each function")]
    fn coded(
        &mut self,
        expr: &Part,
        name: &str,
        call: &Call,
        ctx: Ctx,
        depth: u32,
    ) -> Option<Term> {
        let args = arguments(call);
        let at = expr.at;
        let place = self.session.place(at);
        let values = |this: &mut Self| -> Vec<Term> {
            args.iter()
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
                        let (pattern, case) = self.case_of_pattern(pattern, call.nocase);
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
                let nocase = call.nocase;
                let (_, case) = self.case_of_pattern(patterns.first()?, nocase);
                let texts: Vec<String> = patterns
                    .iter()
                    .map(|p| self.case_of_pattern(p, nocase).0.to_owned())
                    .collect();
                // Where the argument is written, its parentheses too.
                let pattern = self.text_of(&texts, call.args.get(1)?.value_at?);
                call_of("replace", vec![of, pattern, text(&with)])
                    .with("dialect", "re2")
                    .with("case", case)
            }
            "group" => {
                let mut of = None;
                let mut paths = Vec::new();
                for (named, arg) in &args {
                    let (input, path) = self.locate(arg)?;
                    if named.is_some() || *of.get_or_insert(input) != input {
                        return None;
                    }
                    paths.push(path);
                }
                let input = of.filter(|_| self.search && ctx != Ctx::Grouped)?;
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
                    .locate(of)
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
                    .map(|(_, a)| {
                        // What is no string literal is made a text: its type
                        // is not sure to be one.
                        let text = matches!(a.is, Kind::Text(_));
                        let value = self.value(a, ctx, depth + 1);
                        if text {
                            value
                        } else {
                            call_of("cast", vec![value]).with("to", "string")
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
                        if !is_literal(flag) {
                            return None;
                        }
                        (of, flag.is == Kind::Bool(true))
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
}

/// A window's duration.
pub(super) fn duration(seconds: i64) -> Duration {
    Duration::seconds(seconds)
}

verus! {

/// Whether [`Lowering::call_value`] is proved of a part. It is not yet: no part is covered.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool {
    false
}

} // verus!

verus! {

/// Whether [`Lowering::call_truth`] is proved of a part. It is not yet: no part is covered.
pub(super) open spec fn covered_truth(part: Part, depth: nat) -> bool {
    false
}

} // verus!
