//! Calls: which way a call goes, by the profile's row for its function, and
//! the functions that are made here.
//!
//! Verus: pending #5246

#[cfg(verus_keep_ghost)]
use super::expr::gives_truth;
#[cfg(verus_keep_ghost)]
use super::expr::gives_value;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{has_metric_argument, metric_argument};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Argument as Written;
#[cfg(verus_keep_ghost)]
use vstd::prelude::{final_, nat, old};
use vstd::prelude::{verus, verus_spec, verus_verify};

use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

use super::aggs::AGGREGATES;
use super::expr::is_literal;
use super::fields::Source;
use super::kinds::put_case;
use super::numbers::Half;
use super::parts::takes_list;
#[cfg(verus_keep_ghost)]
use super::parts::values_of;
use super::patterns::{groups, patterns_of, replacement};
use super::times::zone_of;
use super::{Ctx, Lowering};
use crate::form::{Argument, Choice, Constant, Duration, Predicate, Term, Value, Why, copy, under};
use crate::profile::{Given, Lowers, asks};
use crate::words::Truth;

/// The most arguments of a call that is lowered. One with more is a box as a
/// whole, with its text: never a call of the first of them.
pub(super) const ARGUMENTS: usize = 32;

/// The arguments of a call that have a value, with the names of the named ones.
#[verus_spec(r =>
    ensures
        r@.len() == values_of(call.args@).len(),
        r@.len() == names_of(call.args@).len(),
        forall|i: int| 0 <= i < r@.len() ==> *(#[trigger] r@[i]).1 == values_of(call.args@)[i],
        forall|i: int|
            0 <= i < r@.len() ==> name_view((#[trigger] r@[i]).0) == names_of(call.args@)[i],
)]
pub(super) fn arguments(call: &Call) -> Vec<(Option<&str>, &Part)> {
    let mut out: Vec<(Option<&str>, &Part)> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= call.args@.len(),
            out@.len() == values_of(call.args@.take(k as int)).len(),
            out@.len() == names_of(call.args@.take(k as int)).len(),
            forall|i: int|
                0 <= i < out@.len() ==> *(#[trigger] out@[i]).1 == values_of(
                    call.args@.take(k as int),
                )[i],
            forall|i: int|
                0 <= i < out@.len() ==> name_view((#[trigger] out@[i]).0) == names_of(
                    call.args@.take(k as int),
                )[i],
        decreases call.args@.len() - k,
    ))]
    while k < call.args.len() {
        let a = &call.args[k];
        proof! {
            assert(call.args@.take(k as int + 1).drop_last() =~= call.args@.take(k as int));
            assert(call.args@.take(k as int + 1).last() == call.args@[k as int]);
        }
        if let Some(value) = &a.value {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(clippy::manual_map, reason = "Verus takes no closure here")
            )]
            let name = match &a.name {
                Some(n) => Some(n.as_str()),
                None => None,
            };
            out.push((name, value));
        }
        k += 1;
    }
    proof! { assert(call.args@.take(call.args@.len() as int) =~= call.args@); }
    out
}

/// Whether a call names an argument, which only a metric's does.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < call.args@.len() && (#[trigger] call.args@[i]).name is Some,
)]
pub(super) fn names_arguments(call: &Call) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= call.args@.len(),
            forall|i: int| 0 <= i < k ==> (#[trigger] call.args@[i]).name is None,
        decreases call.args@.len() - k,
    ))]
    while k < call.args.len() {
        if call.args[k].name.is_some() {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether a call has an argument that only a metrics function takes: a name
/// (`period:1d`), a word (`agg:max`) or the wildcard `*`.
#[verus_spec(r =>
    ensures
        r == has_metric_argument(*call),
)]
pub(super) fn metric_arguments(call: &Call) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= call.args@.len(),
            forall|i: int| 0 <= i < k ==> !metric_argument(*call, i),
        decreases call.args@.len() - k,
    ))]
    while k < call.args.len() {
        let a = &call.args[k];
        let found = a.name.is_some()
            || match &a.value {
                None => true,
                Some(of) => matches!(of.is, Kind::Word(_)),
            };
        if found {
            proof! { assert(metric_argument(*call, k as int)); }
            return true;
        }
        k += 1;
    }
    proof! { assert(!exists|i: int| metric_argument(*call, i)); }
    false
}

/// The text of a string literal, where the pages say what each escape of it is.
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> part.is matches Kind::Text(readings) && readings@.len() == 1
            && text@ == readings@[0]@,
        r is None ==> !(part.is matches Kind::Text(readings) && readings@.len() == 1),
)]
pub(super) fn string_of(part: &Part) -> Option<String> {
    match &part.is {
        Kind::Text(readings) => {
            if readings.len() == 1 {
                Some(readings[0].clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

verus! {

/// What the view of a name is.
pub(super) open spec fn name_view(name: Option<&str>) -> Option<Seq<char>> {
    match name {
        Some(n) => Some(n@),
        None => None,
    }
}

/// The names of the arguments that have a value, in their order.
pub(super) open spec fn names_of(args: Seq<Written>) -> Seq<Option<Seq<char>>>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        match args.last().value {
            Some(_) => names_of(args.drop_last()).push(
                match args.last().name {
                    Some(n) => Some(n@),
                    None => None,
                },
            ),
            None => names_of(args.drop_last()),
        }
    }
}

} // verus!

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
            return self.boxed_call(expr, Why::Unresolved, ctx);
        };
        // A named argument, a word or `*` is a metrics function's, and no page
        // has another function take one; no page says that `nocase` may follow
        // a function but `re.regex`.
        if (metric_arguments(call) && !matches!(row.lowers, Lowers::Box(_)))
            || (call.nocase && name != "re.regex")
        {
            return self.boxed_call(expr, Why::Unsupported, ctx);
        }
        match &row.lowers {
            Lowers::Box(signature) => {
                let args = self.box_arguments(call, ctx, depth);
                let of = signature.of(name, args);
                Term::boxed(of).at(self.session.place(at), self.session.via())
            }
            Lowers::Test(_) => match self.test_row(expr, name, call, ctx, depth) {
                Some(test) => Term::bool(test).at(self.session.place(at), self.session.via()),
                None => self.boxed_call(expr, Why::Unsupported, ctx),
            },
            Lowers::Term(template) => {
                let given = self.givens(call, name, &asks(template).tests, ctx, depth);
                match row.fill(&given) {
                    Some(filled) => {
                        Term::from_json(filled).at(self.session.place(at), self.session.via())
                    }
                    None => self.boxed_call(expr, Why::Unsupported, ctx),
                }
            }
            Lowers::Code(_) => match self.coded(expr, name, call, ctx, depth) {
                Some(term) => term.at(self.session.place(at), self.session.via()),
                None => self.boxed_call(expr, Why::Unsupported, ctx),
            },
            Lowers::Nothing(_) => self.boxed_call(expr, Why::Unsupported, ctx),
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
        if metric_arguments(call)
            || call.args.len() > ARGUMENTS
            || (call.nocase && name != "re.regex")
        {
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
            let case = self.case_of_letters(patterns.first().map_or("", String::as_str), nocase);
            let made = self.pattern(of, &patterns, case, at, false);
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

    /// The arguments of a function that only the vendor answers, each told as
    /// the meaning says (`vendor_told`): the list of its name, where it has
    /// one, and its value. A word is its own text, and `*` a list of nothing.
    // unproved(pending #5246)
    fn box_arguments(&mut self, call: &Call, ctx: Ctx, depth: u32) -> Vec<Argument> {
        call.args
            .iter()
            .map(|argument| {
                let place = self.session.place(argument.at);
                let value = match &argument.value {
                    None => Term::call("list", Vec::new()).at(place, self.session.via()),
                    Some(of) if is_filter(argument.name.as_deref(), of) => {
                        self.filter_told(of, ctx)
                    }
                    Some(Part {
                        is: Kind::Word(word),
                        at,
                        ..
                    }) => Term::text(word).at(self.session.place(*at), self.session.via()),
                    Some(of) => self.value(of, ctx, depth + 1),
                };
                let mut told = Vec::new();
                if let Some(name) = &argument.name {
                    told.push(Term::text(name).at(place, self.session.via()));
                }
                told.push(value);
                Argument::Of(Term::call("list", told).at(place, self.session.via()))
            })
            .collect()
    }

    /// What a metrics function is told of a filter: what the filter reads, and
    /// its text, which are what a box of it is asked of. It tests each value of
    /// the metric, so whether it holds of this event is not told.
    // unproved(pending #5246)
    fn filter_told(&mut self, of: &Part, ctx: Ctx) -> Term {
        let boxed = self.boxed_deep(of, ctx);
        let told = match under(boxed.draft(), "args").map(|args| &args.kind) {
            Some(opentide_mir::Kind::List(args)) => {
                args.iter().map(|arg| Term::from_json(copy(arg))).collect()
            }
            _ => Vec::new(),
        };
        Term::call("list", told).at(self.session.place(of.at), self.session.via())
    }

    /// A call that the meaning has no value for: the box of the part, named
    /// `yaral`, which is told what the part reads and then its text.
    pub(super) fn boxed_call(&mut self, expr: &Part, why: Why, ctx: Ctx) -> Term {
        self.boxed_term(expr, "yaral", why, ctx)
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
        let number = |n: i64| Term::constant(Constant::Int(n)).at(place, &[]);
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
                    return Some(call_of(
                        "coalesce",
                        vec![call_of("size", vec![of]), number(0)],
                    ));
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
                if all.next().is_some() {
                    return None;
                }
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
                        vec![number(0)],
                        Truth::False,
                    )
                    .negated()
                    .at(place, &[]);
                    of = call_of("list_filter", vec![of])
                        .with("as", "$x")
                        .with("where", keep);
                }
                let first = call_of("get", vec![call_of("list_sort", vec![of]), number(0)]);
                call_of("coalesce", vec![first, number(0)])
            }
            "math.round" => {
                let mut all = values(self).into_iter();
                let of = all.next()?;
                let digits = all.next();
                if all.next().is_some() {
                    return None;
                }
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
                call_of("coalesce", vec![made, number(0)])
            }
            "timestamp.get_date"
            | "timestamp.get_day_of_week"
            | "timestamp.get_hour"
            | "timestamp.get_minute"
            | "timestamp.get_week"
            | "timestamp.get_timestamp" => {
                return self.of_time(expr, name, &args, ctx, depth, place);
            }
            "timestamp.as_unix_seconds" => {
                let (of, zone) = match args.as_slice() {
                    [(_, of)] => (of, "GMT".to_owned()),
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

/// Whether an argument of a metrics function is a filter of the metric: its
/// name is `filter`, or it is a test.
// unproved(pending #5246)
fn is_filter(name: Option<&str>, of: &Part) -> bool {
    name == Some("filter")
        || matches!(
            of.is,
            Kind::And(_)
                | Kind::Or(_)
                | Kind::Not(_)
                | Kind::Compare(..)
                | Kind::In(..)
                | Kind::Of(..)
        )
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
