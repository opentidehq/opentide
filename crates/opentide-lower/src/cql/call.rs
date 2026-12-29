//! Calls: which stage a function is, the functions that are filters, and the
//! box of one that is not lowered.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::catalog::Function;
use opentide_cql::reading::{Arg, Call, Called, Given, Kind};
use opentide_mir::Kind as Is;

use crate::form::{Argument, Boxed, Choice, Constant, From, Op, Plan, Predicate, Term, Why, under};
use crate::profile::{Lowers, Signature};
use crate::words::{BoxRows, Case, Truth, Wildcards};

use super::filter::{Cond, RAW, number, regexp, text_test};
use super::text::{self, Pattern};
use super::{Columns, Flow, Lowerer};

/// What `parseUrl()` takes a URL apart into.
const URL_PARTS: [&str; 8] = [
    "scheme", "username", "password", "host", "port", "path", "fragment", "query",
];

/// Whether an argument that names a field, or `as`, does it in backticks, which no
/// field's name has: the call is the vendor's.
pub(super) fn names_in_backticks(call: &Call) -> bool {
    let Some(function) = call.function() else {
        return false;
    };
    call.args.iter().any(|(name, value)| {
        let names = name == "as"
            || function
                .parameters
                .iter()
                .any(|p| &p.name == name && p.ty == "field");
        names && value.elements().iter().any(super::given::in_backticks)
    })
}

impl Lowerer<'_> {
    /// A function as a stage.
    pub(super) fn call_step(
        &mut self,
        call: &Call,
        field: Option<&Arg>,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        let mut call = call.clone();
        if let Some(field) = field {
            bind_field(&mut call, field.clone(), self.query);
        }
        self.run(&call, flow, at);
    }

    /// `!f(...)`, the call saying that it is negated. `!f()` is where the `!`
    /// is, `written`, also after `field =~`.
    pub(super) fn negated_step(
        &mut self,
        call: &Call,
        written: ByteSpan,
        field: Option<&Arg>,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        let mut call = call.clone();
        if let Some(field) = field {
            bind_field(&mut call, field.clone(), self.query);
        }
        match call.name.as_str() {
            "match" => return self.match_table(&call, flow, at, Some(written)),
            "matchAsArray" => return self.match_array(&call, flow, at, Some(written)),
            "selfJoinFilter" => {
                return self.self_join_filter(&call, flow, at, Some(written));
            }
            "join" if self.joined(&call, flow, at, Some(written)) => return,
            _ => {}
        }
        match self.call_test(&call, &flow.cols) {
            Some(cond) => {
                let inner = self.at(cond.test, call.at);
                let settled = self.at(Predicate::settle(inner), call.at);
                let not = self.at(Predicate::not(settled), written);
                self.node(flow, at, |plan| plan.filter(not));
            }
            None => self.box_call(&call, flow, at),
        }
    }

    /// `field =~ f(...)`.
    pub(super) fn shorthand_step(
        &mut self,
        field: &Arg,
        called: &Called,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        match called {
            Called::Plain(call) => self.call_step(call, Some(field), flow, at),
            Called::Not(written, call) => {
                self.negated_step(call, *written, Some(field), flow, at);
            }
            Called::Broken => self.opaque(flow, at, "=~", Why::Unsupported),
        }
    }

    /// A call, its arguments bound.
    pub(super) fn run(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !call.known {
            let of = self.signature_box(call, Why::Unresolved, &flow.cols);
            return self.boxed_step(flow, at, of, BoxRows::Any);
        }
        if self.writes_element(call, &flow.cols) {
            let of = self.signature_box(call, Why::Unsupported, &flow.cols);
            return self.boxed_step(flow, at, of, BoxRows::Any);
        }
        match call.name.as_str() {
            "count" | "sum" | "avg" | "min" | "max" | "range" | "stdDev" | "percentile"
            | "collect" | "selectLast" | "selectFromMax" | "selectFromMin" | "stats"
            | "percentage" | "array:union" => {
                self.stats_step(call, flow, at);
            }
            "groupBy" => self.group_by(call, flow, at),
            "top" => self.top(call, flow, at),
            "sankey" => self.sankey(call, flow, at),
            "parseCsv" => {
                if !self.parse_csv(call, flow, at) {
                    self.box_call(call, flow, at);
                }
            }
            "kvParse" => {
                if !self.kv_parse(call, flow, at) {
                    self.box_call(call, flow, at);
                }
            }
            "bucket" | "timeChart" => self.bucket(call, flow, at),
            "head" | "tail" => self.ends(call, flow, at),
            "accumulate" | "neighbor" | "partition" | "session" | "slidingTimeWindow"
            | "slidingWindow" => self.sequence_step(call, flow, at),
            "sort" => self.sort(call, flow, at),
            "table" => self.table(call, flow, at),
            "rename" => self.rename(call, flow, at),
            "drop" => self.drop_columns(call, flow, at),
            "select" => self.select(call, flow, at),
            "default" => self.default_value(call, flow, at),
            "split" => self.split(call, flow, at),
            "splitString" if call.get("index").is_none() => self.split_list(call, flow, at),
            "array:filter" | "array:eval" | "array:append" => self.array_step(call, flow, at),
            "array:sort" => self.sort_array(call, flow, at),
            "array:reduceColumn" => self.reduce_column(call, flow, at),
            "array:reduceAll" => self.reduce_all(call, flow, at),
            "array:intersection" => self.array_intersection(call, flow, at),
            "appendAggregation" => self.append_aggregation(call, flow, at),
            "correlate" => self.correlate(call, flow, at),
            "createEvents" => self.create_events(call, flow, at),
            "dropEvent" => self.drop_event(call, flow, at),
            "parseJson" => self.parse_json(call, flow, at),
            "readFile" => self.read_file(call, flow, at),
            "eval" => self.eval(call, flow, at),
            "join" => self.join(call, flow, at),
            "selfJoin" => self.self_join(call, flow, at),
            "selfJoinFilter" => self.self_join_filter(call, flow, at, None),
            "match" => self.match_table(call, flow, at, None),
            "matchAsArray" => self.match_array(call, flow, at, None),
            "defineTable" => self.define_table(call, flow, at),
            _ if self.field_step(call, flow, at) => {}
            _ => {
                if let Some(cond) = self.call_test(call, &flow.cols) {
                    self.node(flow, at, |plan| plan.filter(cond.test));
                    self.extract(flow, cond.extracts, at);
                } else if !self.value_step(call, flow, at) {
                    self.box_call(call, flow, at);
                }
            }
        }
    }

    /// Whether a call writes or takes away one element of an array that is one
    /// column, which leaves a gap in it or puts something past its end.
    fn writes_element(&self, call: &Call, cols: &Columns) -> bool {
        let parameters: &[&str] = match call.name.as_str() {
            "drop" => &["fields"],
            "rename" => &["field", "as"],
            "parseCsv" => &["columns"],
            "default" | "lowercase" => &["field"],
            _ if call.get("as").is_some() => &["as"],
            // Without `as` and a default for it, they write to what they read.
            _ if call.output().is_none()
                && call
                    .function()
                    .is_some_and(|f| f.parameters.iter().any(|p| p.name == "as")) =>
            {
                &["field"]
            }
            _ => return false,
        };
        let named = |arg: &Arg| arg.literal().is_some_and(|n| cols.in_list(&n));
        !cols.lists.is_empty()
            && parameters
                .iter()
                .flat_map(|p| call.all(p))
                .any(|a| named(&a) || a.elements().iter().any(named))
    }

    /// A function that adds a column to each row. Whether it is one that is
    /// lowered.
    fn value_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        // The column the function reads, which it writes to without `as`.
        let input = if call.name == "replace" {
            match call.get("field") {
                Some(field) => field.literal(),
                None => Some(RAW.to_owned()),
            }
        } else {
            call.function()
                .and_then(opentide_cql::catalog::Function::unnamed_parameter)
                .filter(|p| p.ty != "string")
                .and_then(|p| call.literal(&p.name))
        };
        let Some((value, ty)) = self.function_value(call, &flow.cols) else {
            return false;
        };
        let Some(column) = call.output().or_else(|| input.clone()) else {
            return false;
        };
        // A text that is no time makes no field, so the one there was stays:
        // the event's `@timestamp`, also where that is the field it reads.
        let time = call.name == "parseTimestamp";
        let written = call.get("as").is_some() || time;
        let keeps = (written || flow.cols.made.contains(&column))
            && (input.as_ref() != Some(&column) || time)
            && value.as_constant().is_none();
        let value = if keeps {
            let old = self.read(&column, &flow.cols, at).0;
            Term::call("coalesce", vec![value, old])
        } else {
            value
        };
        let value = self.at(value, at);
        flow.cols.set(&column, ty == super::expr::Ty::Num);
        self.node(flow, at, |plan| plan.map(vec![(column, value)]));
        true
    }

    /// What is known of a call that is not lowered.
    ///
    /// A call's box is told what a box of a form is told, the row, the call's text, the
    /// rest of the event and the elements that are looked at, and then the values of
    /// the arguments: `getField(foo)` reads the field that `foo` holds, and
    /// `lower(field=x, locale="tr")` the field `x`, so the same arguments may be
    /// answered apart from one event to the next (review (a) of #5727, R1).
    pub(super) fn signature_box(&mut self, call: &Call, why: Why, cols: &Columns) -> Boxed {
        let mut args = self.told(cols, call.at);
        for (name, value) in &call.args {
            let at = value.at;
            let is_field = call.function().is_some_and(|f| {
                f.parameters
                    .iter()
                    .any(|p| &p.name == name && p.ty == "field")
            });
            let elements = value.elements();
            let literals: Option<Vec<String>> = elements.iter().map(|e| e.literal()).collect();
            let term = match (literals.as_deref(), value.expr()) {
                (Some([one]), _) if is_field => self.read(one, cols, at).0,
                (Some([one]), Some(e)) if !matches!(e.is, Kind::Array(_)) => {
                    self.at(number(one), at)
                }
                (Some(all), _) => {
                    let all = all
                        .iter()
                        .map(|one| {
                            if is_field {
                                self.read(one, cols, at).0
                            } else {
                                self.at(number(one), at)
                            }
                        })
                        .collect();
                    self.at(Term::call("list", all), at)
                }
                (None, _) => {
                    let source = self.query.get(at.start..at.end).unwrap_or_default();
                    self.at(Term::text(source), at)
                }
            };
            args.push(if name.is_empty() {
                Argument::Of(term)
            } else {
                Argument::Named(name.clone(), term)
            });
        }
        self.implied(call, cols, &mut args);
        // The box of `!f()` is not that of `f()`.
        let not = if call.negated { "!" } else { "" };
        let name = format!("{not}{}", call.name);
        match self.profile.row("function", &call.name).map(|r| &r.lowers) {
            Some(Lowers::Box(signature)) if why != Why::Unresolved => {
                Signature::of(signature, &name, args)
            }
            _ => Boxed::new(&name, why, args),
        }
    }

    /// The field a call reads though it does not name it: `ip` of
    /// `ipLocation()`. Its answer hangs on it as on an argument.
    fn implied(&self, call: &Call, cols: &Columns, args: &mut Vec<Argument>) {
        let parameter = call
            .function()
            .and_then(Function::unnamed_parameter)
            .filter(|p| p.ty == "field" && call.get(&p.name).is_none());
        if let Some((name, field)) = parameter.and_then(|p| Some((&p.name, p.default.as_ref()?))) {
            let read = self.read(field, cols, call.at).0;
            args.push(Argument::Named(name.clone(), read));
        }
        // A key the event has already keeps its value, unless told.
        if call.name == "kvParse" && call.flag("override", false) != Some(true) {
            args.push(Argument::Row);
        }
    }

    /// What is known of the rows a call gives, and the columns it sets.
    fn shape(&self, call: &Call) -> (BoxRows, Option<Vec<String>>) {
        let Some(function) = call.function() else {
            return (BoxRows::Any, None);
        };
        let kind = |of: &str| function.kind.iter().any(|k| k == of);
        let under = |names: &[&str]| {
            let prefix = match call.get("as").or_else(|| call.get("field")) {
                Some(prefix) => prefix.literal()?,
                None => "ip".to_owned(),
            };
            Some(names.iter().map(|n| format!("{prefix}.{n}")).collect())
        };
        match call.name.as_str() {
            "ipLocation" => (
                BoxRows::Each,
                under(&["country", "city", "lat", "lon", "state"]),
            ),
            "asn" => (BoxRows::Each, under(&["asn", "org"])),
            // Their pages say that they give no event or one for each.
            "parseUrl" => {
                let prefix = call.literal("as");
                let prefix = prefix.or_else(|| call.literal("field"));
                let written = call.get("as").is_some() || call.get("field").is_some();
                let prefix = prefix.or_else(|| (!written).then(|| "url".to_owned()));
                let parts = prefix.map(|prefix| {
                    URL_PARTS
                        .iter()
                        .map(|part| format!("{prefix}.{part}"))
                        .collect()
                });
                (BoxRows::Some, parts)
            }
            "parseCsv" => {
                let columns = call.all("columns");
                let names = columns.iter().map(|c| c.literal()).collect();
                (BoxRows::Some, names)
            }
            "findTimestamp" | "kvParse" | "parseCEF" | "parseFixedWidth" | "parseJson"
            | "parseLEEF" | "parseTimestamp" | "parseUri" | "parseXml" => (BoxRows::Some, None),
            // The rows of the main query pass.
            "defineTable" => (BoxRows::Each, Some(Vec::new())),
            "ioc:lookup" => match call.flag("strict", false) {
                Some(false) => (BoxRows::Each, None),
                _ => (BoxRows::Some, None),
            },
            // These make rows, take columns away, or are not of the pipeline's rows.
            "copyEvent" | "split" | "join" | "match" | "matchAsArray" | "regex" | "beta:param"
            | "beta:repeating" | "drop" | "rename" | "select" | "array:drop" | "array:rename"
            | "remoteTable" | "setTimeInterval" => (BoxRows::Any, None),
            _ if function.aggregate => (BoxRows::Any, None),
            _ if kind("filter") => (BoxRows::Some, Some(Vec::new())),
            // Both write more than one field.
            "eventInternals" | "math:spherical2cartesian" => (BoxRows::Each, None),
            _ if kind("field-computation") => {
                (BoxRows::Each, call.output().map(|column| vec![column]))
            }
            _ if kind("transformation") => (BoxRows::Each, None),
            _ => (BoxRows::Any, None),
        }
    }

    /// A stage that is a box of a call.
    pub(super) fn box_call(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let of = self.signature_box(call, Why::Unsupported, &flow.cols);
        let (rows, sets) = self.shape(call);
        if matches!(rows, BoxRows::Any) {
            self.boxed_step(flow, at, of, rows);
        } else {
            for column in sets.iter().flatten() {
                flow.cols.set(column, false);
            }
            self.node(flow, at, |plan| {
                let plan = Plan::boxed(of, vec![plan], rows);
                match sets {
                    Some(sets) => plan.sets(sets),
                    None => plan,
                }
            });
        }
        flow.aggregated |= call.function().is_some_and(|f| f.aggregate);
    }

    /// A call as a value, or its box.
    pub(super) fn call_value(&mut self, call: &Call, cols: &Columns) -> (Term, super::expr::Ty) {
        // `as` names the column a stage writes, also where it is the unnamed
        // argument, as of `now()`. A value has no column, so one with a name has
        // an argument too many, and its box has it.
        if call.get("as").is_none()
            && let Some(value) = self.function_value(call, cols)
        {
            return value;
        }
        if let Some(cond) = self.call_test(call, cols)
            && cond.extracts.is_empty()
        {
            let test = self.at(cond.test, call.at);
            return (Term::bool(test), super::expr::Ty::Bool);
        }
        let why = if call.known {
            Why::Unsupported
        } else {
            Why::Unresolved
        };
        let of = self.signature_box(call, why, cols);
        let term = self.at(Term::boxed(of), call.at);
        (term, super::expr::Ty::Any)
    }

    /// The functions that are filters.
    pub(super) fn call_test(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        if names_in_backticks(call) {
            return None;
        }
        let at = call.at;
        let test = match call.name.as_str() {
            "test" => {
                if !call.only(&["expression"]) {
                    return None;
                }
                let expression = call.get("expression")?.expr()?.clone();
                // A filter passes only what is true, and the call has a
                // place of its own.
                let inner = self.predicate(&expression, cols);
                Cond::of(Predicate::settle(inner))
            }
            "in" => Cond::of(self.in_values(call, cols)?),
            "wildcard" => Cond::of(self.wildcard(call, cols)?),
            "cidr" => Cond::of(self.cidr(call, cols)?),
            "text:contains" | "text:startsWith" | "text:endsWith" => {
                Cond::of(self.text_test(call, cols)?)
            }
            "regex" => self.regex_call(call, cols)?,
            "array:contains" | "array:regex" | "array:exists" => {
                Cond::of(self.array_test(call, cols)?)
            }
            _ => return None,
        };
        let extracts = test.extracts;
        Some(Cond {
            test: self.at(test.test, at),
            extracts,
        })
    }

    fn in_values(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        if !call.only(&["field", "values", "ignoreCase"]) {
            return None;
        }
        let field = call.literal("field")?;
        let mut parameter = false;
        let values: Vec<(String, ByteSpan)> = call
            .all("values")
            .iter()
            .map(|v| {
                let (value, from) = self.written(v)?;
                parameter |= from;
                Some((value, v.at))
            })
            .collect::<Option<_>>()?;
        if values.is_empty() {
            return None;
        }
        let ignore = call.flag("ignoreCase", false)?;
        let case: Option<Choice<Case>> = ignore.then(|| self.case(true, "ignore_case"));
        let glob = parameter || values.iter().any(|(v, _)| v.contains('*'));
        let terms = values
            .iter()
            .map(|(v, at)| {
                let v = if glob { text::glob(v) } else { v.clone() };
                self.at(Term::text(&v), *at)
            })
            .collect();
        let op = if glob {
            Op::Glob(case.unwrap_or_else(|| Case::Exact.into()), Wildcards::Star)
        } else {
            Op::Eq(case)
        };
        let read = self.read(&field, cols, call.at).0;
        let test = text_test(read, op, terms, Truth::False);
        Some(if parameter {
            test.from(From::Default)
        } else {
            test
        })
    }

    /// A pattern as it is written, or what a parameter stands for in a saved
    /// search nobody gives a value: `*`. The flag says it is the latter.
    fn written(&self, arg: &Arg) -> Option<(String, bool)> {
        if let Some(Kind::Parameter(parameter)) = arg.expr().map(|e| &e.is) {
            return parameter
                .default
                .as_deref()
                .is_none_or(|d| d == "*")
                .then(|| ("*".to_owned(), true));
        }
        Some((arg.literal()?, false))
    }

    fn wildcard(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        if !call.only(&[
            "field",
            "pattern",
            "ignoreCase",
            "includeEverythingOnAsterisk",
        ]) {
            return None;
        }
        let (pattern, parameter) = self.written(call.get("pattern")?)?;
        let ignore = call.flag("ignoreCase", false)?;
        let everything = call.flag("includeEverythingOnAsterisk", false)?;
        let fields: Vec<String> = call
            .all("field")
            .iter()
            .map(|f| f.literal())
            .collect::<Option<_>>()?;
        if everything && text::pattern(&pattern) == Pattern::Any {
            return Some(Predicate::literal(Truth::True));
        }
        // With `ignoreCase` the pattern may stand anywhere in the value.
        let core = pattern.trim_matches('*');
        let written = if !ignore {
            pattern.clone()
        } else if core.is_empty() {
            "*".to_owned()
        } else {
            format!("*{core}*")
        };
        if fields.is_empty() {
            let row = self.event(cols, call.at)?;
            if !ignore {
                return Some(self.contains_row(row, &written, call.at));
            }
            let value = self.at(Term::text(&text::glob(&written)), call.at);
            return Some(text_test(
                row,
                Op::Glob(self.case(true, "ignore_case"), Wildcards::Star),
                vec![value],
                Truth::False,
            ));
        }
        let mut tests = Vec::new();
        for field in fields {
            let read = self.read(&field, cols, call.at).0;
            let value = self.at(Term::text(&text::glob(&written)), call.at);
            let test = text_test(
                read,
                Op::Glob(self.case(ignore, "ignore_case"), Wildcards::Star),
                vec![value],
                Truth::False,
            );
            let test = if parameter {
                test.from(From::Default)
            } else {
                test
            };
            tests.push(self.at(test, call.at));
        }
        Some(if tests.len() == 1 {
            tests.remove(0)
        } else {
            Predicate::some_of(tests)
        })
    }

    fn cidr(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        // `negate` is deprecated, and what it does with a missing field is
        // not said; `!cidr()` is.
        if !call.only(&["field", "subnet"]) {
            return None;
        }
        let field = call.literal("field")?;
        let subnets: Vec<Term> = call
            .all("subnet")
            .iter()
            .map(|v| Some(self.at(Term::text(&v.literal()?), v.at)))
            .collect::<Option<_>>()?;
        if subnets.is_empty() {
            return None;
        }
        let read = self.read(&field, cols, call.at).0;
        Some(Predicate::test(read, Op::Cidr, subnets, Truth::False))
    }

    fn text_test(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        if !call.only(&["string", "substring"]) {
            return None;
        }
        let string = call.get("string")?.clone();
        let substring = call.get("substring")?.clone();
        let of = self.arg_value(&string, cols).0;
        let value = self.arg_value(&substring, cols).0;
        let op = match call.name.as_str() {
            "text:startsWith" => Op::Prefix(Case::Exact.into()),
            "text:endsWith" => Op::Suffix(Case::Exact.into()),
            _ => Op::Contains(Case::Exact.into()),
        };
        Some(text_test(of, op, vec![value], Truth::False))
    }

    /// `regex()`: a filter, unless `strict=false`, and a column for each
    /// named group.
    // unproved(pending #5245)
    fn regex_call(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        if !call.only(&["field", "regex", "flags", "strict", "repeat", "limit"]) {
            return None;
        }
        // The limit changes nothing that is lowered, but a query in it would
        // be read by nobody.
        if call.get("limit").is_some() && call.literal("limit").is_none() {
            return None;
        }
        let pattern = call.literal("regex")?;
        let flags = match call.get("flags") {
            Some(flags) => flags.literal()?,
            None => "m".to_owned(),
        };
        let re = regexp(&pattern, &flags)?;
        let strict = call.flag("strict", true)?;
        let repeat = call.flag("repeat", false)?;
        if repeat && !re.groups.is_empty() {
            return None;
        }
        let field = match call.get("field") {
            Some(field) => field.literal()?,
            None => RAW.to_owned(),
        };
        let read = self.read(&field, cols, call.at).0;
        let test = if strict {
            self.regex_test(read, &re, false)
        } else {
            Predicate::literal(Truth::True)
        };
        let source = |of: &Self| of.read(&field, cols, call.at).0;
        let extracts = self.captures(&source(self), &re, call.at);
        Some(Cond { test, extracts })
    }

    /// `createEvents()` with nothing before it makes the events itself.
    fn create_events(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let rows: Option<Vec<Vec<Term>>> = call
            .all("rawstring")
            .iter()
            .map(|v| {
                let of = self.at(Term::text(&v.literal()?), v.at);
                Some(vec![of])
            })
            .collect();
        let first = !flow.cols.changed && flow.cols.made.is_empty();
        match rows {
            Some(rows) if first && call.only(&["rawstring"]) && self.only_source(flow) => {
                flow.plan = self.at(Plan::values(vec![RAW.to_owned()], rows), at);
            }
            _ => self.box_call(call, flow, at),
        }
    }

    fn drop_event(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !call.only(&[]) {
            return self.box_call(call, flow, at);
        }
        let never = self.at(Predicate::literal(Truth::False), at);
        self.node(flow, at, |plan| plan.filter(never));
    }

    fn eval(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        // `eval(x = e)` or `eval(x := e)`, one assignment or several.
        let lowered = !call.args.is_empty()
            && call.args.iter().all(|(name, arg)| {
                matches!(arg.is, Given::Assign(_)) || (!name.is_empty() && arg.expr().is_some())
            });
        if !lowered {
            return self.box_call(call, flow, at);
        }
        for (name, arg) in &call.args {
            match &arg.is {
                Given::Assign(assignment) => self.assignment_step(assignment, flow, at),
                _ => {
                    let (value, ty) = self.arg_value(arg, &flow.cols);
                    self.set(flow, at, name, value, ty);
                }
            }
        }
    }

    /// Whether nothing was done yet to the events.
    pub(super) fn only_source(&self, flow: &Flow) -> bool {
        matches!(
            under(flow.plan.draft(), "node").map(|n| &n.kind),
            Some(Is::Str(node)) if node == "source"
        )
    }

    /// The value a computed column is made from, where it is lowered.
    pub(super) fn constant_millis(&self, of: &str, at: ByteSpan) -> Option<Term> {
        let millis = match of.strip_suffix("ms") {
            Some(count) => count.trim().parse::<i64>().ok()?,
            None => text::seconds(of)?.checked_mul(1000)?,
        };
        Some(self.at(Term::constant(Constant::Int(millis)), at))
    }
}

/// The field of `field =~ f()` as the function's argument.
pub(super) fn bind_field(call: &mut Call, field: Arg, query: &str) {
    let parameter = call.function().and_then(|f| {
        ["field", "string"]
            .iter()
            .find(|name| f.parameters.iter().any(|p| p.name == **name))
    });
    call.stray |= parameter.is_none();
    let name = parameter.copied().unwrap_or("field").to_owned();
    // `aid =~ join(..., field=aid)` says the field twice.
    let written = |of: &Arg| query.get(of.at.start..of.at.end);
    let said = call
        .args
        .iter()
        .any(|(n, a)| *n == name && written(a) == written(&field));
    if !said {
        call.args.insert(0, (name, field));
    }
}
