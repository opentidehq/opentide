//! Values that take more than one core function: names of days and months, the
//! millisecond and the week of a time, a subnet, a geohash and the flags of a
//! number.
//!
//! Where a function's page says nothing of an input, or a module cannot
//! compute what it says, that input gets a box and the others their value.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_parse::ast::AstNode;

use crate::form::{Choice, Constant, Op, Predicate, Term, Why};
use crate::words::{Depends, Dialect, Repeats, Span, Truth};

use super::args::{Arg, Call};
use super::expr::Ty;
use super::filter::text_test;
use super::{Columns, Lowerer};

const WEEKDAYS: [&str; 7] = [
    "Monday",
    "Tuesday",
    "Wednesday",
    "Thursday",
    "Friday",
    "Saturday",
    "Sunday",
];

const MONTHS: [&str; 12] = [
    "January",
    "February",
    "March",
    "April",
    "May",
    "June",
    "July",
    "August",
    "September",
    "October",
    "November",
    "December",
];

/// The letters of a geohash, by the number each stands for.
const GEOHASH: &str = "0123456789bcdefghjkmnpqrstuvwxyz";

/// The bits of each of longitude and latitude in the longest geohash.
const CELLS: i64 = 1 << 30;

/// An IPv4 address: four numbers to 255, none with a zero before it.
const IPV4: &str = r"((25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9]?[0-9])\.){3}(25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9]?[0-9])";

/// The names of the flags of a number, by the bit each stands at.
pub(super) type Flags = Vec<(u32, String)>;

/// The mean radius of the Earth, in metres.
const EARTH: f64 = 6_371_009.0;

impl Lowerer<'_> {
    /// The functions of this module that give one value.
    pub(super) fn computed(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        match call.name.as_str() {
            "time:dayOfWeekName" => self.named_part(call, cols, "weekday", &WEEKDAYS),
            "time:monthName" => self.named_part(call, cols, "month", &MONTHS),
            "time:millisecond" => self.millisecond(call, cols),
            "time:weekOfYear" => self.week_of_year(call, cols),
            "subnet" => self.subnet(call, cols),
            "geohash" => self.geohash(call, cols),
            "geography:distance" => self.distance(call, cols),
            "bitfield:extractFlagsAsString" => self.flags_text(call, cols),
            _ => None,
        }
    }

    fn texts(&self, of: &[&str], at: ByteSpan) -> Term {
        let all = of.iter().map(|one| self.at(Term::text(one), at)).collect();
        self.at(Term::call("list", all), at)
    }

    /// A call of two terms at one place.
    pub(super) fn two(&self, function: &str, a: Term, b: Term, at: ByteSpan) -> Term {
        self.at(Term::call(function, vec![a, b]), at)
    }

    /// `a / b`, rounded down.
    pub(super) fn quotient(&self, a: Term, b: Term, at: ByteSpan) -> Term {
        let of = Term::call("divide", vec![a, b]).with("result", "floor");
        self.at(of, at)
    }

    fn remainder(&self, a: Term, b: i64, at: ByteSpan) -> Term {
        let b = self.whole(b, at);
        let of = Term::call("modulo", vec![a, b]).with("result", "floor");
        self.at(of, at)
    }

    /// A comparison of two values that are there.
    pub(super) fn holds(&self, a: Term, op: Op, b: Term, at: ByteSpan) -> Predicate {
        self.at(Predicate::test(a, op, vec![b], Truth::False), at)
    }

    /// The value where the input is one that the expression is right for, and
    /// for any other input that is there, a box.
    pub(super) fn where_known(
        &mut self,
        call: &Call,
        cols: &Columns,
        known: Predicate,
        value: Term,
        there: Vec<Term>,
        // The key the value is under, where the box answers with a map.
        key: Option<&str>,
    ) -> Term {
        let mut of = self.signature_box(call, Why::Unsupported, cols);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        let mut other = self.at(Term::boxed(of), call.at);
        if let Some(key) = key {
            let key = self.at(Term::text(key), call.at);
            other = self.two("get", other, key, call.at);
        }
        let mut there: Vec<Predicate> = there
            .into_iter()
            .map(|t| self.at(Predicate::present(t), call.at))
            .collect();
        let there = match there.len() {
            1 => there.remove(0),
            _ => self.at(Predicate::all(there), call.at),
        };
        Term::choose(vec![(known, value), (there, other)], None)
    }

    /// The name of the day or the month, in English.
    fn named_part(
        &mut self,
        call: &Call,
        cols: &Columns,
        part: &str,
        names: &[&str],
    ) -> Option<(Term, Ty)> {
        if !call.only(&["field", "timezone", "as"]) {
            return None;
        }
        let at = call.at;
        let zone = self.zone(call)?;
        let time = self.time_of(call, cols)?;
        let number = Term::call("date_part", vec![time])
            .with("part", part)
            .with("zone", zone);
        let number = self.at(number, at);
        let one = self.whole(1, at);
        let index = self.two("subtract", number, one, at);
        let names = self.texts(names, at);
        Some((Term::call("get", vec![names, index]), Ty::Str))
    }

    /// The milliseconds of a second, which no time zone changes.
    fn millisecond(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "timezone", "as"]) {
            return None;
        }
        if call.get("timezone").is_some() {
            self.zone(call)?;
        }
        let at = call.at;
        let time = self.time_of(call, cols)?;
        let millis = Term::call("cast", vec![time])
            .with("to", "int")
            .with("unit", "1ms")
            .with("fraction", "floor");
        let millis = self.at(millis, at);
        let of = Term::call("modulo", vec![millis, self.whole(1000, at)]).with("result", "floor");
        Some((of, Ty::Num))
    }

    /// The week of ISO 8601: that of the Thursday of the same week, counted in
    /// the year the Thursday is in.
    fn week_of_year(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "timezone", "as"]) {
            return None;
        }
        let at = call.at;
        // Without one it is the query's.
        let written = match call.get("timezone") {
            Some(zone) => Some(super::values::zone_of(&zone.literal(self.query)?)?),
            None => None,
        };
        let time = self.time_of(call, cols)?;
        let part = |of: &Self, part: &str| {
            let zone: Choice<&str> = match written.as_deref() {
                Some(zone) => zone.into(),
                None => Choice::any(&of.profile.unknown("time_zone")),
            };
            let term = Term::call("date_part", vec![time.again()])
                .with("part", part)
                .with("zone", zone);
            of.at(term, at)
        };
        // The day of the year that the week's Thursday has.
        let thursday = |of: &Self| {
            let day = part(of, "yearday");
            let weekday = part(of, "weekday");
            let less = of.two("subtract", day, weekday, at);
            of.two("add", less, of.whole(4, at), at)
        };
        // The days of the year so many before this one.
        let days = |of: &Self, before: i64| {
            let year = |of: &Self| {
                let year = part(of, "year");
                of.two("subtract", year, of.whole(before, at), at)
            };
            let divides = |of: &Self, by: i64| {
                let rest = of.remainder(year(of), by, at);
                of.holds(rest, Op::Eq(None), of.whole(0, at), at)
            };
            let other = of.at(Predicate::not(divides(of, 100)), at);
            let either = of.at(Predicate::some_of(vec![other, divides(of, 400)]), at);
            let leap = of.at(Predicate::all(vec![divides(of, 4), either]), at);
            let long = Term::choose(vec![(leap, of.whole(366, at))], Some(of.whole(365, at)));
            of.at(long, at)
        };
        let week = |of: &Self, day: Term| {
            let one = of.whole(1, at);
            let from = of.two("subtract", day, one, at);
            let weeks = of.quotient(from, of.whole(7, at), at);
            of.two("add", weeks, of.whole(1, at), at)
        };
        let early = self.holds(thursday(self), Op::Lt, self.whole(1, at), at);
        let late = self.holds(thursday(self), Op::Gt, days(self, 0), at);
        let last_year = self.two("add", thursday(self), days(self, 1), at);
        let cases = vec![(early, week(self, last_year)), (late, self.whole(1, at))];
        let own = week(self, thursday(self));
        Some((Term::choose(cases, Some(own)), Ty::Num))
    }

    /// The network of an IPv4 address, written as `192.168.10.0/23`.
    fn subnet(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "bits", "as"]) {
            return None;
        }
        let at = call.at;
        let bits: u32 = call.literal(self.query, "bits")?.parse().ok()?;
        if bits > 32 {
            return None;
        }
        let address = self.input(call, cols, "field")?;
        let mut parts = Vec::new();
        for i in 0..4_u32 {
            if i > 0 {
                parts.push(self.at(Term::text("."), at));
            }
            let kept = bits.saturating_sub(8 * i).min(8);
            if kept == 0 {
                parts.push(self.at(Term::text("0"), at));
                continue;
            }
            let dot = self.at(Term::text("."), at);
            let split = self.two("split", address.again(), dot, at);
            let index = self.whole(i.into(), at);
            let octet = self.two("get", split, index, at);
            parts.push(if kept == 8 {
                octet
            } else {
                let number = self.at(Term::call("cast", vec![octet]).with("to", "int"), at);
                let mask = 256 - (1_i64 << (8 - kept));
                self.two("bit_and", number, self.whole(mask, at), at)
            });
        }
        parts.push(self.at(Term::text(&format!("/{bits}")), at));
        let network = self.at(Term::call("concat", parts), at);
        let test = text_test(
            address.again(),
            Op::Regex(
                crate::words::Case::Exact.into(),
                Dialect::Java,
                "",
                Span::Whole,
            ),
            vec![self.at(Term::text(IPV4), at)],
            Truth::False,
        );
        let test = self.at(test, at);
        let term = self.where_known(call, cols, test, network, vec![address], None);
        Some((term, Ty::Str))
    }

    /// `geography:distance()`: the haversine formula, on a sphere of the radius
    /// that gives the distance of the page's example, to the last digit. Of
    /// coordinates that are no degrees it is a box.
    fn distance(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["lat1", "lat2", "lon1", "lon2", "as"]) {
            return None;
        }
        let at = call.at;
        let real = |of: &Self, n: f64| of.at(Term::constant(Constant::Real(n)), at);
        let mut written = Vec::new();
        let mut within = Vec::new();
        let mut radians = Vec::new();
        for (parameter, far) in [
            ("lat1", 90.0),
            ("lat2", 90.0),
            ("lon1", 180.0),
            ("lon2", 180.0),
        ] {
            let name = call.literal(self.query, parameter)?;
            let held = self.read(&name, cols, at).0;
            let value = Term::call("cast", vec![held.again()]).with("to", "real");
            let value = self.at(value, at);
            written.push(self.at(Predicate::present(held), at));
            within.push(self.holds(value.again(), Op::Ge, real(self, -far), at));
            within.push(self.holds(value.again(), Op::Le, real(self, far), at));
            let turn = real(self, std::f64::consts::PI / 180.0);
            radians.push(self.two("multiply", value, turn, at));
        }
        let [lat1, lat2, lon1, lon2] = <[Term; 4]>::try_from(radians).ok()?;
        let one = |of: &Self, function: &str, a: Term| of.at(Term::call(function, vec![a]), at);
        // The square of the sine of half of what is between two angles.
        let half = |of: &Self, from: Term, to: Term| {
            let between = of.two("subtract", to, from, at);
            let sine = one(of, "sin", of.two("multiply", between, real(of, 0.5), at));
            of.two("multiply", sine.again(), sine, at)
        };
        let cosines = self.two(
            "multiply",
            one(self, "cos", lat1.again()),
            one(self, "cos", lat2.again()),
            at,
        );
        let along = self.two("multiply", cosines, half(self, lon1, lon2), at);
        let chord = self.two("add", half(self, lat1, lat2), along, at);
        let chord = self.two("least", chord, real(self, 1.0), at);
        let angle = one(self, "asin", one(self, "sqrt", chord));
        let angle = self.two("multiply", real(self, 2.0), angle, at);
        let metres = self.two("multiply", real(self, EARTH), angle, at);
        let known = self.at(Predicate::all(within), at);
        let there = self.at(Predicate::all(written), at);
        let other = self.signature_box(call, Why::Unsupported, cols);
        let other = self.at(Term::boxed(other), at);
        let value = Term::choose(vec![(known, metres), (there, other)], None);
        Some((value, Ty::Num))
    }

    /// A geohash: the bits of the cell that the coordinates are in, those of
    /// longitude and latitude in turn, five to a letter.
    fn geohash(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["lat", "lon", "precision", "as"]) {
            return None;
        }
        let at = call.at;
        let letters = match call.get("precision") {
            None => 12,
            Some(p) => p.literal(self.query)?.parse::<i64>().ok()?,
        };
        if !(1..=12).contains(&letters) {
            return None;
        }
        let coordinate = |of: &mut Self, parameter: &str, default: &str| {
            let name = match call.get(parameter) {
                Some(field) => field.literal(of.query)?,
                None => default.to_owned(),
            };
            let read = of.read(&name, cols, at).0;
            Some(of.at(Term::call("cast", vec![read]).with("to", "real"), at))
        };
        let lat = coordinate(self, "lat", "ip.lat")?;
        let lon = coordinate(self, "lon", "ip.lon")?;
        let real = |of: &Self, n: f64| of.at(Term::constant(Constant::Real(n)), at);
        let mut within = Vec::new();
        for (value, far) in [(&lat, 90.0), (&lon, 180.0)] {
            within.push(self.holds(value.again(), Op::Ge, real(self, -far), at));
            within.push(self.holds(value.again(), Op::Le, real(self, far), at));
        }
        let within = self.at(Predicate::all(within), at);
        // Which of 2^30 cells a coordinate is in, as halving the range again
        // and again finds it. A cell's edges are exact numbers, so the value
        // of the division is put right against them.
        let cell_of = |of: &Self, value: &Term, far: f64| {
            let width = far * 2.0 / f64::from(1_u32 << 30);
            let from = of.two("add", value.again(), real(of, far), at);
            let ratio = Term::call("divide", vec![from, real(of, width)]).with("result", "real");
            let down = of.at(Term::call("floor", vec![of.at(ratio, at)]), at);
            let guess = of.at(Term::call("cast", vec![down]).with("to", "int"), at);
            let edge = |of: &Self, cell: Term| {
                let along = of.two("multiply", cell, real(of, width), at);
                of.two("add", real(of, -far), along, at)
            };
            let next = of.two("add", guess.again(), of.whole(1, at), at);
            let before = of.two("subtract", guess.again(), of.whole(1, at), at);
            let cases = vec![
                (
                    of.holds(value.again(), Op::Lt, edge(of, guess.again()), at),
                    before,
                ),
                (
                    of.holds(value.again(), Op::Ge, edge(of, next.again()), at),
                    next,
                ),
            ];
            let found = of.at(Term::choose(cases, Some(guess)), at);
            of.two("least", found, of.whole(CELLS - 1, at), at)
        };
        let (north, east) = (cell_of(self, &lat, 90.0), cell_of(self, &lon, 180.0));
        // Two letters at a time take five bits of each.
        let element = "$five";
        let five = |of: &Self, cells: &Term| {
            let width = of.at(Term::element(element), at);
            let shifted = of.quotient(cells.again(), width, at);
            of.two("bit_and", shifted, of.whole(31, at), at)
        };
        let letter = |of: &Self, east_bits: [i64; 5], north_bits: [i64; 5]| {
            let table = |of: &Self, weights: [i64; 5], cells: &Term| {
                let all = (0..32_i64)
                    .map(|n| {
                        let sum = (0..5)
                            .filter(|bit| n & (1 << bit) != 0)
                            .map(|bit| weights[bit])
                            .sum();
                        of.whole(sum, at)
                    })
                    .collect();
                let all = of.at(Term::call("list", all), at);
                of.two("get", all, five(of, cells), at)
            };
            let x = table(of, east_bits, &east);
            let y = table(of, north_bits, &north);
            let value = of.two("add", x, y, at);
            let alphabet = of.at(Term::text(GEOHASH), at);
            let part = Term::call("substring", vec![alphabet, value, of.whole(1, at)]);
            of.at(part.with("unit", "char"), at)
        };
        // The weights are by the place of a bit among the five, from the last.
        // Ten bits, from the first: longitude 4, latitude 4, longitude 3,
        // latitude 3, longitude 2 are the first letter; latitude 2,
        // longitude 1, latitude 1, longitude 0, latitude 0 the second.
        let first = letter(self, [0, 0, 1, 4, 16], [0, 0, 0, 2, 8]);
        let second = letter(self, [2, 8, 0, 0, 0], [1, 4, 16, 0, 0]);
        let pair = self.at(Term::call("concat", vec![first, second]), at);
        let shifts = (0..6).map(|i| self.whole(1 << (25 - 5 * i), at)).collect();
        let shifts = self.at(Term::call("list", shifts), at);
        let pairs = Term::call("list_map", vec![shifts])
            .with("as", element)
            .with("do", pair);
        let pairs = self.at(pairs, at);
        let nothing = self.at(Term::text(""), at);
        let all = self.two("join", pairs, nothing, at);
        let start = self.whole(0, at);
        let count = self.whole(letters, at);
        let hash = Term::call("substring", vec![all, start, count]).with("unit", "char");
        let hash = self.at(hash, at);
        let term = self.where_known(call, cols, within, hash, vec![lat, lon], None);
        Some((term, Ty::Str))
    }

    /// `[[0, A], [1, B]]`: each flag's bit and name.
    pub(super) fn flags(&self, call: &Call, parameter: &str) -> Option<Flags> {
        let mut flags = Flags::new();
        for pair in call.get(parameter)?.elements() {
            let [bit, name] = <[Arg; 2]>::try_from(pair.elements()).ok()?;
            let written = |a: &Arg| {
                a.literal(self.query).or_else(|| match &a.expr {
                    Some(ast::Expr::Number(n)) => {
                        Some(super::text::text(self.query, n.syntax()).to_owned())
                    }
                    _ => None,
                })
            };
            let bit: u32 = written(&bit)?.parse().ok()?;
            let name = written(&name)?;
            if bit > 63 || name.is_empty() || flags.iter().any(|(b, n)| *b == bit || *n == name) {
                return None;
            }
            flags.push((bit, name));
        }
        flags.sort();
        (!flags.is_empty()).then_some(flags)
    }

    /// A number whose bits are read: the value where it fits in 64 bits, and
    /// the test that it does.
    pub(super) fn bit_field(&mut self, call: &Call, cols: &Columns) -> Option<BitField> {
        let at = call.at;
        let read = self.input(call, cols, "field")?;
        let number = self.at(Term::call("cast", vec![read.again()]).with("to", "int"), at);
        let digits = text_test(
            read.again(),
            Op::Regex(
                crate::words::Case::Exact.into(),
                Dialect::Java,
                "",
                Span::Whole,
            ),
            vec![self.at(Term::text("-?[0-9]+"), at)],
            Truth::False,
        );
        let fits = self.at(Predicate::present(number.again()), at);
        let digits = self.at(digits, at);
        let known = self.at(Predicate::all(vec![digits, fits]), at);
        Some(BitField {
            read,
            number,
            known,
        })
    }

    /// Whether a bit of a number is set.
    pub(super) fn bit(&self, number: &Term, bit: u32, at: ByteSpan) -> Predicate {
        // The highest of the 64 is that of the least number there is.
        let mask = 1_i64.checked_shl(bit).unwrap_or_default();
        let both = self.two("bit_and", number.again(), self.whole(mask, at), at);
        let zero = self.whole(0, at);
        let none = self.holds(both, Op::Eq(None), zero, at);
        self.at(Predicate::not(none), at)
    }

    /// The names of the flags that are set, from the lowest bit on.
    pub(super) fn set_flags(&self, number: &Term, flags: &Flags, at: ByteSpan) -> Term {
        let names = flags
            .iter()
            .map(|(bit, name)| {
                let name = self.at(Term::text(name), at);
                let of = Term::choose(vec![(self.bit(number, *bit, at), name)], None);
                self.at(of, at)
            })
            .collect();
        self.at(Term::call("list", names), at)
    }

    fn flags_text(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "flagNames", "separator", "as"]) {
            return None;
        }
        let at = call.at;
        let flags = self.flags(call, "flagNames")?;
        let separator = match call.get("separator") {
            Some(s) => s.literal(self.query)?,
            None => " ".to_owned(),
        };
        let bits = self.bit_field(call, cols)?;
        let names = self.set_flags(&bits.number, &flags, at);
        let separator = self.at(Term::text(&separator), at);
        let text = self.two("join", names, separator, at);
        let term = self.where_known(call, cols, bits.known, text, vec![bits.read], None);
        Some((term, Ty::Str))
    }
}

/// The number that a function of the flags reads.
pub(super) struct BitField {
    /// The field as it is.
    pub read: Term,
    /// As a whole number.
    pub number: Term,
    /// Whether it is one that 64 bits hold.
    pub known: Predicate,
}
