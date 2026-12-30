//! The functions of numbers and of formats: `round()`, `parseInt()`, `math:*`,
//! `duration()`, `subnet()`, `geohash()`, `geography:distance()`,
//! `bitfield:extractFlagsAsString()`, `shannonEntropy()` and `format()`.
//!
//! Where a function's page says nothing of an input, or a module cannot
//! compute what it says, that input gets a box and the others their value.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{
    Choice, Constant, Json, Op, Predicate, Term, Value as _, Why, list, object, text,
};
use crate::profile::Given;
use crate::words::{Case, Depends, Dialect, Repeats, Span, Truth};

use super::expr::Ty;
use super::filter::text_test;
use super::values::Claim;
use super::values::simple;
use super::{Columns, Lowerer};
use opentide_cql::reading::{Arg, Call};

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

/// One `%` of a format.
struct Specifier {
    /// Which field, from 0, where it says so.
    index: Option<usize>,
    flags: String,
    width: Option<u32>,
    precision: Option<u32>,
    /// What stands before the type: `h`, `l`.
    length: String,
    kind: char,
}

/// The characters at the start that meet a test, and the text after them.
fn leading(of: &str, meets: impl Fn(char) -> bool) -> (&str, &str) {
    let end = of.find(|c| !meets(c)).unwrap_or(of.len());
    of.split_at_checked(end).unwrap_or((of, ""))
}

/// Reads what follows a `%`, and gives the text after it.
fn specifier(of: &str) -> Option<(Specifier, &str)> {
    let digit = |c: char| c.is_ascii_digit();
    let (number, after) = leading(of, digit);
    let (index, rest) = match after.strip_prefix('$') {
        Some(after) => (Some(number.parse::<usize>().ok()?.checked_sub(1)?), after),
        None => (None, of),
    };
    let (flags, rest) = leading(rest, |c| matches!(c, '-' | '+' | ' ' | '#' | '0' | ','));
    let (width, rest) = leading(rest, digit);
    let width = match width {
        "" => None,
        n => Some(n.parse().ok()?),
    };
    let (precision, rest) = match rest.strip_prefix('.') {
        Some(after) => {
            let (number, after) = leading(after, digit);
            // A bare point is a precision of 0.
            let number = if number.is_empty() { "0" } else { number };
            (Some(number.parse().ok()?), after)
        }
        None => (None, rest),
    };
    let (length, rest) = leading(rest, |c| matches!(c, 'h' | 'l'));
    let kind = rest.chars().next()?;
    let of = Specifier {
        index,
        flags: flags.to_owned(),
        width,
        precision,
        length: length.to_owned(),
        kind,
    };
    Some((of, rest.get(kind.len_utf8()..)?))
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

impl Lowerer<'_> {
    /// The value of a call of the functions of this module. [`Claim::Other`] is a call that
    /// is not of them, `Mine(None)` one that is and is not lowered as written.
    pub(super) fn numbered(&mut self, call: &Call, cols: &Columns) -> Claim {
        let made = match call.name.as_str() {
            // The functions that the profile writes as one expression.
            name if name.starts_with("math:") && self.by_row(call) => {
                return Claim::Mine(self.row_value(call, cols));
            }
            "round" => self.round(call, cols),
            // Both are rounded down first.
            "math:mod" => self
                .two_numbers(call, cols, "modulo", "field", "divisor", true)
                .map(|term| (term.with("result", "floor"), Ty::Num)),
            "math:pow" => self
                .two_numbers(call, cols, "pow", "field", "exponent", false)
                .map(|term| (term, Ty::Num)),
            "math:arctan2" => self
                .two_numbers(call, cols, "atan2", "y", "x", false)
                .map(|term| (term, Ty::Num)),
            "parseInt" => self.parse_int(call, cols),
            "shannonEntropy" => self.shannon_entropy(call, cols).map(|term| (term, Ty::Num)),
            "duration" => self.duration(call),
            "format" => self.format(call, cols),
            "subnet" => self.subnet(call, cols),
            "geohash" => self.geohash(call, cols),
            "geography:distance" => self.distance(call, cols),
            "bitfield:extractFlagsAsString" => self.flags_text(call, cols),
            _ => return Claim::Other,
        };
        Claim::Mine(self.placed(made, call))
    }

    /// `duration()`: the milliseconds it writes.
    fn duration(&mut self, call: &Call) -> Option<(Term, Ty)> {
        if !call.only(&["duration", "as"]) {
            return None;
        }
        let of = call.literal("duration")?;
        Some((self.constant_millis(&of, call.at)?, Ty::Num))
    }

    fn round(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let unnamed = call.literal("field").is_some_and(|field| field.is_empty());
        if !call.only(&["field", "how", "as"]) || unnamed {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let value = self.numeric(value, Ty::Any, call.at);
        let how = match call.get("how") {
            Some(how) => how.literal()?.to_ascii_lowercase(),
            None => "round".to_owned(),
        };
        let term = match how.as_str() {
            "round" => Term::call("round", vec![value]).with(
                "half",
                Choice::open(&self.profile.unknown("round_half"), "up", "away"),
            ),
            "floor" => Term::call("floor", vec![value]),
            "ceil" => Term::call("ceil", vec![value]),
            _ => return None,
        };
        Some((term, Ty::Num))
    }

    fn two_numbers(
        &mut self,
        call: &Call,
        cols: &Columns,
        function: &str,
        first: &str,
        second: &str,
        down: bool,
    ) -> Option<Term> {
        if !call.only(&[first, second, "as"]) {
            return None;
        }
        let mut terms = Vec::new();
        for parameter in [first, second] {
            let value = self.input(call, cols, parameter)?;
            let value = self.numeric(value, Ty::Any, call.at);
            terms.push(if down {
                self.at(Term::call("floor", vec![value]), call.at)
            } else {
                value
            });
        }
        Some(Term::call(function, terms))
    }

    /// `parseInt()` in base 10. A module has no function that reads the digits
    /// of another base, and 16 is the default.
    fn parse_int(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let radix = match call.get("radix") {
            None => 16,
            Some(radix) => radix.literal()?.parse::<u8>().ok()?,
        };
        let little = match call.get("endian") {
            None => false,
            Some(endian) => match endian.literal()?.as_str() {
                "little" => true,
                "big" => false,
                _ => return None,
            },
        };
        if !call.only(&["field", "radix", "as", "endian"]) || (little && radix != 16) {
            return None;
        }
        if radix != 10 {
            return self.digits(call, cols, radix, little).map(|t| (t, Ty::Num));
        }
        let mut cases = Vec::new();
        for (pattern, signed) in [("^[0-9]+$", false), ("^-[0-9]+$", true)] {
            let tested = self.input(call, cols, "field")?;
            let value = self.input(call, cols, "field")?;
            let test = self.matches(tested, pattern, call.at);
            let cast = self.at(Term::call("cast", vec![value]).with("to", "int"), call.at);
            let cast = if signed {
                let none = self.at(Term::constant(Constant::Missing), call.at);
                let either = Term::open(&self.profile.unknown("parse_int_sign"), none, cast);
                self.at(either, call.at)
            } else {
                cast
            };
            cases.push((test, cast));
        }
        Some((Term::choose(cases, None), Ty::Num))
    }

    /// Whether a value has the form of an exact expression.
    /// The number that digits of another base than 10 write: the sum of each
    /// digit's place in the alphabet times the weight of where it stands.
    fn digits(&mut self, call: &Call, cols: &Columns, radix: u8, little: bool) -> Option<Term> {
        let at = call.at;
        let alphabet = "0123456789abcdefghijklmnopqrstuvwxyz";
        let (alphabet, _) = alphabet
            .split_at_checked(usize::from(radix))
            .filter(|_| radix >= 2)?;
        let last = alphabet.chars().next_back()?;
        let class = if last.is_ascii_digit() {
            format!("[0-{last}]")
        } else {
            format!("[0-9a-{last}A-{}]", last.to_ascii_uppercase())
        };
        // The weights that fit a number, from the last digit on.
        let mut weights = vec![1_i64];
        while let Some(more) = weights
            .last()
            .and_then(|w| w.checked_mul(i64::from(radix) * i64::from(radix)))
            .map(|w| w / i64::from(radix))
        {
            weights.push(more);
        }
        let prefix = if radix == 16 { "(?:0x|16#)?" } else { "" };
        let pattern = if little {
            // Pairs of digits, the last first; a digit that is not of a pair
            // has no place the page says.
            weights.truncate(weights.len() / 2 * 2);
            for pair in weights.chunks_mut(2) {
                pair.reverse();
            }
            format!("^{prefix}((?:{class}{{2}}){{1,{}}})$", weights.len() / 2)
        } else {
            format!("^{prefix}0*({class}{{1,{}}})$", weights.len())
        };
        let mut text = || {
            let read = self.input(call, cols, "field")?;
            Some(self.at(Term::call("cast", vec![read]).with("to", "string"), at))
        };
        let (tested, taken, rest) = (text()?, text()?, text()?);
        let captured = Term::call("capture", vec![taken])
            .with("pattern", pattern.as_str())
            .with("dialect", "java")
            .with("group", 1_u32)
            .with("case", "exact");
        let lower = Term::call("lower", vec![self.at(captured, at)]).with("case", "ascii");
        let mut digits = self.at(lower, at);
        if !little {
            digits = self.at(Term::call("reverse", vec![digits]), at);
        }
        let element = "$place";
        let of = |i: i64| {
            let index = self.whole(i, at);
            let element = self.at(Term::element(element), at);
            self.at(Term::call("get", vec![element, index]), at)
        };
        let one = self.whole(1, at);
        let digit = self.at(
            Term::call("substring", vec![digits, of(0), one]).with("unit", "char"),
            at,
        );
        let alphabet = self.at(Term::text(alphabet), at);
        let digit = self.at(Term::call("index_of", vec![alphabet, digit]), at);
        let value = self.at(Term::call("multiply", vec![digit, of(1)]), at);
        let places = (0_i64..)
            .zip(&weights)
            .map(|(i, w)| {
                let pair = vec![self.whole(i, at), self.whole(*w, at)];
                self.at(Term::call("list", pair), at)
            })
            .collect();
        let places = self.at(Term::call("list", places), at);
        let values = Term::call("list_map", vec![places])
            .with("as", element)
            .with("do", value);
        let sum = self.at(Term::call("list_sum", vec![self.at(values, at)]), at);
        // The engine's numbers may not hold more digits exactly.
        let short = self.matches(tested, &pattern, at);
        let other = self.matches(rest, &format!("^-?{prefix}{class}+$"), at);
        let unsaid = self.at(Term::any(&self.profile.unknown("parse_int_range")), at);
        Some(Term::choose(vec![(short, sum), (other, unsaid)], None))
    }

    /// A function that the profile writes as one expression.
    pub(super) fn row_value(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let row = self.profile.row("function", &call.name)?;
        let primary = call
            .function()
            .and_then(opentide_cql::catalog::Function::unnamed_parameter)
            .map(|p| p.name.clone())
            .filter(|name| name != "as");
        let names: Vec<&str> = primary.iter().map(String::as_str).chain(["as"]).collect();
        if !call.only(&names) {
            return None;
        }
        let mut given = Vec::new();
        if let Some(primary) = &primary {
            // A list of one field is that field. More than one is for a row
            // that reads them all, or it does not fill.
            for value in call.get(primary)?.elements() {
                let term = self.field_or_value(&value, cols, primary);
                given.push(Given { term, test: None });
            }
        }
        let filled: Json = row.fill(&given)?;
        let ty = match call.name.as_str() {
            "urlDecode" => Ty::Str,
            _ => Ty::Num,
        };
        Some((self.at(Term::from_json(filled), call.at), ty))
    }

    /// The network of an IPv4 address, written as `192.168.10.0/23`.
    fn subnet(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "bits", "as"]) {
            return None;
        }
        let at = call.at;
        let bits: u32 = call.literal("bits")?.parse().ok()?;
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
            let name = call.literal(parameter)?;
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
            Some(p) => p.literal()?.parse::<i64>().ok()?,
        };
        if !(1..=12).contains(&letters) {
            return None;
        }
        let coordinate = |of: &mut Self, parameter: &str, default: &str| {
            let name = match call.get(parameter) {
                Some(field) => field.literal()?,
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
            let bit: u32 = bit.literal()?.parse().ok()?;
            let name = name.literal()?;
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
            Some(s) => s.literal()?,
            None => " ".to_owned(),
        };
        let bits = self.bit_field(call, cols)?;
        let names = self.set_flags(&bits.number, &flags, at);
        let separator = self.at(Term::text(&separator), at);
        let text = self.two("join", names, separator, at);
        let term = self.where_known(call, cols, bits.known, text, vec![bits.read], None);
        Some((term, Ty::Str))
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

    /// Texts put one after another.
    fn join_parts(&self, mut parts: Vec<Term>, at: ByteSpan) -> Term {
        if parts.len() == 1 {
            return parts.remove(0);
        }
        self.at(Term::call("concat", parts), at)
    }

    /// The text there is before a `%`, as a part.
    fn flush(&self, plain: &mut String, parts: &mut Vec<Term>, at: ByteSpan) {
        if !plain.is_empty() {
            parts.push(self.at(Term::text(plain), at));
            plain.clear();
        }
    }

    /// `format()`, for texts, whole numbers and numbers with decimals.
    pub(super) fn format(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["format", "field", "as"]) || !call.all("field").iter().all(simple) {
            return None;
        }
        let format = call.literal("format")?;
        let fields = call.all("field");
        let mut next = 0;
        let mut read = vec![false; fields.len()];
        let mut parts = Vec::new();
        let mut plain = String::new();
        let mut rest = format.as_str();
        while let Some(c) = rest.chars().next() {
            rest = rest.get(c.len_utf8()..)?;
            if c != '%' {
                plain.push(c);
                continue;
            }
            let (of, after) = specifier(rest)?;
            rest = after;
            let bare = of.index.is_none()
                && of.flags.is_empty()
                && of.width.is_none()
                && of.precision.is_none()
                && of.length.is_empty();
            match of.kind {
                '%' if bare => plain.push('%'),
                'n' if bare => plain.push('\n'),
                _ => {
                    self.flush(&mut plain, &mut parts, call.at);
                    let index = of.index.unwrap_or(next);
                    if of.index.is_none() {
                        next += 1;
                    }
                    let field = fields.get(index)?;
                    *read.get_mut(index)? = true;
                    let name = field.literal()?;
                    let (value, numeric) = self.read(&name, cols, field.at);
                    parts.push(self.formatted(&of, value, numeric, call.at)?);
                }
            }
        }
        // A field that no `%` reads is a query the vendor does not explain.
        if !read.iter().all(|r| *r) {
            return None;
        }
        self.flush(&mut plain, &mut parts, call.at);
        if parts.is_empty() {
            parts.push(self.at(Term::text(""), call.at));
        }
        if parts.iter().all(|p| p.as_constant().is_some()) {
            return Some((self.join_parts(parts, call.at), Ty::Str));
        }
        Some((self.with_nulls(parts, call.at), Ty::Str))
    }

    /// Parts one after another, where one may be null: that is no text at all,
    /// a text without the part, or one with the word.
    fn with_nulls(&self, parts: Vec<Term>, at: ByteSpan) -> Term {
        let why = self.profile.unknown("format_missing");
        let mut readings = vec![Term::call(
            "concat",
            parts.iter().map(Term::again).collect(),
        )];
        for null in ["", "null"] {
            let parts = parts.iter().map(Term::again).collect();
            readings.push(Term::call("concat", parts).with("missing", null));
        }
        let readings = readings
            .into_iter()
            .map(|r| self.at(r, at).json())
            .collect();
        Term::from_json(object(vec![
            ("open", list(readings)),
            ("id", text(&why.id)),
            ("reason", text(&why.reason)),
        ]))
    }

    /// A field as one `%` writes it. A value that is not what the type asks
    /// for is missing.
    fn formatted(&self, of: &Specifier, value: Term, numeric: bool, at: ByteSpan) -> Option<Term> {
        let has = |flag: char| of.flags.contains(flag);
        let ty = if numeric { Ty::Num } else { Ty::Any };
        let whole = |value: Term| {
            let number = self.numeric(value, ty, at);
            let int = Term::call("cast", vec![number])
                .with("to", "int")
                .with("fraction", "missing");
            self.at(int, at)
        };
        // The width counts the sign, and a module's the digits only. Blanks on
        // the left are not a thing a module can say.
        let padded = |of_: &Self, term: Term, signed: Option<Term>| match (of.width, signed) {
            (None, _) => Some(term),
            (Some(width), None) if has('0') => Some(term.with("width", width)),
            (Some(width), Some(number)) if has('0') => {
                let zero = of_.at(Term::constant(Constant::Int(0)), at);
                let below = Predicate::test(number, Op::Lt, vec![zero], Truth::False);
                let short = term.again().with("width", width.saturating_sub(1).max(1));
                let cases = vec![(of_.at(below, at), of_.at(short, at))];
                let long = of_.at(term.with("width", width), at);
                Some(Term::choose(cases, Some(long)))
            }
            _ => None,
        };
        let term = match of.kind {
            's' => {
                // `,` groups digits, and a text has none.
                if of.width.is_some() || of.flags.chars().any(|f| f != ',') {
                    return None;
                }
                match of.precision {
                    None => return Some(value),
                    Some(most) => {
                        let zero = self.at(Term::constant(Constant::Int(0)), at);
                        let most = self.at(Term::constant(Constant::Int(most.into())), at);
                        Term::call("substring", vec![value, zero, most]).with("unit", "utf16")
                    }
                }
            }
            'd' | 'i' if of.precision.is_none() && of.flags.chars().all(|f| ",0".contains(f)) => {
                let term = Term::call("format_number", vec![whole(value.again())]);
                if has(',') {
                    if of.width.is_some() {
                        return None;
                    }
                    term.with("separator", ",")
                } else {
                    let number = whole(value.again());
                    padded(self, term, Some(number))?
                }
            }
            'x' | 'X' if of.precision.is_none() && of.flags.chars().all(|f| f == '0') => {
                let negative = match of.length.as_str() {
                    "" | "l" | "ll" => "complement_64",
                    _ => return None,
                };
                let term = Term::call("format_number", vec![whole(value)])
                    .with("base", 16_u32)
                    .with("negative", negative)
                    .with("case", if of.kind == 'X' { "upper" } else { "lower" });
                padded(self, term, None)?
            }
            _ => return None,
        };
        Some(self.at(term, at))
    }

    /// `shannonEntropy()`: the sum, over the different characters of a text,
    /// of `p * log2(1 / p)`, where `p` is the share of the text that one is.
    pub(super) fn shannon_entropy(&mut self, call: &Call, cols: &Columns) -> Option<Term> {
        if !call.only(&["field", "as"]) {
            return None;
        }
        let at = call.at;
        let field = call.literal("field")?;
        let read = self.read(&field, cols, at).0;
        let text = self.at(Term::call("cast", vec![read]).with("to", "string"), at);
        let characters = Term::call("capture", vec![text.again()])
            .with("pattern", "(?s).")
            .with("dialect", "java")
            .with("group", 0_u32)
            .with("case", "exact")
            .with("all", true);
        let characters = self.at(characters, at);
        let (one, other) = (self.name("character"), self.name("character"));
        let element = |of: &Self, name: &str| of.at(Term::element(name), at);
        let same = Predicate::test(
            element(self, &other),
            Op::Eq(Some(Case::Exact.into())),
            vec![element(self, &one)],
            Truth::False,
        );
        let same = self.at(same, at);
        let these = Term::call("list_filter", vec![characters.again()])
            .with("as", other.as_str())
            .with("where", same);
        let count = self.at(Term::call("size", vec![self.at(these, at)]), at);
        let all = self.at(Term::call("size", vec![characters.again()]), at);
        let share = Term::call("divide", vec![count.again(), all.again()]).with("result", "real");
        let inverse = Term::call("divide", vec![all, count]).with("result", "real");
        let bits = Term::call("log", vec![self.at(inverse, at)]).with("base", 2_u32);
        let part = Term::call("multiply", vec![self.at(share, at), self.at(bits, at)]);
        let distinct = self.at(Term::call("list_distinct", vec![characters]), at);
        let parts = Term::call("list_map", vec![distinct])
            .with("as", one.as_str())
            .with("do", self.at(part, at));
        let sum = self.at(Term::call("list_sum", vec![self.at(parts, at)]), at);
        // What a character is beyond ASCII, and what an empty text gives, no
        // page says.
        let beyond = self.found(text.again(), r"[^\x00-\x7F]", at);
        let empty = self.at(Term::text(""), at);
        let none = Predicate::test(text, Op::Eq(None), vec![empty], Truth::False);
        let none = self.at(none, at);
        let bytes = self.at(Term::any(&self.profile.unknown("entropy_unit")), at);
        let nothing = self.at(Term::any(&self.profile.unknown("entropy_empty")), at);
        Some(Term::choose(
            vec![(beyond, bytes), (none, nothing)],
            Some(sum),
        ))
    }
}
