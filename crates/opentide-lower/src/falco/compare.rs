//! A comparison of a condition as a test. What each operator does with each
//! type and with several values is `filter_compare.cpp` and
//! `sinsp_filtercheck*.cpp`; the profile says it row by row.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees; `crate::seal` checks
//! what comes out

use std::net::IpAddr;

use opentide_core::ByteSpan;
use opentide_falco::expr::{Expr, Span, unescape_str};

use super::field::{Cannot, Many, Operand, Ty};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Sort, allowed, comparable, is_order, join_in, operator_in, sign_in, takes_list, text_in,
};
use super::number::{digits, letters, whole_number};
use super::{Text as Written, Work, pattern};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_find;
use crate::form::{Argument, Constant, Op, Predicate, Term, Why};
use crate::words::{As, Case, Dialect, Elements, Quantor, Span as Over, Truth, Wildcards};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::find;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

/// How many items one comparison may take from its lists.
const MAX_ITEMS: usize = 20_000;

/// What a test does with one value.
#[derive(Clone, Copy)]
enum Test {
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
    Prefix,
    Suffix,
    Contains(Case),
    Glob(Case),
    Regex(Case, &'static str),
    Cidr,
}

impl Test {
    fn op(self) -> Op {
        match self {
            Self::Eq => Op::Eq(None),
            Self::Lt => Op::Lt,
            Self::Le => Op::Le,
            Self::Gt => Op::Gt,
            Self::Ge => Op::Ge,
            Self::Prefix => Op::Prefix(Case::Exact.into()),
            Self::Suffix => Op::Suffix(Case::Exact.into()),
            Self::Contains(case) => Op::Contains(case.into()),
            Self::Glob(case) => Op::Glob(case.into(), Wildcards::StarMark),
            Self::Regex(case, flags) => Op::Regex(case.into(), Dialect::Re2, flags, Over::Whole),
            Self::Cidr => Op::Cidr,
        }
    }
}

/// How the values of a comparison are put together.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Join {
    /// One of them, or more: `in`, and `anyof`.
    Any,
    All,
    /// Exactly one: `oneof`.
    One,
}

/// A test before its values.
#[derive(Clone, Copy)]
struct How {
    test: Test,
    negated: bool,
    join: Join,
    elements: Option<Elements>,
    converted: Option<As>,
}

impl How {
    fn of(&self, tested: Term, values: Vec<Term>) -> Predicate {
        let mut made = Predicate::test(tested, self.test.op(), values, Truth::False);
        if self.join == Join::All {
            made = made.matching(Quantor::All);
        }
        if let Some(elements) = self.elements {
            made = made.elements(elements);
        }
        if let Some(converted) = self.converted {
            made = made.converted(converted);
        }
        if self.negated {
            made = made.negated();
        }
        made
    }
}

/// An operator without its modifier.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// `contains`, or `icontains`, which takes `A` to `Z` in either case.
    Contains(bool),
    Starts,
    Ends,
    HexContains,
    HexStarts,
    /// `glob`, or `iglob`.
    Glob(bool),
    Regex,
    /// `pmatch`.
    Under,
    In,
    Intersects,
}

/// An operator with its modifier.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Operator {
    pub sign: Sign,
    pub modifier: Option<Join>,
}

#[verus_verify]
impl Operator {
    /// An operator as a condition has it: `startswith anyof`.
    #[verus_spec(r =>
        ensures
            r == operator_in(op@),
    )]
    fn read(op: &str) -> Option<Self> {
        let (base, modifier) = cut(op);
        let modifier = match modifier {
            None => None,
            Some(of) => Some(Join::read(of.as_str())?),
        };
        let sign = Sign::read(base.as_str())?;
        Some(Self { sign, modifier })
    }
}

/// An operator before and after its first blank.
#[verus_spec(r =>
    ensures
        match find(op@, " "@, 0) {
            Some(at) => r.0@ == op@.take(at as int) && (r.1 matches Some(of) && of@ == op@.skip(at as int + 1)),
            None => r.0@ == op@ && r.1 is None,
        },
)]
fn cut(op: &str) -> (String, Option<String>) {
    let mut base = String::new();
    let mut modifier: Option<String> = None;
    proof! { assert(op@.take(0) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == op@,
            is_cut(op@.take(iter.index() as int), base@, text_in(modifier)),
    ))]
    for c in op.chars() {
        proof_decl! { let ghost (n, head, tail) = (iter.index() as int, base@, text_in(modifier)); }
        match &mut modifier {
            Some(of) => of.push(c),
            None if c == ' ' => modifier = Some(String::new()),
            None => base.push(c),
        }
        proof! {
            let (before, now) = (op@.take(n), op@.take(n + 1));
            assert(now =~= before.push(c));
            match tail {
                Some(of) => {
                    assert(now =~= head + seq![' '] + of.push(c));
                },
                None => {
                    assert(now =~= head.push(c));
                    if c == ' ' {
                        assert(now =~= head + seq![' '] + Seq::<char>::empty());
                    }
                },
            }
        }
    }
    proof! {
        assert(op@.take(op@.len() as int) =~= op@);
        lemma_cut(op@, base@, text_in(modifier));
    }
    (base, modifier)
}

#[verus_verify]
impl Join {
    #[verus_spec(r =>
        ensures
            r == join_in(of@),
    )]
    fn read(of: &str) -> Option<Self> {
        if of == "anyof" {
            Some(Self::Any)
        } else if of == "allof" {
            Some(Self::All)
        } else if of == "oneof" {
            Some(Self::One)
        } else {
            None
        }
    }
}

#[verus_verify]
impl Sign {
    #[verus_spec(r =>
        ensures
            r == sign_in(base@),
    )]
    fn read(base: &str) -> Option<Self> {
        let of = if base == "=" || base == "==" {
            Self::Eq
        } else if base == "!=" {
            Self::Ne
        } else if base == "<" {
            Self::Lt
        } else if base == "<=" {
            Self::Le
        } else if base == ">" {
            Self::Gt
        } else if base == ">=" {
            Self::Ge
        } else if base == "contains" {
            Self::Contains(false)
        } else if base == "icontains" {
            Self::Contains(true)
        } else if base == "startswith" {
            Self::Starts
        } else if base == "endswith" {
            Self::Ends
        } else if base == "bcontains" {
            Self::HexContains
        } else if base == "bstartswith" {
            Self::HexStarts
        } else if base == "glob" {
            Self::Glob(false)
        } else if base == "iglob" {
            Self::Glob(true)
        } else if base == "regex" {
            Self::Regex
        } else if base == "pmatch" {
            Self::Under
        } else if base == "in" {
            Self::In
        } else if base == "intersects" {
            Self::Intersects
        } else {
            return None;
        };
        Some(of)
    }

    /// Whether libsinsp compares values of a type so.
    #[verus_spec(r =>
        ensures
            r == comparable(self, ty),
    )]
    fn compares(self, ty: Ty) -> bool {
        let equality = matches!(self, Self::Eq | Self::Ne | Self::In | Self::Intersects);
        match ty {
            Ty::Text | Ty::Unknown => !matches!(self, Self::HexContains | Self::HexStarts),
            Ty::Number { .. } | Ty::Port => equality || self.orders(),
            Ty::Bool | Ty::Address | Ty::Network => equality,
            Ty::Bytes => {
                equality
                    || matches!(
                        self,
                        Self::Contains(false)
                            | Self::Starts
                            | Self::Ends
                            | Self::HexContains
                            | Self::HexStarts
                    )
            }
        }
    }

    #[verus_spec(r =>
        ensures
            r == is_order(self),
    )]
    fn orders(self) -> bool {
        matches!(self, Self::Lt | Self::Le | Self::Gt | Self::Ge)
    }
}

#[verus_verify]
impl Operator {
    /// Whether it takes a list: one with a modifier does too.
    #[verus_spec(r =>
        ensures
            r == takes_list(self),
    )]
    fn listed(self) -> bool {
        self.modifier.is_some() || matches!(self.sign, Sign::In | Sign::Intersects | Sign::Under)
    }

    /// Whether Falco compares a side of this type and this many values with
    /// constants so.
    #[verus_spec(r =>
        ensures
            forall|sort: Sort| sort.ty == ty && sort.many == many ==> r == #[trigger] allowed(self, sort),
    )]
    fn allows(self, ty: Ty, many: Many) -> bool {
        let sign = self.sign;
        let equality = matches!(sign, Sign::Eq | Sign::Ne | Sign::In);
        let fits = match many {
            Many::List => matches!(sign, Sign::In | Sign::Intersects),
            Many::Ends => equality || (sign.orders() && matches!(ty, Ty::Port)),
            Many::One | Many::Ancestors | Many::Nets => true,
        };
        let plain = matches!(sign, Sign::In | Sign::Intersects | Sign::Under) || sign.orders();
        sign.compares(ty) && fits && !(self.modifier.is_some() && plain)
    }
}

verus! {

/// Whether a text is these two with a blank between them, or the first alone,
/// and that has none.
spec fn is_cut(of: Text, base: Text, modifier: Option<Text>) -> bool {
    &&& forall|i: int| 0 <= i < base.len() ==> base[i] != ' '
    &&& of == match modifier {
        Some(modifier) => base + seq![' '] + modifier,
        None => base,
    }
}

/// That is where the first blank is.
proof fn lemma_cut(of: Text, base: Text, modifier: Option<Text>)
    requires
        is_cut(of, base, modifier),
    ensures
        match find(of, " "@, 0) {
            Some(at) => base == of.take(at as int) && modifier == Some(of.skip(at as int + 1)),
            None => base == of && modifier is None,
        },
{
    reveal_strlit(" ");
    assert(" "@ =~= seq![' ']);
    lemma_find(of, ' ', 0);
    if let Some(modifier) = modifier {
        let n = base.len() as int;
        assert(of[n] == ' ');
        assert forall|i: int| 0 <= i < n implies of[i] != ' ' by {
            assert(of[i] == base[i]);
        }
        let at = find(of, " "@, 0)->0;
        assert(at == n);
        assert(of.take(n) =~= base);
        assert(of.skip(n + 1) =~= modifier);
    }
}

} // verus!
const NAMES: [&str; 4] = ["fd.cip.name", "fd.sip.name", "fd.lip.name", "fd.rip.name"];

fn is_name(operand: &Operand) -> bool {
    operand.field.as_deref().is_some_and(|f| NAMES.contains(&f))
}

/// A whole number that a field holds, where the MIR has room for it: one of 64
/// bits without a sign may be past what it has.
fn number(value: &str, signed: bool, bits: u8) -> Result<Term, Why> {
    let n = whole_number(value, signed, bits).ok_or(Why::Closed)?;
    i64::try_from(n)
        .map(|n| Term::constant(Constant::Int(n)))
        .map_err(|_| Why::Unsupported)
}

/// A value as the type of its field reads it.
///
/// # Errors
///
/// `Closed` where Falco refuses it.
fn constant(value: &str, ty: Ty) -> Result<Term, Why> {
    let of = match ty {
        Ty::Text | Ty::Bytes | Ty::Unknown => return Ok(Term::text(value)),
        Ty::Number { signed, bits } => return number(value, signed, bits),
        Ty::Port => {
            let past = i64::from(i32::MAX);
            match digits(&letters(value), 0).and_then(|n| i64::try_from(n).ok()) {
                Some(n) if n <= past => Constant::Int(n % 0x1_0000),
                _ => return Err(Why::Closed),
            }
        }
        Ty::Bool => match value {
            "true" => Constant::Bool(true),
            "false" => Constant::Bool(false),
            _ => return Err(Why::Closed),
        },
        Ty::Address => {
            address(value).ok_or(Why::Closed)?;
            Constant::Ip(value.to_owned())
        }
        Ty::Network => {
            let (of, length) = value.split_once('/').ok_or(Why::Closed)?;
            let most = if address(of).ok_or(Why::Closed)?.is_ipv4() {
                32
            } else {
                128
            };
            let length = length.parse::<u8>().map_err(|_| Why::Closed)?;
            if length > most {
                return Err(Why::Closed);
            }
            Constant::Text(format!("{of}/{length}"))
        }
    };
    Ok(Term::constant(of))
}

/// An address, which a point makes one of version 4.
fn address(value: &str) -> Option<IpAddr> {
    let of: IpAddr = value.parse().ok()?;
    (of.is_ipv4() == value.contains('.')).then_some(of)
}

/// The text that the hexadecimal digits of `bcontains` say.
///
/// # Errors
///
/// `Closed` where Falco refuses them, and `Unsupported` for bytes that are no
/// text.
fn unhexed(digits: &str) -> Result<String, Why> {
    let nibble = |b: &u8| {
        char::from(*b)
            .to_digit(16)
            .and_then(|d| u8::try_from(d).ok())
    };
    let mut bytes = Vec::with_capacity(digits.len() / 2);
    for pair in digits.as_bytes().chunks(2) {
        match pair {
            [high, low] => {
                let high = nibble(high).ok_or(Why::Closed)?;
                bytes.push(high << 4 | nibble(low).ok_or(Why::Closed)?);
            }
            _ => return Err(Why::Closed),
        }
    }
    String::from_utf8(bytes).map_err(|_| Why::Unsupported)
}

/// Whether a value may be the name of a list that nobody gave: no text but a
/// name, for a field that takes no text.
fn may_name_a_list(value: &str, ty: Ty) -> bool {
    let name = value.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_');
    match ty {
        Ty::Text | Ty::Bytes | Ty::Unknown => false,
        // Names of services have no underscore.
        Ty::Port => name && value.contains('_'),
        _ => name,
    }
}

fn converted(ty: Ty) -> Option<As> {
    match ty {
        Ty::Number { .. } | Ty::Port => Some(As::Number),
        Ty::Bool => Some(As::Bool),
        Ty::Address => Some(As::Ip),
        Ty::Text | Ty::Network | Ty::Bytes | Ty::Unknown => None,
    }
}

/// What the values of a field are read as for a test. Falco refuses a rule that
/// asks an operator on texts of a field of numbers, so a field of no known type
/// holds texts where one is asked, also where the log has a number for it.
fn read_as(ty: Ty, test: Test) -> Option<As> {
    let texts = matches!(
        test,
        Test::Contains(_) | Test::Prefix | Test::Suffix | Test::Glob(_) | Test::Regex(..)
    );
    if ty == Ty::Unknown && texts {
        Some(As::Str)
    } else {
        converted(ty)
    }
}

/// Whether a text that is no number may be the name of a service.
fn names_a_service(value: &str) -> bool {
    value.chars().all(|c| c.is_ascii_graphic()) && value.contains(|c: char| c.is_ascii_alphabetic())
}

/// The same comparison of a field of no known type, with its values read as the
/// type they are written as; `None` where that is a text.
fn typed(how: &How, values: &[String]) -> Option<(How, Vec<Term>)> {
    let ordered = matches!(how.test, Test::Lt | Test::Le | Test::Gt | Test::Ge);
    if values.is_empty() || !(ordered || matches!(how.test, Test::Eq)) {
        return None;
    }
    let number = Ty::Number {
        signed: true,
        bits: 64,
    };
    let types = if ordered {
        &[number][..]
    } else {
        &[number, Ty::Bool, Ty::Address, Ty::Network][..]
    };
    types.iter().find_map(|ty| {
        let terms = values.iter().map(|v| constant(v, *ty));
        let terms: Vec<Term> = terms.collect::<Result<_, _>>().ok()?;
        let test = if *ty == Ty::Network {
            Test::Cidr
        } else {
            how.test
        };
        let converted = converted(*ty);
        let how = How {
            test,
            converted,
            ..*how
        };
        Some((how, terms))
    })
}

/// What an operator and its values come to.
enum Made {
    Test(Test),
    /// Every value of the field holds it: it asks only that there is one.
    OfAny,
}

/// The test an operator makes of a field of a type, with the values it is
/// given: a pattern that the MIR reads differently is rewritten.
///
/// # Errors
///
/// `Closed` where Falco refuses it, and `Unsupported` for a pattern that is not
/// rewritten.
fn test_of(base: &str, ty: Ty, values: &mut Vec<String>) -> Result<Made, Why> {
    let test = match base {
        "=" | "==" | "!=" | "in" | "intersects" if ty == Ty::Network => Test::Cidr,
        "<" => Test::Lt,
        "<=" => Test::Le,
        ">" => Test::Gt,
        ">=" => Test::Ge,
        "contains" => Test::Contains(Case::Exact),
        "icontains" => Test::Contains(Case::Ascii),
        "startswith" => Test::Prefix,
        "endswith" => Test::Suffix,
        "glob" | "iglob" => {
            let case = if base == "glob" {
                Case::Exact
            } else {
                Case::Ascii
            };
            if values.iter().any(|v| pattern::beyond_glob(v)) {
                let made: Option<Vec<_>> = values.iter().map(|v| pattern::of_glob(v)).collect();
                *values = made.ok_or(Why::Unsupported)?;
                Test::Regex(case, "s")
            } else {
                Test::Glob(case)
            }
        }
        "regex" => {
            let made: Option<Vec<_>> = values.iter().map(|v| pattern::of_posix(v)).collect();
            *values = made.ok_or(Why::Closed)?;
            // `^` and `$` also match at line breaks in POSIX mode.
            Test::Regex(Case::Exact, "m")
        }
        "pmatch" => {
            if !matches!(ty, Ty::Text | Ty::Unknown) {
                return Err(Why::Closed);
            }
            if values.iter().any(|v| v.split('/').all(str::is_empty)) {
                return Ok(Made::OfAny);
            }
            let made: Option<Vec<_>> = values.iter().map(|v| pattern::under(v)).collect();
            *values = made.ok_or(Why::Unsupported)?;
            Test::Regex(Case::Exact, "s")
        }
        _ => Test::Eq,
    };
    Ok(Made::Test(test))
}

/// How the values of a comparison with constants are put together.
fn how(left: &Operand, base: &str, join: Join, modifier: Option<Join>, test: Test) -> How {
    let negated = base == "!=";
    How {
        test,
        negated,
        // The result is swapped after the values are put together, so what
        // `!=` asks of each value is the other way round.
        join: match (join, negated) {
            (Join::One, _) => Join::One,
            (Join::Any, true) if modifier.is_some() => Join::All,
            (Join::All, false) => Join::All,
            _ => Join::Any,
        },
        elements: match left.many {
            // It may be a list field.
            Many::One if base == "in" && left.ty == Ty::Unknown => Some(Elements::All),
            Many::One => None,
            Many::List if base == "in" => Some(Elements::All),
            Many::Ancestors if negated => Some(Elements::All),
            _ => Some(Elements::Any),
        },
        converted: read_as(left.ty, test),
    }
}

/// What stands on the right.
enum Right {
    Values(Vec<String>),
    Field(Box<Operand>),
    /// A list nobody gave.
    Unresolved(String),
}

impl Work<'_> {
    fn placed(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.session.place(at), self.session.via())
    }

    /// The box of a test that cannot be made, over what it reads.
    fn cannot(&mut self, cannot: Cannot, args: Vec<Term>, at: ByteSpan) -> Predicate {
        let mut of = cannot.0;
        of.args = args.into_iter().map(Argument::Of).collect();
        self.boxed_as(of, at)
    }

    /// `field exists`.
    pub(super) fn exists(&mut self, left: &Expr, text: Written<'_>, at: ByteSpan) -> Predicate {
        let left = match self.operand(left, 0) {
            Ok(left) => left,
            Err(cannot) => {
                let part = Term::text(text.part(at));
                return self.cannot(cannot, vec![part], at);
            }
        };
        // These are asked of the file descriptor, and are true of one that has
        // no address.
        let tested = if matches!(left.many, Many::Ends | Many::Nets) || is_name(&left) {
            Term::field("fd.type", None)
        } else {
            left.term
        };
        let mut made = Predicate::present(tested);
        if left.may_be_empty {
            made = made.with("empty_list", true);
        }
        self.placed(made, at)
    }

    /// The items of a list, those of the lists it names among them.
    fn items(&mut self, name: &str, above: &mut Vec<String>, into: &mut Vec<String>) -> bool {
        let definitions = self.definitions;
        let catalog = self.catalog;
        let items = match definitions.lists.get(name) {
            Some(items) => items,
            None => match catalog.lists.get(name) {
                Some(list) if definitions.default_rules => &list.items,
                _ => return false,
            },
        };
        self.session.used(format!("list::{name}"));
        above.push(name.to_owned());
        for item in items {
            if into.len() >= MAX_ITEMS {
                break;
            }
            if item.starts_with(['"', '\'']) {
                let bytes = unescape_str(item.as_bytes()).unwrap_or_else(|_| item.clone().into());
                into.push(String::from_utf8_lossy(&bytes).into_owned());
            } else if above.contains(item) || !self.items(item, above, into) {
                into.push(item.clone());
            }
        }
        above.pop();
        true
    }

    /// The values written between parentheses, or as a list's name.
    fn right(
        &mut self,
        of: &Expr,
        text: Written<'_>,
        in_list_position: bool,
    ) -> Result<Right, Cannot> {
        // A list's name is bare: Falco replaces its text, not a quoted one.
        let bare = |value: &str, at: &Span| text.of(*at) == value;
        let mut values = Vec::new();
        match of {
            Expr::Value(value, at) => {
                let named = bare(value, at) && self.items(value, &mut Vec::new(), &mut values);
                if !named {
                    if in_list_position && !self.definitions.complete && bare(value, at) {
                        return Ok(Right::Unresolved(value.clone()));
                    }
                    values.push(value.clone());
                } else if values.len() != 1 {
                    // Falco puts the items in the list's place, and no
                    // parentheses are around them.
                    return Err(Cannot::new("list", Why::Closed));
                }
            }
            Expr::List(items, _) => {
                for (value, at) in items {
                    if !(bare(value, at) && self.items(value, &mut Vec::new(), &mut values)) {
                        values.push(value.clone());
                    }
                }
            }
            field => return Ok(Right::Field(Box::new(self.operand(field, 0)?))),
        }
        if values.len() >= MAX_ITEMS {
            return Err(Cannot::new("list", Why::Unsupported));
        }
        Ok(Right::Values(values))
    }

    /// `field op value`.
    pub(super) fn binary(
        &mut self,
        left: &Expr,
        op: &str,
        right: &Expr,
        text: Written<'_>,
        at: ByteSpan,
    ) -> Predicate {
        let whole = || Term::text(text.part(at));
        let Some(operator) = Operator::read(op) else {
            return self.cannot(Cannot::new(op, Why::Closed), vec![whole()], at);
        };
        let base = op.split(' ').next().unwrap_or(op);
        let left = match self.operand(left, 0) {
            Ok(left) => left,
            Err(cannot) => return self.cannot(cannot, vec![whole()], at),
        };
        let right = match self.right(right, text, operator.listed()) {
            Ok(right) => right,
            Err(cannot) => return self.cannot(cannot, vec![whole()], at),
        };
        let values = match right {
            Right::Unresolved(name) => {
                let cannot = Cannot::new(&name, Why::Unresolved);
                return self.cannot(cannot, vec![left.term], at);
            }
            Right::Field(right) => return self.fields(left, base, operator, *right, at, whole()),
            Right::Values(values) => values,
        };
        if is_name(&left) {
            // Without the name in the event, the addresses the value has in
            // DNS are asked.
            let cannot = self.row_box("field", "fd.sip.name");
            let mut args = vec![left.term];
            args.extend(values.iter().map(|v| Term::text(v)));
            return self.cannot(cannot, args, at);
        }
        self.constants(left, base, operator, values, at, whole())
    }

    /// A comparison with values the condition writes.
    fn constants(
        &mut self,
        left: Operand,
        base: &str,
        operator: Operator,
        mut values: Vec<String>,
        at: ByteSpan,
        whole: Term,
    ) -> Predicate {
        if !operator.allows(left.ty, left.many) {
            return self.cannot(Cannot::new(base, Why::Closed), vec![whole], at);
        }
        // A modifier over no values is false, also `allof`.
        if operator.modifier.is_some() && values.is_empty() {
            return self.truth_of_nothing(at);
        }
        // It is asked of a listening socket and of no other.
        if left.many == Many::Nets && operator.sign == Sign::Intersects {
            let cannot = Cannot::new(base, Why::Unsupported);
            return self.cannot(cannot, vec![left.term], at);
        }
        let base = match base {
            "bcontains" | "bstartswith" => {
                match values.iter().map(|v| unhexed(v)).collect() {
                    Ok(texts) => values = texts,
                    Err(Why::Closed) => {
                        return self.cannot(Cannot::new(base, Why::Closed), vec![whole], at);
                    }
                    Err(why) => {
                        let mut args = vec![left.term];
                        args.extend(values.iter().map(|v| Term::text(v)));
                        return self.cannot(Cannot::new(base, why), args, at);
                    }
                }
                base.trim_start_matches('b')
            }
            _ => base,
        };
        let test = match test_of(base, left.ty, &mut values) {
            Ok(Made::Test(test)) => test,
            // A `pmatch` prefix with no component is over every path.
            Ok(Made::OfAny) => return self.placed(Predicate::present(left.term), at),
            Err(why) => return self.cannot(Cannot::new(base, why), vec![whole], at),
        };
        let mut terms = Vec::with_capacity(values.len());
        for value in &values {
            let term = match constant(value, left.ty) {
                Ok(term) => term,
                Err(_) if !self.definitions.complete && may_name_a_list(value, left.ty) => {
                    let cannot = Cannot::new(value, Why::Unresolved);
                    return self.cannot(cannot, vec![left.term], at);
                }
                // The host that runs Falco looks the name up.
                Err(_) if left.ty == Ty::Port && names_a_service(value) => {
                    Term::any(&self.session.profile.unknown("service_port"))
                }
                Err(why) => return self.cannot(Cannot::new(base, why), vec![whole], at),
            };
            terms.push(term);
        }
        let mut modifier = operator.modifier;
        if left.many.ignores_modifiers() && (modifier.is_some() || left.many == Many::Nets) {
            terms.truncate(1);
            modifier = None;
        }
        let how = how(&left, base, modifier.unwrap_or(Join::Any), modifier, test);
        let released = self.never_in(&left, base);
        let typed = (left.ty == Ty::Unknown)
            .then(|| typed(&how, &values))
            .flatten();
        let tested = left.term.again();
        let made = self.put_together(left, how, terms, at);
        if let Some((how, terms)) = typed {
            let why = self.session.profile.unknown("field_type");
            let left = Operand::of_no_type(tested);
            let other = self.put_together(left, how, terms, at);
            return self.placed(Predicate::open(&why, made, other), at);
        }
        if released {
            let why = self.session.profile.unknown("in_of_numbers");
            let never = self.truth_of_nothing(at);
            return self.placed(Predicate::open(&why, made, never), at);
        }
        made
    }

    /// Whether this is an `in` that released versions of Falco find no value
    /// with: they compare the length of the value too, and take it to be 0.
    fn never_in(&self, left: &Operand, base: &str) -> bool {
        match (left.many, left.ty) {
            (Many::Ends, Ty::Address) => base == "in",
            (Many::Ancestors, Ty::Number { .. }) => matches!(base, "in" | "intersects"),
            _ => false,
        }
    }

    /// The test of a field with its values.
    fn put_together(
        &mut self,
        left: Operand,
        how: How,
        terms: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        const VALUE: &str = "of";
        if how.join == Join::One {
            if terms.len() > 1 {
                return self.exactly_one(left, how, terms, at);
            }
            let one = How {
                join: Join::Any,
                ..how
            };
            return self.placed(one.of(left.term, terms), at);
        }
        if left.may_be_empty && matches!(how.elements, Some(Elements::All)) {
            // Every one of no values is in the set.
            let one = How {
                elements: None,
                ..how
            };
            let each = self.placed(one.of(Term::element(VALUE), terms), at);
            let every = self.placed(Predicate::every(left.term, VALUE, each), at);
            return self.placed(Predicate::settle(every), at);
        }
        self.placed(how.of(left.term, terms), at)
    }

    /// `oneof`: the number of values the test holds of is one.
    fn exactly_one(
        &mut self,
        left: Operand,
        how: How,
        values: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        const VALUE: &str = "value";
        let one = How {
            join: Join::Any,
            ..how
        };
        let holds = self.placed(one.of(left.term, vec![Term::element(VALUE)]), at);
        let held = Term::call("list_filter", vec![Term::call("list", values)])
            .with("as", VALUE)
            .with("where", holds);
        let count = Term::call("size", vec![held]);
        let one = vec![Term::constant(Constant::Int(1))];
        let made = Predicate::test(count, Op::Eq(None), one, Truth::False);
        self.placed(made, at)
    }

    /// `field op val(field)`.
    fn fields(
        &mut self,
        left: Operand,
        base: &str,
        operator: Operator,
        right: Operand,
        at: ByteSpan,
        whole: Term,
    ) -> Predicate {
        let member = matches!(base, "in" | "intersects");
        let allowed = !left.no_rhs
            && !right.no_rhs
            && !matches!(base, "pmatch" | "regex")
            && left.ty != Ty::Network
            && (left.ty == Ty::Unknown
                || right.ty == Ty::Unknown
                || (left.declared == right.declared && left.many == right.many))
            && operator.modifier.is_none()
            && operator.sign.compares(left.ty)
            && (member || (left.many == Many::One && right.many == Many::One));
        if !allowed {
            return self.cannot(Cannot::new(base, Why::Closed), vec![whole], at);
        }
        let test = match base {
            "<" => Test::Lt,
            "<=" => Test::Le,
            ">" => Test::Gt,
            ">=" => Test::Ge,
            "contains" => Test::Contains(Case::Exact),
            "icontains" => Test::Contains(Case::Ascii),
            "startswith" => Test::Prefix,
            "endswith" => Test::Suffix,
            // A pattern from the event may have a bracket, which the MIR's
            // glob does not read.
            "glob" | "iglob" => {
                let cannot = Cannot::new(base, Why::Unsupported);
                return self.cannot(cannot, vec![left.term, right.term], at);
            }
            _ => Test::Eq,
        };
        let how = How {
            test,
            negated: base == "!=",
            join: Join::Any,
            elements: match left.many {
                Many::List if base == "in" => Some(Elements::All),
                Many::List => Some(Elements::Any),
                _ => None,
            },
            converted: read_as(left.ty, test),
        };
        self.placed(how.of(left.term, vec![right.term]), at)
    }
}
