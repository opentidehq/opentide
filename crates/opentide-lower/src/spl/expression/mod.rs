//! The expressions of `eval` and `where`.
//!
//! Splunk's fields hold texts, and what a comparison compares is said by how
//! its sides are written: a number asks for numbers, a quoted text for texts,
//! and two fields are numbers when both read as one.
pub(in crate::spl) mod addresses;
mod among;
#[cfg(verus_keep_ghost)]
mod among_said;
mod arms;
mod bits;
mod called;
#[cfg(verus_keep_ghost)]
mod called_said;
mod calls;
pub(in crate::spl) mod captured;
mod chain;
pub(in crate::spl) mod choose;
#[cfg(verus_keep_ghost)]
mod chosen_said;
mod conditions;
mod connected;
pub(in crate::spl) mod covers;
#[cfg(verus_keep_ghost)]
mod covers_lists;
mod covers_numbers;
#[cfg(verus_keep_ghost)]
mod covers_replace;
#[cfg(verus_keep_ghost)]
pub(crate) mod doubles;
mod extreme_calls;
mod extremes;
#[cfg(verus_keep_ghost)]
mod extremes_said;
pub(super) mod finds;
mod formats;
mod included;
mod joins;
mod likes;
pub(in crate::spl) mod lines;
mod listed;
mod listed_calls;
#[cfg(verus_keep_ghost)]
pub(super) mod listed_said;
mod lists;
mod looked_calls;
#[cfg(verus_keep_ghost)]
pub(super) mod looked_said;
mod moved_calls;
#[cfg(verus_keep_ghost)]
pub(super) mod moved_said;
mod number_calls;
mod numbered;
mod numbers;
#[cfg(verus_keep_ghost)]
pub(super) mod numbers_said;
mod operators;
#[cfg(verus_keep_ghost)]
mod ordered;
mod parted;
mod points;
#[cfg(verus_keep_ghost)]
pub(super) mod reach;
mod replaced;
#[cfg(verus_keep_ghost)]
mod replaced_said;
#[cfg(verus_keep_ghost)]
pub(super) mod said;
pub(super) mod sides;
mod sums;
mod swaps;
#[cfg(verus_keep_ghost)]
mod taking;
mod text_calls;
pub(super) mod texted;
mod texts;
#[cfg(verus_keep_ghost)]
mod texts_said;
mod timed_calls;
#[cfg(verus_keep_ghost)]
mod timed_said;
mod wholes;
mod zipped_calls;
#[cfg(verus_keep_ghost)]
mod zipped_said;

pub(super) use choose::unless_empty;
pub(super) use finds::{matches, pattern};
pub(super) use formats::format_of;
pub(super) use texts::{groups, swapped};
pub(super) use timed_calls::timed;

#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::meaning::can_hold;
#[cfg(verus_keep_ghost)]
use super::meaning::values::operators::compared;
#[cfg(verus_keep_ghost)]
use super::meaning::values::typing::{Checked, answers_as_splunk, checked, column};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    Made as Meant, Ty, known, made as meant, read_before, read_values, refused, truth, unread_box,
};
#[cfg(verus_keep_ghost)]
use super::plain::Sign;
use super::plain::{Called, Expr, Read, Says};
#[cfg(verus_keep_ghost)]
use super::table::Column;
use super::table::{Kind, Table, seconds, whole};
use super::{Lowering, settled};
use crate::form::{Argument, Boxed, Constant, Json, Op, Predicate, Term, Why};
use crate::tested::{How, tested};
use crate::texts::number as parsed;
use crate::words::{As, Truth};
#[cfg(verus_keep_ghost)]
use called_said::is_proved_call;
#[cfg(verus_keep_ghost)]
use connected::{
    is_connective, lemma_all_test, lemma_any_test, lemma_made_test, lemma_not_test,
    lemma_part_smaller, lemma_test_said_asked, lemma_test_said_at, lemma_test_said_stays,
};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, column as column_at, one as alone};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
#[cfg(verus_keep_ghost)]
use points::has_no_infinite;
#[cfg(verus_keep_ghost)]
use reach::told_reach;
#[cfg(verus_keep_ghost)]
use said::{
    args_give, lemma_box_value, lemma_field_plain, lemma_one_more_arg, lemma_truth_said,
    lemma_value_at, lemma_xor_said, read_args,
};
#[cfg(verus_keep_ghost)]
use sides::typed;
use sums::Check;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::{StringSliceAdditionalSpecFns, str_slice_in_bounds};
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    decode_utf8, encode_utf8_decode_utf8, encode_utf8_valid_utf8,
    is_char_boundary_iff_not_is_continuation_byte, is_char_boundary_start_end_of_seq,
    valid_utf8_split,
};

#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::lemma_read_term;
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::times::lemma_dressed_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_worth, lemma_plain_gives, lemma_text_worth, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{constant as read_constant, term_form};

verus! {

/// The one value a test is given, as a list.
pub open spec fn one_value(value: formal::Json) -> formal::Json {
    formal::Json::List(seq![value])
}

/// The test of a term against one other, before anything is added: what is
/// undecided is false.
pub open spec fn base_test(of: formal::Json, op: Op, value: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![("test"@, of), ("op"@, formal::Json::Str(op.name())), ("values"@, one_value(value))]
            + op.says() + seq![("missing"@, Truth::False.formal())],
    )
}

/// Whether an operator reads texts.
pub open spec fn on_text(op: Op) -> bool {
    op is Prefix || op is Suffix || op is Contains || op is Glob || op is Regex || op is Word
}

/// What [`is`] makes: the test, converted to texts for an operator on texts.
pub open spec fn asks(j: formal::Json, of: formal::Json, op: Op, value: formal::Json) -> bool {
    if on_text(op) {
        put_in(base_test(of, op, value), "as"@, As::Str.formal(), j)
    } else {
        j == base_test(of, op, value)
    }
}

/// The value the module tests: the seconds of a column that is a time.
pub open spec fn as_tested(kind: Kind, v: Value) -> Value {
    if kind is Time {
        as_kind(v, crate::words::Kind::Real, Some(1_000_000_000int))
    } else {
        v
    }
}

/// The number that a text is to [`constant`]: one past every double is none.
pub open spec fn number_of(text: Seq<char>) -> Option<Value> {
    match read_number(text) {
        Some(Value::Real(bits)) if !is_finite(bits) => None,
        of => of,
    }
}

/// Whether the meaning's type of a value is one that these allow.
pub(in crate::spl) open spec fn has(types: Types, ty: Ty) -> bool {
    match ty {
        Ty::Field => types.field,
        Ty::Num => types.num,
        Ty::Str => types.text,
        Ty::Bool => false,
    }
}

/// Whether a value has no time in it.
pub(in crate::spl) open spec fn no_time(v: Value) -> bool {
    match v {
        Value::Time(_) => false,
        Value::List(items) => forall|i: int|
            0 <= i < items.len() ==> !(#[trigger] items[i] is Time),
        _ => true,
    }
}

/// Whether a value is what the meaning's `a` gives at a row: its term is worth the value,
/// it may have the type, and a column of which this much is known can hold it.
pub(in crate::spl) open spec fn told_val(v: Val, w: World, at: Scope, a: Meant) -> bool {
    &&& plainly(v.term.formal())
    &&& worth(w, v.term, at, a.v)
    &&& has(v.types, a.ty) || (a.v is Missing && !(a.ty is Bool))
    &&& held_by(v.kind, v.list, a.v)
    &&& typed(
        a,
    )
    // A text is in no column of numbers: `mvindex` of a list of numbers is a guess there.
    &&& a.ty is Str && !(a.v is Missing) ==> v.kind is Str || v.kind is Text
    &&& v.whole_of matches Some(n) ==> a.v == Value::Int(n as int) && !(a.ty is Str)
}

/// Whether a value is one that a column of this kind can hold: a time only in one of times,
/// and never a list of one value, which is that value.
pub(in crate::spl) open spec fn held_by(kind: Kind, list: bool, v: Value) -> bool {
    can_hold(column(kind, list), v) && alone(v) == v
}

/// What the meaning gives, kept apart so that a proof that puts parts together does not
/// unfold the meaning of each of them.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_made(on: meaning::On, of: Expr) -> Meant {
    meant(on, of)
}

/// What is known of an expression from the search alone, kept apart as [`told_made`] is.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_known(cols: meaning::Layout, of: Expr) -> Column {
    known(cols, of)
}

/// Whether the proof says something of an expression: Splunk's type check takes it, and it
/// is of the kinds that are proved ([`is_covered`]). Kept apart as [`told_made`] is.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_covered(cols: meaning::Layout, of: Expr) -> bool {
    is_covered(of) && !refused(cols, of)
}

/// Whether an expression is made of the kinds that are proved: fields, numbers, texts,
/// macros nobody gave, names with points, signs, chains of operators, `AND`, `OR`, `XOR`,
/// `NOT`, comparisons, `IN`, `LIKE` with a pattern that is written, and calls of the functions
/// that [`is_proved_call`] names. Nothing is claimed of
/// one with another kind in it (opentide#5244). A box answers texts and numbers
/// here (`as_a_field`), never a truth value, so of a macro that stands as a condition
/// (`` where `m` ``) this says no more than that it does not hold of those.
pub(in crate::spl) open spec fn is_covered(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Field(_) | Says::Number(_) | Says::Text(_) | Says::Macro(_) => true,
        Says::Unread(_, _) => true,
        Says::Name(name) => !name@.contains('.') || has_no_infinite(name@),
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> is_covered(#[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> is_covered(#[trigger] parts@[i]),
        Says::Not(a) | Says::Plus(a) | Says::Minus(a) => is_covered(*a),
        Says::Chain(first, rest) => rest@.len() > 0 && is_covered(*first) && forall|i: int|
            0 <= i < rest@.len() ==> is_covered((#[trigger] rest@[i]).1),
        Says::Xor(a, b) | Says::Compare(_, _, a, b) => is_covered(*a) && is_covered(*b),
        Says::Among(tested, items) => is_covered(*tested) && forall|i: int|
            0 <= i < items@.len() ==> is_covered(#[trigger] items@[i]),
        Says::AmongMacro(tested, _) => is_covered(*tested),
        Says::Like(tested, pattern) => is_covered(*tested) && pattern.says is Text,
        Says::Call(name, args) => is_proved_call(name@, args@) && forall|i: int|
            0 <= i < args@.len() ==> is_covered(#[trigger] args@[i]),
    }
}

/// Nothing is said of an expression of a kind that is not proved.
pub(in crate::spl) proof fn lemma_uncovered(me: Lowering, table: Table, of: Expr)
    requires
        !is_covered(of),
    ensures
        forall|r: Made| #[trigger] made_said(me, table, of, r),
{
    reveal(told_covered);
}

/// Whether a type check that takes an expression finds a condition, kept apart as
/// [`told_made`] is.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_condition(of: Expr) -> bool {
    checked(of).0 is Bool
}

/// The type that Splunk's check finds before there is a row, kept apart as [`told_made`] is.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_type(of: Expr) -> Checked {
    checked(of).0
}

/// Whether `on` is asked of this place, by an environment whose answers are Splunk's:
/// texts, numbers and lists of them, and which has a zone where the search's profile names none.
/// `typing` proves that there is one.
pub(in crate::spl) open spec fn asked(
    me: Lowering,
    table: Table,
    on: meaning::On,
    w: World,
    at: Scope,
) -> bool {
    &&& me.fits(table, on, w, at)
    &&& me.timely(on, w)
    &&& answers_as_splunk(on.env)
    &&& fields_as_splunk(on)
    &&& answers_no_span(on.env)
}

/// Whether no value that Splunk answers, to a box that says nothing of its answer, is or has a
/// length of time, which Splunk has as its seconds, or is a list without values, which
/// Splunk has as nothing.
pub(in crate::spl) open spec fn answers_no_span(e: opentide_semantics::env::Env) -> bool {
    forall|a: opentide_semantics::env::Ask|
        a.call.holds is None && a.call.reads is Args && #[trigger] (e.boxes)(a) is Gives
            ==> no_span((e.boxes)(a)->Gives_0)
}

/// Whether a value is no length of time and has none in it, and is no list without values.
pub(in crate::spl) open spec fn no_span(v: Value) -> bool {
    match v {
        Value::Duration(_) => false,
        Value::List(items) => 0 < items.len() && forall|i: int|
            0 <= i < items.len() ==> !(#[trigger] items[i] is Duration),
        _ => true,
    }
}

/// Whether the fields hold what Splunk's do: texts and numbers, and never `true` or `false`,
/// which are texts there, nor a length of time, which is a number. A module of a row that has
/// one may take it for 1 or 0, or move a time by it.
pub(in crate::spl) open spec fn fields_as_splunk(on: meaning::On) -> bool {
    forall|name: Seq<char>| as_splunk_holds(#[trigger] meaning::field(on, name))
}

/// Whether a value is no truth value nor a length of time, has none in it, and is no list
/// that is too long to count or that has no value: a field without values is not there.
pub(in crate::spl) open spec fn as_splunk_holds(v: Value) -> bool {
    match v {
        Value::Bool(_) | Value::Duration(_) => false,
        Value::List(items) => 0 < items.len() <= 0x7fff_ffff_ffff_ffff && forall|i: int|
            0 <= i < items.len() ==> !(#[trigger] items[i] is Bool) && !(items[i] is Duration),
        _ => true,
    }
}

/// What the meaning asks of a call in `of`, as `name` with `args`.
pub(in crate::spl) open spec fn is_call(of: Expr, name: Seq<char>, args: Seq<Expr>) -> bool {
    of.says matches Says::Call(n, a) && n@ == name && a@ == args
}

/// Whether nothing was cut or guessed between two states of a lowering: a part too large
/// for a module (`Lowered::large`), or one of which only a row says how it is read
/// (`Lowered::guessed`).
pub(in crate::spl) open spec fn cut_free(me: Lowering, was: Lowering) -> bool {
    me.cut_parts() == was.cut_parts() && me.guesses() == was.guesses()
}

/// Whether `a` compared with `b` by `sign` holds.
pub(in crate::spl) open spec fn compare_holds(sign: Sign, a: Meant, b: Meant) -> bool {
    compared(sign, a, b) == Value::Bool(true)
}

/// What [`Lowering::value`] ensures of its value `r`, where it cut no part and guessed
/// nothing. The kind and the number of values are what the search alone says of the column.
/// It is no condition: one as a value is a guess, for an undecided one is not a false one, and
/// `eval` takes none ("Fields cannot be assigned a boolean result").
pub(in crate::spl) open spec fn value_said(me: Lowering, table: Table, of: Expr, r: Val) -> bool {
    let cols = table.layout(me.elements());
    told_covered(cols, of) ==> {
        &&& !told_condition(of)
        &&& r.kind == told_known(cols, of).kind
        &&& r.list == told_known(cols, of).list
        &&& r.check.says() == told_type(of)
        &&& forall|on: meaning::On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) ==> told_val(
                r,
                w,
                at,
                told_made(on, of),
            ) && !(told_made(on, of).ty is Bool)
    }
}

/// Whether a condition holds: the meaning's `truth`, kept apart so that a proof that
/// puts parts together does not unfold the meaning of each of them.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_truth(on: meaning::On, of: Expr) -> bool {
    truth(on, of)
}

/// What [`Lowering::test`] ensures of its condition `r`, where it cut no part.
pub(in crate::spl) open spec fn test_said(
    me: Lowering,
    table: Table,
    of: Expr,
    r: Predicate,
) -> bool {
    told_covered(table.layout(me.elements()), of) ==> forall|on: meaning::On, w: World, at: Scope|
     #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) ==> true_when(
            w,
            r,
            at,
            told_truth(on, of),
        )
}

/// What [`Lowering::made`] ensures of what it makes, where it cut no part: a value as
/// [`value_said`] says, or a condition as [`test_said`] says. Which one it is, is
/// whether the type check finds a condition.
pub(in crate::spl) open spec fn made_said(me: Lowering, table: Table, of: Expr, r: Made) -> bool {
    told_covered(table.layout(me.elements()), of) ==> match r {
        Made::Value(v) => value_said(me, table, of, v),
        Made::Test(t) => {
            &&& told_condition(of)
            &&& test_said(me, table, of, t)
            &&& forall|on: meaning::On, w: World, at: Scope| #[trigger]
                asked(me, table, on, w, at) && told_reach(on, of) ==> told_made(on, of).ty is Bool
        },
    }
}

/// What stays but for what is left out, twice, and cut nothing in all, cut nothing in
/// either step.
pub(in crate::spl) proof fn lemma_cut_free_chain(a: Lowering, b: Lowering, c: Lowering)
    requires
        b.stays_but_aside(a),
        c.stays_but_aside(b),
        cut_free(c, a),
    ensures
        cut_free(b, a),
        cut_free(c, b),
{
    a.lemma_aside_cuts(a);
    b.lemma_aside_cuts(a);
    c.lemma_aside_cuts(b);
    assert(b.cut_parts() =~= a.cut_parts());
    assert(c.cut_parts() =~= b.cut_parts());
    assert(b.guesses() =~= a.guesses());
    assert(c.guesses() =~= b.guesses());
}

} // verus!
/// The types that a value may have when the search runs: those of
/// [`Ty`](super::meaning::values::Ty) but a condition's, which is [`Made::Test`].
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Types {
    /// What a field holds: a number where its text reads as one.
    pub field: bool,
    /// A number that is written or computed.
    pub num: bool,
    /// A text that is written or made.
    pub text: bool,
}

verus! {

/// What nothing else is known of a value of this kind: a text that is made is a text, a
/// number a number or nothing (the meaning types nothing as a made text, `nothing()`), and a
/// text that may be a field's, any. A value that is picked from others has their types
/// (`Types::or`), for `coalesce(a, "0")` may be the field `a`.
pub(in crate::spl) open spec fn types_of(kind: Kind) -> Types {
    match kind {
        Kind::Str => Types { field: false, num: false, text: true },
        Kind::Num | Kind::Time => Types { field: false, num: true, text: true },
        Kind::Text => Types { field: true, num: true, text: true },
    }
}

} // verus!
#[verus_verify]
impl Types {
    /// A field's.
    #[verus_spec(r => ensures r == (Types { field: true, num: false, text: false }))]
    pub(super) const fn field_only() -> Self {
        Self {
            field: true,
            num: false,
            text: false,
        }
    }

    /// A number's that the search writes.
    #[verus_spec(r => ensures r == (Types { field: false, num: true, text: false }))]
    pub(super) const fn number_only() -> Self {
        Self {
            field: false,
            num: true,
            text: false,
        }
    }

    /// Whether it is a field's alone.
    #[verus_spec(r => ensures r == (self.field && !self.num && !self.text))]
    pub(super) const fn only_field(self) -> bool {
        self.field && !self.num && !self.text
    }

    /// What either of two may be, as of a value that is picked from them.
    #[verus_spec(r =>
        ensures
            r == (Types {
                field: self.field || other.field,
                num: self.num || other.num,
                text: self.text || other.text,
            }),
    )]
    pub(super) const fn or(self, other: Self) -> Self {
        Self {
            field: self.field || other.field,
            num: self.num || other.num,
            text: self.text || other.text,
        }
    }

    /// What nothing else is known of a value of this kind.
    #[verus_spec(r => ensures r == types_of(kind))]
    pub(super) const fn of(kind: Kind) -> Self {
        match kind {
            Kind::Str => Self {
                field: false,
                num: false,
                text: true,
            },
            Kind::Num | Kind::Time => Self {
                field: false,
                num: true,
                text: true,
            },
            Kind::Text => Self {
                field: true,
                num: true,
                text: true,
            },
        }
    }
}

/// A value.
#[verus_verify]
pub(super) struct Val {
    pub term: Term,
    pub kind: Kind,
    /// Whether it may have several values.
    pub list: bool,
    /// The types it may have when the search runs: `coalesce(a,"5")` is a field's or a
    /// text, by the row.
    pub types: Types,
    /// The type that Splunk's check gives it before there is a row.
    pub check: Check,
    /// A number with no digits after its point.
    pub whole: bool,
    /// The whole number it is, where the search writes one.
    pub whole_of: Option<i64>,
}

/// What an expression makes: Splunk keeps values and conditions apart.
#[verus_verify]
pub(super) enum Made {
    Value(Val),
    Test(Predicate),
}

#[verus_verify]
impl Val {
    #[verus_spec(r =>
        ensures
            r.term == term && r.kind == kind && !r.list && !r.whole && r.types == types_of(kind),
            r.check == (match kind {
                Kind::Str => Check::Str,
                Kind::Num | Kind::Time => Check::Num,
                Kind::Text => Check::Any,
            }) && r.whole_of is None,
    )]
    pub(super) fn made(term: Term, kind: Kind) -> Self {
        Self {
            term,
            kind,
            list: false,
            types: Types::of(kind),
            check: match kind {
                Kind::Str => Check::Str,
                Kind::Num | Kind::Time => Check::Num,
                Kind::Text => Check::Any,
            },
            whole: false,
            whole_of: None,
        }
    }

    /// A whole number that is written.
    #[verus_spec(r =>
        ensures
            r.kind is Num && !r.list && r.whole && r.check is Num && r.whole_of == Some(n),
            r.types == (Types { field: false, num: true, text: false }),
            plainly(r.term.formal()),
            forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Int(n as int)),
    )]
    pub(super) fn whole(n: i64) -> Self {
        Self {
            whole: true,
            whole_of: Some(n),
            types: Types::number_only(),
            ..Self::made(whole(n), Kind::Num)
        }
    }

    #[verus_spec(r => ensures r == (Val { list, ..self }))]
    fn listed(self, list: bool) -> Self {
        Self {
            term: self.term,
            kind: self.kind,
            list,
            types: self.types,
            check: self.check,
            whole: self.whole,
            whole_of: self.whole_of,
        }
    }
}

#[verus_verify]
impl Val {
    /// It as Splunk's number or text: a time is its seconds.
    #[verus_spec(r =>
        ensures
            plainly(self.term.formal()) ==> plainly(r.formal()),
            forall|w: World, at: Scope, v: Value| #[trigger]
                worth(w, self.term, at, v) ==> worth(w, r, at, as_tested(self.kind, v)),
    )]
    pub(super) fn plain(&self) -> Term {
        let term = self.term.again();
        proof_decl! { let ghost read = term; }
        let timed = matches!(self.kind, Kind::Time);
        let r = if timed { seconds(term) } else { term };
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger]
                worth(w, self.term, at, v) implies worth(w, r, at, as_tested(self.kind, v)) by {
                assert(worth(w, read, at, v));
            }
        }
        r
    }
}

#[verus_verify]
impl Val {
    /// The text it is, where it is one the search writes. That it is worth that text takes
    /// that the term names no field: an object with `field` is read as a field.
    #[verus_spec(r =>
        ensures
            r matches Some(s) ==> literal_of(self.term) == Some(formal::Json::Str(s@)),
            r is None ==> !(literal_of(self.term) matches Some(formal::Json::Str(_))),
            r matches Some(s) ==> (get(self.term.formal(), "field"@) is None ==> forall|
                w: World,
                at: Scope,
            | #[trigger] worth(w, self.term, at, Value::Str(s@))),
    )]
    pub(super) fn literal(&self) -> Option<&str> {
        match self.term.as_constant() {
            Some((value, None)) => match &value.kind {
                Is::Str(of) => {
                    proof! {
                        if get(self.term.formal(), "field"@) is None {
                            assert forall|w: World, at: Scope| #[trigger]
                                worth(w, self.term, at, Value::Str(of@)) by {
                                lemma_literal_worth(w, self.term, at);
                            }
                        }
                    }
                    Some(of)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The whole number it is, where the search writes one, as [`Self::literal`] has a text.
    /// None for one that 64 bits do not hold.
    #[verus_spec(r =>
        ensures
            r matches Some(n) ==> literal_of(self.term) == Some(formal::Json::Int(n as int)),
            r is None ==> !(self.term.const_member() matches Some(v) && v.kind is Int
                && !(get(self.term.formal(), "type"@) matches Some(formal::Json::Str(_)))),
            r matches Some(n) ==> (get(self.term.formal(), "field"@) is None ==> forall|
                w: World,
                at: Scope,
            | #[trigger] worth(w, self.term, at, Value::Int(n as int))),
    )]
    pub(super) fn integer(&self) -> Option<i64> {
        match self.term.as_constant() {
            Some((value, None)) => match value.kind {
                Is::Int(n) => {
                    proof! {
                        if get(self.term.formal(), "field"@) is None {
                            assert forall|w: World, at: Scope| #[trigger]
                                worth(w, self.term, at, Value::Int(n as int)) by {
                                lemma_literal_worth(w, self.term, at);
                            }
                        }
                    }
                    Some(n)
                }
                _ => None,
            },
            _ => None,
        }
    }
}

verus! {

/// The constant of a term that has no type.
pub(in crate::spl) open spec fn literal_of(of: Term) -> Option<formal::Json> {
    if get(of.formal(), "type"@) matches Some(formal::Json::Str(_)) {
        None
    } else {
        get(of.formal(), "const"@)
    }
}

/// A term with a constant and no field is worth that constant, where it has no type.
proof fn lemma_literal_worth(w: World, of: Term, at: Scope)
    requires
        get(of.formal(), "field"@) is None,
        get(of.formal(), "type"@) is None || !(get(of.formal(), "type"@) matches Some(
            formal::Json::Str(_),
        )),
        get(of.formal(), "const"@) matches Some(c) && (c is Str || c is Int),
    ensures
        get(of.formal(), "const"@) matches Some(formal::Json::Str(s)) ==> worth(
            w,
            of,
            at,
            Value::Str(s),
        ),
        get(of.formal(), "const"@) matches Some(formal::Json::Int(n)) ==> (
        opentide_semantics::text::fits(n) ==> worth(w, of, at, Value::Int(n))),
{
    let c = get(of.formal(), "const"@)->0;
    let v = match c {
        formal::Json::Str(s) => Value::Str(s),
        _ => Value::Int(c->Int_0),
    };
    if c is Str || opentide_semantics::text::fits(c->Int_0) {
        assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
            w,
            x,
            at,
            v,
        ) by {
            reveal_strlit("field");
            reveal_strlit("const");
            let deep = lemma_read_term(of.formal(), x);
            reveal(term_form);
            reveal(read_constant);
            assert(x == means::Term::Const(v));
            lemma_plain_gives(w, x, at, v);
        }
    }
}

} // verus!
impl From<Val> for Made {
    fn from(of: Val) -> Self {
        Self::Value(of)
    }
}

/// An undecided comparison is false, in both grammars, but for an order that
/// `search` negates. A pattern reads a number as its text, which every field
/// of Splunk is.
#[verus_spec(r =>
    ensures
        asks(r.formal(), of.formal(), op, value.formal()),
)]
pub(super) fn is(of: Term, op: Op, value: Term) -> Predicate {
    let on_text = matches!(
        op,
        Op::Prefix(_)
            | Op::Suffix(_)
            | Op::Contains(_)
            | Op::Glob(..)
            | Op::Regex(..)
            | Op::Word(..)
    );
    proof_decl! { let ghost (tested, given) = (of.formal(), value.formal()); }
    let values = vec![value];
    proof! { assert(each(values@)->List_0 =~= seq![given]); }
    let test = Predicate::test(of, op, values, Truth::False);
    proof! { assert(each(values@) == one_value(given)); }
    if on_text {
        test.converted(As::Str)
    } else {
        test
    }
}

/// How deep one expression may nest: a module has 64 levels, and the plan
/// around the expression the others.
#[verus_verify]
const DEEP: usize = 44;

/// How large a term may be to be written twice.
#[verus_verify]
const TWICE: usize = 400;

verus! {

/// What a read says, apart from the text that holds it.
spec fn said_read(of: Read) -> (int, Seq<char>) {
    match of {
        Read::Name(name) => (0, name@),
        Read::Field(name) => (1, name@),
        Read::Text(text) => (2, text@),
    }
}

/// The values directly inside a draft.
spec fn inside(of: Json) -> Seq<Json> {
    match of.kind {
        Is::List(items) => items@,
        Is::Object(members) => members@.map_values(|m: (String, Json)| m.1),
        _ => Seq::empty(),
    }
}

/// The levels of a draft: none for a plain value, else one more than the deepest inside.
spec fn depth(of: Json) -> nat
    decreases of, 1nat, 0nat,
{
    match of.kind {
        Is::List(_) | Is::Object(_) => 1 + deepest(of, inside(of).len() as int),
        _ => 0,
    }
}

/// The deepest of the first `n` values inside.
spec fn deepest(of: Json, n: int) -> nat
    decreases of, 0nat, n,
{
    if 0 < n <= inside(of).len() {
        let one = match of.kind {
            Is::List(items) => depth(items@[n - 1]),
            Is::Object(members) => depth(members@[n - 1].1),
            _ => 0,
        };
        let rest = deepest(of, n - 1);
        if one > rest {
            one
        } else {
            rest
        }
    } else {
        0
    }
}

/// The parts of a draft: one for each value, list and object.
spec fn count(of: Json) -> nat
    decreases of, 1nat, 0nat,
{
    1 + counted(of, inside(of).len() as int)
}

/// The parts of the first `n` values inside.
spec fn counted(of: Json, n: int) -> nat
    decreases of, 0nat, n,
{
    if 0 < n <= inside(of).len() {
        counted(of, n - 1) + match of.kind {
            Is::List(items) => count(items@[n - 1]),
            Is::Object(members) => count(members@[n - 1].1),
            _ => 0,
        }
    } else {
        0
    }
}

spec fn most(n: nat) -> usize {
    if n < usize::MAX {
        n as usize
    } else {
        usize::MAX
    }
}

} // verus!
/// Whether a draft nests deeper than an expression may.
#[verus_spec(r => ensures r == (depth(*of) > DEEP))]
fn is_too_deep(of: &Json) -> bool {
    levels(of) > DEEP
}

/// Whether two drafts are together too large to be written twice.
#[verus_spec(r => ensures r == (count(*one) + count(*other) > TWICE))]
fn is_too_large_twice(one: &Json, other: &Json) -> bool {
    parts(one).saturating_add(parts(other)) > TWICE
}

/// Whether a call that chooses has become too large or too deep for a module. It may be long,
/// as a `case` of thousands of pairs is; one that doubles with each call within it is soon past
/// any limit.
#[verus_spec(r => ensures r == (count(*of) > 200_000 || depth(*of) > DEEP))]
fn is_too_large_a_choice(of: &Json) -> bool {
    parts(of) > 200_000 || levels(of) > DEEP
}

/// Whether a chain has become too large or too deep for a module.
#[verus_spec(r => ensures r == (count(*of) > 20_000 || depth(*of) > DEEP))]
fn is_too_large(of: &Json) -> bool {
    parts(of) > 20_000 || levels(of) > DEEP
}

/// [`depth`], or the largest number there is.
#[verus_spec(r =>
    ensures
        r == most(depth(*of)),
    decreases *of,
)]
fn levels(of: &Json) -> usize {
    let mut deep: usize = 0;
    let mut i: usize = 0;
    match &of.kind {
        Is::List(items) => {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.kind == Is::List(*items),
                    i <= items.len(),
                    deep == most(deepest(*of, i as int)),
                decreases items.len() - i,
            ))]
            while i < items.len() {
                let one = levels(&items[i]);
                if one > deep {
                    deep = one;
                }
                i += 1;
            }
            deep.saturating_add(1)
        }
        Is::Object(members) => {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.kind == Is::Object(*members),
                    i <= members.len(),
                    deep == most(deepest(*of, i as int)),
                decreases members.len() - i,
            ))]
            while i < members.len() {
                let one = levels(&members[i].1);
                if one > deep {
                    deep = one;
                }
                i += 1;
            }
            deep.saturating_add(1)
        }
        _ => 0,
    }
}

/// [`count`], or the largest number there is.
#[verus_spec(r =>
    ensures
        r == most(count(*of)),
    decreases *of,
)]
fn parts(of: &Json) -> usize {
    let mut sum: usize = 1;
    let mut i: usize = 0;
    match &of.kind {
        Is::List(items) =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.kind == Is::List(*items),
                    i <= items.len(),
                    sum == most(1 + counted(*of, i as int)),
                decreases items.len() - i,
            ))]
            while i < items.len() {
                sum = sum.saturating_add(parts(&items[i]));
                i += 1;
            }
        }
        Is::Object(members) =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.kind == Is::Object(*members),
                    i <= members.len(),
                    sum == most(1 + counted(*of, i as int)),
                decreases members.len() - i,
            ))]
            while i < members.len() {
                sum = sum.saturating_add(parts(&members[i].1));
                i += 1;
            }
        }
        _ => {}
    }
    sum
}

#[verus_verify]
impl Lowering<'_> {
    /// A field.
    #[verus_spec(r =>
        ensures
            r.types == (Types { field: true, num: false, text: false }) && !r.whole,
            r.check is Field && r.whole_of is None,
            plainly(r.term.formal()),
            r.kind == meaning::known_of(table.layout(self.elements()), name@).kind,
            r.list == meaning::known_of(table.layout(self.elements()), name@).list,
            forall|on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(*table, on, w, at) ==> worth(w, r.term, at, meaning::field(on, name@)),
    )]
    pub(super) fn field(&self, name: &str, table: &Table) -> Val {
        #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
        if let Some((list, element)) = &self.element {
            if list.as_str() == name {
                let term = Term::element(element);
                proof! {
                    assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                        self.fits(*table, on, w, at) implies worth(w, term, at, meaning::field(on, name@)) by {
                        assert(on.cols.elements.contains_key(name@));
                        let v = meaning::field(on, name@);
                        assert(v == at.elements[element@]);
                        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(w, x, at, v) by {
                            lemma_plain_gives(w, x, at, v);
                        }
                    }
                }
                return Val {
                    types: Types::field_only(),
                    check: Check::Field,
                    ..Val::made(term, Kind::Text)
                };
            }
        }
        let column = table.column(name);
        let term = table.read(name);
        proof! {
            assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(*table, on, w, at) implies worth(w, term, at, meaning::field(on, name@)) by {
                assert(!on.cols.elements.contains_key(name@));
                let place = meaning::place_of(table.layout(Map::empty()), name@);
                assert(meaning::place_of(on.cols, name@) == place);
                assert(worth(w, term, at, alone(column_at(Value::Map(at.row), place))));
            }
        }
        Val {
            term,
            kind: column.kind,
            list: column.list,
            types: Types::field_only(),
            check: Check::Field,
            whole: false,
            whole_of: None,
        }
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// The box of a part this does not lower. Nothing is said of what it is worth: a part that
    /// is too large is told of, and any other is of a kind that `is_covered` leaves out.
    #[verus_verify(external_body)]
    #[verus_spec]
    // unproved(no-promise): a part this does not lower, of which nothing is said.
    fn unknown(&self, of: &Expr, table: &Table) -> Val {
        #[cfg(test)]
        crate::spl::untold::note("expression", "a part that is not lowered");
        // A box is called by what its part begins with.
        let name = match &of.says {
            Says::Chain(first, _) | Says::Like(first, _) => self.written(first).to_lowercase(),
            Says::Call(name, _) => name.clone(),
            _ => self.written(of).to_lowercase(),
        };
        self.unread_box(&name, &reads(of), table)
    }

    /// The box of a part that no module says, of what is read there.
    #[verus_spec(r =>
        ensures
            r.kind is Text && r.list && r.types.field && r.check is Any && r.whole_of is None,
            forall|on: meaning::On, w: World, at: Scope| #[trigger]
                asked(*self, *table, on, w, at) ==> told_val(r, w, at, unread_box(on, name@, reads@)),
    )]
    fn unread_box(&self, name: &str, reads: &[Read], table: &Table) -> Val {
        let args = self.read_by(reads, table);
        let boxed = settled(Boxed::new(name, Why::Unsupported, args));
        proof_decl! { let ghost of = boxed; }
        let term = Term::boxed(boxed);
        let r = any_value(term);
        proof! {
            assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                asked(*self, *table, on, w, at) implies told_val(r, w, at, unread_box(on, name@, reads@)) by {
                lemma_box_value(on, w, at, r, of, read_args(on, reads@));
            }
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// A part as the text that was read writes it, parentheses and all: what stands between
    /// its two places, without white space around it; empty where they are no places of it.
    #[verus_spec(r =>
        ensures
            r@ == trimmed(between(self.read, of.read.0, of.read.1)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::needless_as_bytes,
            reason = "only the bytes' length has a bound that is proved"
        )
    )]
    fn written(&self, of: &Expr) -> &str {
        let (from, to) = of.read;
        let read = self.read;
        proof! { encode_utf8_valid_utf8(read@); }
        let written = if from <= to
            && to <= read.as_bytes().len()
            && read.is_char_boundary(from)
            && read.is_char_boundary(to)
        {
            let head = read.split_at(to).0;
            proof! {
                let bytes = read.spec_bytes();
                valid_utf8_split(bytes, to as int);
                let front = bytes.subrange(0, to as int);
                assert(head.spec_bytes() =~= front);
                if 0 < from < to {
                    is_char_boundary_iff_not_is_continuation_byte(bytes, from as int);
                    is_char_boundary_iff_not_is_continuation_byte(front, from as int);
                }
                is_char_boundary_start_end_of_seq(front);
            }
            let written = head.split_at(from).1;
            proof! {
                assert(written.spec_bytes() =~= read.spec_bytes().subrange(from as int, to as int));
                encode_utf8_decode_utf8(written@);
            }
            proof! {
                assert(str_slice_in_bounds(&(from..to), read));
                assert(written@ == between(read, from, to));
            }
            written
        } else {
            proof! {
                reveal_strlit("");
                assert(!str_slice_in_bounds(&(from..to), read));
                assert(between(read, from, to) =~= ""@);
            }
            ""
        };
        written.trim()
    }
}

verus! {

/// The characters of the bytes of `read` from one place to another, where both are places
/// between characters and in order; else none.
spec fn between(read: &str, from: usize, to: usize) -> Seq<char> {
    if str_slice_in_bounds(&(from..to), read) {
        decode_utf8(read.spec_bytes().subrange(from as int, to as int))
    } else {
        Seq::empty()
    }
}

} // verus!
/// What a box gives: one value or several, of which nothing is known.
#[verus_spec(r =>
    ensures
        r == (Val {
            term,
            kind: Kind::Text,
            list: true,
            types: Types { field: true, num: false, text: false },
            check: Check::Any,
            whole: false,
            whole_of: None,
        }),
)]
fn any_value(term: Term) -> Val {
    Val {
        types: Types::field_only(),
        ..Val::made(term, Kind::Text).listed(true)
    }
}

/// Whether the name at this place was read before it.
#[verus_spec(r =>
    requires
        at < reads@.len(),
    ensures
        r == read_before(reads@, at as int),
)]
fn is_read_before(reads: &[Read], at: usize) -> bool {
    let Read::Name(name) = &reads[at] else {
        return false;
    };
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= at < reads@.len(),
            reads@[at as int] matches Read::Name(n) && n@ == name@,
            forall|k: int| 0 <= k < j ==> !(#[trigger] reads@[k] matches Read::Name(first) && first@ == name@),
        decreases at - j,
    ))]
    while j < at {
        #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
        if let Read::Name(first) = &reads[j] {
            if first.as_str() == name.as_str() {
                proof! { assert(reads@[j as int] matches Read::Name(f) && f@ == name@); }
                return true;
            }
        }
        j += 1;
    }
    false
}

#[verus_verify]
impl Lowering<'_> {
    /// The fields a part reads, for the arguments of its box: with more than 200, the row.
    #[verus_spec(r =>
        ensures
            forall|on: meaning::On, w: World, at: Scope| #[trigger]
                asked(*self, *table, on, w, at) ==> args_give(w, r@, at, read_args(on, reads@)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::single_char_add_str,
            reason = "a text is added, which has a contract"
        )
    )]
    fn read_by(&self, reads: &[Read], table: &Table) -> Vec<Argument> {
        let mut args: Vec<Argument> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= reads@.len(),
                forall|on: meaning::On, w: World, at: Scope| #[trigger]
                    asked(*self, *table, on, w, at) ==> args_give(w, args@, at, read_values(on, reads@, i as nat)),
            decreases reads@.len() - i,
        ))]
        while i < reads.len() {
            proof_decl! { let ghost before = args@; }
            let one = match &reads[i] {
                Read::Name(name) => {
                    if is_read_before(reads, i) {
                        None
                    } else {
                        let of = self.field(name, table);
                        let term = of.plain();
                        proof! {
                            assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                                asked(*self, *table, on, w, at) implies worth(w, term, at, meaning::plain(meaning::field(on, name@))) by {
                                lemma_field_plain(*self, *table, on, w, at, name@, of);
                            }
                        }
                        Some(term)
                    }
                }
                // A name in single quotes is a text in a box, quotes and all.
                Read::Field(name) => {
                    let mut quoted = "'".to_owned();
                    quoted.push_str(name);
                    quoted.push_str("'");
                    Some(told_text(&quoted))
                }
                Read::Text(text) => Some(told_text(text)),
            };
            proof_decl! { let ghost given = one; }
            if let Some(term) = one {
                args.push(Argument::Of(term));
            }
            proof! {
                assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                    asked(*self, *table, on, w, at) implies args_give(w, args@, at, read_values(on, reads@, (i + 1) as nat)) by {
                    let values = read_values(on, reads@, i as nat);
                    assert(args_give(w, before, at, values));
                    if given is Some {
                        lemma_one_more_arg(w, before, at, values, given->0, read_values(on, reads@, (i + 1) as nat).last());
                        assert(read_values(on, reads@, (i + 1) as nat) == values.push(read_values(on, reads@, (i + 1) as nat).last()));
                    }
                }
            }
            i += 1;
        }
        if args.len() > 200 {
            let row = vec![Argument::Row];
            proof! { assert(row@ =~= seq![Argument::Row]); }
            return row;
        }
        args
    }
}

/// A text, as an argument of a box.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(of@)),
)]
fn told_text(of: &str) -> Term {
    let r = Term::text(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(of@)) by {
            lemma_text_worth(w, r, at, of@);
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// An expression as a condition, with the shape it is written in.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
        decreases *of, if is_connective(*of) { 1int } else { 6int },
    )]
    pub(super) fn test(&mut self, of: &Expr, table: &Table) -> Predicate {
        let made = match &of.says {
            Says::All(all) => self.all_test(of, all.as_slice(), table),
            Says::Any(any) => self.any_test(of, any.as_slice(), table),
            Says::Not(one) => self.not_test(of, one, table),
            Says::Xor(a, b) => self.xor_test(of, a, b, table),
            _ => self.expression_test(of, table),
        };
        proof_decl! { let ghost bare = made; }
        let r = made.at(of.at.span, &of.at.via);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_test_said_at(*old(self), *table, *of, bare, r);
            }
        }
        r
    }

    /// `a AND b`: each part, as it is told.
    #[verus_spec(r =>
        requires
            of.says matches Says::All(v) && v@ == all@,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
        decreases *of, 0int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    fn all_test(&mut self, of: &Expr, all: &[Expr], table: &Table) -> Predicate {
        proof! { old(self).lemma_aside_self(); }
        let mut parts: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                parts@.len() == i,
                of.says matches Says::All(of_all) && of_all@ == all@,
                self.stays_but_aside(*old(self)),
                cut_free(*self, *old(self)) ==> forall|k: int|
                    0 <= k < i ==> test_said(*old(self), *table, all@[k], #[trigger] parts@[k]),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            proof_decl! { let ghost before = *self; }
            proof! { lemma_part_smaller(*of, i as int); }
            let one = self.test(&all[i], table);
            proof! {
                self.lemma_aside_trans(before, *old(self));
                if cut_free(*self, *old(self)) {
                    lemma_cut_free_chain(*old(self), before, *self);
                    lemma_test_said_stays(before, *old(self), *table, all@[i as int], one);
                    assert forall|k: int| 0 <= k < i + 1 implies test_said(*old(self), *table,
                        all@[k], #[trigger] parts@.push(one)[k]) by {
                        if k < i {
                            assert(parts@.push(one)[k] == parts@[k]);
                        }
                    }
                }
            }
            parts.push(one);
            i += 1;
        }
        proof_decl! { let ghost each = parts@; }
        let r = Predicate::all(parts);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_all_test(*old(self), *table, r, *of, all@, each);
            }
        }
        r
    }

    /// `a OR b`: one part, as it is told.
    #[verus_spec(r =>
        requires
            of.says matches Says::Any(v) && v@ == any@,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
        decreases *of, 0int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    fn any_test(&mut self, of: &Expr, any: &[Expr], table: &Table) -> Predicate {
        proof! { old(self).lemma_aside_self(); }
        let mut parts: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= any@.len(),
                parts@.len() == i,
                of.says matches Says::Any(of_any) && of_any@ == any@,
                self.stays_but_aside(*old(self)),
                cut_free(*self, *old(self)) ==> forall|k: int|
                    0 <= k < i ==> test_said(*old(self), *table, any@[k], #[trigger] parts@[k]),
            decreases any@.len() - i,
        ))]
        while i < any.len() {
            proof_decl! { let ghost before = *self; }
            proof! { lemma_part_smaller(*of, i as int); }
            let one = self.test(&any[i], table);
            proof! {
                self.lemma_aside_trans(before, *old(self));
                if cut_free(*self, *old(self)) {
                    lemma_cut_free_chain(*old(self), before, *self);
                    lemma_test_said_stays(before, *old(self), *table, any@[i as int], one);
                    assert forall|k: int| 0 <= k < i + 1 implies test_said(*old(self), *table,
                        any@[k], #[trigger] parts@.push(one)[k]) by {
                        if k < i {
                            assert(parts@.push(one)[k] == parts@[k]);
                        }
                    }
                }
            }
            parts.push(one);
            i += 1;
        }
        proof_decl! { let ghost each = parts@; }
        let r = Predicate::some_of(parts);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_any_test(*old(self), *table, r, *of, any@, each);
            }
        }
        r
    }

    /// `NOT a`: what the part is not told, which is settled first.
    #[verus_spec(r =>
        requires
            of.says matches Says::Not(p) && *p == *one,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
        decreases *of, 0int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    fn not_test(&mut self, of: &Expr, one: &Expr, table: &Table) -> Predicate {
        proof_decl! { let ghost start = *self; }
        self.negated = !self.negated;
        proof! { self.lemma_flags_kept(start); }
        proof_decl! { let ghost flipped = *self; }
        let inner = self.test(one, table);
        proof_decl! { let ghost tested = *self; }
        self.negated = !self.negated;
        proof! {
            self.lemma_flags_back(tested, flipped, start);
        }
        proof_decl! { let ghost part = inner; }
        let settled = Predicate::settle(inner);
        let r = Predicate::not(settled);
        proof! {
            if cut_free(*self, *old(self)) {
                assert(cut_free(tested, flipped));
                lemma_test_said_asked(flipped, start, *table, *one, part);
                lemma_not_test(start, *table, r, *of, *one, part, settled);
            }
        }
        r
    }

    /// `a XOR b`: the two sides, each as true or false, differ.
    #[verus_spec(r =>
        requires
            of.says matches Says::Xor(x, y) && *x == *a && *y == *b,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
        decreases *of, 0int,
    )]
    fn xor_test(&mut self, of: &Expr, a: &Expr, b: &Expr, table: &Table) -> Predicate {
        let one = self.test(a, table);
        proof_decl! { let ghost (between, first) = (*self, one); }
        let one = Term::bool(Predicate::settle(one));
        let other = self.test(b, table);
        proof_decl! { let ghost second = other; }
        let other = Term::bool(Predicate::settle(other));
        proof_decl! { let ghost terms = (one, other); }
        proof! { self.lemma_aside_trans(between, *old(self)); }
        let how = How {
            all: false,
            every: None,
            converted: None,
            negated: true,
            missing: Truth::False,
        };
        let values = vec![other];
        proof! { assert(values@ =~= seq![terms.1]); }
        let made = tested(one, Op::Eq(None), values, how);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), between, *self);
                lemma_test_said_stays(between, *old(self), *table, *b, second);
                lemma_xor_said(*old(self), *table, *of, (*a, *b), (first, second), terms, made);
            }
        }
        if is_too_deep(made.draft()) {
            proof_decl! { let ghost before = *self; }
            // An exclusive or too deep for a module.
            self.session.too_large(of.at.span);
            proof! {
                self.lemma_aside_large(before);
                self.lemma_aside_trans(before, *old(self));
            }
            let unknown = Boxed::new("xor", Why::Unsupported, vec![Argument::Row]);
            Predicate::truth(Term::boxed(unknown).at(of.at.span, &of.at.via))
        } else {
            made
        }
    }

    /// What is no connective, as a condition.
    #[verus_spec(r =>
        requires
            !is_connective(*of),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
        decreases *of, 5int,
    )]
    fn expression_test(&mut self, of: &Expr, table: &Table) -> Predicate {
        match self.made(of, table) {
            Made::Test(test) => test,
            // `where x` is an error in Splunk, unless what it calls is not
            // known here.
            Made::Value(value) => {
                proof_decl! { let ghost part = value; }
                let term = value.term.at(of.at.span, &of.at.via);
                proof_decl! { let ghost given = term; }
                let r = Predicate::truth(term);
                proof! {
                    if cut_free(*self, *old(self)) {
                        lemma_truth_said(*old(self), *table, *of, part, given, r);
                    }
                }
                r
            }
        }
    }

    /// An expression as a value.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> value_said(*old(self), *table, *of, r),
        decreases *of, 5int,
    )]
    pub(super) fn value(&mut self, of: &Expr, table: &Table) -> Val {
        let (span, via) = (of.outer.span, &of.outer.via);
        match self.made(of, table) {
            Made::Value(value) => {
                proof_decl! { let ghost bare = value; }
                let r = Val {
                    term: value.term.at(span, via),
                    kind: value.kind,
                    list: value.list,
                    types: value.types,
                    check: value.check,
                    whole: value.whole,
                    whole_of: value.whole_of,
                };
                proof! {
                    if cut_free(*self, *old(self)) {
                        lemma_value_at(*old(self), *table, *of, bare, r);
                    }
                }
                r
            }
            // "Fields cannot be assigned a boolean result": Splunk refuses the search but for
            // `(a=b)=(c=d)`, where a side that is undecided is not one that is false.
            Made::Test(test) => {
                proof_decl! { let ghost before = *self; }
                self.guess(of.at.span);
                proof! { self.lemma_aside_trans(before, *old(self)); before.lemma_aside_cuts(*old(self)); }
                Val::made(Term::bool(test).at(span, via), Kind::Text)
            }
        }
    }

    /// An expression with a sign before it.
    #[verus_spec(r =>
        requires
            of.says matches Says::Minus(_) || of.says matches Says::Plus(_),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 2int,
    )]
    fn unary(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Minus(_) => Made::Value(self.minus_arm(of, table)),
            // Splunk: `+lower(n)` is the text itself, `+l` the list.
            _ => self.plus_arm(of, table),
        }
    }

    /// Operands with operators between them, and the comparisons.
    #[verus_spec(r =>
        requires
            of.says matches Says::Chain(..) || of.says matches Says::Among(..)
                || of.says matches Says::AmongMacro(..) || of.says matches Says::Like(..)
                || of.says matches Says::Compare(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 2int,
    )]
    fn binary(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Chain(..) => self.chain_arm(of, table),
            Says::Among(..) => self.among_arm(of, table),
            Says::AmongMacro(..) => self.among_macro_arm(of, table),
            Says::Like(..) => self.like_arm(of, table),
            _ => self.compare_arm(of, table),
        }
    }

    /// What an expression gives: a value, or a condition.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 4int,
    )]
    pub(super) fn made(&mut self, of: &Expr, table: &Table) -> Made {
        proof! { old(self).lemma_aside_self(); }
        match &of.says {
            Says::Name(_) => Made::Value(self.name_arm(of, table)),
            Says::Number(_) => Made::Value(self.number_arm(of, table)),
            Says::Field(_) => Made::Value(self.field_arm(of, table)),
            Says::Text(_) => Made::Value(self.text_arm(of, table)),
            Says::All(_) | Says::Any(_) | Says::Xor(..) | Says::Not(_) => {
                let r = self.test(of, table);
                proof! {
                    if cut_free(*self, *old(self)) {
                        lemma_made_test(*old(self), *table, *of, r);
                    }
                }
                Made::Test(r)
            }
            Says::Minus(_) | Says::Plus(_) => self.unary(of, table),
            Says::Chain(..)
            | Says::Among(..)
            | Says::AmongMacro(..)
            | Says::Like(..)
            | Says::Compare(..) => self.binary(of, table),
            Says::Call(..) => self.call_arm(of, table),
            Says::Macro(_) => Made::Value(self.macro_arm(of, table)),
            Says::Unread(..) => Made::Value(self.unread_arm(of, table)),
        }
    }
}

/// A number the search writes, or a text that reads as none: with spaces around it as
/// without.
#[verus_spec(r =>
    ensures
        written_as(r, trimmed(of@)),
)]
pub(super) fn constant(of: &str) -> Val {
    written(of.trim())
}

verus! {

/// Whether a value is the number that a text reads as, or the text where it reads as none.
pub(in crate::spl) open spec fn written_as(r: Val, text: Seq<char>) -> bool {
    &&& !r.list
    &&& plainly(r.term.formal())
    &&& match number_of(text) {
        Some(v) => {
            &&& r.kind is Num
            &&& r.types == (Types { field: false, num: true, text: false })
            &&& r.whole == (v is Int)
            &&& v is Int || v is Real
            &&& r.whole_of matches Some(n) ==> v == Value::Int(n as int)
            &&& r.check is Num
            &&& forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, v)
        },
        None => {
            &&& r.kind is Str
            &&& r.types == (Types { field: false, num: false, text: true })
            &&& !r.whole
            &&& r.check is Str && r.whole_of is None
            &&& forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Str(text))
        },
    }
}

} // verus!
/// [`constant`] of a text as it is.
#[verus_spec(r =>
    ensures
        written_as(r, of@),
)]
fn written(of: &str) -> Val {
    match parsed::number(of) {
        Some(parsed::Number::Whole(n)) => Val::whole(n),
        Some(parsed::Number::Real(bits)) => {
            let double = Constant::Real(parsed::double(bits));
            proof_decl! { let ghost says = double; }
            let term = Term::constant(double);
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, term, at, Value::Real(bits)) by {
                    lemma_constant_worth(w, says, term, at);
                }
            }
            Val {
                types: Types::number_only(),
                ..Val::made(term, Kind::Num)
            }
        }
        None => {
            let term = Term::text(of);
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, term, at, Value::Str(of@)) by {
                    lemma_text_worth(w, term, at, of@);
                }
            }
            Val::made(term, Kind::Str)
        }
    }
}

verus! {

/// What an expression reads, from left to right as it is written: its names but `true` and
/// `false`, its fields in quotes, its numbers and texts. A function's name is none.
spec fn read_in(of: Expr) -> Seq<(int, Seq<char>)>
    decreases of, 1nat, 0nat,
{
    match of.says {
        Says::All(all) => read_list(of, all@.len() as int),
        Says::Any(all) => read_list(of, all@.len() as int),
        Says::Call(_, all) => read_list(of, all@.len() as int),
        Says::Xor(a, b) => read_in(*a) + read_in(*b),
        Says::Compare(_, _, a, b) => read_in(*a) + read_in(*b),
        Says::Like(a, b) => read_in(*a) + read_in(*b),
        Says::Not(a) => read_in(*a),
        Says::Minus(a) => read_in(*a),
        Says::Plus(a) => read_in(*a),
        Says::AmongMacro(a, _) => read_in(*a),
        Says::Among(tested, values) => read_in(*tested) + read_list(of, values@.len() as int),
        Says::Chain(first, rest) => read_in(*first) + read_list(of, rest@.len() as int),
        Says::Name(name) => if name@ == "true"@ || name@ == "false"@ || name@ == "TRUE"@ || name@
            == "FALSE"@ {
            Seq::empty()
        } else {
            seq![(0int, name@)]
        },
        Says::Field(name) => seq![(1int, name@)],
        Says::Number(written) => seq![(2int, written@)],
        Says::Text(written) => seq![(2int, written@)],
        Says::Macro(_) => Seq::empty(),
        Says::Unread(_, reads) => reads@.map_values(|x: Read| said_read(x)),
    }
}

/// What the first `n` expressions of an expression's list read.
spec fn read_list(of: Expr, n: int) -> Seq<(int, Seq<char>)>
    decreases of, 0nat, n,
{
    match of.says {
        Says::All(all) => if 0 < n <= all@.len() {
            read_list(of, n - 1) + read_in(all@[n - 1])
        } else {
            Seq::empty()
        },
        Says::Any(all) => if 0 < n <= all@.len() {
            read_list(of, n - 1) + read_in(all@[n - 1])
        } else {
            Seq::empty()
        },
        Says::Call(_, all) => if 0 < n <= all@.len() {
            read_list(of, n - 1) + read_in(all@[n - 1])
        } else {
            Seq::empty()
        },
        Says::Among(_, values) => if 0 < n <= values@.len() {
            read_list(of, n - 1) + read_in(values@[n - 1])
        } else {
            Seq::empty()
        },
        Says::Chain(_, rest) => if 0 < n <= rest@.len() {
            read_list(of, n - 1) + read_in(rest@[n - 1].1)
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

} // verus!
/// The names and literals of an expression, in the order they are written. A
/// function's own name is none, and nor are `true` and `false`.
#[verus_spec(r => ensures r@.map_values(|x: Read| said_read(x)) == read_in(*of))]
fn reads(of: &Expr) -> Vec<Read> {
    let mut found = Vec::new();
    read_into(of, &mut found);
    proof! { assert(found@.map_values(|x: Read| said_read(x)) =~= read_in(*of)); }
    found
}

/// [`reads`] behind what is found. The calls are as deep as the expression. The parser bounds
/// that, but not of a chain of `XOR`, which `read::either` nests as deep as it is long.
#[verus_spec(
    ensures
        final(found)@.map_values(|x: Read| said_read(x))
            == old(found)@.map_values(|x: Read| said_read(x)) + read_in(*of),
    decreases *of,
)]
fn read_into(of: &Expr, found: &mut Vec<Read>) {
    proof_decl! {
        let ghost said = |x: Read| said_read(x);
        let ghost start = found@.map_values(said);
    }
    match &of.says {
        Says::All(all) | Says::Any(all) | Says::Call(_, all) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    said == (|x: Read| said_read(x)),
                    (of.says matches Says::All(l) && l == *all) || (of.says matches Says::Any(l) && l == *all)
                        || (of.says matches Says::Call(_, l) && l == *all),
                    found@.map_values(said) == start + read_list(*of, i as int),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                read_into(&all[i], found);
                i += 1;
                proof! { assert(found@.map_values(said) =~= start + read_list(*of, i as int)); }
            }
        }
        Says::Among(tested, values) => {
            read_into(tested, found);
            proof_decl! { let ghost after = found@.map_values(said); }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= values@.len(),
                    said == (|x: Read| said_read(x)),
                    of.says matches Says::Among(_, l) && l == *values,
                    found@.map_values(said) == after + read_list(*of, i as int),
                decreases values@.len() - i,
            ))]
            while i < values.len() {
                read_into(&values[i], found);
                i += 1;
                proof! { assert(found@.map_values(said) =~= after + read_list(*of, i as int)); }
            }
        }
        Says::Chain(first, rest) => {
            read_into(first, found);
            proof_decl! { let ghost after = found@.map_values(said); }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= rest@.len(),
                    said == (|x: Read| said_read(x)),
                    of.says matches Says::Chain(_, l) && l == *rest,
                    found@.map_values(said) == after + read_list(*of, i as int),
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                read_into(&rest[i].1, found);
                i += 1;
                proof! { assert(found@.map_values(said) =~= after + read_list(*of, i as int)); }
            }
        }
        Says::Xor(a, b) | Says::Compare(_, _, a, b) | Says::Like(a, b) => {
            read_into(a, found);
            read_into(b, found);
        }
        Says::Not(a) | Says::Minus(a) | Says::Plus(a) | Says::AmongMacro(a, _) => {
            read_into(a, found);
        }
        Says::Name(name) => {
            let name_of = name.as_str();
            if !(name_of == "true" || name_of == "false" || name_of == "TRUE" || name_of == "FALSE")
            {
                found.push(Read::Name(name.clone()));
            }
        }
        Says::Field(name) => found.push(Read::Field(name.clone())),
        Says::Number(written) | Says::Text(written) => found.push(Read::Text(written.clone())),
        Says::Macro(_) => {}
        Says::Unread(_, reads) => again_into(reads, found),
    }
    proof! { assert(found@.map_values(said) =~= start + read_in(*of)); }
}

/// What each of `reads` says, behind what is found.
#[verus_spec(
    ensures
        final(found)@.map_values(|x: Read| said_read(x))
            == old(found)@.map_values(|x: Read| said_read(x)) + reads@.map_values(|x: Read| said_read(x)),
)]
fn again_into(reads: &[Read], found: &mut Vec<Read>) {
    proof_decl! {
        let ghost said = |x: Read| said_read(x);
        let ghost start = found@.map_values(said);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= reads@.len(),
            said == (|x: Read| said_read(x)),
            found@.map_values(said) == start + reads@.take(i as int).map_values(said),
        decreases reads@.len() - i,
    ))]
    while i < reads.len() {
        proof_decl! { let ghost before = found@; }
        found.push(again(&reads[i]));
        proof! {
            assert(found@.map_values(said) =~= before.map_values(said).push(said_read(reads@[i as int])));
            assert(reads@.take(i + 1).map_values(said)
                =~= reads@.take(i as int).map_values(said).push(said_read(reads@[i as int])));
        }
        i += 1;
        proof! {
            assert(found@.map_values(said) =~= start + reads@.take(i as int).map_values(said));
        }
    }
    proof! { assert(reads@.take(reads@.len() as int) =~= reads@); }
}

#[verus_spec(r => ensures said_read(r) == said_read(*of))]
fn again(of: &Read) -> Read {
    match of {
        Read::Name(name) => Read::Name(name.clone()),
        Read::Field(name) => Read::Field(name.clone()),
        Read::Text(text) => Read::Text(text.clone()),
    }
}

/// A macro nobody gave: a box of its name between backticks, over `args` and what the
/// call gives it.
#[verus_spec(r =>
    ensures
        r.name@ == "`"@ + of.name@ + "`"@,
        r.args@.len() == args@.len() + if of.given is Some {
            1int
        } else {
            0int
        },
        forall|k: int| 0 <= k < args@.len() ==> #[trigger] r.args@[k] == args@[k],
        of.given matches Some(given) ==> (r.args@.last() matches Argument::Of(t) && plainly(
            t.formal(),
        ) && forall|w: World, s: Scope|
            #[trigger] worth(w, t, s, Value::Str(given@))),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::single_char_add_str,
        reason = "a text is added, which has a contract"
    )
)]
pub(super) fn macro_box(of: &Called, mut args: Vec<Argument>) -> Boxed {
    if let Some(given) = &of.given {
        let text = Term::text(given);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, text, s, Value::Str(given@)) by {
                lemma_text_worth(w, text, s, given@);
            }
        }
        args.push(Argument::Of(text));
    }
    let mut name = "`".to_owned();
    name.push_str(&of.name);
    name.push_str("`");
    Boxed::new(&name, Why::Unresolved, args)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A term of so many calls, one in the other: each adds two levels.
    fn nested(calls: usize) -> Term {
        (0..calls).fold(Term::field("a", None), |of, _| {
            Term::call("floor", vec![of])
        })
    }

    /// A call of so many fields.
    fn wide(fields: usize) -> Term {
        let all = (0..fields).map(|_| Term::field("a", None)).collect();
        Term::call("concat", all)
    }

    #[test]
    fn a_term_may_nest_as_deep_as_an_expression() {
        assert_eq!(levels(nested(0).draft()), 1);
        assert_eq!(levels(nested(3).draft()), 7);
        assert!(!is_too_deep(nested(21).draft()) && !is_too_large(nested(21).draft()));
        assert!(is_too_deep(nested(22).draft()) && is_too_large(nested(22).draft()));
    }

    #[test]
    fn a_term_has_so_many_parts() {
        assert_eq!(parts(wide(0).draft()), 3);
        assert_eq!(parts(wide(5).draft()), 13);
        let (half, more) = (wide(98), wide(99));
        assert_eq!(parts(half.draft()), 199);
        assert!(!is_too_large_twice(half.draft(), more.draft()));
        assert!(is_too_large_twice(more.draft(), more.draft()));
        assert!(!is_too_large(wide(9_998).draft()) && is_too_large(wide(9_999).draft()));
        let (long, longer) = (wide(99_998), wide(99_999));
        assert!(!is_too_large_a_choice(long.draft()) && is_too_large_a_choice(longer.draft()));
        assert!(is_too_large_a_choice(nested(22).draft()));
    }
}
