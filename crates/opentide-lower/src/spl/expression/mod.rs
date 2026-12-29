//! The expressions of `eval` and `where`.
//!
//! Splunk's fields hold texts, and what a comparison compares is said by how
//! its sides are written: a number asks for numbers, a quoted text for texts,
//! and two fields are numbers when both read as one.

mod calls;
mod conditions;
mod connected;
mod lists;
mod numbers;
mod operators;
mod texts;
mod times;

pub(super) use conditions::{matches, pattern};
pub(super) use texts::{groups, swapped};
pub(super) use times::timed;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::given;
#[cfg(verus_keep_ghost)]
use super::meaning::values::operators::{among, compared, holds};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    Made as Meant, Ty, argument, boxed as asked_box, known, made as meant, refused, truth,
};
#[cfg(verus_keep_ghost)]
use super::plain::Sign;
use super::plain::{Called, Expr, Read, Says};
use super::table::{Kind, Table, seconds, whole};
use crate::form::{Argument, Boxed, Constant, Json, Op, Predicate, Term, Why};
use crate::texts::number as parsed;
use crate::words::{As, Truth};
#[cfg(verus_keep_ghost)]
use connected::{
    lemma_all_test, lemma_any_test, lemma_not_test, lemma_part_smaller, lemma_test_said_at,
    lemma_test_said_stays,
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
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::times::lemma_dressed_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_worth, lemma_plain_gives, lemma_text_worth, true_when, worth,
};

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
/// it may have the type, and it holds a time only where it is of times.
pub(in crate::spl) open spec fn told_val(v: Val, w: World, at: Scope, a: Meant) -> bool {
    &&& worth(w, v.term, at, a.v)
    &&& has(v.types, a.ty)
    &&& v.kind is Time || no_time(a.v)
}

/// What the meaning asks of a call in `of`, as `name` with `args`.
pub(in crate::spl) open spec fn is_call(of: Expr, name: Seq<char>, args: Seq<Expr>) -> bool {
    of.says matches Says::Call(n, a) && n@ == name && a@ == args
}

/// Whether the second lowering has cut what the first has not: a part too large for a
/// module, which the meaning says nothing of.
pub(in crate::spl) open spec fn cut_free(me: Lowering, was: Lowering) -> bool {
    me.cut_parts() == was.cut_parts()
}

/// Whether `a` compared with `b` by `sign` holds.
pub(in crate::spl) open spec fn compare_holds(sign: Sign, a: Meant, b: Meant) -> bool {
    compared(sign, a, b) == Value::Bool(true)
}

/// Whether `a IN (b, c)` holds, `bs` being what the meaning gives the values.
pub(in crate::spl) open spec fn among_holds(a: Meant, bs: Seq<Meant>) -> bool {
    among(a, bs) == Value::Bool(true)
}

/// Whether `a like b` holds: Splunk's own answer, a condition's box where it has none.
pub(in crate::spl) open spec fn like_holds(
    on: meaning::On,
    a: Meant,
    b: Meant,
    ea: Expr,
    eb: Expr,
) -> bool {
    let args = seq![a, b];
    holds(
        match given(on, "like"@, args, seq![ea, eb]) {
            Some(made) => made,
            None => asked_box(on, "like"@, args.map_values(|m: Meant| argument(m)), true),
        },
    )
}

/// What [`Lowering::value`] ensures of its value `r`, where it cut no part. The
/// kind and the number of values are what the search alone says of the column. Where
/// the meaning's type is not a condition's (`eval` sets none, "Fields cannot be
/// assigned a boolean result": a condition is asked of [`Lowering::made`]), the term is
/// worth what the meaning gives and its type is one that the meaning gives.
pub(in crate::spl) open spec fn value_said(me: Lowering, table: Table, of: Expr, r: Val) -> bool {
    let cols = table.layout(me.elements());
    &&& r.kind == known(cols, of).kind
    &&& r.list == known(cols, of).list
    &&& forall|on: meaning::On, w: World, at: Scope|
        me.fits(table, on, w, at) && !refused(cols, of) && !(meant(on, of).ty is Bool) ==> {
            &&& #[trigger] worth(w, r.term, at, meant(on, of).v)
            &&& has(r.types, meant(on, of).ty)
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
    let cols = table.layout(me.elements());
    forall|on: meaning::On, w: World, at: Scope|
        me.fits(table, on, w, at) && !refused(cols, of) ==> #[trigger] true_when(
            w,
            r,
            at,
            told_truth(on, of),
        )
}

/// What [`Lowering::made`] ensures of what it makes, where it cut no part: a value as
/// [`value_said`] says, or a condition as [`test_said`] says. Which one it is, is
/// whether the meaning's type is a condition's.
pub(in crate::spl) open spec fn made_said(me: Lowering, table: Table, of: Expr, r: Made) -> bool {
    let cols = table.layout(me.elements());
    match r {
        Made::Value(v) => {
            &&& v.kind == known(cols, of).kind
            &&& v.list == known(cols, of).list
            &&& forall|on: meaning::On, w: World, at: Scope|
                me.fits(table, on, w, at) && !refused(cols, of) ==> {
                    &&& !(meant(on, of).ty is Bool)
                    &&& #[trigger] worth(w, v.term, at, meant(on, of).v)
                    &&& has(v.types, meant(on, of).ty)
                }
        },
        Made::Test(t) => {
            &&& known(cols, of).kind is Text
            &&& !known(cols, of).list
            &&& forall|on: meaning::On, w: World, at: Scope|
                me.fits(table, on, w, at) && !refused(cols, of) ==> {
                    &&& meant(on, of).ty is Bool
                    &&& #[trigger] true_when(w, t, at, holds(meant(on, of)))
                }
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
/// field's text, which a function may pick, any.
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

    /// Whether it is a field's alone.
    #[verus_spec(r => ensures r == (self.field && !self.num && !self.text))]
    pub(super) const fn only_field(self) -> bool {
        self.field && !self.num && !self.text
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
    /// A number with no digits after its point.
    pub whole: bool,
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
    )]
    pub(super) fn made(term: Term, kind: Kind) -> Self {
        Self {
            term,
            kind,
            list: false,
            types: Types::of(kind),
            whole: false,
        }
    }

    fn listed(self, list: bool) -> Self {
        Self { list, ..self }
    }
}

#[verus_verify]
impl Val {
    /// It as Splunk's number or text: a time is its seconds.
    #[verus_spec(r =>
        ensures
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

impl Val {
    // unproved(pending #5244)
    fn wants_number(&self) -> bool {
        self.kind == Kind::Num && !self.types.field
    }

    // unproved(pending #5244)
    fn wants_text(&self) -> bool {
        self.kind == Kind::Str && !self.types.field
    }

    /// The text it is, where it is one the search writes.
    // unproved(pending #5244)
    pub(super) fn literal(&self) -> Option<&str> {
        match self.term.as_constant() {
            Some((value, None)) => match &value.kind {
                Is::Str(of) => Some(of),
                _ => None,
            },
            _ => None,
        }
    }

    // unproved(pending #5244)
    pub(super) fn integer(&self) -> Option<i64> {
        match self.term.as_constant() {
            Some((value, None)) => match value.kind {
                Is::Int(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }
}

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
/// around the expression some of them.
const DEEP: usize = 36;

// unproved(pending #5244)
fn levels(of: &Json) -> usize {
    match &of.kind {
        Is::List(items) => 1 + items.iter().map(levels).max().unwrap_or(0),
        Is::Object(members) => 1 + members.iter().map(|(_, v)| levels(v)).max().unwrap_or(0),
        _ => 0,
    }
}

// unproved(pending #5244)
fn parts(of: &Json) -> usize {
    match &of.kind {
        Is::List(items) => 1 + items.iter().map(parts).sum::<usize>(),
        Is::Object(members) => 1 + members.iter().map(|(_, v)| parts(v)).sum::<usize>(),
        _ => 1,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// A field.
    #[verus_spec(r =>
        ensures
            r.types == (Types { field: true, num: false, text: false }) && !r.whole,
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
            whole: false,
        }
    }
}

impl Lowering<'_> {
    /// The box of a part this does not lower.
    // unproved(pending #5244)
    fn unknown(&self, of: &Expr, table: &Table) -> Val {
        let (name, args) = match &of.says {
            Says::Unread(name, reads) => (name.clone(), self.read_by(reads, table)),
            says => {
                // A box is called by what its part begins with.
                let name = match says {
                    Says::Chain(first, _) | Says::Like(first, _) => {
                        self.written(first).to_lowercase()
                    }
                    Says::Call(name, _) => name.clone(),
                    _ => self.written(of).to_lowercase(),
                };
                (name, self.read_by(&reads(of), table))
            }
        };
        Val::made(
            Term::boxed(Boxed::new(&name, Why::Unsupported, args)),
            Kind::Text,
        )
        .listed(true)
    }

    /// A part as the text that was read writes it, parentheses and all.
    // unproved(pending #5244)
    fn written(&self, of: &Expr) -> &str {
        let written = self.read.get(of.read.0..of.read.1);
        written.unwrap_or_default().trim()
    }

    /// The fields a part reads, for the arguments of its box.
    // unproved(pending #5244)
    fn read_by(&self, reads: &[Read], table: &Table) -> Vec<Argument> {
        let mut args = Vec::new();
        let mut names: Vec<&str> = Vec::new();
        for read in reads {
            match read {
                Read::Name(name) if !names.contains(&name.as_str()) => {
                    args.push(Argument::Of(self.field(name, table).term));
                    names.push(name);
                }
                Read::Name(_) => {}
                // A name in single quotes is a text in a box, quotes and all.
                Read::Field(name) => args.push(Argument::Of(Term::text(&format!("'{name}'")))),
                Read::Text(text) => args.push(Argument::Of(Term::text(text))),
            }
        }
        if args.len() > 200 {
            return vec![Argument::Row];
        }
        args
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// An expression as a condition, with the shape it is written in.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
        decreases *of, 1int,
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
        proof! { self.lemma_flags_aside(start); }
        proof_decl! { let ghost flipped = *self; }
        let inner = self.test(one, table);
        proof_decl! { let ghost tested = *self; }
        self.negated = !self.negated;
        proof! {
            self.lemma_flags_aside(tested);
            self.lemma_aside_trans(tested, flipped);
            self.lemma_aside_trans(flipped, start);
        }
        proof_decl! { let ghost part = inner; }
        let settled = Predicate::settle(inner);
        let r = Predicate::not(settled);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(start, flipped, tested);
                lemma_test_said_stays(flipped, start, *table, *one, part);
                lemma_not_test(start, *table, r, *of, *one, part, settled);
            }
        }
        r
    }

    /// `a XOR b`: the two sides, each as true or false, differ.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Xor(x, y) && *x == *a && *y == *b,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
    )]
    fn xor_test(&mut self, of: &Expr, a: &Expr, b: &Expr, table: &Table) -> Predicate {
        let a = Term::bool(Predicate::settle(self.test(a, table)));
        let b = Term::bool(Predicate::settle(self.test(b, table)));
        let made = is(a, Op::Eq(None), b).negated();
        if levels(made.draft()) > DEEP {
            self.session
                .cut(of.at.span, "an exclusive or too deep for a module");
            let unknown = Boxed::new("xor", Why::Unsupported, vec![Argument::Row]);
            Predicate::truth(Term::boxed(unknown).at(of.at.span, &of.at.via))
        } else {
            made
        }
    }

    /// What is no connective, as a condition.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> test_said(*old(self), *table, *of, r),
    )]
    fn expression_test(&mut self, of: &Expr, table: &Table) -> Predicate {
        match self.made(of, table) {
            Made::Test(test) => test,
            // `where x` is an error in Splunk, unless what it calls is not
            // known here.
            Made::Value(value) => Predicate::truth(value.term.at(of.at.span, &of.at.via)),
        }
    }

    /// An expression as a value.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> value_said(*old(self), *table, *of, r),
    )]
    pub(super) fn value(&mut self, of: &Expr, table: &Table) -> Val {
        let (span, via) = (of.outer.span, &of.outer.via);
        match self.made(of, table) {
            Made::Value(value) => {
                proof_decl! { let ghost bare = value.term; }
                let r = Val {
                    term: value.term.at(span, via),
                    kind: value.kind,
                    list: value.list,
                    types: value.types,
                    whole: value.whole,
                };
                proof! {
                    let cols = table.layout(old(self).elements());
                    if cut_free(*self, *old(self)) {
                        assert forall|on: meaning::On, w: World, at: Scope|
                            old(self).fits(*table, on, w, at) && !refused(cols, *of)
                                && !(meant(on, *of).ty is Bool) implies worth(w, r.term, at, meant(on, *of).v)
                                && has(r.types, meant(on, *of).ty) by {
                            assert(worth(w, bare, at, meant(on, *of).v));
                            lemma_dressed_worth(w, r.term, bare, at, meant(on, *of).v);
                        }
                    }
                }
                r
            }
            // "Fields cannot be assigned a boolean result."
            Made::Test(test) => {
                proof_decl! { let ghost cols = table.layout(old(self).elements()); }
                proof! {
                    if cut_free(*self, *old(self)) {
                        assert forall|on: meaning::On, w: World, at: Scope|
                            old(self).fits(*table, on, w, at) && !refused(cols, *of)
                                && !(meant(on, *of).ty is Bool) implies false by {
                            assert(true_when(w, test, at, holds(meant(on, *of))));
                        }
                    }
                }
                Val::made(Term::bool(test).at(span, via), Kind::Text)
            }
        }
    }

    /// An expression with a sign before it.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
    )]
    fn unary(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Minus(inner) => {
                let value = self.value(inner, table);
                if let Some(n) = value.integer() {
                    return Val {
                        whole: true,
                        ..Val::made(whole(n.saturating_neg()), Kind::Num)
                    }
                    .into();
                }
                self.negate(value).into()
            }
            // Splunk: `+lower(n)` is the text itself, `+l` the list.
            Says::Plus(inner) => match self.made(inner, table) {
                Made::Value(value) => Made::Value(Val {
                    term: value.term.at(inner.outer.span, &inner.outer.via),
                    ..value
                }),
                test @ Made::Test(_) => test,
            },
            _ => Made::Test(self.test(of, table)),
        }
    }

    /// Operands with operators between them, and the comparisons. It and
    /// `unary` are apart from `made` to keep each frame of the descent small.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
    )]
    fn binary(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Chain(first, rest) => {
                let mut value = self.value(first, table);
                for (join, side) in rest {
                    let right = self.value(side, table);
                    value = self.operate(of.at.span, *join, value, right);
                    let made = value.term.draft();
                    if parts(made) > 20_000 || levels(made) > DEEP {
                        self.session
                            .cut(of.at.span, "a chain too large for a module");
                        return self.unknown(of, table).into();
                    }
                }
                value.into()
            }
            Says::Among(tested, values) => {
                let tested = self.value(tested, table);
                let values = values.iter().map(|v| self.value(v, table)).collect();
                Made::Test(self.one_of(&tested, values))
            }
            Says::AmongMacro(tested, called) => {
                let tested = self.value(tested, table);
                let args = vec![Argument::Of(tested.term), Argument::Row];
                Made::Test(self.unsure(macro_box(called, args)))
            }
            Says::Like(left, right) => {
                let tested = self.value(left, table);
                let pattern = self.value(right, table);
                self.like(&tested, &pattern, left, right)
                    .map_or_else(|| self.unknown(of, table).into(), Made::Test)
            }
            Says::Compare(sign, written, left, right) => {
                let tested = self.value(left, table);
                let value = self.value(right, table);
                Made::Test(self.compare(*sign, &tested, value).written(written))
            }
            _ => self.unknown(of, table).into(),
        }
    }

    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
    )]
    pub(super) fn made(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Name(name) => self.names(name, table).into(),
            Says::Number(number) => constant(number).into(),
            Says::Field(name) => self.field(name, table).into(),
            Says::Text(text) => Val::made(Term::text(text), Kind::Str).into(),
            Says::All(_) | Says::Any(_) | Says::Xor(..) | Says::Not(_) => {
                Made::Test(self.test(of, table))
            }
            Says::Minus(_) | Says::Plus(_) => self.unary(of, table),
            Says::Chain(..)
            | Says::Among(..)
            | Says::AmongMacro(..)
            | Says::Like(..)
            | Says::Compare(..) => self.binary(of, table),
            Says::Call(name, args) => self.call(name, args, of, table),
            Says::Macro(called) => {
                let of = macro_box(called, vec![Argument::Row]);
                Val::made(Term::boxed(of), Kind::Text).listed(true).into()
            }
            Says::Unread(..) => self.unknown(of, table).into(),
        }
    }

    /// A name without quotes, in which a point puts two fields together.
    // TEMP(spl): proved by T3
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r.kind == if of@.contains('.') {
                Kind::Str
            } else {
                meaning::known_of(table.layout(self.elements()), of@).kind
            },
            r.list == if of@.contains('.') {
                false
            } else {
                meaning::known_of(table.layout(self.elements()), of@).list
            },
            forall|on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(*table, on, w, at) ==> told_val(
                    r,
                    w,
                    at,
                    meaning::values::name_made(on, of@),
                ),
    )]
    fn names(&self, of: &str, table: &Table) -> Val {
        // What follows a point is a number where the whole rest reads as one: Splunk
        // puts `n` and `2.5` together for `n.2.5`, never `n`, `2` and `5`.
        let Some((first, mut rest)) = of.split_once('.') else {
            return self.field(of, table);
        };
        let mut terms = vec![self.field(first, table).plain()];
        loop {
            let number = constant(rest);
            if number.kind == Kind::Num {
                terms.push(number.plain());
                break;
            }
            match rest.split_once('.') {
                Some((part, after)) => {
                    terms.push(self.field(part, table).plain());
                    rest = after;
                }
                None => {
                    terms.push(self.field(rest, table).plain());
                    break;
                }
            }
        }
        Val::made(Term::call("concat", terms), Kind::Str)
    }
}

// unproved(pending #5244)
const fn plain_kind(of: Kind) -> Kind {
    match of {
        Kind::Time => Kind::Num,
        kind => kind,
    }
}

/// A number the search writes.
#[verus_spec(r =>
    ensures
        !r.types.field && !r.list,
        match number_of(trimmed(of@)) {
            Some(v) => r.kind == Kind::Num && r.whole == (v is Int)
                && forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, v),
            None => r.kind == Kind::Str && !r.whole
                && forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Str(trimmed(of@))),
        },
)]
pub(super) fn constant(of: &str) -> Val {
    let of = of.trim();
    match parsed::number(of) {
        Some(parsed::Number::Whole(n)) => {
            let term = whole(n);
            Val {
                whole: true,
                ..Val::made(term, Kind::Num)
            }
        }
        Some(parsed::Number::Real(bits)) => {
            let double = Constant::Real(parsed::double(bits));
            proof_decl! { let ghost says = double; }
            let term = Term::constant(double);
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, term, at, Value::Real(bits)) by {
                    lemma_constant_worth(w, says, term, at);
                }
            }
            Val::made(term, Kind::Num)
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

/// The names and literals of an expression, in the order they are written. A
/// function's own name is none, and nor are `true` and `false`.
// unproved(pending #5244)
fn reads(of: &Expr) -> Vec<Read> {
    let mut found = Vec::new();
    let mut todo = vec![of];
    while let Some(one) = todo.pop() {
        match &one.says {
            Says::All(all) | Says::Any(all) | Says::Call(_, all) => todo.extend(all.iter().rev()),
            Says::Xor(a, b) | Says::Compare(_, _, a, b) | Says::Like(a, b) => {
                todo.extend([&**b, &**a]);
            }
            Says::Not(a) | Says::Minus(a) | Says::Plus(a) | Says::AmongMacro(a, _) => todo.push(a),
            Says::Among(tested, values) => {
                todo.extend(values.iter().rev());
                todo.push(tested);
            }
            Says::Chain(first, rest) => {
                todo.extend(rest.iter().rev().map(|(_, side)| side));
                todo.push(first);
            }
            Says::Name(name) => {
                if !matches!(name.as_str(), "true" | "false" | "TRUE" | "FALSE") {
                    found.push(Read::Name(name.clone()));
                }
            }
            Says::Field(name) => found.push(Read::Field(name.clone())),
            Says::Number(written) | Says::Text(written) => {
                found.push(Read::Text(written.clone()));
            }
            Says::Macro(_) => {}
            Says::Unread(_, reads) => found.extend(reads.iter().map(again)),
        }
    }
    found
}

// unproved(pending #5244)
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
