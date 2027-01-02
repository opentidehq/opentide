//! ES|QL's expressions and conditions.
//!
//! Verus: proved in #5242

use opentide_core::ByteSpan;
use opentide_esql::Catalog;
use opentide_esql::reading::{Expr, Says};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::leading;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
use vstd::prelude::*;

use super::arithmetic::negated_number;
#[cfg(verus_keep_ghost)]
use super::array_proof::{
    agrees_array, array_item, item_read, item_type, item_value, lemma_array, lemma_array_alone,
    lemma_array_item, lemma_array_refused, list_items,
};
#[cfg(verus_keep_ghost)]
use super::call_proof::{casts_by, is_call};
#[cfg(verus_keep_ghost)]
use super::compared_said::gives_opaque_not;
#[cfg(verus_keep_ghost)]
use super::expr_proof::{
    lemma_bare_plain, lemma_beside_aggregates, lemma_condition_value, lemma_constant_truth,
    lemma_opaque, lemma_opaque_box, lemma_opaque_not_box, lemma_placed, lemma_same_state,
    lemma_span, lemma_unread, lemma_untyped,
};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_interval, all_proved, bare, calendar, cast_named, casts, chain_step, cols_of, column_in,
    column_of, const_of, everywhere, fits, fits_64, gives_chain, gives_column, gives_constant,
    gives_each, gives_expr, gives_opaque, gives_some, keeps, known_of, lemma_absent, lemma_first,
    lemma_leading, mapping_of, named_type, negates, proved, refused, representable, said_single,
    spans, typed,
};
#[cfg(verus_keep_ghost)]
use super::known_proof::{
    forgotten, lemma_known_forget, lemma_known_less, lemma_known_more, lemma_known_push,
    lemma_known_replace,
};
use super::lists::same_type;
#[cfg(verus_keep_ghost)]
use super::lists_proof::lemma_above_none;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::same::same;
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_choose_one;
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Length, Ty, Val, length, length_of, number, stored};
#[cfg(verus_keep_ghost)]
use crate::called::how_many;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Aggregate, Argument, Boxed, Constant, Duration, Json, Op, Predicate, Term, Unknown, Why, copy,
    list,
};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_plain_gives, tells, value_in, worth};
use crate::words::{Depends, OnFailure, Repeats, Truth};

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

/// A column of the query: the module's name for it, and what is known of it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Column {
    /// Its name in the module's rows.
    pub stored: String,
    /// Its type.
    pub ty: Ty,
    /// Whether it never holds a list.
    pub one: bool,
}

#[verus_verify]
impl Column {
    /// One that the query made, under its own name.
    #[verus_spec(r =>
        ensures
            r.stored@ == doubled(name@),
            r.ty == ty,
            r.one == one,
    )]
    pub fn made(name: &str, ty: Ty, one: bool) -> Self {
        Self {
            stored: stored(name),
            ty,
            one,
        }
    }
}

/// The columns at one point of a pipeline.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one thing the engine knows, and all mix"
)]
pub struct Env {
    /// Those with a name the query has given or read.
    pub columns: Columns,
    /// Whether the index may have others.
    pub open: bool,
    /// Whether these are fields of ECS.
    pub ecs: bool,
    /// Whether `@timestamp` is still the event's.
    pub clock: bool,
    /// Whether the rows are those of time series, not aggregated yet.
    pub series: bool,
}

/// The columns the query has named, each name once.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub struct Columns(pub(super) Vec<(String, Column)>);

#[verus_verify]
impl Columns {
    /// Where a name is.
    #[verus_spec(r =>
        ensures
            match r {
                Some(i) => i < self.0@.len() && self.0@[i as int].0@ == name@ && forall|j: int|
                    0 <= j < i ==> (#[trigger] self.0@[j]).0@ != name@,
                None => forall|j: int|
                    0 <= j < self.0@.len() ==> (#[trigger] self.0@[j]).0@ != name@,
            },
    )]
    fn find(&self, name: &str) -> Option<usize> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.0@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.0@[j]).0@ != name@,
            decreases self.0@.len() - i,
        ))]
        while i < self.0.len() {
            if self.0[i].0.as_str() == name {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// The column of a name.
    #[verus_spec(r =>
        ensures
            match r {
                Some(of) => known_of(self.0@).contains_key(name@) && known_of(self.0@)[name@]
                    == column_of(*of),
                None => !known_of(self.0@).contains_key(name@),
            },
    )]
    pub(super) fn get(&self, name: &str) -> Option<&Column> {
        match self.find(name) {
            Some(i) => {
                proof! { lemma_first(self.0@, name@, i as int); }
                Some(&self.0[i].1)
            }
            None => {
                proof! { lemma_absent(self.0@, name@); }
                None
            }
        }
    }

    /// Whether a name is one of them.
    pub fn has(&self, name: &str) -> bool {
        self.find(name).is_some()
    }

    /// Sets the column of a name: the first of that name is replaced, or one is added.
    #[verus_spec(
        ensures
            known_of(final(self).0@) == known_of(old(self).0@).insert(name@, column_of(column)),
    )]
    pub(super) fn insert(&mut self, name: String, column: Column) {
        proof_decl! {
            let ghost before = self.0@;
            let ghost label = name@;
            let ghost made = column;
        }
        match self.find(&name) {
            Some(i) => {
                self.0[i] = (name, column);
                proof! { lemma_known_replace(before, i as int, label, made, self.0@); }
            }
            None => {
                self.0.push((name, column));
                proof! { lemma_known_push(before, label, made, self.0@); }
            }
        }
    }

    /// Takes a name away: the others are left as they were.
    #[verus_spec(
        ensures
            known_of(final(self).0@) == known_of(old(self).0@).remove(name@),
    )]
    pub(super) fn remove(&mut self, name: &str) {
        let mut i = self.0.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.0@.len(),
                known_of(self.0@).remove(name@) == known_of(old(self).0@).remove(name@),
                forall|j: int| i <= j < self.0@.len() ==> (#[trigger] self.0@[j]).0@ != name@,
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            if self.0[i].0.as_str() == name {
                proof! { lemma_known_less(self.0@, i as int); }
                self.0.remove(i);
            }
        }
        proof! {
            lemma_absent(self.0@, name@);
            assert(known_of(self.0@).remove(name@) =~= known_of(self.0@));
        }
    }

    /// Every name with its column, in no order that means anything.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn list(&self) -> &[(String, Column)] {
        &self.0
    }

    /// Leaves every name and nothing else that is known of its column.
    #[verus_spec(
        ensures
            known_of(final(self).0@) == known_of(old(self).0@).map_values(
                |c: meaning::Column| forgotten(c),
            ),
    )]
    pub(super) fn forget(&mut self) {
        let mut out: Vec<(String, Column)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.0@.len(),
                self.0@ == old(self).0@,
                out@.len() == i,
                forall|j: int|
                    0 <= j < i ==> {
                        &&& (#[trigger] out@[j]).0@ == self.0@[j].0@
                        &&& out@[j].1.stored@ == self.0@[j].1.stored@
                        &&& out@[j].1.ty == Ty::Unknown
                        &&& !out@[j].1.one
                    },
            decreases self.0@.len() - i,
        ))]
        while i < self.0.len() {
            let name = self.0[i].0.clone();
            let stored = self.0[i].1.stored.clone();
            out.push((
                name,
                Column {
                    stored,
                    ty: Ty::Unknown,
                    one: false,
                },
            ));
            i += 1;
        }
        proof! { lemma_known_forget(self.0@, out@); }
        self.0 = out;
    }
}

#[verus_verify]
impl Env {
    /// A column.
    #[verus_spec(r =>
        ensures
            r.stored@ == meaning::stored(cols_of(*self), name@),
            r.ty == named_type(cols_of(*self), name@),
            r.one == said_single(cols_of(*self), name@),
    )]
    pub(super) fn column(&self, name: &str) -> Column {
        proof! { reveal_strlit("@timestamp"); reveal_strlit("$time"); }
        if let Some(column) = self.columns.get(name) {
            return Column {
                stored: column.stored.clone(),
                ty: column.ty,
                one: column.one,
            };
        }
        if self.clock && name == "@timestamp" {
            return Column {
                stored: "$time".to_owned(),
                ty: Ty::Time,
                one: true,
            };
        }
        let ty = if self.open && self.ecs {
            ecs_ty(name)
        } else {
            Ty::Unknown
        };
        Column::made(name, ty, false)
    }
}

/// How the values of a column are ranked.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub enum Rank {
    /// By their own order.
    Own,
    /// As addresses or versions, which no node does.
    Other,
    /// One or the other: the index mapping says which.
    Open(Unknown),
}

impl Rank {
    /// What goes by the values' own order, or the box that stands for it.
    pub fn choose(&self, own: Term, boxed: Term) -> Term {
        match self {
            Self::Own => own,
            Self::Other => boxed,
            Self::Open(why) => Term::open(why, own, boxed),
        }
    }
}

/// The aggregates of one `STATS`, while its expressions are read.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub struct Aggs {
    /// Those found so far.
    pub made: Vec<Aggregate>,
    /// The columns they read; an expression around them reads the keys.
    pub env: Env,
    /// The condition of the one being read.
    pub only: Option<Predicate>,
    /// The keys: the expression of each, its name and what is known of it.
    pub keys: Vec<(Expr, Column)>,
    /// Whether the `STATS` has a key at all.
    pub is_grouped: bool,
}

/// One lowering of an ES|QL query.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub struct Lower<'q> {
    /// The draft.
    pub s: Session<'q>,
    /// The query.
    pub text: &'q str,
    /// Each name it writes ([`opentide_esql::reading::Query::names`]).
    pub names: &'q [String],
    /// The columns here.
    pub env: Env,
    /// Where aggregates go.
    pub aggs: Option<Box<Aggs>>,
    /// A number for each name of the module's own.
    pub named: usize,
    /// Whether it computes with numbers of 32 bits, or may.
    pub narrow: bool,
    /// The columns of the module's own that later stages read.
    pub carried: Vec<String>,
    /// The most rows the end of a query without a `LIMIT` keeps.
    pub last_cut: u32,
}

/// Where a part stands, as far as the engine reads it by that.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default)]
pub struct Stands {
    /// Whether it is in a condition that chooses rows.
    pub choosing: bool,
    /// Whether it is in one of several comparisons of one operand, which the
    /// engine reads as one `IN`.
    pub several: bool,
    /// Whether it is a condition right under a `NOT`.
    pub under_not: bool,
}

/// A literal as a value.
#[verus_spec(r =>
    ensures
        gives_constant(r, of, ty),
)]
pub(super) fn constant(of: Constant, ty: Ty) -> Val {
    proof_decl! { let ghost given = of; }
    let r = Val::one(Term::constant(of), ty);
    proof! {
        if let Some(v) = value_in(given) {
            lemma_constant_truth(given);
            assert forall|w: World, at: Scope|
                #![trigger stays_worth(w, r.term, at, v)]
                stays_worth(w, r.term, at, v) by {
                assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                    w,
                    r.term,
                    here,
                    v,
                ) by {
                    lemma_constant_worth(w, given, r.term, here);
                }
            }
        }
    }
    r
}

/// The value of a literal that the query writes out, where the lowering has
/// one.
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> forall|l: Lower<'_>, stands: Stands|
            #[trigger] gives_expr(l, v, *expr, stands),
        r matches Some(v) ==> forall|l: Lower<'_>, stands: Stands|
            #[trigger] bare(l, v, *expr, stands),
        r is None && (expr.says is Number || expr.says is Null || expr.says is Bool
            || expr.says matches Says::Text(Some(_))) ==> (expr.says matches Says::Number(s)
            && refused(s@)),
)]
fn literal(expr: &Expr) -> Option<Val> {
    proof! { reveal(bare); }
    match &expr.says {
        Says::Null => Some(constant(Constant::Missing, Ty::Null)),
        Says::Bool(of) => Some(constant(Constant::Bool(*of), Ty::Bool)),
        Says::Number(written) => {
            let (of, ty) = number(written)?;
            proof! {
                let s = written@;
                if of is Real && leading(s) == s.len() {
                    lemma_leading(s);
                }
            }
            Some(constant(of, ty))
        }
        Says::Text(Some(of)) => Some(constant(Constant::Text(of.clone()), Ty::Text)),
        _ => None,
    }
}

/// A whole number as a term.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(n as int)),
)]
pub fn whole(n: i64) -> Term {
    let r = Term::constant(Constant::Int(n));
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(n as int)) by {
            lemma_constant_worth(w, Constant::Int(n), r, at);
        }
    }
    r
}

/// A box of a call that nothing but its arguments decides.
#[verus_spec(r =>
    ensures
        r.name@ == name@,
        r.args@ == args@.map_values(|x: Term| Argument::Of(x)),
        r.why is Unsupported,
        r.reads == Some(Depends::Args),
        r.same_answer == Some(Repeats::Always),
        r.on_failure == Some(OnFailure::Missing),
)]
pub fn pure(name: &str, args: Vec<Term>) -> Boxed {
    let mut given = Vec::with_capacity(args.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == args@,
            given@ =~= args@.take(iter.index() as int).map_values(|x: Term| Argument::Of(x)),
    ))]
    for arg in args {
        given.push(Argument::Of(arg));
        proof! { assert(args@.take(iter.index() as int + 1) =~= args@.take(iter.index() as int).push(arg)); }
    }
    proof! { assert(args@.take(args@.len() as int) =~= args@); }
    pure_of(name, given)
}

/// A box of a call that nothing but its arguments decides, each already said.
#[verus_spec(r =>
    ensures
        r.name@ == name@,
        r.args == args,
        r.why is Unsupported,
        r.reads == Some(Depends::Args),
        r.same_answer == Some(Repeats::Always),
        r.on_failure == Some(OnFailure::Missing),
)]
pub fn pure_of(name: &str, args: Vec<Argument>) -> Boxed {
    let mut of = Boxed::new(name, Why::Unsupported, args);
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    of
}

/// The values of some expressions, each in turn.
#[verus_spec(r =>
    ensures
        r@ == of@.map_values(|x: Val| x.term),
)]
pub fn terms(of: Vec<Val>) -> Vec<Term> {
    let mut terms = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            terms@ =~= of@.take(iter.index() as int).map_values(|x: Val| x.term),
    ))]
    for one in of {
        terms.push(one.term);
        proof! { assert(of@.take(iter.index() as int + 1) =~= of@.take(iter.index() as int).push(one)); }
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    terms
}

/// A text with its ASCII letters in upper case, as a box is called.
// unproved(library): vstd has no specification of `str::to_ascii_uppercase`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == meaning::upper(of@),
)]
pub fn uppercase(of: &str) -> String {
    of.to_ascii_uppercase()
}

/// The type that ECS gives a field.
// unproved(library): the fields that ECS has.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(word) => meaning::ecs_word(name@) == Some(word@),
            None => meaning::ecs_word(name@) is None,
        },
)]
pub fn ecs_type(name: &str) -> Option<&'static str> {
    opentide_ecs::field(name).map(|field| field.type_name.as_str())
}

/// The type that ECS gives a field, unknown where it has none.
#[verus_spec(r =>
    ensures
        r == meaning::ecs_type(name@),
)]
pub(super) fn ecs_ty(name: &str) -> Ty {
    proof! { reveal(meaning::ecs_type); }
    match ecs_type(name) {
        Some(type_name) => Ty::mapped(type_name),
        None => Ty::Unknown,
    }
}

/// Whether an expression stands by itself, with no parentheses and no `+`
/// around it.
#[verus_spec(r =>
    ensures
        r == (expr.at.start == expr.outer.start && expr.at.end == expr.outer.end),
)]
pub fn is_bare(expr: &Expr) -> bool {
    expr.at.start == expr.outer.start && expr.at.end == expr.outer.end
}

/// The range that two whole numbers of 32 bits are the ends of.
pub fn in_32_bits(of: &Term) -> Predicate {
    let least = vec![whole(i64::from(i32::MIN))];
    let least = Predicate::test(of.again(), Op::Ge, least, Truth::False);
    let most = vec![whole(i64::from(i32::MAX))];
    let most = Predicate::test(of.again(), Op::Le, most, Truth::False);
    Predicate::all(vec![least, most])
}

#[verus_verify]
impl Lower<'_> {
    /// The text of a part of the query.
    // unproved(library): `str::get`.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == meaning::source_at(self.text@, at),
    ))]
    pub fn of(&self, at: ByteSpan) -> String {
        self.text
            .get(at.start..at.end)
            .unwrap_or_default()
            .to_owned()
    }

    /// Why a value is open, for one field where the answer goes by it. Its name
    /// is the profile's: the language, the open value's and the field's.
    #[verus_spec(r =>
        ensures
            r.name() == open_name(name@, match field {
                Some(of) => Some(of@),
                None => None,
            }),
    )]
    pub fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut of = self.s.profile().unknown(name);
        let mut id = joined("esql", ':', name);
        if let Some(field) = field {
            id = joined(&id, ':', field);
        }
        of.id = id;
        of
    }

    /// The value of a string.
    #[expect(clippy::unused_self, reason = "one of the readers of an expression")]
    #[verus_spec(r =>
        ensures
            match r {
                    Some(s) => meaning::text_literal(*expr) == Some(s@),
                    None => meaning::text_literal(*expr) is None,
                },
    )]
    pub(super) fn string(&self, expr: &Expr) -> Option<String> {
        match &expr.says {
            Says::Text(of) => of.clone(),
            _ => None,
        }
    }

    /// The values of some expressions, in order.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r@.len() == of@.len(),
            all_proved(of@) ==> gives_each(*old(self), r@, of@, stands),
    )]
    pub(super) fn values(&mut self, of: &[Expr], stands: Stands) -> Vec<Val> {
        let mut values: Vec<Val> = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= of@.len(),
                    values@.len() == i,
                    keeps(*old(self), *self),
                    all_proved(of@) ==> gives_each(*old(self), values@, of@.take(i as int), stands),
                decreases of@.len() - i,
            )
        )]
        while i < of.len() {
            proof_decl! { let ghost before = *self; }
            let value = self.value(&of[i], stands);
            proof! {
                if all_proved(of@) {
                    lemma_same_state(*old(self), before, value, of@[i as int], stands);
                }
            }
            values.push(value);
            i += 1;
        }
        proof! { assert(of@.take(of@.len() as int) =~= of@); }
        values
    }

    /// An expression as a value.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> gives_expr(*old(self), r, *expr, stands) && bare(*old(self), r, *expr, stands),
            old(self).aggs is None && (expr.says matches Says::Name(Some(_))) ==> const_of(r.term) is None
                && (meaning::single(cols_of(old(self).env), *expr) ==> r.one),
    )]
    pub(super) fn value(&mut self, expr: &Expr, stands: Stands) -> Val {
        let key = self.key(expr);
        let of = match key {
            Some(key) => {
                proof! {
                    lemma_beside_aggregates(*old(self), key, *expr, stands);
                    lemma_bare_plain(*old(self), key, *expr, stands);
                }
                key
            }
            None => self.value_of(expr, stands),
        };
        proof_decl! { let ghost before = of; }
        let mut of = of;
        of.term = of.term.at(self.s.place(expr.at), self.s.via());
        proof! {
            if proved(*expr) {
                lemma_placed(*old(self), before, of, *expr, stands);
            }
        }
        of
    }

    /// The key of a `STATS` that an expression beside its aggregates repeats.
    #[verus_spec(r =>
        ensures
            self.aggs is None ==> r is None,
            r matches Some(v) ==> plainly(v.term.formal()) && get(v.term.formal(), "bool"@) is None
                && get(v.term.formal(), "const"@) is None,
    )]
    fn key(&self, expr: &Expr) -> Option<Val> {
        let aggs = self.aggs.as_ref()?;
        if matches!(expr.says, Says::Name(_)) {
            return None;
        }
        let mut i = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= aggs.keys@.len(),
                    self.aggs is Some,
                decreases aggs.keys@.len() - i,
            )
        )]
        while i < aggs.keys.len() {
            let (asked, key) = &aggs.keys[i];
            if same(self.text, asked, expr) {
                return Some(column_value(key));
            }
            i += 1;
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover, rlimit(40))]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> gives_expr(*old(self), r, *expr, stands) && bare(*old(self), r, *expr, stands),
            old(self).aggs is None && (expr.says matches Says::Name(Some(_))) ==> const_of(r.term) is None
                && (meaning::single(cols_of(old(self).env), *expr) ==> r.one),
    )]
    fn value_of(&mut self, expr: &Expr, stands: Stands) -> Val {
        match &expr.says {
            Says::Null | Says::Bool(_) | Says::Number(_) | Says::Text(Some(_)) => {
                match literal(expr) {
                    Some(value) => value,
                    None => {
                        let r = self.opaque(expr);
                        proof! {
                            lemma_untyped(cols_of(old(self).env), *expr);
                            lemma_opaque(*old(self), r, *expr, stands);
                            lemma_bare_plain(*old(self), r, *expr, stands);
                        }
                        r
                    }
                }
            }
            Says::Interval(..) => match self.fixed_span(expr) {
                Some(of) => {
                    let r = constant(Constant::Duration(Duration(of)), Ty::Span);
                    proof! { lemma_span(*old(self), r, of, *expr, stands); }
                    r
                }
                None => {
                    let r = self.opaque(expr);
                    proof! {
                        lemma_untyped(cols_of(old(self).env), *expr);
                        lemma_opaque(*old(self), r, *expr, stands);
                        lemma_bare_plain(*old(self), r, *expr, stands);
                    }
                    r
                }
            },
            Says::List(items) => self.array(expr, items, stands),
            // Beside aggregates only the keys are columns.
            Says::Name(Some(name)) if self.aggs.is_some() && !self.env.columns.has(name) => {
                let r = self.opaque(expr);
                proof! {
                    lemma_opaque(*old(self), r, *expr, stands);
                    lemma_bare_plain(*old(self), r, *expr, stands);
                }
                r
            }
            Says::Name(Some(name)) => named(&self.env, name),
            Says::Minus(of) => {
                let r = self.negative(of, stands);
                proof! { assert(negates(*expr, **of)); }
                r
            }
            Says::Chain(first, rest) => self.chained(expr, first, rest, stands),
            Says::Cast(of, to) => self.cast(expr, of, to, stands),
            Says::Call(call) => {
                let r = self.call(call, expr.at, stands);
                proof! { assert(is_call(*expr, *call)); }
                r
            }
            Says::Compare(..)
            | Says::All(_)
            | Says::Any(_)
            | Says::Not(_)
            | Says::In(..)
            | Says::InQuery(..)
            | Says::InTuples(..)
            | Says::IsNull(..)
            | Says::Like(_)
            | Says::Match(..) => {
                // What a `NOT` right over it is told stays with the condition.
                let cleared = Stands {
                    choosing: stands.choosing,
                    several: stands.several,
                    under_not: false,
                };
                let of = self.condition(expr, cleared);
                proof_decl! { let ghost condition = of; }
                let r = Val::one(Term::bool(of), Ty::Bool);
                proof! {
                    if proved(*expr) {
                        lemma_condition_value(*old(self), condition, r, *expr, stands);
                    }
                }
                r
            }
            Says::Text(None)
            | Says::Name(None)
            | Says::Parameter
            | Says::Star
            | Says::Options
            | Says::Deep
            | Says::Broken => {
                let r = self.opaque(expr);
                proof! {
                    if expr.says is Broken || expr.says matches Says::Text(None) {
                        lemma_unread(cols_of(old(self).env), *expr);
                    }
                    lemma_opaque(*old(self), r, *expr, stands);
                    lemma_bare_plain(*old(self), r, *expr, stands);
                }
                r
            }
        }
    }

    /// `::` and the conversions it stands for.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) && casts(*expr, *of, to@) ==> gives_expr(
                *old(self),
                r,
                *expr,
                stands,
            ) && bare(*old(self), r, *expr, stands),
    )]
    pub(super) fn cast(&mut self, expr: &Expr, of: &Expr, to: &str, stands: Stands) -> Val {
        let Some(function) = cast_function(to) else {
            let r = self.opaque(expr);
            proof! {
                if casts(*expr, *of, to@) {
                    lemma_unread(cols_of(old(self).env), *expr);
                    lemma_opaque(*old(self), r, *expr, stands);
                    lemma_bare_plain(*old(self), r, *expr, stands);
                }
            }
            return r;
        };
        let args = std::slice::from_ref(of);
        let r = self.function(&function, args, expr.at, stands);
        proof! {
            if proved(*expr) && casts(*expr, *of, to@) {
                reveal_with_fuel(everywhere, 1);
                assert(args@ =~= seq![*of]);
                assert(casts_by(*expr, function@, *of));
            }
        }
        r
    }

    /// Something whose value the query's text does not give: a parameter, a
    /// part that is too deep, a name or a text that does not read. A box of its
    /// text, which takes the event's row where it may read a column.
    #[verus_spec(r =>
        ensures
            gives_opaque(*self, r, *expr),
    )]
    pub(super) fn opaque(&self, expr: &Expr) -> Val {
        let mut args = Vec::new();
        if expr.has_name || matches!(expr.says, Says::Name(_) | Says::Deep) {
            args.push(Argument::Row);
        }
        let mut of = pure_of(&self.of(expr.at), args);
        if expr.has_parameter {
            of.why = Why::Unresolved;
        }
        proof_decl! { let ghost boxed = of; }
        let term = Term::boxed(of);
        proof! { lemma_opaque_box(*self, *expr, boxed, term); }
        Val {
            term,
            ty: Ty::Unknown,
            one: false,
        }
    }

    /// The box of the text of a part under a `NOT`, which the engine reads before
    /// it reads the part: `NOT TO_LOWER(s) == CONCAT("", "K")` is not the `not` of
    /// the comparison.
    #[verus_spec(r =>
        ensures
            gives_opaque_not(*self, r, *expr),
    )]
    pub(super) fn opaque_not(&self, expr: &Expr) -> Val {
        let mut args = Vec::new();
        if expr.has_name || matches!(expr.says, Says::Name(_) | Says::Deep) {
            args.push(Argument::Row);
        }
        let mut of = pure_of(&joined("NOT", ' ', &self.of(expr.at)), args);
        if expr.has_parameter {
            of.why = Why::Unresolved;
        }
        proof_decl! { let ghost boxed = of; }
        let term = Term::boxed(of);
        proof! {
            reveal_strlit("NOT");
            lemma_opaque_not_box(*self, *expr, boxed, term);
        }
        Val {
            term,
            ty: Ty::Unknown,
            one: false,
        }
    }

    /// A list the query writes out, `[1, -2]`: a constant of its items. The
    /// grammar takes numbers, truth values or texts in one, and no other part
    /// ([`agrees_array`]); a list that has another is asked of the engine.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract is of the value in a state")
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            expr.says is List,
            list_items(*expr) == parts@,
        ensures
            gives_expr(*self, r, *expr, stands),
            bare(*self, r, *expr, stands),
    )]
    fn array(&self, expr: &Expr, parts: &[(bool, Expr)], stands: Stands) -> Val {
        // A list of one is that value where it is read as a condition
        // (`WHERE [true]`), so a list of one truth value is that truth value.
        let truth = if parts.len() == 1 && !parts[0].0 {
            match &parts[0].1.says {
                Says::Bool(of) => Some(*of),
                _ => None,
            }
        } else {
            None
        };
        if let Some(of) = truth {
            let r = constant(Constant::Bool(of), Ty::Bool);
            proof! { lemma_array_alone(*self, r, *expr, stands); }
            return r;
        }
        let mut items: Vec<Json> = Vec::with_capacity(parts.len());
        let mut ty = Ty::Unknown;
        let mut i = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= parts@.len(),
                    items@.len() == i,
                    list_items(*expr) == parts@,
                    expr.says is List,
                    forall|k: int|
                        0 <= k < i ==> array_item(#[trigger] parts@[k])
                            && formal::value_of(json(items@[k])) == item_value(parts@[k]),
                    agrees_array(cols_of(self.env), *expr) ==> ty == if i == 0 {
                        Ty::Unknown
                    } else {
                        item_type(parts@[0])
                    },
                decreases parts@.len() - i,
            )
        )]
        while i < parts.len() {
            let minus = parts[i].0;
            let part = &parts[i].1;
            let read = match &part.says {
                Says::Number(written) => {
                    if minus {
                        let negative = negated_number(written);
                        number(negative.as_str())
                    } else {
                        number(written)
                    }
                }
                Says::Bool(of) if !minus => Some((Constant::Bool(*of), Ty::Bool)),
                Says::Text(Some(of)) if !minus => Some((Constant::Text(of.clone()), Ty::Text)),
                _ => None,
            };
            proof_decl! { let ghost taken = read; }
            proof! { assert(item_read(parts@[i as int], taken)); }
            let Some((of, of_ty)) = read else {
                let r = self.opaque(expr);
                proof! {
                    lemma_array_refused(cols_of(self.env), *expr, parts@, i as int);
                    lemma_opaque(*self, r, *expr, stands);
                    lemma_bare_plain(*self, r, *expr, stands);
                }
                return r;
            };
            let term = Term::constant(of);
            let Some((inner, _)) = term.as_constant() else {
                proof! { assert(false); }
                return self.opaque(expr);
            };
            let one = copy(inner);
            proof! { lemma_array_item(parts@[i as int], taken, json(one)); }
            items.push(one);
            ty = if i == 0 {
                of_ty
            } else if same_type(ty, of_ty) {
                ty
            } else {
                ty.with(of_ty)
            };
            proof! {
                reveal(agrees_array);
                if agrees_array(cols_of(self.env), *expr) {
                    let all = list_items(*expr);
                    assert(all == parts@);
                    assert(all[i as int] == parts@[i as int]);
                    assert(item_type(all[i as int]) == item_type(all[0]));
                }
            }
            i += 1;
        }
        proof_decl! { let ghost kept = items@; }
        let all = list(items);
        proof_decl! { let ghost made = Constant::Json(all); }
        let r = Val {
            term: Term::constant(Constant::Json(all)),
            ty,
            one: false,
        };
        proof! { lemma_array(*self, r, *expr, parts@, kept, made, stands); }
        r
    }

    /// The nanoseconds of a span a query writes, where it always has as many.
    #[verus_spec(r =>
        ensures
            r matches Some(n) ==> expr.says is Interval || expr.says is Text,
            r matches Some(n) ==> (expr.says is Interval ==> meaning::interval_value(*expr)
                    == Value::Duration(n as int)),
            r is None && expr.says is Interval && agrees_interval(*expr) && representable(
                meaning::span_of(*expr),
            ) ==> meaning::span_of(*expr) is None || calendar(meaning::span_of(*expr)),
    )]
    pub(super) fn fixed_span(&self, expr: &Expr) -> Option<i64> {
        match self.span(expr) {
            Some(of) => of.fixed(),
            None => None,
        }
    }

    /// The span a query writes, as an interval or in a text.
    #[verus_spec(r =>
        ensures
            spans(*expr, r),
    )]
    pub(super) fn span(&self, expr: &Expr) -> Option<Length> {
        match &expr.says {
            Says::Interval(count, unit) => length(count, unit, false),
            Says::Text(_) => length_of(&self.string(expr)?),
            _ => None,
        }
    }

    /// How the values of a column are ranked.
    #[verus_spec(r =>
        ensures
            match r {
                Rank::Own => !(of.ty is Ip) && !(of.ty is Version) && !(of.ty is Unknown),
                Rank::Other => of.ty is Ip || of.ty is Version,
                Rank::Open(why) => of.ty is Unknown && why.name() == mapping_of(*of),
            },
    )]
    pub(super) fn rank(&self, of: &Val) -> Rank {
        match of.ty {
            Ty::Ip | Ty::Version => Rank::Other,
            Ty::Unknown => {
                let why = self.unknown("mapping", of.column());
                proof! {
                    reveal_strlit("esql");
                    reveal_strlit("mapping");
                    reveal_strlit("esql:mapping:");
                    reveal_strlit("esql:mapping");
                    assert("esql:mapping"@ =~= "esql"@.push(':') + "mapping"@);
                    if column_in(of.term) is Some {
                        assert("esql:mapping:"@ =~= "esql:mapping"@.push(':'));
                    }
                }
                Rank::Open(why)
            }
            _ => Rank::Own,
        }
    }
}

verus! {

/// The name of an open value of ES|QL, for one field where it has one.
pub open spec fn open_name(name: Text, field: Option<Text>) -> Text {
    let of = "esql"@.push(':') + name;
    match field {
        Some(field) => of.push(':') + field,
        None => of,
    }
}

} // verus!
/// Whether a name after `::` is one of the conversions' types.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == cast_named(to@),
)]
fn is_cast_type(to: &str) -> bool {
    Catalog::cached().cast_type(to).is_some()
}

/// The function that a conversion's type stands for, the name being in lower
/// case as a query's is read.
#[verus_spec(r =>
    ensures
        match r {
            Some(f) => f@ == meaning::cast_function(to@),
            None => !cast_named(to@),
        },
)]
fn cast_function(to: &str) -> Option<String> {
    if !is_cast_type(to) {
        return None;
    }
    let name = if to == "bool" || to == "boolean" {
        "to_boolean"
    } else if to == "int" || to == "integer" {
        "to_integer"
    } else if to == "keyword" || to == "string" {
        "to_string"
    } else if to == "date" || to == "datetime" {
        "to_datetime"
    } else if to == "date_period" {
        "to_dateperiod"
    } else if to == "time_duration" {
        "to_timeduration"
    } else if to == "geo_point" {
        "to_geopoint"
    } else if to == "geo_shape" {
        "to_geoshape"
    } else if to == "cartesian_point" {
        "to_cartesianpoint"
    } else if to == "cartesian_shape" {
        "to_cartesianshape"
    } else {
        let mut name = "to_".to_owned();
        name.push_str(to);
        return Some(name);
    };
    Some(name.to_owned())
}

/// A list, or nothing where it is empty.
#[verus_spec(r =>
    ensures
        r.ty == ty && !r.one,
        plainly(r.term.formal()),
        gives_some(of, r),
)]
pub(super) fn some_of_it(of: Term, ty: Ty) -> Val {
    proof_decl! { let ghost list = of; }
    let same = of.again();
    proof_decl! { let ghost read = same; }
    let size = crate::called::size(same);
    proof_decl! { let ghost counted = size; }
    let zero = whole(0);
    proof_decl! { let ghost none = zero; }
    let zeros = vec![zero];
    proof! { assert(zeros@ =~= seq![none]); }
    let there = Predicate::test(size, Op::Gt, zeros, Truth::False);
    proof_decl! { let ghost test = there; }
    let cases = vec![(there, of)];
    proof! { assert(cases@ =~= seq![(test, list)]); }
    let term = Term::choose(cases, None);
    proof! {
        assert forall|w: World, at: Scope, items: Seq<Value>|
            #![trigger stays_worth(w, list, at, Value::List(items))]
            plainly(list.formal()) && stays_worth(w, list, at, Value::List(items)) && fits_64(
                items.len() as int,
            ) implies stays_worth(
            w,
            term,
            at,
            if items.len() == 0 {
                Value::Missing
            } else {
                Value::List(items)
            },
        ) by {
            let v = Value::List(items);
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                w,
                term,
                here,
                if items.len() == 0 {
                    Value::Missing
                } else {
                    v
                },
            ) by {
                assert(worth(w, list, here, v));
                assert(worth(w, read, here, v));
                assert(listed(v) == items);
                assert(worth(w, counted, here, how_many(v)));
                assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(
                    w,
                    p,
                    here,
                    items.len() > 0,
                ) by {
                    lemma_above_none(w, here, test, counted, none, items.len(), p);
                }
                lemma_choose_one(w, term, test, list, here, items.len() > 0, v);
            }
        }
    }
    Val {
        term,
        ty,
        one: false,
    }
}

verus! {

/// Whether a list has a name.
pub open spec fn has_text(names: Seq<String>, name: Text) -> bool {
    exists|k: int| 0 <= k < names.len() && #[trigger] names[k]@ == name
}

/// Whether what a module writes names a column: a member `field` that is a text, at any depth,
/// but in a constant.
pub open spec fn names_column(of: formal::Json, name: Text) -> bool
    decreases of, 0nat,
{
    match of {
        formal::Json::List(items) => exists|i: int|
            0 <= i < items.len() && names_column(#[trigger] items[i], name),
        formal::Json::Object(members) => exists|i: int|
            0 <= i < members.len() && member_names((#[trigger] members[i]).0, members[i].1, name),
        _ => false,
    }
}

/// The same of one member of an object.
pub open spec fn member_names(key: Text, value: formal::Json, name: Text) -> bool
    decreases value, 1nat,
{
    if key == "field"@ && value is Str {
        value->Str_0 == name
    } else {
        key != "const"@ && names_column(value, name)
    }
}

/// A list with one more text has that one and those it had.
proof fn lemma_has_pushed(names: Seq<String>, more: Seq<String>)
    requires
        more.len() == names.len() + 1,
        more.drop_last() == names,
    ensures
        forall|name: Text| #[trigger]
            has_text(more, name) <==> has_text(names, name) || more.last()@ == name,
{
    assert forall|name: Text| #[trigger] has_text(more, name) implies has_text(names, name)
        || more.last()@ == name by {
        let k = choose|k: int| 0 <= k < more.len() && #[trigger] more[k]@ == name;
        if k < names.len() {
            assert(names[k]@ == name);
        }
    }
    assert forall|name: Text|
        has_text(names, name) || more.last()@ == name implies #[trigger] has_text(more, name) by {
        if has_text(names, name) {
            let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k]@ == name;
            assert(more[k]@ == name);
        } else {
            assert(more[more.len() - 1]@ == name);
        }
    }
}

} // verus!
/// The names of the columns something reads.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_spec(
    ensures
        forall|name: Text| #[trigger] has_text(final(out)@, name) <==> (has_text(old(out)@, name)
            || names_column(json(*of), name)),
)]
pub fn read_by(of: &Json, out: &mut Vec<String>) {
    proof_decl! { let ghost before = out@; }
    match &of.kind {
        Is::List(items) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= items@.len(),
                    forall|name: Text| #[trigger] has_text(out@, name) <==> (has_text(before, name)
                        || exists|k: int| 0 <= k < i && names_column(json(#[trigger] items@[k]), name)),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                read_by(&items[i], out);
                i += 1;
            }
            proof! {
                let written = json(*of)->List_0;
                assert forall|k: int| 0 <= k < items@.len() implies #[trigger] written[k] == json(items@[k]) by {}
                assert forall|name: Text| #[trigger] has_text(out@, name) <==> (has_text(before, name)
                    || names_column(json(*of), name)) by {
                    if exists|k: int| 0 <= k < i && names_column(json(#[trigger] items@[k]), name) {
                        let k = choose|k: int| 0 <= k < i && names_column(json(#[trigger] items@[k]), name);
                        assert(names_column(written[k], name));
                    }
                    if names_column(json(*of), name) {
                        let k = choose|k: int| 0 <= k < written.len() && names_column(#[trigger] written[k], name);
                        assert(names_column(json(items@[k]), name));
                    }
                }
            }
        }
        Is::Object(members) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= members@.len(),
                    forall|name: Text| #[trigger] has_text(out@, name) <==> (has_text(before, name)
                        || exists|k: int| 0 <= k < i && member_names((#[trigger] members@[k]).0@, json(members@[k].1), name)),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                let (key, value) = &members[i];
                proof_decl! { let ghost so_far = out@; }
                let column = match &value.kind {
                    Is::Str(name) if key.as_str() == "field" => Some(name),
                    _ => None,
                };
                if let Some(name) = column {
                    out.push(name.clone());
                    proof! {
                        assert(out@.drop_last() =~= so_far);
                        lemma_has_pushed(so_far, out@);
                    }
                } else if key.as_str() != "const" {
                    read_by(value, out);
                }
                i += 1;
            }
            proof! {
                let written = json(*of)->Object_0;
                assert forall|k: int| 0 <= k < members@.len() implies #[trigger] written[k] == (members@[k].0@, json(members@[k].1)) by {}
                assert forall|name: Text| #[trigger] has_text(out@, name) <==> (has_text(before, name)
                    || names_column(json(*of), name)) by {
                    if exists|k: int| 0 <= k < i && member_names((#[trigger] members@[k]).0@, json(members@[k].1), name) {
                        let k = choose|k: int| 0 <= k < i && member_names((#[trigger] members@[k]).0@, json(members@[k].1), name);
                        assert(member_names(written[k].0, written[k].1, name));
                    }
                    if names_column(json(*of), name) {
                        let k = choose|k: int| 0 <= k < written.len() && member_names((#[trigger] written[k]).0, written[k].1, name);
                        assert(member_names(members@[k].0@, json(members@[k].1), name));
                    }
                }
            }
        }
        _ => {}
    }
}

/// Two texts with a mark between them.
#[verus_spec(r =>
    ensures
        r@ == of@.push(by) + more@,
)]
pub fn joined(of: &str, by: char, more: &str) -> String {
    let mut joined = String::new();
    joined.push_str(of);
    joined.push(by);
    joined.push_str(more);
    proof! { assert(joined@ =~= of@.push(by) + more@); }
    joined
}

/// A column as a value.
#[verus_spec(r =>
    ensures
        gives_column(r, *of),
)]
fn column_value(of: &Column) -> Val {
    let r = Val {
        term: Term::field(&of.stored, None),
        ty: of.ty,
        one: of.one,
    };
    proof! {
        let ghost name = of.stored@;
        assert forall|w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, one(column(Value::Map(at.row), name)))]
            stays_worth(w, r.term, at, one(column(Value::Map(at.row), name))) by {
            let v = one(column(Value::Map(at.row), name));
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                w,
                r.term,
                here,
                v,
            ) by {
                assert forall|x: means::Term| #[trigger] says_term(r.term.formal(), x) implies gives(
                    w,
                    x,
                    here,
                    v,
                ) by {
                    lemma_plain_gives(w, x, here, v);
                }
            }
        }
    }
    r
}

/// The column of a name as a value.
#[verus_spec(r =>
    ensures
        forall|l: Lower<'_>, of: Expr, stands: Stands|
            l.env == *env && (of.says matches Says::Name(Some(n)) && n@ == name@)
                ==> #[trigger] gives_expr(l, r, of, stands),
        forall|l: Lower<'_>, of: Expr, stands: Stands|
            l.env == *env && (of.says matches Says::Name(Some(n)) && n@ == name@)
                ==> #[trigger] bare(l, r, of, stands),
        const_of(r.term) is None,
        said_single(cols_of(*env), name@) ==> r.one,
)]
fn named(env: &Env, name: &str) -> Val {
    let found = env.column(name);
    let r = column_value(&found);
    proof! {
        reveal(bare);
        assert forall|l: Lower<'_>, of: Expr, stands: Stands|
            l.env == *env && (of.says matches Says::Name(Some(n)) && n@ == name@) implies
            #[trigger] gives_expr(l, r, of, stands) by {
            assert forall|q: Asked, w: World, at: Scope|
                fits(l, q, w, at) implies #[trigger] stays_worth(w, r.term, at, meaning::value(q, of))
                && (r.one ==> !(meaning::value(q, of) is List)) by {
                assert(meaning::value(q, of) == meaning::read(q, name@));
                assert(r.one ==> said_single(q.cols, name@));
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::{Column, Columns, cast_function};
    use crate::esql::value::Ty;
    use opentide_esql::Catalog;

    fn column(stored: &str, ty: Ty, one: bool) -> Column {
        Column {
            stored: stored.to_owned(),
            ty,
            one,
        }
    }

    fn names(of: &Columns) -> Vec<&str> {
        of.list().iter().map(|(name, _)| name.as_str()).collect()
    }

    /// What the proved contracts of `insert`, `remove` and `forget` say, held to the code.
    #[test]
    fn a_column_is_set_taken_away_and_forgotten_as_the_proof_says() {
        let mut of = Columns::default();
        of.insert("a".to_owned(), column("a1", Ty::Int, true));
        of.insert("b".to_owned(), column("b1", Ty::Text, false));
        // The first of a name is replaced, and no other name is touched.
        of.insert("a".to_owned(), column("a2", Ty::Long, false));
        assert_eq!(names(&of), ["a", "b"]);
        assert_eq!(
            of.get("a"),
            Some(&column("a2", Ty::Long, false)),
            "the column set is the one read"
        );
        assert_eq!(of.get("b"), Some(&column("b1", Ty::Text, false)));
        // A name taken away leaves the others, and one that is not there leaves all.
        of.remove("zzz");
        assert_eq!(names(&of), ["a", "b"]);
        of.remove("a");
        assert_eq!(names(&of), ["b"]);
        assert_eq!(of.get("a"), None);
        // Forgotten, a column keeps its name and where it is stored, and nothing else.
        of.insert("c".to_owned(), column("c1", Ty::Double, true));
        of.forget();
        assert_eq!(names(&of), ["b", "c"]);
        assert_eq!(of.get("b"), Some(&column("b1", Ty::Unknown, false)));
        assert_eq!(of.get("c"), Some(&column("c1", Ty::Unknown, false)));
    }

    #[test]
    fn every_type_of_the_catalog_casts_by_its_function() {
        for row in &Catalog::cached().types {
            assert_eq!(
                cast_function(&row.name).as_deref(),
                Some(row.function.as_str()),
                "{}",
                row.name
            );
        }
        assert_eq!(cast_function("nothing"), None);
    }
}
