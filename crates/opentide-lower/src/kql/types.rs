//! KQL's types, proved to be what KQL's meaning says of them, and a table with
//! what is known of its columns.

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::convert::lowercased;
use super::copies::Copies;
#[cfg(verus_keep_ghost)]
use super::cut::orders_by;
#[cfg(verus_keep_ghost)]
use super::frame::known;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::rows::set_column;
#[cfg(verus_keep_ghost)]
use super::meaning::values::type_name;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    calls::any_type, either_type, found, loose, number_type, type_named, whole_type,
};
use crate::form::{Choice, Order, Plan, Term};
use crate::words::{Dir, Place};

/// A type of KQL, as far as a lowering tells them apart.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Type {
    Str,
    Int,
    Long,
    Real,
    Bool,
    Time,
    Span,
    Guid,
    Dyn,
    /// A column of a table whose schema nobody gave: KQL treats what it does
    /// with one as with `dynamic`, but for an absent string.
    Unknown,
}

#[verus_verify]
impl Type {
    /// By its name in KQL.
    #[verus_spec(r =>
        ensures
            r == type_named(name@),
    )]
    pub(super) fn named(name: &str) -> Self {
        if name == "string" {
            Self::Str
        } else if name == "int" || name == "int32" {
            Self::Int
        } else if name == "long" || name == "int64" {
            Self::Long
        } else if name == "real" || name == "double" || name == "decimal" {
            Self::Real
        } else if name == "bool" || name == "boolean" {
            Self::Bool
        } else if name == "datetime" || name == "date" {
            Self::Time
        } else if name == "timespan" || name == "time" {
            Self::Span
        } else if name == "guid" || name == "uuid" || name == "uniqueid" {
            Self::Guid
        } else if name == "dynamic" {
            Self::Dyn
        } else {
            Self::Unknown
        }
    }

    /// By its name in `typeof(…)`, which takes it in any letter case.
    #[verus_spec(r =>
        ensures
            r == type_named(fold(Case::Ascii, name@)),
    )]
    pub(super) fn asked(name: &str) -> Self {
        let lower = lowercased(name);
        Self::named(&lower)
    }

    /// Its name in the rows of the profile that convert values.
    #[verus_spec(r =>
        ensures
            self != Type::Unknown ==> r@ == type_name(self),
    )]
    pub(super) const fn name(self) -> &'static str {
        match self {
            Self::Str => "string",
            Self::Int => "int",
            Self::Long => "long",
            Self::Real => "real",
            Self::Bool => "bool",
            Self::Time => "datetime",
            Self::Span => "timespan",
            Self::Guid => "guid",
            Self::Dyn => "dynamic",
            Self::Unknown => "unknown",
        }
    }

    /// Whether it is that type.
    #[verus_spec(r =>
        ensures
            r == (self == other),
    )]
    pub(super) const fn is(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Self::Str, Self::Str)
                | (Self::Int, Self::Int)
                | (Self::Long, Self::Long)
                | (Self::Real, Self::Real)
                | (Self::Bool, Self::Bool)
                | (Self::Time, Self::Time)
                | (Self::Span, Self::Span)
                | (Self::Guid, Self::Guid)
                | (Self::Dyn, Self::Dyn)
                | (Self::Unknown, Self::Unknown)
        )
    }

    /// Whether it is a whole number's.
    #[verus_spec(r =>
        ensures
            r == whole_type(self),
    )]
    pub(super) const fn is_whole(self) -> bool {
        matches!(self, Self::Int | Self::Long)
    }

    /// Whether it is a number's.
    #[verus_spec(r =>
        ensures
            r == number_type(self),
    )]
    pub(super) const fn is_number(self) -> bool {
        matches!(self, Self::Int | Self::Long | Self::Real)
    }

    /// Whether a value of it may be of several types.
    #[verus_spec(r =>
        ensures
            r == loose(self),
    )]
    pub(super) const fn is_loose(self) -> bool {
        matches!(self, Self::Dyn | Self::Unknown)
    }

    /// The type of one of two values: a typed one's beside a loose one.
    #[verus_spec(r =>
        ensures
            r == either_type(self, other),
    )]
    pub(super) const fn or(self, other: Self) -> Self {
        if self.is(other) {
            self
        } else if self.is_whole() && other.is_whole() {
            Self::Long
        } else if self.is_number() && other.is_number() {
            Self::Real
        } else if self.is_loose() && other.is_loose() {
            Self::Dyn
        } else if self.is_loose() {
            other
        } else if other.is_loose() {
            self
        } else {
            Self::Unknown
        }
    }

    /// The type of one of these values, `None` for none.
    #[verus_spec(r =>
        ensures
            r == (if types@.len() == 0 { None } else { Some(any_type(types@)) }),
    )]
    pub(super) fn one_of(types: &[Self]) -> Option<Self> {
        if types.is_empty() {
            return None;
        }
        let mut of = types[0];
        let mut i = 1;
        proof! { assert(types@.take(1).last() == types@[0]); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= types@.len(),
                of == any_type(types@.take(i as int)),
            decreases types@.len() - i,
        ))]
        while i < types.len() {
            of = of.or(types[i]);
            i += 1;
            proof! {
                let sofar = types@.take(i as int);
                assert(sofar.drop_last() =~= types@.take(i - 1));
                assert(sofar.last() == types@[i - 1]);
            }
        }
        proof! { assert(types@.take(i as int) =~= types@); }
        Some(of)
    }
}

/// Columns, in their order.
pub(super) type Columns = Vec<(String, Type)>;

/// A table: its plan, and its columns.
#[verus_verify]
pub(super) struct Table {
    pub(super) plan: Plan,
    pub(super) columns: Columns,
    /// Whether it may have others.
    pub(super) open: bool,
    /// What its rows are sorted by, as hidden columns, where something reads
    /// that. Empty when nothing sorted them.
    pub(super) order: Vec<(String, Dir, Place)>,
    /// The columns that a `union` named by their types, `a_long` for `a`, each with
    /// the name before. The next `union` reads the names before: to Kusto, two
    /// with no stage between them are one.
    pub(super) split: Vec<(String, String)>,
    /// Which of its columns have their lists, and which are copies of another.
    pub(super) copies: Copies,
}

#[verus_verify]
impl Table {
    #[verus_spec(r =>
        ensures
            r.plan == plan,
            r.columns == columns,
            r.open == open,
            r.order@.len() == 0,
            r.split@.len() == 0,
            r.copies.keeps_none(),
    )]
    pub(super) fn new(plan: Plan, columns: Columns, open: bool) -> Self {
        Self {
            plan,
            columns,
            open,
            order: Vec::new(),
            split: Vec::new(),
            copies: Copies::none(),
        }
    }

    /// The same, as a source gives it: each list is there as it came.
    #[verus_spec(r =>
        ensures
            r == (Table { copies: r.copies, ..self }),
            r.copies.keeps_none(),
    )]
    pub(super) fn sourced(self) -> Self {
        Self {
            copies: Copies::of_source(),
            ..self
        }
    }
}

#[verus_verify]
impl Table {
    /// Sets a column: in its place where it is there, else at the end.
    #[verus_spec(
        ensures
            *final(self) == (Table { columns: final(self).columns, copies: final(self).copies, ..*old(self) }),
            known(final(self).columns@) == set_column(known(old(self).columns@), name@, ty),
            old(self).copies.keeps_none() ==> final(self).copies.keeps_none(),
    )]
    pub(super) fn set(&mut self, name: &str, ty: Type) {
        self.copies.forget(name);
        self.typed(name, ty);
    }

    /// Says the type of a column, whose value stays.
    #[verus_spec(
        ensures
            *final(self) == (Table { columns: final(self).columns, ..*old(self) }),
            known(final(self).columns@) == set_column(known(old(self).columns@), name@, ty),
    )]
    pub(super) fn typed(&mut self, name: &str, ty: Type) {
        let mut there = false;
        let mut i = 0;
        proof_decl! { let ghost was = known(self.columns@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.columns@.len(),
                self.columns@.len() == was.len(),
                was == known(old(self).columns@),
                *self == (Table { columns: self.columns, ..*old(self) }),
                there == exists|j: int| 0 <= j < i && (#[trigger] was[j]).0 == name@,
                forall|j: int| 0 <= j < was.len() ==> #[trigger] known(self.columns@)[j] == if j < i && was[j].0 == name@ { (name@, ty) } else { was[j] },
            decreases self.columns@.len() - i,
        ))]
        while i < self.columns.len() {
            proof! { assert(known(self.columns@)[i as int] == was[i as int]); }
            if self.columns[i].0.as_str() == name {
                proof_decl! { let ghost so_far = known(self.columns@); }
                self.columns[i] = (name.to_owned(), ty);
                proof! { assert(known(self.columns@) =~= so_far.update(i as int, (name@, ty))); }
                there = true;
            }
            i += 1;
        }
        proof_decl! { let ghost looped = known(self.columns@); }
        if !there {
            self.columns.push((name.to_owned(), ty));
            proof! { assert(known(self.columns@) =~= looped.push((name@, ty))); }
        }
        proof! {
            let want = set_column(was, name@, ty);
            if there {
                assert forall|j: int| 0 <= j < was.len() implies looped[j] == #[trigger] want[j] by {}
                assert(looped =~= want);
            } else {
                assert forall|j: int| 0 <= j < was.len() implies looped[j] == #[trigger] was[j] by {}
                assert(looped =~= was);
            }
        }
    }
}

/// The type of the column of a name, the first of several.
#[verus_spec(r =>
    ensures
        r == found(known(columns@), name@),
)]
pub(super) fn type_in(columns: &[(String, Type)], name: &str) -> Option<Type> {
    let mut i = 0;
    proof! { assert(known(columns@).skip(0) =~= known(columns@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            found(known(columns@), name@) == found(known(columns@).skip(i as int), name@),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if columns[i].0.as_str() == name {
            return Some(columns[i].1);
        }
        proof! { assert(known(columns@).skip(i as int).drop_first() =~= known(columns@).skip(i + 1)); }
        i += 1;
    }
    None
}

impl Table {
    /// The name a column had before a `union` named it by its type.
    pub(super) fn before<'n>(&'n self, name: &'n str) -> &'n str {
        let found = self.split.iter().find(|(now, _)| now == name);
        found.map_or(name, |(_, before)| before)
    }

    /// Its columns by the names before.
    pub(super) fn named_before(&self) -> impl Iterator<Item = (&str, Type)> {
        self.columns.iter().map(|(n, ty)| (self.before(n), *ty))
    }

    /// The same rows with one more column.
    pub(super) fn with_column(self, name: &str, of: Term, ty: Type) -> Self {
        let mut table = self.with(|plan| plan.map(vec![(name.to_owned(), of)]));
        table.set(name, ty);
        table
    }

    /// The same rows by another plan.
    pub(super) fn with(mut self, plan: impl FnOnce(Plan) -> Plan) -> Self {
        self.plan = plan(self.plan);
        self
    }
}

#[verus_verify]
impl Table {
    /// The type of the column of a name.
    #[verus_spec(r =>
        ensures
            r == found(known(self.columns@), name@),
    )]
    pub(super) fn find(&self, name: &str) -> Option<Type> {
        type_in(&self.columns, name)
    }

    /// The order of its rows.
    #[verus_spec(r =>
        ensures
            orders_by(self.order@, r),
    )]
    pub(super) fn order(&self) -> Order {
        order_of(&self.order)
    }
}

/// An order by columns.
#[verus_spec(r =>
    ensures
        orders_by(by@, r),
)]
pub(super) fn order_of(by: &[(String, Dir, Place)]) -> Order {
    let mut keys = Vec::with_capacity(by.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            orders_by(by@.take(i as int), Order(keys)),
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        let (name, dir, place) = &by[i];
        proof_decl! { let ghost was = keys@; }
        keys.push((
            Term::field(name, None),
            Choice::of(*dir),
            Choice::of(*place),
        ));
        i += 1;
        proof! {
            let some = by@.take(i as int);
            assert forall|j: int| 0 <= j < was.len() implies #[trigger] keys@[j] == was[j] && some[j] == by@.take(i - 1)[j] by {}
        }
    }
    proof! { assert(by@.take(i as int) =~= by@); }
    Order(keys)
}
