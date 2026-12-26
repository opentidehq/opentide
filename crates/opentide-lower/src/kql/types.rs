//! KQL's types, and a table with what is known of its columns.
//!
//! Verus: out of scope (rule 3): a finite table

use vstd::prelude::*;

use super::copies::Copies;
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

impl Type {
    /// By its name in KQL.
    pub(super) fn named(name: &str) -> Self {
        match name {
            "string" => Self::Str,
            "int" | "int32" => Self::Int,
            "long" | "int64" => Self::Long,
            "real" | "double" | "decimal" => Self::Real,
            "bool" | "boolean" => Self::Bool,
            "datetime" | "date" => Self::Time,
            "timespan" | "time" => Self::Span,
            "guid" | "uuid" | "uniqueid" => Self::Guid,
            "dynamic" => Self::Dyn,
            _ => Self::Unknown,
        }
    }

    /// Its name in the rows of the profile that convert values.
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

    pub(super) const fn is_whole(self) -> bool {
        matches!(self, Self::Int | Self::Long)
    }

    pub(super) const fn is_number(self) -> bool {
        matches!(self, Self::Int | Self::Long | Self::Real)
    }

    /// Whether a value of it may be of several types.
    pub(super) const fn is_loose(self) -> bool {
        matches!(self, Self::Dyn | Self::Unknown)
    }

    /// The type of one of two values.
    pub(super) fn or(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
            (a, b) if a.is_whole() && b.is_whole() => Self::Long,
            (a, b) if a.is_number() && b.is_number() => Self::Real,
            (Self::Dyn, _) | (_, Self::Dyn) => Self::Dyn,
            _ => Self::Unknown,
        }
    }
}

/// Columns, in their order.
pub(super) type Columns = Vec<(String, Type)>;

/// A table: its plan, and its columns.
pub(super) struct Table {
    pub(super) plan: Plan,
    pub(super) columns: Columns,
    /// Whether it may have others.
    pub(super) open: bool,
    /// What its rows are sorted by, as hidden columns, where something reads
    /// that. Empty when nothing sorted them.
    pub(super) order: Vec<(String, Dir, Place)>,
    /// Which of its columns have their lists, and which are copies of another.
    pub(super) copies: Copies,
}

impl Table {
    pub(super) fn new(plan: Plan, columns: Columns, open: bool) -> Self {
        Self {
            plan,
            columns,
            open,
            order: Vec::new(),
            copies: Copies::default(),
        }
    }

    /// The same, as a source gives it: each list is there as it came.
    pub(super) fn from_source(mut self) -> Self {
        self.copies = Copies::of_source();
        self
    }

    pub(super) fn find(&self, name: &str) -> Option<Type> {
        self.columns
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, ty)| *ty)
    }

    /// Sets a column: in its place where it is there, else at the end.
    pub(super) fn set(&mut self, name: &str, ty: Type) {
        self.copies.forget(name);
        self.typed(name, ty);
    }

    /// Says the type of a column, whose value stays.
    pub(super) fn typed(&mut self, name: &str, ty: Type) {
        match self.columns.iter_mut().find(|(n, _)| n == name) {
            Some(column) => column.1 = ty,
            None => self.columns.push((name.to_owned(), ty)),
        }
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

    /// The order of its rows.
    pub(super) fn order(&self) -> Order {
        order_of(&self.order)
    }
}

/// An order by columns.
pub(super) fn order_of(by: &[(String, Dir, Place)]) -> Order {
    Order(
        by.iter()
            .map(|(name, dir, place)| {
                (
                    Term::field(name, None),
                    Choice::of(*dir),
                    Choice::of(*place),
                )
            })
            .collect(),
    )
}
