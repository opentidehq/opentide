//! Whether a name or a call is of a table or of a value. The reader asks it of a
//! `let`, the lowering where a value and a table are written alike.
//!
//! Verus: out of scope (rule 3): it asks the catalogue

use opentide_kql::Catalog;

use super::tree::{Body, Of, Says, Stands};

/// What answers it: the catalogue, and which numbers are tables'
/// ([`Stands::Given`]).
#[derive(Clone, Copy)]
pub(super) struct Kinds<'k> {
    pub(super) catalog: &'k Catalog,
    pub(super) is_table_given: &'k dyn Fn(usize) -> bool,
}

impl Kinds<'_> {
    /// Whether a name stands for a table. One `let` after another: a chain of
    /// ten thousand aliases is a loop.
    pub(super) fn is_table<'a>(self, mut name: &'a str, mut stands: &'a Stands) -> bool {
        loop {
            let one = match stands {
                Stands::Nothing => {
                    return self.catalog.table(name).is_some() || name.ends_with("_CL");
                }
                Stands::Given(number) => return (self.is_table_given)(*number),
                Stands::Let(one) => one,
            };
            match &one.of {
                Of::Value(value) => match &value.says {
                    Says::Name(inner) if inner.text != name => {
                        (name, stands) = (&inner.text, &inner.stands);
                    }
                    _ => {
                        return value
                            .call()
                            .is_some_and(|call| self.gives_table(&call.name, &call.stands));
                    }
                },
                Of::Table(_) => return true,
                Of::Function(function) => return matches!(function.body, Body::Table(_)),
                Of::Unset(_) => return false,
            }
        }
    }

    /// Whether a call by a name gives a table.
    pub(super) fn gives_table(self, name: &str, stands: &Stands) -> bool {
        let Some((_, function)) = stands.function() else {
            return matches!(
                name,
                "table" | "_GetWatchlist" | "materialize" | "external_table"
            ) || self.catalog.asim_parser(name).is_some();
        };
        match &function.body {
            Body::Table(_) => true,
            Body::Value(body) => match &body.says {
                Says::Name(inner) => self.is_table(&inner.text, &inner.stands),
                _ => false,
            },
            Body::Nothing => false,
        }
    }

    /// Whether a call may give a table: not one of Kusto's own functions of
    /// values, nor one the query defines as a value.
    pub(super) fn may_be_table(self, name: &str, stands: &Stands) -> bool {
        self.gives_table(name, stands)
            || (stands.function().is_none() && self.catalog.function(name).is_none())
    }
}
