//! The part of the shape classification every language shares: a table from an operator's (or
//! command's) name to its class, and how the classes of a query's parts combine into the query's.
//!
//! Each language file (`kql`, `spl`, and the ones issue 06b fills) walks its own typed tree and
//! asks [`Operators::shape`] for the class of each operator it meets; the table is where a
//! language says what it knows, and a catalog test beside it (`every_catalog_operator_is_classified`)
//! fails when the language's catalog grows an operator the table does not list. A name the table
//! does not list is [`QueryShape::Unknown`], never row-wise.

use super::QueryShape;

/// A language's operators (or commands), each with its class.
///
/// `table` is sorted by name, so that a lookup is a binary search: a query of a million stages is
/// a million lookups. A test holds each table sorted and free of duplicates
/// ([`Operators::is_sorted`]).
#[derive(Debug, Clone, Copy)]
pub(super) struct Operators {
    table: &'static [(&'static str, QueryShape)],
}

impl Operators {
    /// The operators of `table`, sorted by name.
    pub(super) const fn new(table: &'static [(&'static str, QueryShape)]) -> Self {
        Self { table }
    }

    /// The class of the operator `name`, exactly as spelt; [`QueryShape::Unknown`] when the table
    /// does not list it.
    pub(super) fn shape(&self, name: &str) -> QueryShape {
        self.table
            .binary_search_by(|(listed, _)| (*listed).cmp(name))
            .map_or(QueryShape::Unknown, |at| self.table[at].1)
    }

    /// Whether the table lists `name`.
    #[cfg(test)]
    pub(super) fn lists(&self, name: &str) -> bool {
        self.table
            .binary_search_by(|(listed, _)| (*listed).cmp(name))
            .is_ok()
    }

    /// Every name of the table, in order.
    #[cfg(test)]
    pub(super) fn names(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.table.iter().map(|(name, _)| *name)
    }

    /// Whether the names are strictly increasing: sorted and without a duplicate.
    #[cfg(test)]
    pub(super) fn is_sorted(&self) -> bool {
        self.table.windows(2).all(|pair| pair[0].0 < pair[1].0)
    }
}

/// The class of a query from the classes of its parts: row-wise only when every part is, and
/// aggregating as soon as one part is (a part that is not told does not outweigh one that is: both
/// are sent run by run). No parts at all is [`QueryShape::Unknown`]: there is nothing to say a
/// query reads rows.
pub(super) fn combine(parts: impl IntoIterator<Item = QueryShape>) -> QueryShape {
    let mut any = false;
    let mut unknown = false;
    for part in parts {
        any = true;
        match part {
            QueryShape::RowWise => {}
            QueryShape::Aggregating => return QueryShape::Aggregating,
            QueryShape::Unknown => unknown = true,
        }
    }
    if !any || unknown {
        QueryShape::Unknown
    } else {
        QueryShape::RowWise
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use QueryShape::{Aggregating, RowWise, Unknown};

    const TABLE: Operators = Operators::new(&[("a", RowWise), ("b", Aggregating), ("c", Unknown)]);

    #[test]
    fn a_listed_operator_has_its_class() {
        assert_eq!(TABLE.shape("a"), RowWise);
        assert_eq!(TABLE.shape("b"), Aggregating);
        assert_eq!(TABLE.shape("c"), Unknown);
    }

    #[test]
    fn an_operator_the_table_does_not_list_is_unknown_never_row_wise() {
        assert_eq!(TABLE.shape("d"), Unknown);
        assert_eq!(TABLE.shape(""), Unknown);
        assert_eq!(TABLE.shape("A"), Unknown);
    }

    #[test]
    fn the_table_lists_what_it_holds_and_only_that() {
        assert!(TABLE.lists("a"));
        assert!(TABLE.lists("c"));
        assert!(!TABLE.lists("d"));
        assert_eq!(TABLE.names().collect::<Vec<_>>(), ["a", "b", "c"]);
    }

    #[test]
    fn a_table_out_of_order_or_with_a_duplicate_is_not_sorted() {
        assert!(TABLE.is_sorted());
        assert!(!Operators::new(&[("b", RowWise), ("a", RowWise)]).is_sorted());
        assert!(!Operators::new(&[("a", RowWise), ("a", RowWise)]).is_sorted());
        assert!(Operators::new(&[]).is_sorted());
    }

    #[test]
    fn parts_that_are_all_row_wise_make_a_row_wise_query() {
        assert_eq!(combine([RowWise]), RowWise);
        assert_eq!(combine([RowWise, RowWise, RowWise]), RowWise);
    }

    #[test]
    fn one_aggregating_part_makes_the_query_aggregating_wherever_it_is() {
        assert_eq!(combine([Aggregating, RowWise]), Aggregating);
        assert_eq!(combine([RowWise, Aggregating]), Aggregating);
        assert_eq!(combine([Unknown, Aggregating]), Aggregating);
        assert_eq!(combine([Aggregating, Unknown]), Aggregating);
    }

    #[test]
    fn one_part_not_told_makes_the_query_not_told() {
        assert_eq!(combine([RowWise, Unknown]), Unknown);
        assert_eq!(combine([Unknown, RowWise, RowWise]), Unknown);
    }

    #[test]
    fn no_parts_is_not_told() {
        assert_eq!(combine([]), Unknown);
    }
}
