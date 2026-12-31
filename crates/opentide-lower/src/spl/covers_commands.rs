//! What is said of a command is said of some: each kind of stage that `staged::told_stage` names
//! has a stage. A definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::expression::{told_condition, told_covered};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Says, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::told_stage;
use vstd::prelude::*;

verus! {

/// `where 'a'="b"`, whatever is known of the columns.
proof fn check_where(cols: Layout, of: Stage)
    requires
        of.does matches Does::Where(Some(c)) && (c.says matches Says::Compare(_, _, a, b)
            && a.says is Field && b.says is Text),
    ensures
        told_stage(cols, of),
{
    reveal(told_covered);
    reveal(told_condition);
    if let Does::Where(Some(c)) = of.does {
        if let Says::Compare(_, _, a, b) = c.says {
            assert(told_covered(cols, *a) && !told_condition(*a));
            assert(told_covered(cols, *b) && !told_condition(*b));
            assert(told_covered(cols, c) && told_condition(c));
        }
    }
}

} // verus!
