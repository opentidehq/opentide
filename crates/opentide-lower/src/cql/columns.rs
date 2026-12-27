//! What a column of a module holds, for the field of the query that it stands for.
//!
//! What is proved: two fields have two columns.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, own};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::column_of;

verus! {

/// Two fields have two columns, and neither is one that the module names itself.
pub proof fn lemma_columns_apart(a: Text, b: Text)
    ensures
        column_of(a) == column_of(b) ==> a == b,
        !own(column_of(a)),
{
    let (c, d) = (column_of(a), column_of(b));
    if c == d {
        let doubles = a.len() > 0 && a[0] == '$';
        let other = b.len() > 0 && b[0] == '$';
        if doubles && other {
            assert(a =~= c.skip(1));
            assert(b =~= d.skip(1));
        } else if doubles {
            assert(c[1] == '$' && c[0] == '$');
        } else if other {
            assert(d[1] == '$' && d[0] == '$');
        }
    }
    if a.len() > 0 && a[0] == '$' {
        assert(c[1] == '$');
    }
}

} // verus!
