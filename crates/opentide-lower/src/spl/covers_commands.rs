//! What is said of a command is said of some: each kind of stage that `staged::told_stage` names
//! has a stage. A definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::assigned::told_eval;
#[cfg(verus_keep_ghost)]
use super::expression::{told_condition, told_covered};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::eval_refused;
#[cfg(verus_keep_ghost)]
use super::plain::{Assigned, Does, Says, Stage};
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

/// `eval a=b`, whatever is known of the columns.
proof fn check_eval(cols: Layout, of: Stage, parts: Seq<Assigned>)
    requires
        of.does matches Does::Eval(Some(all)) && all@ == parts,
        parts.len() == 1,
        parts[0].name@ == "a"@,
        !parts[0].minus,
        parts[0].value matches Some(x) && x.says is Field,
    ensures
        told_stage(cols, of),
{
    reveal(told_covered);
    reveal(told_eval);
    reveal_strlit("a");
    let x = parts[0].value->0;
    assert(told_covered(cols, x));
    assert(!eval_refused(cols, x));
    assert(parts[0].name@.len() == 1);
}

} // verus!
