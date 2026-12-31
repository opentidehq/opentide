//! What is said of an expression is said of some: each kind that `is_covered` names has
//! expressions that Splunk's type check takes too, and what is asked of a row is no more than
//! what it is written as. A definition here that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::{
    answers_as_splunk, asked, cut_free, fields_as_splunk, meaning, told_condition, told_covered,
};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::Layout;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

verus! {

/// A field, a text, a number and a macro nobody gave are covered, whatever they are.
proof fn check_one_value(cols: Layout, of: Expr)
    requires
        of.says is Field || of.says is Text || of.says is Number || of.says is Macro,
    ensures
        told_covered(cols, of),
        !told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
}

/// So is a name with no point.
proof fn check_name(cols: Layout, of: Expr)
    requires
        of.says matches Says::Name(name) && name@ == "user"@,
    ensures
        told_covered(cols, of),
{
    reveal(told_covered);
    reveal_strlit("user");
}

/// Two fields compared, by any sign, and a field beside a text.
proof fn check_comparison(cols: Layout, of: Expr)
    requires
        of.says matches Says::Compare(_, _, a, b) && a.says is Field && (b.says is Field
            || b.says is Text),
    ensures
        told_covered(cols, of),
        told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Compare(_, _, a, b) = of.says {
        check_one_value(cols, *a);
        check_one_value(cols, *b);
    }
}

/// `AND` and `OR` of conditions that are covered.
proof fn check_all_or_any(cols: Layout, of: Expr)
    requires
        of.says is All || of.says is Any,
        match of.says {
            Says::All(parts) => forall|i: int|
                0 <= i < parts@.len() ==> told_covered(cols, #[trigger] parts@[i])
                    && told_condition(parts@[i]),
            Says::Any(parts) => forall|i: int|
                0 <= i < parts@.len() ==> told_covered(cols, #[trigger] parts@[i])
                    && told_condition(parts@[i]),
            _ => false,
        },
    ensures
        told_covered(cols, of),
{
    reveal(told_covered);
    reveal(told_condition);
}

/// `NOT` of a comparison, and `XOR` of two conditions.
proof fn check_not_and_xor(cols: Layout, of: Expr)
    requires
        match of.says {
            Says::Not(a) => told_covered(cols, *a) && told_condition(*a) && !(a.says is Not),
            Says::Xor(a, b) => told_covered(cols, *a) && told_condition(*a) && told_covered(
                cols,
                *b,
            ) && told_condition(*b),
            _ => false,
        },
    ensures
        told_covered(cols, of),
{
    reveal(told_covered);
    reveal(told_condition);
}

/// What is asked of a place is this and no more.
proof fn check_asked(me: Lowering, table: Table, on: meaning::On, w: World, at: Scope)
    ensures
        asked(me, table, on, w, at) == (me.fits(table, on, w, at) && answers_as_splunk(on.env)
            && fields_as_splunk(on)),
        cut_free(me, me),
{
}

} // verus!
