//! Three-valued logic (specs/mir.md, "Predicates").

use vstd::prelude::*;

verus! {

/// "A predicate is `true`, `false` or `unknown`."
#[derive(Clone, Copy, Debug)]
pub enum Truth {
    /// "A filter keeps a row when its predicate is `true`."
    True,
    /// It is not.
    False,
    /// Neither.
    Unknown,
}

/// "Kleene's tables: `all` is false if one is false, else unknown if one is
/// unknown, else true"; "`all` of nothing is true".
pub open spec fn all(of: Seq<Truth>) -> Truth {
    if of.contains(Truth::False) {
        Truth::False
    } else if of.contains(Truth::Unknown) {
        Truth::Unknown
    } else {
        Truth::True
    }
}

/// "`any` is the mirror"; "`any` of nothing is false".
pub open spec fn any(of: Seq<Truth>) -> Truth {
    if of.contains(Truth::True) {
        Truth::True
    } else if of.contains(Truth::Unknown) {
        Truth::Unknown
    } else {
        Truth::False
    }
}

/// "Swaps true and false; unknown stays unknown."
pub open spec fn not(a: Truth) -> Truth {
    match a {
        Truth::True => Truth::False,
        Truth::False => Truth::True,
        Truth::Unknown => Truth::Unknown,
    }
}

/// "False when p is unknown, else p."
pub open spec fn settle(a: Truth) -> Truth {
    match a {
        Truth::Unknown => Truth::False,
        _ => a,
    }
}

/// `any` is the mirror of `all`: a check of the two tables against each other.
pub proof fn lemma_mirror(of: Seq<Truth>)
    ensures
        any(of) == not(all(of.map_values(|a: Truth| not(a)))),
{
    let turned = of.map_values(|a: Truth| not(a));
    assert forall|a: Truth| of.contains(a) == turned.contains(#[trigger] not(a)) by {
        if of.contains(a) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == a;
            assert(turned[i] == not(a));
        }
        if turned.contains(not(a)) {
            let i = choose|i: int| 0 <= i < turned.len() && turned[i] == not(a);
            assert(not(of[i]) == not(a));
            assert(of[i] == a);
        }
    }
    assert(turned.contains(not(Truth::True)) == of.contains(Truth::True));
    assert(turned.contains(not(Truth::Unknown)) == of.contains(Truth::Unknown));
}

/// The order of a chain does not matter, nor how often a part stands in it:
/// only which outcomes its parts have.
pub proof fn lemma_only_which(a: Seq<Truth>, b: Seq<Truth>)
    requires
        forall|v: Truth| a.contains(v) == b.contains(v),
    ensures
        all(a) == all(b),
        any(a) == any(b),
{
}

} // verus!
