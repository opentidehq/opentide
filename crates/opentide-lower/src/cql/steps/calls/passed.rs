//! The filter functions of a pipeline: what `passing`, `captures`, `holding`, `among` and
//! `exists` prove of each, as one contract that holds of a row and of an element. A call is
//! left to the vendor only where `meaning` says nothing of it.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::Term;

#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

use super::super::super::DEPTH;
#[cfg(verus_keep_ghost)]
use super::super::super::captures::{lemma_groups_fit, takes_groups};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_true_there;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::captures::regex_groups;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    DEPTH as DEEPEST, array_regex_said, call_said, cidr_said, contains_said, exists_said, in_said,
    regex_said, test_said, text_said, wildcard_said,
};
#[cfg(verus_keep_ghost)]
use super::super::super::passing::{leaves, passes_as};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::Place;

verus! {

/// Whether a function looks for one text in another.
spec fn is_of_texts(name: Seq<char>) -> bool {
    name == "text:contains"@ || name == "text:startsWith"@ || name == "text:endsWith"@
}

/// Whether each argument of a call is of a parameter that its function has.
spec fn fits(call: Call) -> bool {
    !call.stray && meaning::binds(call.name@, args_of(call))
}

/// Whether it is said what a call holds of, wherever the row is seen.
pub(in crate::cql) open spec fn is_said(of: Place, call: Call, depth: nat) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) ==> call_said(q, call, depth)
}

/// Whether a call is the vendor's: it is said of no row of these columns.
pub(in crate::cql) open spec fn is_left(of: Place, call: Call, depth: nat) -> bool {
    forall|q: Asked| q.cols == of.cols ==> !(#[trigger] call_said(q, call, depth))
}

/// The call of such a filter is the vendor's where its own reading says nothing.
proof fn lemma_left(of: Place, call: Call, depth: nat, said: spec_fn(Asked) -> Option<bool>)
    requires
        leaves(of, call, call.name@, said),
        forall|q: Asked| #[trigger] call_said(q, call, depth) == (fits(call) && said(q) is Some),
    ensures
        is_left(of, call, depth),
{
    assert forall|q: Asked| q.cols == of.cols implies !(#[trigger] call_said(q, call, depth)) by {
        if fits(call) {
            assert(said(q) is None);
        }
    }
}

/// What the call of such a filter is said to hold of is what its own reading says.
proof fn lemma_says(call: Call, depth: nat, said: spec_fn(Asked) -> Option<bool>)
    requires
        depth < DEEPEST,
        ({
            let args = args_of(call);
            ||| call.name@ == "in"@ && said == (|q: Asked| in_said(q, args))
            ||| call.name@ == "cidr"@ && said == (|q: Asked| cidr_said(q, args))
            ||| call.name@ == "wildcard"@ && said == (|q: Asked| wildcard_said(q, args, call.at))
            ||| call.name@ == "test"@ && said == (|q: Asked| test_said(q, args, depth))
            ||| is_of_texts(call.name@) && said == (|q: Asked|
                text_said(q, call.name@, args, depth))
        }),
    ensures
        forall|q: Asked|
            said(q) is Some && call_said(q, call, depth) ==> #[trigger] says_call(
                call,
                false,
                depth,
            )(q) == said(q)->0,
        forall|q: Asked| #[trigger] call_said(q, call, depth) == (fits(call) && said(q) is Some),
        call.name@ != "regex"@,
{
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("regex");
    reveal_strlit("text:contains");
    reveal_strlit("text:startsWith");
    reveal_strlit("text:endsWith");
    assert("test"@[0] == 't' && "cidr"@[0] == 'c');
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "regex"@.len() == 5 && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15
        && "text:endsWith"@.len() == 13);
}

/// The same of `regex()`.
proof fn lemma_says_regex(call: Call, depth: nat)
    requires
        depth < DEEPEST,
        call.name@ == "regex"@,
    ensures
        forall|q: Asked|
            regex_said(q, args_of(call), false) is Some && fits(call) ==> #[trigger] says_call(
                call,
                false,
                depth,
            )(q) == regex_said(q, args_of(call), false)->0,
        forall|q: Asked| #[trigger]
            call_said(q, call, depth) == (fits(call) && regex_said(
                q,
                args_of(call),
                false,
            ) is Some),
{
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("regex");
    reveal_strlit("text:contains");
    reveal_strlit("text:startsWith");
    reveal_strlit("text:endsWith");
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "regex"@.len() == 5 && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15
        && "text:endsWith"@.len() == 13);
}

/// The same of a filter of the elements of an array.
proof fn lemma_says_array(call: Call, depth: nat, said: spec_fn(Asked) -> Option<bool>)
    requires
        depth < DEEPEST,
        ({
            let args = args_of(call);
            ||| call.name@ == "array:contains"@ && said == (|q: Asked| contains_said(q, args))
            ||| call.name@ == "array:regex"@ && said == (|q: Asked| array_regex_said(q, args))
            ||| call.name@ == "array:exists"@ && said == (|q: Asked| exists_said(q, args, depth))
        }),
    ensures
        forall|q: Asked|
            said(q) is Some && call_said(q, call, depth) ==> #[trigger] says_call(
                call,
                false,
                depth,
            )(q) == said(q)->0,
        forall|q: Asked| #[trigger] call_said(q, call, depth) == (fits(call) && said(q) is Some),
        call.name@ != "regex"@,
{
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("regex");
    reveal_strlit("text:contains");
    reveal_strlit("text:startsWith");
    reveal_strlit("text:endsWith");
    reveal_strlit("array:contains");
    reveal_strlit("array:regex");
    reveal_strlit("array:exists");
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "regex"@.len() == 5 && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15
        && "text:endsWith"@.len() == 13 && "array:contains"@.len() == 14 && "array:regex"@.len()
        == 11 && "array:exists"@.len() == 12);
}

/// Whether a condition tells of every row that is seen what `says` does.
pub(in crate::cql) open spec fn tells_of(
    of: Place,
    test: Predicate,
    says: spec_fn(Asked) -> bool,
) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> true_when(w, test, s, says(q))
}

/// Whether the columns that a filter adds are the named groups of `regex()`, and
/// those of no other function.
pub(in crate::cql) open spec fn adds_groups(
    of: Place,
    call: Call,
    extracts: Seq<(String, Term)>,
) -> bool {
    if call.name@ == "regex"@ {
        takes_groups(of, extracts, regex_groups(call))
    } else {
        extracts.len() == 0
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// The functions that are filters, as a stage of the pipeline.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(c) ==> true_there(old(self).plans(), old(self).query@, cols.layout(), c.test, says_call(*call, false, old(self).depth as nat))
                && captures_fit(old(self).plans(), old(self).query@, cols.layout(), c.extracts@, call_captures(old(self).query@, *call, old(self).depth as nat)),
    )]
    pub(in crate::cql) fn call_tested(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        let r = self.filter_call(call, cols);
        proof! {
            if r is Some {
                let c = r->Some_0;
                let (plans, query) = (old(self).plans(), old(self).query@);
                let says = says_call(*call, false, old(self).depth as nat);
                lemma_plans_vendors(*old(self));
                assert(old(self).place(*cols) == Place { query, cols: cols.layout() });
                lemma_true_there(plans, query, cols.layout(), c.test, says);
                if call.name@ == "regex"@ {
                    lemma_groups_fit(plans, query, cols.layout(), c.extracts@, regex_groups(*call));
                }
            }
        }
        r
    }

    /// A call of a filter wherever it stands: of a row, or of an element of an array.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(c) ==> tells_of(old(self).place(*cols), c.test, says_call(*call, false, old(self).depth as nat))
                && adds_groups(old(self).place(*cols), *call, c.extracts@) && is_said(old(self).place(*cols), *call, old(self).depth as nat),
            r is None ==> is_left(old(self).place(*cols), *call, old(self).depth as nat),
        decreases meaning::room(old(self).depth as nat), 1nat,
    )]
    pub(in crate::cql) fn filter_call(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        let name = call.name.as_str();
        if name == "regex" {
            return self.regex_tested(call, cols);
        }
        let of_texts =
            name == "text:contains" || name == "text:startsWith" || name == "text:endsWith";
        if name == "test" || name == "array:exists" || of_texts {
            return self.expression_tested(call, cols);
        }
        if name == "array:contains" || name == "array:regex" {
            return self.elements_tested(call, cols);
        }
        if name != "in" && name != "cidr" && name != "wildcard" {
            return None;
        }
        if self.depth >= DEPTH {
            return None;
        }
        let found = if name == "in" {
            self.in_values(call, cols)
        } else if name == "cidr" {
            self.cidr(call, cols)
        } else {
            self.wildcard(call, cols)
        };
        proof_decl! {
            let ghost args = args_of(*call);
            let ghost said = if name@ == "in"@ {
                |q: Asked| in_said(q, args)
            } else if name@ == "cidr"@ {
                |q: Asked| cidr_said(q, args)
            } else {
                |q: Asked| wildcard_said(q, args, call.at)
            };
            let ghost depth = self.depth as nat;
        }
        proof! {
            lemma_says(*call, depth, said);
            if found is None {
                assert(leaves(self.place(*cols), *call, name@, said));
                lemma_left(self.place(*cols), *call, depth, said);
            }
        }
        let made = found?;
        let test = placed::put(&self.s, made, call.at);
        proof! {
            assert(passes_as(self.place(*cols), made, said));
            let says = says_call(*call, false, depth);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies true_when(w, test, s, says(q)) by {
                assert(said(q) is Some && true_when(w, made, s, said(q)->0));
            }
        }
        Some(Cond::of(test))
    }

    /// The filters of what an expression gives, whose arguments stand one deeper.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            call.name@ == "test"@ || call.name@ == "array:exists"@ || is_of_texts(call.name@),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(c) ==> tells_of(old(self).place(*cols), c.test, says_call(*call, false, old(self).depth as nat))
                && adds_groups(old(self).place(*cols), *call, c.extracts@) && is_said(old(self).place(*cols), *call, old(self).depth as nat),
            r is None ==> is_left(old(self).place(*cols), *call, old(self).depth as nat),
        decreases meaning::room(old(self).depth as nat), 0nat,
    )]
    fn expression_tested(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        // The deepest that an argument is read.
        if self.depth >= DEPTH - 1 {
            return None;
        }
        self.depth += 1;
        let made = if call.name.as_str() == "test" {
            self.test_holds(call, cols)
        } else if call.name.as_str() == "array:exists" {
            self.array_exists(call, cols)
        } else {
            self.text_holds(call, cols)
        };
        self.depth -= 1;
        proof_decl! {
            let ghost args = args_of(*call);
            let ghost depth = self.depth as nat;
            let ghost said = if call.name@ == "test"@ {
                |q: Asked| test_said(q, args, depth)
            } else if call.name@ == "array:exists"@ {
                |q: Asked| exists_said(q, args, depth)
            } else {
                |q: Asked| text_said(q, call.name@, args, depth)
            };
        }
        proof! {
            if call.name@ == "array:exists"@ {
                lemma_says_array(*call, depth, said);
            } else {
                lemma_says(*call, depth, said);
            }
            if made is None {
                assert(leaves(old(self).place(*cols), *call, call.name@, said));
                lemma_left(old(self).place(*cols), *call, depth, said);
            }
        }
        let made = made?;
        proof_decl! { let ghost first = made; }
        let test = placed::put(&self.s, made, call.at);
        proof! {
            assert(passes_as(old(self).place(*cols), first, said));
            let says = says_call(*call, false, depth);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) implies true_when(w, test, s, says(q)) by {
                assert(said(q) is Some && true_when(w, first, s, said(q)->0));
            }
        }
        Some(Cond::of(test))
    }

    /// The filters of the elements of an array.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            call.name@ == "array:contains"@ || call.name@ == "array:regex"@,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(c) ==> tells_of(old(self).place(*cols), c.test, says_call(*call, false, old(self).depth as nat))
                && adds_groups(old(self).place(*cols), *call, c.extracts@) && is_said(old(self).place(*cols), *call, old(self).depth as nat),
            r is None ==> is_left(old(self).place(*cols), *call, old(self).depth as nat),
    )]
    fn elements_tested(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        if self.depth >= DEPTH {
            return None;
        }
        let found = if call.name.as_str() == "array:contains" {
            self.array_contains(call, cols)
        } else {
            self.array_regex(call, cols)
        };
        proof_decl! {
            let ghost args = args_of(*call);
            let ghost depth = self.depth as nat;
            let ghost said = if call.name@ == "array:contains"@ {
                |q: Asked| contains_said(q, args)
            } else {
                |q: Asked| array_regex_said(q, args)
            };
        }
        proof! {
            lemma_says_array(*call, depth, said);
            if found is None {
                assert(leaves(old(self).place(*cols), *call, call.name@, said));
                lemma_left(old(self).place(*cols), *call, depth, said);
            }
        }
        let made = found?;
        proof_decl! { let ghost first = made; }
        let test = placed::put(&self.s, made, call.at);
        proof! {
            assert(passes_as(old(self).place(*cols), first, said));
            let says = says_call(*call, false, depth);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) implies true_when(w, test, s, says(q)) by {
                assert(said(q) is Some && true_when(w, first, s, said(q)->0));
            }
        }
        Some(Cond::of(test))
    }

    /// `regex()`, with a column for each named group of its expression.
    #[verus_spec(r =>
        requires
            call.name@ == "regex"@,
        ensures
            r matches Some(c) ==> tells_of(self.place(*cols), c.test, says_call(*call, false, self.depth as nat))
                && adds_groups(self.place(*cols), *call, c.extracts@) && is_said(self.place(*cols), *call, self.depth as nat),
            r is None ==> is_left(self.place(*cols), *call, self.depth as nat),
    )]
    fn regex_tested(&self, call: &Call, cols: &Columns) -> Option<Cond> {
        if self.depth >= DEPTH {
            return None;
        }
        let found = self.regex(call, cols);
        proof_decl! {
            let ghost args = args_of(*call);
            let ghost said = |q: Asked| regex_said(q, args, false);
            let ghost depth = self.depth as nat;
        }
        proof! {
            lemma_says_regex(*call, depth);
            if found is None {
                assert(leaves(self.place(*cols), *call, "regex"@, said));
                lemma_left(self.place(*cols), *call, depth, said);
            }
        }
        let made = found?;
        proof_decl! { let ghost first = made.test; }
        let test = placed::put(&self.s, made.test, call.at);
        proof! {
            assert(passes_as(self.place(*cols), first, said));
            let says = says_call(*call, false, depth);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies true_when(w, test, s, says(q)) by {
                assert(said(q) is Some && true_when(w, first, s, said(q)->0));
            }
        }
        Some(Cond {
            test,
            extracts: made.extracts,
        })
    }
}
