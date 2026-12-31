//! The filter functions of a pipeline: those that `passing` proves, and the rest behind
//! the contract that is still pending.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

use super::super::super::DEPTH;
#[cfg(verus_keep_ghost)]
use super::super::super::captures::lemma_groups_fit;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_true_there;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::captures::regex_groups;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    DEPTH as DEEPEST, cidr_said, in_said, regex_said, wildcard_said,
};
#[cfg(verus_keep_ghost)]
use super::super::super::passing::passes_as;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::Place;

verus! {

/// What the call of such a filter is said to hold of is what its own reading says.
proof fn lemma_says(call: Call, depth: nat, said: spec_fn(Asked) -> Option<bool>)
    requires
        depth < DEEPEST,
        !call.stray,
        meaning::binds(call.name@, args_of(call)),
        ({
            let args = args_of(call);
            ||| call.name@ == "in"@ && said == (|q: Asked| in_said(q, args))
            ||| call.name@ == "cidr"@ && said == (|q: Asked| cidr_said(q, args))
            ||| call.name@ == "wildcard"@ && said == (|q: Asked| wildcard_said(q, args, call.at))
        }),
    ensures
        forall|q: Asked|
            said(q) is Some ==> #[trigger] says_call(call, false, depth)(q) == said(q)->0,
        call.name@ != "regex"@ && call.name@ != "test"@,
{
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("regex");
    assert("test"@[0] == 't' && "cidr"@[0] == 'c');
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "regex"@.len() == 5);
}

/// The same of `regex()`.
proof fn lemma_says_regex(call: Call, depth: nat)
    requires
        depth < DEEPEST,
        !call.stray,
        call.name@ == "regex"@,
        meaning::binds(call.name@, args_of(call)),
    ensures
        forall|q: Asked|
            regex_said(q, args_of(call), false) is Some ==> #[trigger] says_call(
                call,
                false,
                depth,
            )(q) == regex_said(q, args_of(call), false)->0,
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

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// The functions that are filters.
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
        let name = call.name.as_str();
        if name == "regex" {
            return self.regex_tested(call, cols);
        }
        if name != "in" && name != "cidr" && name != "wildcard" {
            return self.call_tested_rest(call, cols);
        }
        if self.depth >= DEPTH {
            return None;
        }
        let made = if name == "in" {
            self.in_values(call, cols)?
        } else if name == "cidr" {
            self.cidr(call, cols)?
        } else {
            self.wildcard(call, cols)?
        };
        let test = placed::put(&self.s, made, call.at);
        proof! {
            let args = args_of(*call);
            let said = if name@ == "in"@ {
                |q: Asked| in_said(q, args)
            } else if name@ == "cidr"@ {
                |q: Asked| cidr_said(q, args)
            } else {
                |q: Asked| wildcard_said(q, args, call.at)
            };
            let depth = self.depth as nat;
            assert(passes_as(self.place(*cols), made, said));
            lemma_says(*call, depth, said);
            lemma_plans_vendors(*self);
            let says = says_call(*call, false, depth);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] (Place { query: self.query@, cols: cols.layout() }).sees(q, w, s) implies true_when(w, test, s, says(q)) by {
                assert(self.place(*cols).sees(q, w, s));
                assert(said(q) is Some && true_when(w, made, s, said(q)->0));
            }
            lemma_true_there(self.plans(), self.query@, cols.layout(), test, says);
        }
        Some(Cond::of(test))
    }

    /// `regex()`, with a column for each named group of its expression.
    #[verus_spec(r =>
        requires
            call.name@ == "regex"@,
        ensures
            r matches Some(c) ==> true_there(self.plans(), self.query@, cols.layout(), c.test, says_call(*call, false, self.depth as nat))
                && captures_fit(self.plans(), self.query@, cols.layout(), c.extracts@, call_captures(self.query@, *call, self.depth as nat)),
    )]
    fn regex_tested(&self, call: &Call, cols: &Columns) -> Option<Cond> {
        if self.depth >= DEPTH {
            return None;
        }
        let made = self.regex(call, cols)?;
        proof_decl! { let ghost first = made.test; }
        let test = placed::put(&self.s, made.test, call.at);
        proof! {
            let args = args_of(*call);
            let said = |q: Asked| regex_said(q, args, false);
            let depth = self.depth as nat;
            assert(passes_as(self.place(*cols), first, said));
            lemma_says_regex(*call, depth);
            lemma_plans_vendors(*self);
            let says = says_call(*call, false, depth);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] (Place { query: self.query@, cols: cols.layout() }).sees(q, w, s) implies true_when(w, test, s, says(q)) by {
                assert(self.place(*cols).sees(q, w, s));
                assert(said(q) is Some && true_when(w, first, s, said(q)->0));
            }
            lemma_true_there(self.plans(), self.query@, cols.layout(), test, says);
            lemma_groups_fit(self.plans(), self.query@, cols.layout(), made.extracts@, regex_groups(*call));
        }
        Some(Cond {
            test,
            extracts: made.extracts,
        })
    }
}
