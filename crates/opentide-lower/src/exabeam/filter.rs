//! A filter as a predicate: its connectives, which keep the query's shape, and its
//! tests of a field.
//!
//! What is proved: the predicate of a filter is true of a row exactly when `meaning`
//! says that the filter finds it.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::{Asks, Link, Part, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::column::{Column, Holds};
use super::glyphs::{Scalar, foreign, is, lower, wordless};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Named, other};
use super::numbers::{is_ipv4, is_ipv6, number};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::value_given;
use super::texts::Sought;
#[cfg(verus_keep_ghost)]
use super::texts::{alike, found};
use crate::form::{Predicate, Why};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{all, any, literal, not};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when};
#[cfg(verus_keep_ghost)]
use crate::words::Case;

/// How one value that a field is asked for is read.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub enum Reading {
    /// One test.
    Is(Sought),
    /// One of two: the open value of this name says whether it is the second.
    Either(&'static str, Sought, Sought),
    /// A value with no word: its characters, or nothing.
    NoWords(String),
    /// `null`.
    Null,
    /// The value of the `FOREACH`: its whole text, or its words.
    Given(bool),
    /// A value with `*` or `?`.
    Wildcard,
    /// A value between slashes: a regular expression, or else read as written.
    Slashed(String, Box<Reading>),
    /// No page gives it a meaning: the box's name, and why.
    Unsaid(&'static str, Why),
}

verus! {

/// Whether a field passes a value that is read so.
pub open spec fn passes(q: Asked, of: Named, read: Reading, token: Text, at: ByteSpan) -> bool
    decreases read,
{
    match read {
        Reading::Is(what) => found(q, of, what),
        Reading::Either(name, first, second) => if other(q, name@) {
            found(q, of, second)
        } else {
            found(q, of, first)
        },
        Reading::NoWords(text) => !other(q, "no_words"@) && meaning::has_text(q, of, text@),
        Reading::Null => !there(meaning::value_of(q, of)),
        Reading::Given(whole) => q.each is Some && (as_text(value_given(q)) matches Some(text)
            && if whole {
            meaning::is_text(q, of, text)
        } else {
            meaning::is_word_match_of(q, of, Case::Simple, text)
        }),
        Reading::Wildcard => meaning::is_wildcard_match(q, of, token),
        Reading::Slashed(pattern, rest) => if other(q, "slash_value"@) {
            passes(q, of, *rest, token, at)
        } else {
            meaning::is_regex_match(q, of, pattern@, None, at)
        },
        Reading::Unsaid(name, _) => meaning::unsaid(q, name@, at),
    }
}

/// Whether a term begins an alternative, where terms side by side are `OR`.
pub open spec fn begins(links: Seq<Link>, from: int) -> bool {
    from == 0 || meaning::unjoined(links, from)
}

/// Whether every term of the alternative that begins there is found.
pub open spec fn group_holds(q: Asked, links: Seq<Link>, from: int, depth: nat) -> bool {
    forall|i: int|
        0 <= i < links.len() && meaning::together(links, from, i) ==> meaning::holds(
            q,
            (#[trigger] links[i]).part,
            depth,
        )
}

/// Whether some alternative is.
pub open spec fn some_group(q: Asked, links: Seq<Link>, depth: nat) -> bool {
    exists|from: int|
        0 <= from < links.len() && begins(links, from) && #[trigger] group_holds(
            q,
            links,
            from,
            depth,
        )
}

/// An alternative is the terms from where it begins to where the next one does.
proof fn lemma_group(q: Asked, links: Seq<Link>, from: int, end: int, depth: nat, hold: Seq<bool>)
    requires
        0 <= from < end <= links.len(),
        forall|k: int| from < k < end ==> !#[trigger] meaning::unjoined(links, k),
        end == links.len() || meaning::unjoined(links, end),
        hold.len() == end - from,
        forall|k: int|
            0 <= k < hold.len() ==> #[trigger] hold[k] == meaning::holds(q, links[from + k].part, depth),
    ensures
        group_holds(q, links, from, depth) == (forall|k: int| 0 <= k < hold.len() ==> hold[k]),
{
    assert forall|i: int| 0 <= i < links.len() implies (#[trigger] meaning::together(links, from, i)
        <==> from <= i < end) by {
        if i >= end && from <= i {
            assert(meaning::unjoined(links, end));
        }
    }
    if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
        assert forall|i: int|
            0 <= i < links.len() && meaning::together(links, from, i) implies meaning::holds(
            q,
            (#[trigger] links[i]).part,
            depth,
        ) by {
            assert(hold[i - from]);
        }
    }
    if group_holds(q, links, from, depth) {
        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
            assert(meaning::together(links, from, from + k));
            assert(meaning::holds(q, links[from + k].part, depth));
        }
    }
}

/// `OR` finds what one of its parts does.
proof fn lemma_or(q: Asked, of: Part, parts: Seq<Part>, depth: nat, hold: Seq<bool>)
    requires
        of.says matches Says::Or(all) && all@ == parts,
        depth < meaning::deep(),
        hold.len() == parts.len(),
        forall|k: int|
            0 <= k < hold.len() ==> #[trigger] hold[k] == meaning::holds(q, parts[k], depth + 1),
    ensures
        meaning::holds(q, of, depth) == (exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    if meaning::holds(q, of, depth) {
        let i = choose|i: int|
            0 <= i < parts.len() && meaning::holds(q, #[trigger] parts[i], depth + 1);
        assert(hold[i]);
    }
    if exists|i: int| 0 <= i < hold.len() && hold[i] {
        let i = choose|i: int| 0 <= i < hold.len() && hold[i];
        assert(meaning::holds(q, parts[i], depth + 1));
    }
}

/// `AND` with no term side by side that no page joins, or where that is `AND`,
/// finds what all of its parts do.
proof fn lemma_and(q: Asked, of: Part, links: Seq<Link>, depth: nat, below: nat, hold: Seq<bool>)
    requires
        of.says matches Says::And(all) && all@ == links,
        depth < meaning::deep(),
        !meaning::has_unjoined(links) || !other(q, "adjacent"@),
        below == if meaning::has_unjoined(links) {
            depth + 2
        } else {
            depth + 1
        },
        hold.len() == links.len(),
        forall|k: int|
            0 <= k < hold.len() ==> #[trigger] hold[k] == meaning::holds(q, links[k].part, below),
    ensures
        meaning::holds(q, of, depth) == (forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    if meaning::holds(q, of, depth) {
        assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
            assert(meaning::holds(q, links[i].part, below));
        }
    }
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|i: int| 0 <= i < links.len() implies meaning::holds(
            q,
            (#[trigger] links[i]).part,
            below,
        ) by {
            assert(hold[i]);
        }
    }
}

/// Whether the meaning's alternative that begins at a term is found: what
/// `meaning::holds` writes under its `exists`.
pub open spec fn meant_group(q: Asked, links: Seq<Link>, depth: nat) -> bool {
    exists|from: int|
        0 <= from < links.len() && (from == 0 || #[trigger] meaning::unjoined(links, from))
            && forall|i: int|
            0 <= i < links.len() && meaning::together(links, from, i) ==> meaning::holds(
                q,
                (#[trigger] links[i]).part,
                depth,
            )
}

/// The two say the same, whatever is found.
proof fn lemma_meant(q: Asked, links: Seq<Link>, depth: nat)
    requires
        links.len() > 0,
    ensures
        meant_group(q, links, depth) == some_group(q, links, depth),
{
    hide(meaning::holds);
    hide(meaning::together);
    if meant_group(q, links, depth) && !group_holds(q, links, 0, depth) {
        let from = choose|from: int|
            0 < from < links.len() && #[trigger] meaning::unjoined(links, from) && forall|i: int|
                0 <= i < links.len() && meaning::together(links, from, i) ==> meaning::holds(
                    q,
                    (#[trigger] links[i]).part,
                    depth,
                );
        assert(group_holds(q, links, from, depth));
        assert(begins(links, from));
    }
    if group_holds(q, links, 0, depth) {
        assert(begins(links, 0));
    }
    if some_group(q, links, depth) {
        let from = choose|from: int|
            0 <= from < links.len() && begins(links, from) && #[trigger] group_holds(
                q,
                links,
                from,
                depth,
            );
        assert(from == 0 || meaning::unjoined(links, from));
        assert forall|i: int|
            0 <= i < links.len() && meaning::together(links, from, i) implies meaning::holds(
            q,
            (#[trigger] links[i]).part,
            depth,
        ) by {}
    }
}

/// Where terms side by side are `OR`, it finds what one alternative does.
proof fn lemma_apart(q: Asked, of: Part, links: Seq<Link>, depth: nat)
    requires
        of.says matches Says::And(all) && all@ == links,
        depth < meaning::deep(),
        meaning::has_unjoined(links),
        other(q, "adjacent"@),
    ensures
        meaning::holds(q, of, depth) == some_group(q, links, depth + 2),
{
    assert(meaning::holds(q, of, depth) == meant_group(q, links, depth + 2));
    lemma_meant(q, links, depth + 2);
}

} // verus!

/// How deep in predicates a connective may be and still be lowered.
#[verus_spec(r =>
    ensures
        r == meaning::deep(),
)]
const fn deep() -> usize {
    12
}

/// Whether no page says how a term is joined to the one before it.
#[verus_spec(r =>
    requires
        i < links@.len(),
    ensures
        r == meaning::unjoined(links@, i as int),
)]
fn apart(links: &[Link], i: usize) -> bool {
    i > 0 && !links[i].joined && !(is_free(&links[i - 1]) && is_free(&links[i]))
}

/// Free text as it is.
#[verus_spec(r =>
    ensures
        r == meaning::is_free(*link),
)]
fn is_free(link: &Link) -> bool {
    link.bare && matches!(link.part.says, Says::Free(_))
}

/// Whether a chain has a term that no page joins.
#[verus_spec(r =>
    ensures
        r == meaning::has_unjoined(links@),
)]
fn has_apart(links: &[Link]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= links@.len(),
            forall|k: int| k < i ==> !#[trigger] meaning::unjoined(links@, k),
        decreases links@.len() - i,
    ))]
    while i < links.len() {
        if apart(links, i) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether two values are asked for with one test.
#[verus_spec(r =>
    ensures
        r == alike(*a, *b),
)]
fn one_test(a: &Sought, b: &Sought) -> bool {
    match (a, b) {
        (Sought::Words(a), Sought::Words(b)) => foreign(a) == foreign(b),
        (Sought::Text(_), Sought::Text(_))
        | (Sought::Part(_), Sought::Part(_))
        | (Sought::Number(_), Sought::Number(_))
        | (Sought::Bool(_), Sought::Bool(_))
        | (Sought::Address(_), Sought::Address(_)) => true,
        _ => false,
    }
}

/// How `field==value` reads a value that is neither a parameter, `null` nor a
/// keyword.
#[verus_spec(r =>
    requires
        value.reads(),
        meaning::parameter(value.token@) is None,
        !meaning::is_null(value.token@),
        meaning::keyword(value.token@) is None,
        !meaning::part_keyword(value.token@),
    ensures
        !(r is Given),
        forall|q: Asked, of: Named, at: ByteSpan| of.holds == holds ==>
            #[trigger] meaning::is_exactly(q, of, value.token@, at) == passes(q, of, r, value.token@, at),
        r matches Reading::Is(what) ==> forall|q: Asked, of: Named, at: ByteSpan| of.holds == holds ==>
            #[trigger] meaning::is_exactly(q, of, value.token@, at) == found(q, of, what),
)]
fn exact(holds: Holds, value: &Scalar) -> Reading {
    if matches!(holds, Holds::Time) {
        return Reading::Unsaid("time value", Why::Unsupported);
    }
    match value.boolean() {
        Some(of) if matches!(holds, Holds::Bool) => return Reading::Is(Sought::Bool(of)),
        _ => {}
    }
    match number(&value.text) {
        Some(of) if matches!(holds, Holds::Number) => Reading::Is(Sought::Number(of)),
        Some(of) if matches!(holds, Holds::Unknown) && !value.quoted => Reading::Either(
            "unquoted_number",
            Sought::Text(value.text.clone()),
            Sought::Number(of),
        ),
        _ => Reading::Is(Sought::Text(value.text.clone())),
    }
}

/// How `field:value` reads a value that is neither a parameter, `null`, a keyword
/// nor between slashes.
#[verus_spec(r =>
    requires
        value.reads(),
    ensures
        !(r is Given),
        forall|q: Asked, of: Named, at: ByteSpan| of.holds == holds ==>
            #[trigger] meaning::is_worded(q, of, value.token@, at) == passes(q, of, r, value.token@, at),
        r matches Reading::Is(what) ==> forall|q: Asked, of: Named, at: ByteSpan| of.holds == holds ==>
            #[trigger] meaning::is_worded(q, of, value.token@, at) == found(q, of, what),
)]
fn worded(holds: Holds, value: &Scalar) -> Reading {
    let boolish =
        matches!(holds, Holds::Bool) || (matches!(holds, Holds::Unknown) && !value.quoted);
    match value.boolean() {
        Some(of) if boolish => return Reading::Is(Sought::Bool(of)),
        _ => {}
    }
    let number = number(&value.text);
    match number {
        Some(of) if matches!(holds, Holds::Number) => return Reading::Is(Sought::Number(of)),
        _ => {}
    }
    if matches!(holds, Holds::Time) {
        return Reading::Unsaid("time value", Why::Unsupported);
    }
    let text = value.text.clone();
    match number {
        Some(of) if !value.quoted => {
            return Reading::Either("unquoted_number", Sought::Words(text), Sought::Number(of));
        }
        _ => {}
    }
    if !value.quoted && (is_ipv4(&value.text) || is_ipv6(&value.text)) {
        return Reading::Either(
            "unquoted_address",
            Sought::Words(text),
            Sought::Address(value.text.clone()),
        );
    }
    if value.wild() {
        return Reading::Wildcard;
    }
    if wordless(&value.text) {
        return Reading::NoWords(text);
    }
    if !value.quoted {
        return Reading::Either(
            "unquoted_word",
            Sought::Words(text),
            Sought::Text(value.text.clone()),
        );
    }
    Reading::Is(Sought::Words(text))
}

#[verus_verify]
impl Lower<'_, '_> {
    /// How a value that a field is asked for is read: `field==value`, or
    /// `field:value`.
    #[verus_spec(r =>
        requires
            value.reads(),
        ensures
            forall|q: Asked, w: World, s: Scope, at: ByteSpan| #![trigger self.fits(q, w, s), meaning::is_one(q, of.means(), sign, value.token@, at)]
                self.fits(q, w, s) ==> meaning::is_one(q, of.means(), sign, value.token@, at) == passes(q, of.means(), r, value.token@, at),
            r matches Reading::Is(what) ==> forall|q: Asked, at: ByteSpan|
                #[trigger] meaning::is_one(q, of.means(), sign, value.token@, at) == found(q, of.means(), what),
    )]
    fn read_value(&self, of: &Column, sign: Sign, value: &Scalar) -> Reading {
        let whole = matches!(sign, Sign::Exact);
        if let Some(name) = value.parameter() {
            let small = lower(&name);
            return match self.each {
                Some(each) if is(each, &small) => Reading::Given(whole),
                _ => Reading::Unsaid("@", Why::Unresolved),
            };
        }
        if value.null() {
            return Reading::Null;
        }
        if let Some(keyword) = value.keyword() {
            return Reading::Is(if whole {
                Sought::Text(keyword)
            } else {
                Sought::Part(keyword)
            });
        }
        if value.part_keyword() {
            return Reading::Unsaid("`", Why::Unsupported);
        }
        if whole {
            return exact(of.holds, value);
        }
        let read = worded(of.holds, value);
        match value.slashed() {
            Some(pattern) => Reading::Slashed(pattern, Box::new(read)),
            None => read,
        }
    }

    /// The value as one test, where it is one whatever is open.
    #[verus_spec(r =>
        requires
            value.reads(),
        ensures
            r matches Some(what) ==> forall|q: Asked, at: ByteSpan|
                #[trigger] meaning::is_one(q, of.means(), sign, value.token@, at) == found(q, of.means(), what),
    )]
    fn sought(&self, of: &Column, sign: Sign, value: &Scalar) -> Option<Sought> {
        match self.read_value(of, sign, value) {
            Reading::Is(what) => Some(what),
            _ => None,
        }
    }

    /// The predicate of a value that is read.
    #[verus_spec(r =>
        requires
            value.reads(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, passes(q, of.means(), read, value.token@, at)),
        decreases read
    )]
    fn tested(&self, of: &Column, value: &Scalar, read: Reading, at: ByteSpan) -> Predicate {
        match read {
            Reading::Is(what) => self.has(of, what, at),
            Reading::Either(name, first, second) => {
                let a = self.has(of, first, at);
                let b = self.has(of, second, at);
                let r = self.either(name, a, b, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, passes(q, of.means(), read, value.token@, at)) by {
                        assert(true_when(w, a, s, found(q, of.means(), first)));
                        assert(true_when(w, b, s, found(q, of.means(), second)));
                    }
                }
                r
            }
            Reading::NoWords(text) => {
                let a = self.has(of, Sought::Part(text), at);
                let b = literal(self.s, false, at);
                let r = self.either("no_words", a, b, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, passes(q, of.means(), read, value.token@, at)) by {
                        assert(true_when(w, a, s, meaning::has_text(q, of.means(), text@)));
                        assert(true_when(w, b, s, false));
                    }
                }
                r
            }
            Reading::Null => self.null(of, at),
            Reading::Given(whole) => match self.each {
                Some(_) => self.has_given(of, whole, at),
                None => literal(self.s, false, at),
            },
            Reading::Wildcard => self.wildcard(of, value, at),
            Reading::Slashed(pattern, rest) => {
                let a = self.regex(of, &pattern, None, at);
                proof_decl! { let ghost after = *rest; }
                let b = self.tested(of, value, *rest, at);
                let r = self.either("slash_value", a, b, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, passes(q, of.means(), read, value.token@, at)) by {
                        assert(true_when(w, a, s, meaning::is_regex_match(q, of.means(), pattern@, None, at)));
                        assert(true_when(w, b, s, passes(q, of.means(), after, value.token@, at)));
                    }
                }
                r
            }
            Reading::Unsaid(name, why) => self.boxed(name, why, at),
        }
    }

    /// A field and one value of it.
    #[verus_spec(r =>
        requires
            value.reads(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_one(q, of.means(), sign, value.token@, at)),
    )]
    fn one(&self, of: &Column, sign: Sign, value: &Scalar, at: ByteSpan) -> Predicate {
        let read = self.read_value(of, sign, value);
        let r = self.tested(of, value, read, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_one(q, of.means(), sign, value.token@, at)) by {
                assert(meaning::is_one(q, of.means(), sign, value.token@, at) == passes(q, of.means(), read, value.token@, at));
            }
        }
        r
    }

    /// The values of a list as those of one test, where all are asked for alike.
    #[verus_spec(r =>
        with Ghost(at): Ghost<ByteSpan>
        ensures
            r matches Some(tests) ==> {
                &&& tests@.len() == values@.len()
                &&& forall|i: int| 0 <= i < tests@.len() ==> alike(tests@[0], #[trigger] tests@[i])
                &&& forall|q: Asked, i: int| 0 <= i < tests@.len() ==>
                    meaning::is_one(q, of.means(), sign, values@[i]@, at) == #[trigger] found(q, of.means(), tests@[i])
            },
    )]
    fn together(&self, of: &Column, sign: Sign, values: &[String]) -> Option<Vec<Sought>> {
        let mut tests: Vec<Sought> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                tests@.len() == i,
                forall|k: int| 0 <= k < tests@.len() ==> alike(tests@[0], #[trigger] tests@[k]),
                forall|q: Asked, k: int| 0 <= k < tests@.len() ==>
                    meaning::is_one(q, of.means(), sign, values@[k]@, at) == #[trigger] found(q, of.means(), tests@[k]),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            let value = Scalar::read(&values[i]);
            let Some(what) = self.sought(of, sign, &value) else {
                return None;
            };
            if i > 0 && !one_test(&tests[0], &what) {
                return None;
            }
            proof_decl! { let ghost before = tests@; }
            tests.push(what);
            proof! {
                assert forall|k: int| 0 <= k < tests@.len() implies alike(tests@[0], #[trigger] tests@[k]) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    }
                }
                assert forall|q: Asked, k: int| 0 <= k < tests@.len() implies
                    meaning::is_one(q, of.means(), sign, values@[k]@, at) == #[trigger] found(q, of.means(), tests@[k]) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        Some(tests)
    }

    /// `field:(a, b)`: any of its values.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s,
                exists|i: int| 0 <= i < values@.len() && meaning::is_one(q, of.means(), sign, (#[trigger] values@[i])@, at)),
    )]
    fn list(&self, of: &Column, sign: Sign, values: &[String], at: ByteSpan) -> Predicate {
        if values.is_empty() {
            return literal(self.s, false, at);
        }
        proof_with! {Ghost(at)}
        let tests = self.together(of, sign, values);
        if let Some(tests) = tests {
            let r = self.has_one(of, &tests, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s,
                    exists|i: int| 0 <= i < values@.len() && meaning::is_one(q, of.means(), sign, (#[trigger] values@[i])@, at)) by {
                    let held = exists|i: int| 0 <= i < tests@.len() && found(q, of.means(), #[trigger] tests@[i]);
                    let meant = exists|i: int| 0 <= i < values@.len() && meaning::is_one(q, of.means(), sign, (#[trigger] values@[i])@, at);
                    if held {
                        let i = choose|i: int| 0 <= i < tests@.len() && found(q, of.means(), #[trigger] tests@[i]);
                        assert(meaning::is_one(q, of.means(), sign, values@[i]@, at));
                    }
                    if meant {
                        let i = choose|i: int| 0 <= i < values@.len() && meaning::is_one(q, of.means(), sign, (#[trigger] values@[i])@, at);
                        assert(found(q, of.means(), tests@[i]));
                    }
                    assert(held == meant);
                }
            }
            return r;
        }
        let mut each: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                each@.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), each@[k]]
                    self.fits(q, w, s) && 0 <= k < i ==> true_when(w, each@[k], s, meaning::is_one(q, of.means(), sign, values@[k]@, at)),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            let value = Scalar::read(&values[i]);
            proof_decl! { let ghost before = each@; }
            let one = self.one(of, sign, &value, at);
            each.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), each@[k]]
                    self.fits(q, w, s) && 0 <= k < i + 1 implies true_when(w, each@[k], s, meaning::is_one(q, of.means(), sign, values@[k]@, at)) by {
                    if k < i {
                        assert(each@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = each@; }
        let r = any(self.s, each, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s,
                exists|i: int| 0 <= i < values@.len() && meaning::is_one(q, of.means(), sign, (#[trigger] values@[i])@, at)) by {
                let hold = Seq::new(values@.len(), |k: int| meaning::is_one(q, of.means(), sign, values@[k]@, at));
                assert(each_when(w, given, s, hold));
                let held = exists|i: int| 0 <= i < hold.len() && hold[i];
                let meant = exists|i: int| 0 <= i < values@.len() && meaning::is_one(q, of.means(), sign, (#[trigger] values@[i])@, at);
                if held {
                    let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                    assert(meaning::is_one(q, of.means(), sign, values@[i]@, at));
                }
                if meant {
                    let i = choose|i: int| 0 <= i < values@.len() && meaning::is_one(q, of.means(), sign, (#[trigger] values@[i])@, at);
                    assert(hold[i]);
                }
                assert(held == meant);
            }
        }
        r
    }

    /// A test of a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::field_holds(q, name@, sign, *asks, at)),
    )]
    pub fn field(&self, name: &str, sign: Sign, asks: &Asks, at: ByteSpan) -> Predicate {
        let of = self.shown.column(name);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies of.means() == meaning::field_of(q, name@) by {}
        }
        if matches!(sign, Sign::Unequal) {
            return self.boxed("!=", Why::Unresolved, at);
        }
        let compares = matches!(sign, Sign::Gt | Sign::Ge | Sign::Lt | Sign::Le);
        match asks {
            Asks::One(value) if compares => self.comparison(&of, sign, value, at),
            Asks::One(value) => self.one(&of, sign, &Scalar::read(value), at),
            _ if compares => self.boxed("field", Why::Unsupported, at),
            Asks::List(values) => self.list(&of, sign, values, at),
            Asks::Range(open, close, bounds) => self.range(&of, *open, *close, bounds, at),
            Asks::Call(function, given) => self.called(&of, function, given, at),
            Asks::Broken => self.boxed("field", Why::Unsupported, at),
        }
    }

    /// Each term of a chain of `OR`.
    #[verus_spec(r =>
        with Ghost(whole): Ghost<Part>
        requires
            whole.says matches Says::Or(all) && all@ == parts@,
        ensures
            r@.len() == parts@.len(),
            forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), r@[k]]
                self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) && 0 <= k < parts@.len()
                    ==> true_when(w, r@[k], s, meaning::holds(q, parts@[k], depth as nat)),
        decreases whole, 0nat
    )]
    fn each_part(&self, parts: &[Part], depth: usize, side: Option<bool>) -> Vec<Predicate> {
        let mut out: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                whole.says matches Says::Or(all) && all@ == parts@,
                i <= parts@.len(),
                out@.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) && 0 <= k < i
                        ==> true_when(w, out@[k], s, meaning::holds(q, parts@[k], depth as nat)),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            proof_decl! { let ghost before = out@; }
            let one = self.part(&parts[i], depth, side);
            out.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) && 0 <= k < i + 1
                        implies true_when(w, out@[k], s, meaning::holds(q, parts@[k], depth as nat)) by {
                    if k < i {
                        assert(out@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        out
    }

    /// Each term of a chain of `AND`.
    #[verus_spec(r =>
        with Ghost(whole): Ghost<Part>
        requires
            whole.says matches Says::And(all) && all@ == links@,
        ensures
            r@.len() == links@.len(),
            forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), r@[k]]
                self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) && 0 <= k < links@.len()
                    ==> true_when(w, r@[k], s, meaning::holds(q, links@[k].part, depth as nat)),
        decreases whole, 0nat
    )]
    fn each_link(&self, links: &[Link], depth: usize, side: Option<bool>) -> Vec<Predicate> {
        let mut out: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                whole.says matches Says::And(all) && all@ == links@,
                i <= links@.len(),
                out@.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) && 0 <= k < i
                        ==> true_when(w, out@[k], s, meaning::holds(q, links@[k].part, depth as nat)),
            decreases links@.len() - i,
        ))]
        while i < links.len() {
            proof_decl! { let ghost before = out@; }
            let one = self.part(&links[i].part, depth, side);
            out.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) && 0 <= k < i + 1
                        implies true_when(w, out@[k], s, meaning::holds(q, links@[k].part, depth as nat)) by {
                    if k < i {
                        assert(out@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        out
    }

    /// The chain where terms side by side are `OR`: any of its alternatives, each
    /// all of the terms up to the next place that no page joins.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[verus_spec(r =>
        with Ghost(whole): Ghost<Part>
        requires
            whole.says matches Says::And(all) && all@ == links@,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && other(q, "adjacent"@)
                ==> true_when(w, r, s, some_group(q, links@, depth as nat)),
        decreases whole, 0nat
    )]
    fn alternatives(&self, links: &[Link], depth: usize, at: ByteSpan) -> Predicate {
        let mut groups: Vec<Predicate> = Vec::new();
        proof_decl! { let ghost mut starts = Seq::<int>::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                whole.says matches Says::And(all) && all@ == links@,
                i <= links@.len(),
                i < links@.len() ==> begins(links@, i as int),
                groups@.len() == starts.len(),
                forall|g: int| 0 <= g < starts.len() ==> 0 <= #[trigger] starts[g] < links@.len() && begins(links@, starts[g]),
                forall|from: int| 0 <= from < i && #[trigger] begins(links@, from) ==> starts.contains(from),
                forall|q: Asked, w: World, s: Scope, g: int| #![trigger self.fits(q, w, s), groups@[g]]
                    self.fits(q, w, s) && other(q, "adjacent"@) && 0 <= g < groups@.len()
                        ==> true_when(w, groups@[g], s, group_holds(q, links@, starts[g], depth as nat)),
            decreases links@.len() - i,
        ))]
        while i < links.len() {
            proof_decl! { let ghost from = i; }
            let first = self.part(&links[i].part, depth, Some(true));
            i += 1;
            let group = if i == links.len() || apart(links, i) {
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && other(q, "adjacent"@)
                        implies true_when(w, first, s, group_holds(q, links@, from as int, depth as nat)) by {
                        let hold = seq![meaning::holds(q, links@[from as int].part, depth as nat)];
                        lemma_group(q, links@, from as int, i as int, depth as nat, hold);
                        assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) == hold[0]);
                    }
                }
                first
            } else {
                let mut terms: Vec<Predicate> = vec![first];
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        whole.says matches Says::And(all) && all@ == links@,
                        from < i <= links@.len(),
                        terms@.len() == i - from,
                        forall|k: int| from < k < i ==> !#[trigger] meaning::unjoined(links@, k),
                        forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), terms@[k]]
                            self.fits(q, w, s) && other(q, "adjacent"@) && 0 <= k < terms@.len()
                                ==> true_when(w, terms@[k], s, meaning::holds(q, links@[from + k].part, depth as nat)),
                    decreases links@.len() - i,
                ))]
                while i < links.len() && !apart(links, i) {
                    proof_decl! { let ghost before = terms@; }
                    let one = self.part(&links[i].part, depth, Some(true));
                    terms.push(one);
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), terms@[k]]
                            self.fits(q, w, s) && other(q, "adjacent"@) && 0 <= k < terms@.len()
                                implies true_when(w, terms@[k], s, meaning::holds(q, links@[from + k].part, depth as nat)) by {
                            if k < before.len() {
                                assert(terms@[k] == before[k]);
                            }
                        }
                    }
                    i += 1;
                }
                proof_decl! { let ghost given = terms@; }
                let r = all(self.s, terms, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && other(q, "adjacent"@)
                        implies true_when(w, r, s, group_holds(q, links@, from as int, depth as nat)) by {
                        let hold = Seq::new(given.len(), |k: int| meaning::holds(q, links@[from + k].part, depth as nat));
                        assert(each_when(w, given, s, hold));
                        lemma_group(q, links@, from as int, i as int, depth as nat, hold);
                    }
                }
                r
            };
            proof_decl! {
                let ghost before = groups@;
                let ghost earlier = starts;
            }
            groups.push(group);
            proof! {
                starts = starts.push(from as int);
                assert forall|k: int| 0 <= k < links@.len() && from < k < i implies !#[trigger] begins(links@, k) by {
                    assert(!meaning::unjoined(links@, k));
                }
                assert forall|k: int| 0 <= k < i && #[trigger] begins(links@, k) implies starts.contains(k) by {
                    if k < from {
                        let g = choose|g: int| 0 <= g < earlier.len() && earlier[g] == k;
                        assert(starts[g] == k);
                    } else {
                        assert(k == from);
                        assert(starts[earlier.len() as int] == k);
                    }
                }
                assert forall|q: Asked, w: World, s: Scope, g: int| #![trigger self.fits(q, w, s), groups@[g]]
                    self.fits(q, w, s) && other(q, "adjacent"@) && 0 <= g < groups@.len()
                        implies true_when(w, groups@[g], s, group_holds(q, links@, starts[g], depth as nat)) by {
                    if g < before.len() {
                        assert(groups@[g] == before[g]);
                        assert(starts[g] == earlier[g]);
                    }
                }
            }
        }
        proof_decl! { let ghost given = groups@; }
        let r = any(self.s, groups, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && other(q, "adjacent"@)
                implies true_when(w, r, s, some_group(q, links@, depth as nat)) by {
                let hold = Seq::new(starts.len(), |g: int| group_holds(q, links@, starts[g], depth as nat));
                assert(each_when(w, given, s, hold));
                let held = exists|g: int| 0 <= g < hold.len() && hold[g];
                if held {
                    let g = choose|g: int| 0 <= g < hold.len() && hold[g];
                    assert(group_holds(q, links@, starts[g], depth as nat));
                }
                if some_group(q, links@, depth as nat) {
                    let from = choose|from: int| 0 <= from < links@.len() && begins(links@, from)
                        && #[trigger] group_holds(q, links@, from, depth as nat);
                    assert(starts.contains(from));
                    let g = choose|g: int| 0 <= g < starts.len() && starts[g] == from;
                    assert(hold[g]);
                }
                assert(held == some_group(q, links@, depth as nat));
            }
        }
        r
    }

    /// A filter, `depth` connectives deep. `side` is what terms side by side are in a
    /// part of a chain that is lowered once for each: `Some(true)` where they are `OR`.
    /// A chain has both only where no chain around it does, so a query grows by twice
    /// and no more.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) ==> true_when(w, r, s, meaning::holds(q, *of, depth as nat)),
        decreases *of, 1nat
    )]
    pub fn part(&self, of: &Part, depth: usize, side: Option<bool>) -> Predicate {
        let at = of.at;
        let connective = matches!(&of.says, Says::Or(_) | Says::And(_) | Says::Not(_));
        if connective && depth >= deep() {
            return self.boxed("nested filter", Why::Unsupported, at);
        }
        match &of.says {
            Says::Or(parts) => {
                proof_with! {Ghost(*of)}
                let each = self.each_part(parts, depth + 1, side);
                proof_decl! { let ghost given = each@; }
                let r = any(self.s, each, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is)
                        implies true_when(w, r, s, meaning::holds(q, *of, depth as nat)) by {
                        let hold = Seq::new(parts@.len(), |k: int| meaning::holds(q, parts@[k], (depth + 1) as nat));
                        assert(each_when(w, given, s, hold));
                        lemma_or(q, *of, parts@, depth as nat, hold);
                    }
                }
                r
            }
            Says::And(links) => {
                proof_decl! { let ghost whole = *of; }
                if !has_apart(links) {
                    proof_with! {Ghost(whole)}
                    let each = self.each_link(links, depth + 1, side);
                    proof_decl! { let ghost given = each@; }
                    let r = all(self.s, each, at);
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is)
                            implies true_when(w, r, s, meaning::holds(q, *of, depth as nat)) by {
                            let hold = Seq::new(links@.len(), |k: int| meaning::holds(q, links@[k].part, (depth + 1) as nat));
                            assert(each_when(w, given, s, hold));
                            lemma_and(q, *of, links@, depth as nat, (depth + 1) as nat, hold);
                        }
                    }
                    return r;
                }
                match side {
                    Some(true) => {
                        proof_with! {Ghost(whole)}
                        let r = self.alternatives(links, depth + 2, at);
                        proof! {
                            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && other(q, "adjacent"@)
                                implies true_when(w, r, s, meaning::holds(q, *of, depth as nat)) by {
                                lemma_apart(q, *of, links@, depth as nat);
                            }
                        }
                        r
                    }
                    Some(false) => {
                        proof_with! {Ghost(whole)}
                        let each = self.each_link(links, depth + 2, side);
                        proof_decl! { let ghost given = each@; }
                        let r = all(self.s, each, at);
                        proof! {
                            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && !other(q, "adjacent"@)
                                implies true_when(w, r, s, meaning::holds(q, *of, depth as nat)) by {
                                let hold = Seq::new(links@.len(), |k: int| meaning::holds(q, links@[k].part, (depth + 2) as nat));
                                assert(each_when(w, given, s, hold));
                                lemma_and(q, *of, links@, depth as nat, (depth + 2) as nat, hold);
                            }
                        }
                        r
                    }
                    None => {
                        proof_with! {Ghost(whole)}
                        let each = self.each_link(links, depth + 2, Some(false));
                        proof_decl! { let ghost given = each@; }
                        let both = all(self.s, each, at);
                        proof_with! {Ghost(whole)}
                        let either = self.alternatives(links, depth + 2, at);
                        let r = self.either("adjacent", both, either, at);
                        proof! {
                            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                                implies true_when(w, r, s, meaning::holds(q, *of, depth as nat)) by {
                                if other(q, "adjacent"@) {
                                    lemma_apart(q, *of, links@, depth as nat);
                                    assert(true_when(w, either, s, some_group(q, links@, (depth + 2) as nat)));
                                } else {
                                    let hold = Seq::new(links@.len(), |k: int| meaning::holds(q, links@[k].part, (depth + 2) as nat));
                                    assert(each_when(w, given, s, hold));
                                    lemma_and(q, *of, links@, depth as nat, (depth + 2) as nat, hold);
                                    assert(true_when(w, both, s, forall|i: int| 0 <= i < hold.len() ==> hold[i]));
                                }
                            }
                        }
                        r
                    }
                }
            }
            Says::Not(part) => {
                let meets = self.part(part, depth + 2, side);
                not(self.s, meets, at)
            }
            Says::Field(name, sign, asks) => self.field(name, *sign, asks, at),
            Says::In(name, names) => self.lookup(name, names, at),
            Says::Call(name, given) => self.alone(name, given, at),
            Says::Free(value) => self.free(value, at),
            Says::Deep => self.boxed("nested filter", Why::Unsupported, at),
            Says::Broken => self.boxed("term", Why::Unsupported, at),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What each kind of field makes of a value as written.
    #[test]
    fn a_value_is_read_by_what_its_field_holds() {
        for (holds, token, loose, whole) in [
            (
                Holds::Text,
                "\"a b\"",
                "Is(Words(\"a b\"))",
                "Is(Text(\"a b\"))",
            ),
            (
                Holds::Text,
                "web",
                "Either(\"unquoted_word\", Words(\"web\"), Text(\"web\"))",
                "Is(Text(\"web\"))",
            ),
            (Holds::Bool, "TRUE", "Is(Bool(true))", "Is(Bool(true))"),
            (
                Holds::Number,
                "7",
                "Is(Number(Int(7)))",
                "Is(Number(Int(7)))",
            ),
            (
                Holds::Unknown,
                "7",
                "Either(\"unquoted_number\", Words(\"7\"), Number(Int(7)))",
                "Either(\"unquoted_number\", Text(\"7\"), Number(Int(7)))",
            ),
            (
                Holds::Address,
                "10.0.0.1",
                "Either(\"unquoted_address\", Words(\"10.0.0.1\"), Address(\"10.0.0.1\"))",
                "Is(Text(\"10.0.0.1\"))",
            ),
            (
                Holds::Time,
                "\"now\"",
                "Unsaid(\"time value\", Unsupported)",
                "Unsaid(\"time value\", Unsupported)",
            ),
            (Holds::Text, "a*", "Wildcard", "Is(Text(\"a*\"))"),
            (Holds::Text, "\"--\"", "NoWords(\"--\")", "Is(Text(\"--\"))"),
        ] {
            let value = Scalar::read(token);
            let read = format!("{:?}", worded(holds, &value));
            assert_eq!(read, loose, "{holds:?} {token}");
            let read = format!("{:?}", exact(holds, &value));
            assert_eq!(read, whole, "{holds:?} {token}");
        }
    }

    /// Words are asked for with one test only where they fold alike.
    #[test]
    fn values_that_are_alike_share_a_test() {
        let words = |of: &str| Sought::Words(of.to_owned());
        assert!(one_test(&words("a"), &words("b")));
        assert!(!one_test(&words("a"), &words("é")));
        assert!(!one_test(&words("a"), &Sought::Text("a".to_owned())));
        assert!(one_test(&Sought::Bool(true), &Sought::Bool(false)));
    }

    /// Only free text side by side is `AND` without a word.
    #[test]
    fn a_term_side_by_side_with_another_is_apart() {
        let link = |says: Says, joined| Link {
            joined,
            bare: true,
            part: Part {
                at: ByteSpan::new(0, 0),
                says,
            },
        };
        let free = |joined| link(Says::Free("a".to_owned()), joined);
        let other = |joined| link(Says::Broken, joined);
        assert!(!has_apart(&[free(false), free(false)]));
        assert!(!has_apart(&[other(false), other(true)]));
        assert!(has_apart(&[free(false), other(false)]));
        assert!(apart(&[other(false), free(false)], 1));
    }
}
