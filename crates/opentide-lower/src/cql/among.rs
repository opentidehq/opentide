//! The functions that are filters of the elements of an array: `array:contains()` and
//! `array:regex()`.
//!
//! What is proved: the predicate of such a call holds of a row where `meaning`'s
//! `contains_said` and `array_regex_said` say that the call holds. A call that they say
//! nothing of is left out: it is the vendor's.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{arg_written, misfits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::placed::{plain_term, put};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_plain_gives, true_when, worth};
use crate::words::As;

#[cfg(verus_keep_ghost)]
use super::Element;
#[cfg(verus_keep_ghost)]
use super::elements::{holds_elements, lemma_some_element};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, args_of, argument, array_name, array_regex_said, contains_said, element, found,
    found_in_some, known_flags, literal, literal_of, same_text,
};
#[cfg(verus_keep_ghost)]
use super::passing::{always, leaves, lemma_binds, lemma_misfit, passes_as};
#[cfg(verus_keep_ghost)]
use super::patterns::reads;
use super::patterns::{Regexp, regexp};
#[cfg(verus_keep_ghost)]
use super::seen::{Place, lemma_seen, one_string};
use super::steps::given;
use super::{Columns, Lowerer};

verus! {

/// What an element of an array is asked.
#[cfg(verus_keep_ghost)]
pub(super) type Holding = spec_fn(Asked, Value) -> bool;

/// What the row is asked is asked of it for an element too, which goes by a name that
/// nothing else has.
pub(super) proof fn lemma_sees_inside(
    of: Place,
    q: Asked,
    w: World,
    s: Scope,
    here: Scope,
    at: nat,
    name: Text,
    v: Value,
)
    requires
        of.sees(q, w, s),
        alike(here, s),
        forall|n: Text| #[trigger] of.cols.elements.contains_key(n) ==> of.cols.elements[n] != name,
    ensures
        of.sees(q, w, here.element(at, name, v)),
{
}

/// The parameters of the two functions, by the names that their pages give.
proof fn lemma_parameters()
    ensures
        meaning::is_parameter("array:contains"@, "array"@),
        meaning::is_parameter("array:contains"@, "value"@),
        meaning::is_parameter("array:regex"@, "array"@),
        meaning::is_parameter("array:regex"@, "regex"@),
        meaning::is_parameter("array:regex"@, "flags"@),
        forall|of: Text| #[trigger]
            meaning::is_parameter("array:contains"@, of) ==> of == "array"@ || of == "value"@,
        forall|of: Text| #[trigger]
            meaning::is_parameter("array:regex"@, of) ==> of == "array"@ || of == "regex"@ || of
                == "flags"@,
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
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "regex"@.len() == 5 && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15
        && "text:endsWith"@.len() == 13 && "array:contains"@.len() == 14 && "array:regex"@.len()
        == 11);
}

/// `array:contains()` with an argument twice is the vendor's.
proof fn lemma_contains_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["array", "value"],
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        !meaning::binds("array:contains"@, args_of(call)),
{
    if meaning::binds("array:contains"@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "array:contains"@, names, i);
        assert(names[0]@ == "array"@ && names[1]@ == "value"@);
    }
}

/// Whether `array:regex()` is the vendor's.
#[verifier::opaque]
spec fn regex_left(call: Call) -> bool {
    ||| call.stray
    ||| !meaning::binds("array:regex"@, args_of(call))
    ||| forall|q: Asked| (#[trigger] array_regex_said(q, args_of(call))) is None
}

/// It is with an argument twice.
proof fn lemma_regex_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["array", "regex", "flags"],
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        regex_left(call),
{
    reveal(regex_left);
    if meaning::binds("array:regex"@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "array:regex"@, names, i);
        assert(names[0]@ == "array"@ && names[1]@ == "regex"@ && names[2]@ == "flags"@);
    }
}

/// It is without an expression that is written out, and with one that no module can say or
/// that has named groups.
proof fn lemma_regex_left(call: Call)
    requires
        ({
            let args = args_of(call);
            ||| argument(args, "regex"@) is None
            ||| forall|q: Asked| !#[trigger] meaning::written_out(q, args, "regex"@)
            ||| forall|q: Asked| !#[trigger] meaning::written_out(q, args, "flags"@)
            ||| exists|pattern: Text, flags: Text| #[trigger]
                unsaid_regex(pattern, flags) && gives_regex(call, pattern, flags)
        }),
    ensures
        regex_left(call),
{
    reveal(regex_left);
    let args = args_of(call);
    assert forall|q: Asked| (#[trigger] array_regex_said(q, args)) is None by {
        let written = meaning::written_out(q, args, "regex"@) && meaning::written_out(
            q,
            args,
            "flags"@,
        );
        if exists|pattern: Text, flags: Text| #[trigger]
            unsaid_regex(pattern, flags) && gives_regex(call, pattern, flags) {
            let (pattern, flags) = choose|pattern: Text, flags: Text| #[trigger]
                unsaid_regex(pattern, flags) && gives_regex(call, pattern, flags);
            assert(literal_of(q, args, "regex"@) == Some(pattern));
        }
    }
}

/// Whether an expression is one that `array:regex()` leaves to the vendor.
spec fn unsaid_regex(pattern: Text, flags: Text) -> bool {
    !meaning::captures::is_read(pattern, flags) || meaning::captures::groups_named(pattern).len()
        > 0
}

/// Whether `array:regex()` is given this expression with these flags.
spec fn gives_regex(call: Call, pattern: Text, flags: Text) -> bool {
    let args = args_of(call);
    forall|q: Asked|
        #![trigger literal_of(q, args, "regex"@)]
        literal_of(q, args, "regex"@) == Some(pattern) && (if argument(args, "flags"@) is Some {
            literal_of(q, args, "flags"@)
        } else {
            Some(Seq::empty())
        }) == Some(flags)
}

/// How long the names of some elements are at most.
spec fn longest(all: Seq<Element>) -> nat
    decreases all.len(),
{
    if all.len() == 0 {
        0
    } else {
        let rest = longest(all.drop_last());
        let last = all.last().element@.len();
        if last > rest {
            last
        } else {
            rest
        }
    }
}

/// None is longer.
proof fn lemma_longest(all: Seq<Element>, i: int)
    requires
        0 <= i < all.len(),
    ensures
        all[i].element@.len() <= longest(all),
    decreases all.len(),
{
    if i < all.len() - 1 {
        assert(all.drop_last()[i] == all[i]);
        lemma_longest(all.drop_last(), i);
    }
}

/// Whether a test asks each element, by its name, what `hold` says.
pub(super) open spec fn asks_each(of: Place, test: Predicate, name: Text, hold: Holding) -> bool {
    forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
        #![trigger of.sees(q, w, s), here.element(i, name, u)]
        of.sees(q, w, s) && alike(here, s) && one_string(u) ==> true_when(
            w,
            test,
            here.element(i, name, u),
            hold(q, u),
        )
}

/// Whether a term is a list of an array's elements wherever the row is seen.
pub(super) open spec fn lists(of: Place, list: Term, array: Text) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> exists|v: Value| #[trigger]
            worth(w, list, s, v) && holds_elements(q, array, v)
}

/// Whether some element of an array is one that `hold` holds of.
pub(super) open spec fn some_element(q: Asked, array: Text, hold: Holding) -> bool {
    exists|i: int| (#[trigger] element(q, array, i)) matches Some(v) && hold(q, v)
}

/// Every element that an array has is a value.
pub(super) open spec fn all_there(q: Asked, array: Text) -> bool {
    forall|i: int| (#[trigger] element(q, array, i)) matches Some(v) ==> !(v is Missing)
}

/// `array:contains()` holds where some element is the text that it is given.
proof fn lemma_contains(q: Asked, args: Seq<(Text, Arg)>, array: Text, text: Text, hold: Holding)
    requires
        array_name(q, args) == Some(array),
        literal_of(q, args, "value"@) == Some(text),
        forall|v: Value| #[trigger] hold(q, v) == (as_text(v) == Some(text)),
    ensures
        contains_said(q, args) == Some(some_element(q, array, hold)),
{
    hide(element);
    hide(literal_of);
    hide(array_name);
    hide(as_text);
    if some_element(q, array, hold) {
        let i = choose|i: int| (#[trigger] element(q, array, i)) matches Some(v) && hold(q, v);
        assert(as_text(element(q, array, i)->0) == Some(text));
        assert(contains_said(q, args)->0);
    }
    if contains_said(q, args)->0 {
        let i = choose|i: int|
            (#[trigger] element(q, array, i)) matches Some(v) && as_text(v) == Some(text);
        assert(hold(q, element(q, array, i)->0));
        assert(some_element(q, array, hold));
    }
}

/// `array:regex()` holds where its expression is found in some element.
proof fn lemma_regex(q: Asked, array: Text, pattern: Text, flags: Text, hold: Holding)
    requires
        forall|v: Value| #[trigger] hold(q, v) == found(q, v, pattern, flags),
    ensures
        found_in_some(q, array, pattern, flags) == some_element(q, array, hold),
{
    hide(element);
    hide(found);
    if some_element(q, array, hold) {
        let i = choose|i: int| (#[trigger] element(q, array, i)) matches Some(v) && hold(q, v);
        assert(found(q, element(q, array, i)->0, pattern, flags));
        assert(found_in_some(q, array, pattern, flags));
    }
    if found_in_some(q, array, pattern, flags) {
        let i = choose|i: int|
            (#[trigger] element(q, array, i)) matches Some(v) && found(q, v, pattern, flags);
        assert(hold(q, element(q, array, i)->0));
        assert(some_element(q, array, hold));
    }
}

} // verus!
/// Where a function has no name for the element: what its parameter writes.
#[verus_spec(r =>
    ensures
        r is None ==> regex_left(*call),
        r matches Some(re) ==> !call.stray && meaning::binds("array:regex"@, args_of(*call))
            && exists|pattern: Text, flags: Text| #![trigger reads(re, pattern, flags)]
                reads(re, pattern, flags) && !unsaid_regex(pattern, flags) && gives_regex(*call, pattern, flags)
                && (forall|q: Asked| #[trigger] meaning::written_out(q, args_of(*call), "regex"@))
                && forall|q: Asked| #[trigger] meaning::written_out(q, args_of(*call), "flags"@),
)]
fn regex_of(call: &Call) -> Option<Regexp> {
    let parameters = ["array", "regex", "flags"];
    if !call.only(&parameters) {
        proof! {
            if call.stray {
                reveal(regex_left);
            } else {
                lemma_regex_only(*call, parameters@);
            }
        }
        return None;
    }
    let flags = match given(call, "flags") {
        Some(arg) => {
            let outcome = arg.literal();
            proof! {
                if outcome is None {
                    lemma_regex_left(*call);
                }
            }
            let written = outcome?;
            proof! { assert(arg_written(*arg) == Some(written@)); }
            written
        }
        None => String::new(),
    };
    let outcome = given(call, "regex");
    proof! {
        if outcome is None {
            lemma_regex_left(*call);
        }
    }
    let arg = outcome?;
    let outcome = arg.literal();
    proof! {
        if outcome is None {
            lemma_regex_left(*call);
        }
    }
    let pattern = outcome?;
    proof! {
        assert(arg_written(*arg) == Some(pattern@));
        lemma_parameters();
        lemma_binds(*call, "array:regex"@, parameters@);
        assert(always(*arg, pattern@));
    }
    proof! {
        assert(argument(args_of(*call), "flags"@) is None ==> flags@ =~= Seq::empty());
        assert(gives_regex(*call, pattern@, flags@));
    }
    let outcome = regexp(&pattern, &flags);
    proof! {
        if outcome is None {
            assert(unsaid_regex(pattern@, flags@));
            lemma_regex_left(*call);
        }
    }
    let re = outcome?;
    // The groups of an element are no fields that a page names.
    if !re.groups.is_empty() {
        proof! {
            assert(unsaid_regex(pattern@, flags@));
            lemma_regex_left(*call);
        }
        return None;
    }
    proof! {
        assert(reads(re, pattern@, flags@));
    }
    Some(re)
}

#[verus_verify]
impl Lowerer<'_> {
    /// `array:contains()`: "the given value matches any of the values of the array", as a
    /// text.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < super::DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> !call.stray && meaning::binds("array:contains"@, args_of(*call))
                && passes_as(old(self).place(*cols), p, |q: Asked| contains_said(q, args_of(*call))),
            r is None ==> leaves(old(self).place(*cols), *call, "array:contains"@, |q: Asked| contains_said(q, args_of(*call))),
    )]
    pub(super) fn array_contains(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let name = self.array(call, "array")?;
        let element = self.unused_element(cols);
        let parameters = ["array", "value"];
        if !call.only(&parameters) {
            proof! {
                if !call.stray {
                    lemma_contains_only(*call, parameters@);
                }
            }
            return None;
        }
        let arg = given(call, "value")?;
        let value = self.sought(arg, cols)?;
        proof_decl! { let ghost of = value; }
        let held = self.element_term(&element, call.at);
        proof_decl! { let ghost one = held; }
        let test = self.beside(held, Op::Eq(None), value, As::Str, call.at);
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost hold = |q: Asked, u: Value| as_text(u) == Some(literal(q, *arg)->0);
        }
        proof! {
            assert forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
                #![trigger place.sees(q, w, s), here.element(i, element@, u)]
                place.sees(q, w, s) && alike(here, s) && one_string(u) implies
                true_when(w, test, here.element(i, element@, u), hold(q, u)) by {
                lemma_sees_inside(place, q, w, s, here, i, element@, u);
                let inside = here.element(i, element@, u);
                assert(worth(w, one, inside, u));
                assert(worth(w, of, inside, Value::Str(literal(q, *arg)->0)));
                assert(same_text(u, Value::Str(literal(q, *arg)->0)) == hold(q, u));
            }
        }
        proof_with! { Ghost(hold) }
        let r = self.some_of_array(&name, &element, test, cols, call.at);
        proof! {
            lemma_parameters();
            lemma_binds(*call, "array:contains"@, parameters@);
            let said = |q: Asked| contains_said(q, args_of(*call));
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                (said(q) matches Some(b) && true_when(w, r, s, b)) by {
                assert(array_name(q, args_of(*call)) == Some(name@));
                assert(argument(args_of(*call), "value"@) == Some(*arg));
                assert(literal(q, *arg) is Some) by {
                    assert(worth(w, of, s, Value::Str(literal(q, *arg)->0)));
                }
                let text = literal(q, *arg)->0;
                lemma_contains(q, args_of(*call), name@, text, hold);
            }
        }
        Some(r)
    }

    /// `array:regex()`: "the given pattern matches any of the values of the array".
    #[verus_spec(r =>
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> !call.stray && meaning::binds("array:regex"@, args_of(*call))
                && passes_as(old(self).place(*cols), p, |q: Asked| array_regex_said(q, args_of(*call))),
            r is None ==> leaves(old(self).place(*cols), *call, "array:regex"@, |q: Asked| array_regex_said(q, args_of(*call))),
    )]
    pub(super) fn array_regex(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let name = self.array(call, "array")?;
        let element = self.unused_element(cols);
        let outcome = regex_of(call);
        proof! {
            if outcome is None {
                reveal(regex_left);
            }
        }
        let re = outcome?;
        let held = self.element_term(&element, call.at);
        proof_decl! { let ghost one = held; }
        let test = self.regex_test(held, &re, false);
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost (pattern, flags) = choose|pattern: Text, flags: Text| #![trigger reads(re, pattern, flags)]
                reads(re, pattern, flags) && !unsaid_regex(pattern, flags) && gives_regex(*call, pattern, flags)
                && (forall|q: Asked| #[trigger] meaning::written_out(q, args_of(*call), "regex"@))
                && forall|q: Asked| #[trigger] meaning::written_out(q, args_of(*call), "flags"@);
            let ghost hold = |q: Asked, u: Value| found(q, u, pattern, flags);
        }
        proof! {
            assert forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
                #![trigger place.sees(q, w, s), here.element(i, element@, u)]
                place.sees(q, w, s) && alike(here, s) && one_string(u) implies
                true_when(w, test, here.element(i, element@, u), hold(q, u)) by {
                lemma_seen(place, q, w, s);
                assert(worth(w, one, here.element(i, element@, u), u));
                assert(found(q, u, pattern, flags) == hold(q, u));
            }
        }
        proof_with! { Ghost(hold) }
        let r = self.some_of_array(&name, &element, test, cols, call.at);
        proof! {
            let said = |q: Asked| array_regex_said(q, args_of(*call));
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                (said(q) matches Some(b) && true_when(w, r, s, b)) by {
                assert(array_name(q, args_of(*call)) == Some(name@));
                assert(literal_of(q, args_of(*call), "regex"@) == Some(pattern));
                assert(meaning::written_out(q, args_of(*call), "regex"@));
                assert(meaning::written_out(q, args_of(*call), "flags"@));
                assert(said(q) == Some(found_in_some(q, name@, pattern, flags)));
                lemma_regex(q, name@, pattern, flags, hold);
            }
        }
        Some(r)
    }

    /// A name for an element that no other has, neither one that the module made nor one
    /// that the query gives.
    #[verus_spec(r =>
        ensures
            final(self).as_before(*old(self)),
            forall|name: Text| #[trigger] cols.layout().elements.contains_key(name)
                ==> cols.layout().elements[name] != r@,
    )]
    fn unused_element(&mut self, cols: &Columns) -> String {
        let mut name = self.name("element");
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.as_before(*old(self)),
            ensures
                forall|other: Text| #[trigger] cols.layout().elements.contains_key(other)
                    ==> cols.layout().elements[other] != name@,
            decreases longest(cols.elements@) + 1 - name@.len(),
        ))]
        loop {
            if !cols.uses(&name) {
                break;
            }
            proof! {
                let i = choose|i: int| 0 <= i < cols.elements@.len() && (#[trigger] cols.elements@[i]).element@ == name@;
                lemma_longest(cols.elements@, i);
            }
            name.push('_');
        }
        name
    }

    /// The value that `array:contains()` looks for: a text, or that of a parameter.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < super::DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r is None ==> forall|q: Asked| (#[trigger] literal(q, *arg)) is None,
            r matches Some(of) ==> forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                ==> (literal(q, *arg) matches Some(text) && worth(w, of, s, Value::Str(text))),
    )]
    fn sought(&mut self, arg: &Arg, cols: &Columns) -> Option<Term> {
        let parameter = match &arg.is {
            Given::Expr(expr) => matches!(expr.is, Kind::Parameter(_)),
            _ => false,
        };
        if parameter {
            let of = self.arg_value(arg, cols).0;
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                    implies (literal(q, *arg) matches Some(text) && worth(w, of, s, Value::Str(text))) by {
                    assert(worth(w, of, s, meaning::expr_arg(q, *arg, old(self).depth as nat)));
                }
            }
            return Some(of);
        }
        let written = arg.literal()?;
        proof! {
            assert(arg_written(*arg) == Some(written@));
            assert(always(*arg, written@));
        }
        let of = self.text_value(&written, arg.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                implies (literal(q, *arg) matches Some(text) && worth(w, of, s, Value::Str(text))) by {
                assert(literal(q, *arg) == Some(written@));
            }
        }
        Some(of)
    }

    /// The element that a list function looks at.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, i: nat, v: Value|
                #![trigger worth(w, r, here.element(i, name@, v), v)]
                worth(w, r, here.element(i, name@, v), v),
    )]
    pub(super) fn element_term(&self, name: &str, at: ByteSpan) -> Term {
        let made = Term::element(name);
        proof_decl! { let ghost first = made; }
        let r = plain_term(&self.s, made, at);
        proof! {
            assert forall|w: World, here: Scope, i: nat, v: Value|
                #![trigger worth(w, r, here.element(i, name@, v), v)]
                worth(w, r, here.element(i, name@, v), v) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here.element(i, name@, v), v) by {
                    assert(says_term(first.formal(), x));
                    lemma_plain_gives(w, x, here.element(i, name@, v), v);
                }
            }
        }
        r
    }

    /// Whether some element of an array meets a test of it by its name.
    #[verus_spec(r =>
        with Ghost(hold): Ghost<Holding>
        requires
            asks_each(old(self).place(*cols), test, element@, hold),
            forall|q: Asked| !(#[trigger] hold(q, Value::Missing)),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                ==> true_when(w, r, s, some_element(q, name@, hold)) && all_there(q, name@),
    )]
    pub(super) fn some_of_array(
        &mut self,
        name: &str,
        element: &str,
        test: Predicate,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost first = test; }
        let test = put(&self.s, test, at);
        proof_decl! { let ghost meets = test; }
        let list = self.all_elements(name, cols, at);
        proof_decl! { let ghost of = list; }
        let r = Predicate::some(list, element, test);
        proof! {
            let place = old(self).place(*cols);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                implies true_when(w, r, s, some_element(q, name@, hold)) && all_there(q, name@) by {
                let v = choose|v: Value| #[trigger] worth(w, of, s, v) && holds_elements(q, name@, v);
                let one = |u: Value| hold(q, u);
                assert(!hold(q, Value::Missing));
                assert forall|here: Scope, i: nat, u: Value| alike(here, s) && one_string(u) implies true_when(
                    w,
                    meets,
                    #[trigger] here.element(i, element@, u),
                    one(u),
                ) by {
                    assert(true_when(w, first, here.element(i, element@, u), hold(q, u)));
                }
                lemma_some_element(q, w, s, r, of, element@, meets, name@, v, one);
                let b = exists|i: int| (#[trigger] super::meaning::element(q, name@, i)) matches Some(u) && one(u);
                assert(b == some_element(q, name@, hold));
            }
        }
        r
    }
}
