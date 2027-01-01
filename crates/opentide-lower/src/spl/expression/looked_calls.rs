//! `mvfilter` and `mvmap`, which look into a list: a value of it stands under the field's name.
use super::Val;
use super::addresses::has_sign;
use super::called::is_there;
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller};
use super::listed::as_held;
#[cfg(verus_keep_ghost)]
use super::looked_said::{
    filtered_to, goes_through, is_looked, is_the_field, is_the_read, lemma_filter_said,
    lemma_filter_term, lemma_map_said, lemma_map_term, lemma_reads_only, looked_at, looked_on,
    mapped_to, reads_only,
};
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::{Made, Meant, cut_free, made_said};
use crate::called::{filtered, mapped};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{named, reads};
use crate::spl::plain::{Expr, Join, Read, Says};
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::spl::times::lemma_dressed_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{there, worth};
use crate::worked::only_where;
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

// The field that a condition reads.
/// A field that an expression reads; none where it reads none, or has a macro or a name with
/// points where it might be.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> reads(*of, name@),
        r is None ==> forall|name: Text| !#[trigger] is_the_field(*of, name),
    decreases *of,
)]
fn first_read(of: &Expr) -> Option<&str> {
    let r = match &of.says {
        Says::All(parts) | Says::Any(parts) | Says::Call(_, parts) => first_among(parts),
        Says::Xor(a, b) | Says::Compare(_, _, a, b) | Says::Like(a, b) => match first_read(a) {
            Some(name) => Some(name),
            None => first_read(b),
        },
        Says::Not(a) | Says::Minus(a) | Says::Plus(a) => first_read(a),
        Says::Among(tested, items) => match first_read(tested) {
            Some(name) => Some(name),
            None => first_among(items),
        },
        Says::Chain(first, rest) => match first_read(first) {
            Some(name) => Some(name),
            None => first_joined(rest),
        },
        Says::Name(name) if !has_sign(name, '.') => Some(name.as_str()),
        Says::Field(name) => Some(name.as_str()),
        Says::Unread(_, parts) => first_part(parts),
        Says::Name(_) | Says::Number(_) | Says::Text(_) | Says::AmongMacro(..) | Says::Macro(_) => {
            None
        }
    };
    proof! {
        if r is None {
            assert forall|name: Text| !#[trigger] is_the_field(*of, name) by {
                if is_the_field(*of, name) {
                    lemma_read_in_a_part(*of, name);
                }
            }
        }
    }
    r
}

/// The same of the first of several expressions that has one.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> exists|i: int| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], name@),
        r is None ==> forall|i: int, name: Text| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], name)
            ==> !#[trigger] reads_only(parts@[i], name),
    decreases *parts,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::ptr_arg,
        reason = "a list is smaller than what holds it to the proof"
    )
)]
fn first_among(parts: &Vec<Expr>) -> Option<&str> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|k: int, name: Text| 0 <= k < i && reads(#[trigger] parts@[k], name)
                ==> !#[trigger] reads_only(parts@[k], name),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        proof! { assert(is_smaller_than(parts@[i as int], *parts)); }
        let found = first_read(&parts[i]);
        if found.is_some() {
            return found;
        }
        proof! {
            assert forall|name: Text| reads(parts@[i as int], name) implies !#[trigger] reads_only(parts@[i as int], name) by {
                assert(!is_the_field(parts@[i as int], name));
            }
        }
        i += 1;
    }
    None
}

/// The same of what follows in a chain.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> exists|i: int| 0 <= i < rest@.len() && reads((#[trigger] rest@[i]).1, name@),
        r is None ==> forall|i: int, name: Text| 0 <= i < rest@.len() && reads((#[trigger] rest@[i]).1, name)
            ==> !#[trigger] reads_only(rest@[i].1, name),
    decreases *rest,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::ptr_arg,
        reason = "a list is smaller than what holds it to the proof"
    )
)]
fn first_joined(rest: &Vec<(Join, Expr)>) -> Option<&str> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rest@.len(),
            forall|k: int, name: Text| 0 <= k < i && reads((#[trigger] rest@[k]).1, name)
                ==> !#[trigger] reads_only(rest@[k].1, name),
        decreases rest@.len() - i,
    ))]
    while i < rest.len() {
        proof! {
            assert(is_smaller_than(rest@[i as int], *rest));
            assert(is_smaller_than(rest@[i as int].1, rest@[i as int]));
        }
        let found = first_read(&rest[i].1);
        if found.is_some() {
            return found;
        }
        proof! {
            assert forall|name: Text| reads(rest@[i as int].1, name) implies !#[trigger] reads_only(rest@[i as int].1, name) by {
                assert(!is_the_field(rest@[i as int].1, name));
            }
        }
        i += 1;
    }
    None
}

/// The first field that a box reads.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> exists|i: int| 0 <= i < parts@.len() && (match #[trigger] parts@[i] {
            Read::Name(read) => read@ == name@,
            Read::Field(read) => read@ == name@,
            Read::Text(_) => false,
        }),
        r is None ==> forall|i: int| 0 <= i < parts@.len() ==> #[trigger] parts@[i] is Text,
)]
fn first_part(parts: &[Read]) -> Option<&str> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] parts@[k] is Text,
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        if let Read::Name(name) | Read::Field(name) = &parts[i] {
            proof! { assert(parts@[i as int] == parts@[i as int]); }
            return Some(name.as_str());
        }
        i += 1;
    }
    None
}

/// Whether an expression has no other field than this one, no name with points and no macro.
#[verus_spec(r => ensures r == reads_only(*of, name@), decreases *of)]
fn has_only(of: &Expr, name: &str) -> bool {
    match &of.says {
        Says::All(parts) | Says::Any(parts) | Says::Call(_, parts) => all_have_only(parts, name),
        Says::Xor(a, b) | Says::Compare(_, _, a, b) | Says::Like(a, b) => {
            has_only(a, name) && has_only(b, name)
        }
        Says::Not(a) | Says::Minus(a) | Says::Plus(a) => has_only(a, name),
        Says::Among(tested, items) => has_only(tested, name) && all_have_only(items, name),
        Says::Chain(first, rest) => has_only(first, name) && joined_have_only(rest, name),
        Says::Name(written) => !has_sign(written, '.') && written.as_str() == name,
        Says::Field(written) => written.as_str() == name,
        Says::Number(_) | Says::Text(_) => true,
        Says::AmongMacro(..) | Says::Macro(_) => false,
        Says::Unread(_, parts) => parts_have_only(parts, name),
    }
}

/// The same of several.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < parts@.len() ==> reads_only(#[trigger] parts@[i], name@),
    decreases *parts,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::ptr_arg,
        reason = "a list is smaller than what holds it to the proof"
    )
)]
fn all_have_only(parts: &Vec<Expr>, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|k: int| 0 <= k < i ==> reads_only(#[trigger] parts@[k], name@),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        proof! { assert(is_smaller_than(parts@[i as int], *parts)); }
        if !has_only(&parts[i], name) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of what follows in a chain.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < rest@.len() ==> reads_only((#[trigger] rest@[i]).1, name@),
    decreases *rest,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::ptr_arg,
        reason = "a list is smaller than what holds it to the proof"
    )
)]
fn joined_have_only(rest: &Vec<(Join, Expr)>, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rest@.len(),
            forall|k: int| 0 <= k < i ==> reads_only((#[trigger] rest@[k]).1, name@),
        decreases rest@.len() - i,
    ))]
    while i < rest.len() {
        proof! {
            assert(is_smaller_than(rest@[i as int], *rest));
            assert(is_smaller_than(rest@[i as int].1, rest@[i as int]));
        }
        if !has_only(&rest[i].1, name) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of what a box reads.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < parts@.len() ==> is_the_read(#[trigger] parts@[i], name@),
)]
fn parts_have_only(parts: &[Read], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|k: int| 0 <= k < i ==> is_the_read(#[trigger] parts@[k], name@),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let same = match &parts[i] {
            Read::Name(read) | Read::Field(read) => read.as_str() == name,
            Read::Text(_) => true,
        };
        if !same {
            proof! { assert(!is_the_read(parts@[i as int], name@)); }
            return false;
        }
        i += 1;
    }
    true
}

/// The list that a call goes through.
#[verus_spec(r =>
    ensures
        r matches Some(list) ==> goes_through(name@, args@, list@),
        r is None ==> !is_looked(name@, args@),
)]
pub(super) fn looked_of<'a>(name: &str, args: &'a [Expr]) -> Option<&'a str> {
    proof! { letters!["mvfilter" "mvmap"]; }
    if name == "mvfilter" && args.len() == 1 {
        let found = first_read(&args[0]);
        #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
        if let Some(list) = found {
            if has_only(&args[0], list) {
                return Some(list);
            }
        }
        proof! {
            assert forall|list: Text| !goes_through(name@, args@, list) by {
                if is_the_field(args@[0], list) {
                    if let Some(other) = found {
                        lemma_reads_only(args@[0], list, other@);
                    }
                }
            }
        }
        return None;
    }
    if name == "mvmap" && args.len() == 2 {
        return match &args[0].says {
            Says::Name(list) if !has_sign(list, '.') => Some(list.as_str()),
            Says::Field(list) => Some(list.as_str()),
            _ => {
                proof! {
                    assert forall|list: Text| !goes_through(name@, args@, list) by {
                        assert(named(args@[0]) is None);
                    }
                }
                None
            }
        };
    }
    None
}

// What stands under the field's name.
verus! {

/// Whether one of some expressions has this field and no other.
spec fn one_has(parts: Seq<Expr>, name: Text) -> bool {
    exists|i: int|
        0 <= i < parts.len() && reads(#[trigger] parts[i], name) && reads_only(parts[i], name)
}

/// Of the parts of an expression with one field, one has it.
proof fn lemma_read_in_a_part(of: Expr, name: Text)
    requires
        is_the_field(of, name),
    ensures
        match of.says {
            Says::All(parts) => one_has(parts@, name),
            Says::Any(parts) => one_has(parts@, name),
            Says::Call(_, parts) => one_has(parts@, name),
            Says::Xor(a, b) => is_the_field(*a, name) || is_the_field(*b, name),
            Says::Compare(_, _, a, b) => is_the_field(*a, name) || is_the_field(*b, name),
            Says::Like(a, b) => is_the_field(*a, name) || is_the_field(*b, name),
            Says::Not(a) => is_the_field(*a, name),
            Says::Minus(a) => is_the_field(*a, name),
            Says::Plus(a) => is_the_field(*a, name),
            Says::Among(x, items) => is_the_field(*x, name) || one_has(items@, name),
            Says::Chain(first, rest) => is_the_field(*first, name) || exists|i: int|
                0 <= i < rest@.len() && reads((#[trigger] rest@[i]).1, name) && reads_only(
                    rest@[i].1,
                    name,
                ),
            Says::Name(written) => !written@.contains('.'),
            Says::Field(_) => true,
            Says::Unread(_, parts) => exists|i: int|
                0 <= i < parts@.len() && !(#[trigger] parts@[i] is Text),
            _ => false,
        },
{
    match of.says {
        Says::All(parts) => {
            let i = choose|i: int| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], name);
            assert(reads_only(parts@[i], name));
        },
        Says::Any(parts) => {
            let i = choose|i: int| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], name);
            assert(reads_only(parts@[i], name));
        },
        Says::Call(_, parts) => {
            let i = choose|i: int| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], name);
            assert(reads_only(parts@[i], name));
        },
        Says::Among(x, items) => if !reads(*x, name) {
            let i = choose|i: int| 0 <= i < items@.len() && reads(#[trigger] items@[i], name);
            assert(reads_only(items@[i], name));
        },
        Says::Chain(first, rest) => if !reads(*first, name) {
            let i = choose|i: int| 0 <= i < rest@.len() && reads((#[trigger] rest@[i]).1, name);
            assert(reads_only(rest@[i].1, name));
        },
        Says::Unread(_, parts) => {
            let i = choose|i: int|
                0 <= i < parts@.len() && match #[trigger] parts@[i] {
                    Read::Name(read) => read@ == name,
                    Read::Field(read) => read@ == name,
                    Read::Text(_) => false,
                };
            assert(!(parts@[i] is Text));
        },
        _ => {},
    }
}

/// Whether a lowering is another that looks into a list, `called` being what it calls a value
/// of it.
spec fn looks_into(me: Lowering, of: Lowering, list: Text, called: Text) -> bool {
    &&& me == (Lowering { element: me.element, ..of })
    &&& me.elements() == Map::<Text, Text>::empty().insert(list, called)
    &&& of.elements() == Map::<Text, Text>::empty() ==> called == "it"@
}

/// What was done inside leaves what is outside as it was.
proof fn lemma_left(start: Lowering, entered: Lowering, after: Lowering, end: Lowering)
    requires
        entered == (Lowering { element: entered.element, ..start }),
        after.stays_but_aside(entered),
        end == (Lowering { element: start.element, ..after }),
    ensures
        end.stays_but_aside(start),
        cut_free(end, start) ==> cut_free(after, entered),
        entered.whole() == start.whole(),
        entered.speaks_spl() == start.speaks_spl(),
{
}

} // verus!

/// What an element is called within one of this name: `it`, `it1`, `it2`.
#[verus_verify(external_body)]
#[verus_spec]
// unproved(no-promise): of a list within another nothing is said, but that the names differ.
fn within(outer: &str) -> String {
    let depth = outer.trim_start_matches("it").parse::<usize>().unwrap_or(0);
    format!("it{}", depth + 1)
}

#[verus_verify]
impl Lowering<'_> {
    /// Looks into a list: what its value is called, and what was looked into before.
    #[verus_spec(r =>
        ensures
            looks_into(*final(self), *old(self), list@, r.0@),
            r.1 == old(self).element,
    )]
    fn enter(&mut self, list: &str) -> (String, Option<(String, String)>) {
        let called = match &self.element {
            None => "it".to_owned(),
            Some((_, name)) => {
                proof! {
                    assert(self.elements().contains_key((self.element->0).0@));
                    assert(!Map::<Text, Text>::empty().contains_key((self.element->0).0@));
                }
                within(name)
            }
        };
        let was = self.element.take();
        let same = called.clone();
        self.element = Some((list.to_owned(), same));
        (called, was)
    }

    /// A call of `mvfilter` or `mvmap`.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(name, args) && args@ == parts@ && goes_through(name@, parts@, list@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn looked_call(
        &mut self,
        of: &Expr,
        parts: &[Expr],
        list: &str,
        table: &Table,
    ) -> Val {
        if parts.len() == 1 {
            self.filter_call(of, parts, list, table)
        } else {
            self.map_call(of, parts, list, table)
        }
    }

    /// `mvfilter`: the values of the field that the condition holds for.
    #[verus_spec(r =>
        requires
            calls_it(*of, "mvfilter"@, args@),
            args@.len() == 1,
            is_the_field(args@[0], list@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 0int,
    )]
    fn filter_call(&mut self, of: &Expr, args: &[Expr], list: &str, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let value = self.field(list, table);
        let (called, was) = self.enter(list);
        proof_decl! { let ghost entered = *self; }
        let test = self.test(&args[0], table);
        proof_decl! { let ghost (after, holds) = (*self, test); }
        self.element = was;
        proof! { lemma_left(start, entered, after, *self); }
        let r = Val {
            term: filter_term(&value, &called, test),
            kind: value.kind,
            list: value.list,
            types: value.types,
            check: Check::Str,
            whole: false,
            whole_of: None,
        };
        proof! {
            if cut_free(*self, start) {
                lemma_filter_said(start, entered, *table, *of, args@, list@, value, holds, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }

    /// `mvmap`: what the body gives for each value of the field. What gives several for one is
    /// Splunk's to answer, as no module makes one list of lists.
    #[verus_spec(r =>
        requires
            calls_it(*of, "mvmap"@, args@),
            args@.len() == 2,
            named(args@[0]) == Some(list@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 0int,
    )]
    fn map_call(&mut self, of: &Expr, args: &[Expr], list: &str, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 1); }
        let value = standing(self.field(list, table), &args[0]);
        let (called, was) = self.enter(list);
        proof_decl! { let ghost entered = *self; }
        let each = self.value(&args[1], table);
        proof_decl! { let ghost after = *self; }
        self.element = was;
        proof! { lemma_left(start, entered, after, *self); }
        let term = if each.list {
            self.unknown(of, table).term
        } else {
            map_term(&value, &called, &each)
        };
        let r = Val {
            term,
            kind: if matches!(each.kind, Kind::Time) {
                Kind::Num
            } else {
                each.kind
            },
            list: value.list || each.list,
            types: each.types,
            check: Check::Str,
            whole: false,
            whole_of: None,
        };
        proof! {
            if cut_free(*self, start) {
                lemma_map_said(start, entered, *table, *of, args@, list@, called@, value, each, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

/// What a field holds, where the field is written.
#[verus_spec(r =>
    ensures
        r.kind == x.kind && r.list == x.list && r.types == x.types && r.whole_of == x.whole_of,
        plainly(x.term.formal()) ==> plainly(r.term.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x.term, at, v) ==> worth(w, r.term, at, v),
)]
fn standing(x: Val, of: &Expr) -> Val {
    let term = x.term.at(of.outer.span, &of.outer.via);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x.term, at, v) implies worth(w, term, at, v) by {
            lemma_dressed_worth(w, term, x.term, at, v);
        }
    }
    Val {
        term,
        kind: x.kind,
        list: x.list,
        types: x.types,
        check: x.check,
        whole: x.whole,
        whole_of: x.whole_of,
    }
}

/// A value where something is left, and nothing elsewhere.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, u: Value, v: Value| #[trigger] two_worth(w, left, own, at, u, v)
            ==> worth(w, r, at, if there(u) { v } else { Value::Missing }),
)]
fn where_left(left: Term, own: Term) -> Term {
    let some = is_there(left, true);
    let r = only_where(some, own);
    proof! {
        assert forall|w: World, at: Scope, u: Value, v: Value| #[trigger] two_worth(w, left, own, at, u, v)
            implies worth(w, r, at, if there(u) { v } else { Value::Missing }) by {
            assert(worth(w, left, at, u));
            assert(one_case(w, some, own, at, there(u), v));
        }
    }
    r
}

/// The values that a condition holds for, as Splunk has them.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        called@ == "it"@ ==> forall|w: World, at: Scope, a: Meant, hold: spec_fn(Value) -> bool| #[trigger]
            looked_at(w, *x, test, at, a, hold) ==> worth(w, r, at, filtered_to(a.v, hold)),
)]
fn filter_term(x: &Val, called: &str, test: Predicate) -> Term {
    let own = x.plain();
    proof_decl! { let ghost (given, asks) = (own, test); }
    let left = filtered(own, called, test);
    proof_decl! { let ghost kept = left; }
    let r = if x.list && !matches!(x.kind, Kind::Time) {
        as_held(left)
    } else {
        let whole = x.term.again();
        proof_decl! { let ghost bare = whole; }
        let r = where_left(left, whole);
        proof! {
            assert forall|w: World, at: Scope, u: Value, v: Value| #[trigger] two_worth(w, kept, x.term, at, u, v)
                implies worth(w, r, at, if there(u) { v } else { Value::Missing }) by {
                assert(worth(w, x.term, at, v));
                assert(two_worth(w, kept, bare, at, u, v));
            }
        }
        r
    };
    proof! {
        assert forall|w: World, at: Scope, a: Meant, hold: spec_fn(Value) -> bool| #[trigger]
            looked_at(w, *x, asks, at, a, hold) && called@ == "it"@ implies worth(w, r, at, filtered_to(a.v, hold)) by {
            lemma_filter_term(*x, given, kept, asks, r, w, at, a, hold);
        }
    }
    r
}

/// What a body gives of each value, as Splunk has it.
#[verus_spec(r =>
    requires
        !each.list,
    ensures
        plainly(r.formal()),
        called@ == "it"@ ==> forall|w: World, at: Scope, a: Meant, f: spec_fn(Value) -> Meant| #[trigger]
            looked_on(w, *x, *each, at, a, f) ==> worth(w, r, at, mapped_to(a.v, f)),
)]
fn map_term(x: &Val, called: &str, each: &Val) -> Term {
    let own = x.plain();
    proof_decl! { let ghost given = own; }
    let make = each.plain();
    proof_decl! { let ghost body = make; }
    let answers = mapped(own, called, make);
    proof_decl! { let ghost all = answers; }
    let r = as_held(answers);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, f: spec_fn(Value) -> Meant| #[trigger]
            looked_on(w, *x, *each, at, a, f) && called@ == "it"@ implies worth(w, r, at, mapped_to(a.v, f)) by {
            lemma_map_term(*x, given, *each, body, all, w, at, a, f);
        }
    }
    r
}
