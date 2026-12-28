//! A field of a `search` beside a value that the search writes: `u=alice`, `u!=a*`,
//! `port<1024`.
//!
//! What is proved, of every value of a field: [`value`] reads a written value as
//! [`code_said`] and takes it for what [`reads_as`] says; [`equal`] holds exactly when
//! [`code_equals`] does, and its `NOT` or [`unequal`] exactly when there is a value and
//! it does not; the order [`in_order`] holds exactly when [`code_orders`] does, or,
//! under a `NOT`, when there is no value too. The lemmas at the end say when those are
//! what `meaning::terms` says of the search: [`lemma_said`], [`lemma_equals`] and
//! [`lemma_ordered`].
use opentide_mir::spelled::characters;
use opentide_mir::{Network, network};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::expression::{as_tested, asks, base_test, number_of, on_text};
use super::expression::{constant, is};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, On, field as field_of, known_of, plain as as_splunk_has, seconds_of, terms,
};
#[cfg(verus_keep_ghost)]
use super::plain;
use super::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::glob::{self, Part};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, lemma_plain_options, lemma_test, lemma_test_cased, put_in, put_later, says,
    says_term,
};
#[cfg(verus_keep_ghost)]
use crate::tested::{How, asking, beside, comes_to, decided, lemma_made_so_tells, made_so, passes};
use crate::texts::number::place_of;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_all_tells, lemma_any_tells, lemma_compared, lemma_each,
    lemma_not_present_tells, lemma_not_tells, lemma_present_tells, lemma_settle_tells,
    lemma_text_worth, tells, there, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
use crate::words::{As, Case, Elements, Wildcards};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, in_network, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, glob as matched, is_number, pieces, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value as Held, key, keys, listed, one, texts};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

/// The names of keys and words, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// A value of a search, as Splunk reads it.
#[verus_verify]
pub enum Value {
    /// A number without quotes: compared as one with what reads as one.
    Number(Term),
    /// A text.
    Text(String),
    /// A text with `*`, as the module writes one: `\` before what is no
    /// wildcard. And as it is, for an order, where a `*` is a character.
    Glob(String, String),
    /// A network.
    Network(String),
}

#[verus_verify]
impl Lowering<'_> {
    /// The field of a comparison, as a term that a search compares. `None` for a name with a
    /// wildcard, which is any field it matches.
    #[verus_spec(r =>
        ensures
            r is None <==> name@.contains('*'),
            r matches Some(t) ==> forall|on: On, w: World, at: Scope|
                self.fits(*table, on, w, at) ==> #[trigger] worth(w, t, at, seen(on, name@)),
    )]
    pub(super) fn compared_field(&self, name: &str, table: &Table) -> Option<Term> {
        let s = characters(name);
        if place_of(s.as_slice(), '*') < s.len() {
            return None;
        }
        let of = self.field(name, table);
        proof_decl! { let ghost (kind, read) = (of.kind, of.term); }
        let r = of.plain();
        proof! {
            assert forall|on: On, w: World, at: Scope| self.fits(*table, on, w, at) implies
                #[trigger] worth(w, r, at, seen(on, name@)) by {
                assert(worth(w, read, at, field_of(on, name@)));
            }
        }
        Some(r)
    }
}

/// A word of a search: a backslash takes itself, a quote and nothing else, and
/// no `*` can be escaped.
#[verus_spec(r =>
    ensures
        reads_as(r, code_said(written@), terms::quoted(written@)),
)]
pub(super) fn value(written: &str) -> Value {
    let s = characters(written);
    let bare = s.is_empty() || s[0] != '"';
    // Without the quote at its start, and the one at its end if it has one.
    let (start, end): (usize, usize) = if bare {
        (0, s.len())
    } else if s.len() > 1 && s[s.len() - 1] == '"' {
        (1, s.len() - 1)
    } else {
        (1, s.len())
    };
    proof_decl! {
        let ghost whole = s@.subrange(start as int, end as int);
    }
    proof! {
        assert(whole =~= inside(written@));
    }
    let mut plain = String::new();
    let mut glob = String::new();
    let mut wild = false;
    let mut i = start;
    proof! {
        assert(plain@ + read_word(whole) =~= read_word(whole));
        assert(glob@ + backslashed(read_word(whole)) =~= backslashed(read_word(whole)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= end <= s@.len(),
            whole == s@.subrange(start as int, end as int),
            plain@ + read_word(s@.subrange(i as int, end as int)) == read_word(whole),
            glob@ + backslashed(read_word(s@.subrange(i as int, end as int)))
                == backslashed(read_word(whole)),
            wild == plain@.contains('*'),
        decreases end - i,
    ))]
    while i < end {
        proof_decl! {
            let ghost (before, made, rest) = (plain@, glob@, s@.subrange(i as int, end as int));
        }
        proof! {
            assert(rest[0] == s@[i as int]);
            assert(rest.skip(1) =~= s@.subrange(i + 1, end as int));
            if i + 1 < end {
                assert(rest[1] == s@[i + 1]);
                assert(rest.skip(2) =~= s@.subrange(i + 2, end as int));
            }
        }
        let mut c = s[i];
        i += 1;
        if c == '*' {
            wild = true;
            plain.push('*');
            glob.push('*');
            proof! {
                lemma_step(before, made, '*', read_word(rest.skip(1)));
                assert(plain@[before.len() as int] == '*');
            }
            continue;
        }
        if c == '\\' {
            if i < end && (s[i] == '\\' || s[i] == '"') {
                c = s[i];
                i += 1;
            } else {
                continue;
            }
        }
        plain.push(c);
        if c == '\\' {
            glob.push('\\');
        }
        glob.push(c);
        proof! {
            let tail = read_word(s@.subrange(i as int, end as int));
            assert(read_word(rest) == seq![c] + tail);
            lemma_step(before, made, c, tail);
            assert(plain@ =~= before.push(c));
            assert(glob@ =~= made + one_backslashed(c));
            lemma_has_star(before, c);
        }
    }
    proof! {
        assert(s@.subrange(end as int, end as int) =~= Seq::<char>::empty());
        assert(plain@ =~= read_word(whole));
        assert(glob@ =~= backslashed(read_word(whole)));
    }
    if wild {
        return Value::Glob(glob, plain);
    }
    if bare {
        let of = constant(plain.as_str());
        if matches!(of.kind, Kind::Num) {
            return Value::Number(of.term);
        }
    }
    if is_network(plain.as_str()) {
        return Value::Network(plain);
    }
    Value::Text(plain)
}

/// `10.0.0.0/8`, `fe80::/10`.
#[verus_spec(r =>
    ensures
        terms::is_network(of@) ==> r,
        r ==> of@.contains('/'),
)]
fn is_network(of: &str) -> bool {
    let s = characters(of);
    if place_of(s.as_slice(), '/') == s.len() {
        return false;
    }
    matches!(
        network(of),
        Some(Network {
            prefix: Some(_),
            ..
        })
    ) || loosely_network(of)
}

/// A network as `std` reads one, which takes lengths that a module does not, `/08`.
// unproved(library): `std` reads the address and the length
#[verus_verify(external_body)]
fn loosely_network(of: &str) -> bool {
    of.split_once('/').is_some_and(|(address, length)| {
        address.parse::<std::net::IpAddr>().is_ok_and(|a| {
            length
                .parse::<u8>()
                .is_ok_and(|n| n <= if a.is_ipv4() { 32 } else { 128 })
        })
    })
}

#[verus_spec(r =>
    ensures
        r.formal() == Case::Ascii.formal(),
)]
pub(super) fn any_case() -> Choice<Case> {
    Choice::of(Case::Ascii)
}

/// A field that matches a value with wildcards.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Held, g: Text|
            #![trigger worth(w, of, at, u), backslashed(g)]
            worth(w, of, at, u) && worth(w, value, at, Held::Str(backslashed(g)))
                ==> beside_text(w, r.formal(), at, u, g),
)]
pub(super) fn glob(of: Term, value: Term) -> Predicate {
    proof_decl! { let ghost (tested, given) = (of, value); }
    let case = any_case();
    proof_decl! { let ghost op = Op::Glob(case, Wildcards::Star); }
    let r = is(of, Op::Glob(case, Wildcards::Star), value);
    proof! {
        assert forall|w: World, at: Scope, u: Held, g: Text|
            #![trigger worth(w, tested, at, u), backslashed(g)]
            worth(w, tested, at, u) && worth(w, given, at, Held::Str(backslashed(g)))
                implies beside_text(w, r.formal(), at, u, g) by {
            lemma_glob_at(w, at, r.formal(), tested, given, op, u, g);
        }
    }
    r
}

/// A field that equals a value of a search.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Held, t: Text, q: bool|
            #![trigger worth(w, of, at, u), reads_as(*value, t, q)]
            worth(w, of, at, u) && reads_as(*value, t, q)
                ==> true_when(w, r, at, code_equals(u, *value, t)),
        negatable(*value) ==> forall|w: World, at: Scope, u: Held, t: Text, q: bool, not: formal::Json|
            #![trigger worth(w, of, at, u), reads_as(*value, t, q), put_in(r.formal(), "negated"@, formal::Json::Bool(true), not)]
            worth(w, of, at, u) && reads_as(*value, t, q) && scalars(u) && written_back(*value, t)
                && put_in(r.formal(), "negated"@, formal::Json::Bool(true), not)
                ==> says_when(w, not, at, there(u) && !code_equals(u, *value, t)),
)]
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
pub(super) fn equal(of: Term, value: &Value) -> Predicate {
    proof_decl! { let ghost tested = of; }
    match value {
        Value::Number(n) => {
            let given = n.again();
            proof_decl! { let ghost second = given; }
            let case = any_case();
            proof_decl! { let ghost op = Op::Eq(Some(case)); }
            let first = is(of, Op::Eq(Some(case)), given);
            proof_decl! { let ghost asked = first.formal(); }
            let r = first.converted(As::Auto);
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                    worth(w, tested, at, u) && reads_as(*value, t, q) implies
                    equals_said(w, r.formal(), at, u, *value, t) by {
                    assert(worth(w, *n, at, number_of(opentide_spec::std_specs::trimmed(t))->0));
                    lemma_number_at(w, at, asked, r.formal(), tested, second, op, *value, u, t, q);
                }
            }
            r
        }
        Value::Text(t) => {
            let given = Term::text(t);
            proof_decl! { let ghost second = given; }
            let case = any_case();
            proof_decl! { let ghost op = Op::Eq(Some(case)); }
            let first = is(of, Op::Eq(Some(case)), given);
            proof_decl! { let ghost asked = first.formal(); }
            let r = first.converted(As::Str);
            proof! {
                assert forall|w: World, at: Scope, u: Held, s: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, s, q)]
                    worth(w, tested, at, u) && reads_as(*value, s, q) implies
                    equals_said(w, r.formal(), at, u, *value, s) by {
                    lemma_text_worth(w, second, at, t@);
                    lemma_text_at(w, at, asked, r.formal(), tested, second, op, *value, u, s, q);
                }
            }
            r
        }
        Value::Glob(g, _) => {
            if g.as_str() == "*" {
                let r = Predicate::present(of);
                proof! {
                    assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                        #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                        worth(w, tested, at, u) && reads_as(*value, t, q) implies
                        true_when(w, r, at, code_equals(u, *value, t)) by {
                        letters!["*"];
                        lemma_one_star(t);
                        assert(g@ =~= seq!['*']);
                        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, there(u)) by {
                            let x = p->Present_0;
                            assert(says_term(tested.formal(), x));
                            lemma_present_tells(w, x, at, u);
                        }
                    }
                }
                r
            } else {
                let given = Term::text(g);
                proof_decl! { let ghost second = given; }
                let r = glob(of, given);
                proof! {
                    assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                        #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                        worth(w, tested, at, u) && reads_as(*value, t, q) implies
                        equals_said(w, r.formal(), at, u, *value, t) by {
                        letters!["*"];
                        lemma_one_star(t);
                        assert("*"@ =~= seq!['*']);
                        assert(t != seq!['*']);
                        lemma_text_worth(w, second, at, g@);
                        assert(beside_text(w, r.formal(), at, u, t));
                        lemma_ones_are(u, *value, t);
                    }
                }
                r
            }
        }
        Value::Network(net) => {
            let first = Term::text(net);
            proof_decl! { let ghost (copied, address) = (of, first); }
            let copy = of.again();
            proof_decl! { let ghost copied = copy; }
            let in_it = is(copy, Op::Cidr, first);
            let second = Term::text(net);
            proof_decl! { let ghost text = second; }
            let case = any_case();
            proof_decl! { let ghost op = Op::Eq(Some(case)); }
            let same = is(of, Op::Eq(Some(case)), second);
            proof_decl! { let ghost asked = same.formal(); }
            let same = same.converted(As::Str);
            let both = vec![in_it, same];
            proof_decl! { let ghost parts = both@; }
            let r = Predicate::some_of(both);
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                    worth(w, tested, at, u) && reads_as(*value, t, q) implies
                    true_when(w, r, at, code_equals(u, *value, t)) by {
                    lemma_text_worth(w, address, at, t);
                    lemma_text_worth(w, text, at, t);
                    assert(worth(w, copied, at, u));
                    lemma_network_at(w, at, parts[0].formal(), parts[1].formal(), asked, r.formal(), copied, tested, address, text, op, *value, u, t, q);
                }
            }
            r
        }
    }
}

/// A field no value of which equals one of a search, and which has one.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Held, t: Text, q: bool|
            #![trigger worth(w, of, at, u), reads_as(*value, t, q)]
            worth(w, of, at, u) && reads_as(*value, t, q) && scalars(u) && written_back(*value, t)
                ==> true_when(w, r, at, there(u) && !code_equals(u, *value, t)),
)]
pub(super) fn unequal(of: Term, value: &Value) -> Predicate {
    proof_decl! { let ghost tested = of; }
    match value {
        Value::Glob(g, _) if g.as_str() == "*" => {
            let given = Term::text(g);
            proof_decl! { let ghost second = given; }
            let first = glob(of, given);
            proof_decl! { let ghost asked = first.formal(); }
            let r = first.negated();
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                    worth(w, tested, at, u) && reads_as(*value, t, q) && scalars(u)
                    implies true_when(w, r, at, there(u) && !code_equals(u, *value, t)) by {
                    letters!["*"];
                    lemma_one_star(t);
                    assert(g@ =~= seq!['*']);
                    lemma_text_worth(w, second, at, g@);
                    assert(beside_text(w, asked, at, u, t));
                    if there(u) {
                        lemma_any_text(u);
                    }
                }
            }
            r
        }
        Value::Network(_) => {
            let there_is = Predicate::present(of.again());
            let first = equal(of, value);
            proof_decl! { let ghost asked = first; }
            let settled = Predicate::settle(first);
            proof_decl! { let ghost quiet = settled; }
            let none = Predicate::not(settled);
            let both = vec![there_is, none];
            proof_decl! { let ghost parts = both@; }
            let r = Predicate::all(both);
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                    worth(w, tested, at, u) && reads_as(*value, t, q)
                    implies true_when(w, r, at, there(u) && !code_equals(u, *value, t)) by {
                    let equals = code_equals(u, *value, t);
                    assert(true_when(w, asked, at, equals));
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies
                        tells(w, p, at, there(u) && !equals) by {
                        let ps = p->All_0;
                        assert(says(parts[0].formal(), ps[0]));
                        assert(says(parts[1].formal(), ps[1]));
                        let x = ps[0]->Present_0;
                        assert(says_term(tested.formal(), x));
                        lemma_present_tells(w, x, at, u);
                        let settled_is = *ps[1]->Not_0;
                        assert(says(quiet.formal(), settled_is));
                        let inner = *settled_is->Settle_0;
                        assert(says(asked.formal(), inner));
                        lemma_not_tells(w, inner, at, equals);
                        let hold = seq![there(u), !equals];
                        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
                            if i == 0 {
                                assert(tells(w, ps[0], at, there(u)));
                            } else {
                                assert(tells(w, ps[1], at, !equals));
                            }
                        }
                        lemma_all_tells(w, ps, at, hold);
                        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (there(u) && !equals)) by {
                            assert(hold[0] == there(u) && hold[1] == !equals);
                        }
                    }
                }
            }
            r
        }
        _ => {
            let first = equal(of, value);
            proof_decl! { let ghost asked = first.formal(); }
            let r = first.negated();
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                    worth(w, tested, at, u) && reads_as(*value, t, q) && scalars(u)
                    && written_back(*value, t)
                    implies true_when(w, r, at, there(u) && !code_equals(u, *value, t)) by {
                    letters!["*"];
                    assert(negatable(*value));
                    assert(put_in(asked, "negated"@, formal::Json::Bool(true), r.formal()));
                }
            }
            r
        }
    }
}

/// An order of a field and a value of a search, `<` and the three others. Under a
/// `NOT` a row without the field passes, so that the `NOT` around it drops the row.
#[verus_spec(r =>
    requires
        is_order(op),
    ensures
        forall|w: World, at: Scope, u: Held, t: Text, q: bool|
            #![trigger worth(w, *field, at, u), reads_as(*value, t, q)]
            worth(w, *field, at, u) && reads_as(*value, t, q) ==> true_when(
                w,
                r,
                at,
                code_orders(u, *value, t, op) || (negated && !there(u)),
            ),
)]
pub(super) fn in_order(field: &Term, value: &Value, op: Op, negated: bool) -> Predicate {
    proof_decl! { let ghost asked_op = op; }
    let (of, to) = match value {
        Value::Number(n) => (As::Auto, n.again()),
        Value::Text(t) | Value::Glob(_, t) | Value::Network(t) => (As::Str, Term::text(t)),
    };
    proof_decl! { let ghost given = to; }
    let copy = field.again();
    proof_decl! { let ghost copied = copy; }
    let first = is(copy, op, to);
    proof_decl! { let ghost first_said = first.formal(); }
    let second = first.converted(of);
    proof_decl! { let ghost second_said = second.formal(); }
    let third = second.with("case", Case::Ascii);
    proof_decl! { let ghost third_said = third.formal(); }
    let test = third.elements(Elements::Single);
    proof_decl! { let ghost tested = test; }
    proof! {
        assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
            #![trigger worth(w, *field, at, u), reads_as(*value, t, q)]
            worth(w, *field, at, u) && reads_as(*value, t, q) implies
            true_when(w, tested, at, code_orders(u, *value, t, asked_op)) by {
            match *value {
                Value::Number(n) => {
                    assert(worth(w, n, at, ordered_to(*value, t)));
                },
                _ => {
                    lemma_text_worth(w, given, at, t);
                },
            }
            assert(worth(w, copied, at, u));
            lemma_order_at(w, at, first_said, second_said, third_said, tested.formal(), copied, given, asked_op, of, *value, u, t, q);
        }
    }
    if negated {
        // Splunk turns `NOT n<3` into `n>=3`, which a row without `n`
        // fails too. One with several values fails `n<3` and passes
        // this.
        let held = field.again();
        proof_decl! { let ghost kept = held; }
        let present = Predicate::present(held);
        proof_decl! { let ghost has = present; }
        let missing = Predicate::not(present);
        let both = vec![test, missing];
        proof_decl! { let ghost parts = both@; }
        let r = Predicate::some_of(both);
        proof! {
            assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                #![trigger worth(w, *field, at, u), reads_as(*value, t, q)]
                worth(w, *field, at, u) && reads_as(*value, t, q) implies
                true_when(w, r, at, code_orders(u, *value, t, asked_op) || !there(u)) by {
                assert(worth(w, kept, at, u));
                assert(true_when(w, tested, at, code_orders(u, *value, t, asked_op)));
                lemma_or_missing(w, at, r.formal(), tested.formal(), has.formal(), kept, u, code_orders(u, *value, t, asked_op));
            }
        }
        r
    } else {
        test
    }
}

verus! {

/// What a search compares a field with: what it holds, and a time as its seconds.
pub open spec fn seen(on: On, name: Text) -> Held {
    as_tested(known_of(on.cols, name).kind, field_of(on, name))
}

// ---- How a written value is read
/// Without the quote at its start, and the one at its end if it has one.
pub open spec fn inside(written: Text) -> Text {
    if terms::quoted(written) {
        written.subrange(
            1,
            if written.len() > 1 && written.last() == '"' {
                written.len() - 1
            } else {
                written.len() as int
            },
        )
    } else {
        written
    }
}

/// The word that the lowering reads: `\\` and `\"` are one character, and any other
/// backslash is dropped.
pub open spec fn read_word(s: Text) -> Text
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '*' {
        seq!['*'] + read_word(s.skip(1))
    } else if s[0] == '\\' {
        if s.len() > 1 && (s[1] == '\\' || s[1] == '"') {
            seq![s[1]] + read_word(s.skip(2))
        } else {
            read_word(s.skip(1))
        }
    } else {
        seq![s[0]] + read_word(s.skip(1))
    }
}

/// What a written value says, as the lowering reads it.
pub open spec fn code_said(written: Text) -> Text {
    read_word(inside(written))
}

/// A character in a pattern of the module: a `\` has one before it.
pub open spec fn one_backslashed(c: char) -> Text {
    if c == '\\' {
        seq!['\\', '\\']
    } else {
        seq![c]
    }
}

/// A text as a pattern of the module whose `*` stay wildcards.
pub open spec fn backslashed(t: Text) -> Text
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        one_backslashed(t[0]) + backslashed(t.skip(1))
    }
}

/// What a written value is taken for, where `t` is what it says and `q` whether it is in
/// quotes.
pub open spec fn reads_as(of: Value, t: Text, q: bool) -> bool {
    let number = number_of(opentide_spec::std_specs::trimmed(t));
    match of {
        Value::Number(n) => !t.contains('*') && !q && number is Some && forall|w: World, at: Scope|
            #[trigger] worth(w, n, at, number->0),
        Value::Text(x) => x@ == t && !t.contains('*') && (q || number is None)
            && !terms::is_network(t),
        Value::Glob(g, p) => t.contains('*') && p@ == t && g@ == backslashed(t),
        Value::Network(x) => x@ == t && !t.contains('*') && (q || number is None) && t.contains('/'),
    }
}

// ---- What the module's tests ask of one value
/// Whether a value of a field holds no other and is there: what a text is asked of.
pub open spec fn scalar(x: Held) -> bool {
    !(x is Missing) && !(x is List) && !(x is Map)
}

/// Whether each value of a field is a scalar, and there is one if the field is there.
pub open spec fn scalars(u: Held) -> bool {
    &&& there(u) ==> listed(one(u)).len() > 0
    &&& forall|i: int|
        0 <= i < listed(one(u)).len() ==> {
            let x = #[trigger] listed(one(u))[i];
            !(x is List) && !(x is Map) && (x is Missing ==> u is Missing)
        }
}

/// Whether a value is this text, without the case of A to Z.
pub open spec fn text_same(x: Held, t: Text) -> bool {
    as_text(x) matches Some(s) && fold(Case::Ascii, s) == fold(Case::Ascii, t)
}

/// Whether a value is this number: as numbers where it reads as one, and else as the
/// text that the module writes the number as.
pub open spec fn number_same(x: Held, v: Held) -> bool {
    if number(x) is Some {
        key(number(x)->0) == key(v)
    } else {
        as_text(x) matches Some(s) && as_text(v) matches Some(m) && fold(Case::Ascii, s) == fold(
            Case::Ascii,
            m,
        )
    }
}

/// Whether a value fits this text with `*`, without the case of A to Z.
pub open spec fn glob_same(x: Held, t: Text) -> bool {
    as_text(x) matches Some(s) && matched(
        fold(Case::Ascii, s),
        glob::shape(terms::starred(t), Case::Ascii),
    )
}

/// Whether one value of a field is what the module's test of a written value takes.
pub open spec fn code_one(x: Held, of: Value, t: Text) -> bool {
    match of {
        Value::Number(_) => number_same(x, number_of(opentide_spec::std_specs::trimmed(t))->0),
        Value::Text(_) => text_same(x, t),
        Value::Glob(_, _) => glob_same(x, t),
        Value::Network(_) => in_network(x, Held::Str(t)) is True || text_same(x, t),
    }
}

/// When [`equal`] holds of the value `u` that is tested.
pub open spec fn code_equals(u: Held, of: Value, t: Text) -> bool {
    if of is Glob && t == seq!['*'] {
        there(u)
    } else {
        exists|i: int| 0 <= i < listed(one(u)).len() && code_one(#[trigger] listed(one(u))[i], of, t)
    }
}

/// Whether an operator is one of the four orders.
pub open spec fn is_order(op: Op) -> bool {
    op is Lt || op is Le || op is Gt || op is Ge
}

/// Whether two texts or numbers stand as an operator of order asks.
pub open spec fn stands_as(op: Op, of: Order) -> bool {
    match op {
        Op::Lt => of is Before,
        Op::Le => !(of is After),
        Op::Gt => of is After,
        _ => !(of is Before),
    }
}

/// Whether one value of a field stands so to a written value: a number where both are
/// one, and else a text.
pub open spec fn one_orders(x: Held, of: Value, t: Text, op: Op) -> bool {
    match of {
        Value::Number(_) => {
            let v = number_of(opentide_spec::std_specs::trimmed(t))->0;
            if number(x) is Some {
                stands_as(op, keys(key(number(x)->0), key(v)))
            } else {
                as_text(x) matches Some(s) && as_text(v) matches Some(m) && stands_as(
                    op,
                    texts(fold(Case::Ascii, s), fold(Case::Ascii, m)),
                )
            }
        },
        _ => as_text(x) matches Some(s) && stands_as(
            op,
            texts(fold(Case::Ascii, s), fold(Case::Ascii, t)),
        ),
    }
}

/// When [`in_order`] holds of the value `u` that is tested: it is one, and stands so.
/// Several never do.
pub open spec fn code_orders(u: Held, of: Value, t: Text, op: Op) -> bool {
    listed(one(u)).len() == 1 && one_orders(listed(one(u))[0], of, t, op)
}

/// Whether [`equal`] writes its test so that a `NOT` can be written in it.
pub open spec fn negatable(of: Value) -> bool {
    match of {
        Value::Network(_) => false,
        Value::Glob(g, _) => g@ != "*"@,
        _ => true,
    }
}

/// Whether the module writes a number as a number. A double is taken to.
pub open spec fn written_back(of: Value, t: Text) -> bool {
    of is Number ==> (as_text(number_of(opentide_spec::std_specs::trimmed(t))->0) matches Some(m)
        && is_number(m))
}

/// Whether a draft of a predicate is true exactly when `holds`.
pub open spec fn says_when(w: World, j: formal::Json, at: Scope, holds: bool) -> bool {
    forall|p: means::Predicate| #[trigger] says(j, p) ==> tells(w, p, at, holds)
}

/// What a test of a text with `*` says, and what its `NOT` does.
pub open spec fn beside_text(w: World, j: formal::Json, at: Scope, u: Held, g: Text) -> bool {
    &&& says_when(
        w,
        j,
        at,
        exists|i: int| 0 <= i < listed(one(u)).len() && glob_same(#[trigger] listed(one(u))[i], g),
    )
    &&& scalars(u) ==> forall|not: formal::Json| #[trigger]
        put_in(j, "negated"@, formal::Json::Bool(true), not) ==> says_when(
            w,
            not,
            at,
            there(u) && !exists|i: int|
                0 <= i < listed(one(u)).len() && glob_same(#[trigger] listed(one(u))[i], g),
        )
}

// ---- A draft of a test with what was put in it
/// Whether a draft is a test with a conversion and a negation, and nothing else put in.
pub open spec fn tested_as(j: formal::Json, base: formal::Json, to: Option<As>, negated: bool) -> bool {
    &&& j is Object
    &&& forall|k: Seq<char>| !put_later(k) ==> #[trigger] get(j, k) == get(base, k)
    &&& get(j, "match"@) is None
    &&& get(j, "both_missing"@) is None
    &&& get(j, "elements"@) is None
    &&& get(j, "as"@) == match to {
        Some(to) => Some(to.formal()),
        None => None,
    }
    &&& get(j, "negated"@) == if negated {
        Some(formal::Json::Bool(true))
    } else {
        None
    }
}

/// What [`is`] makes is such a test.
proof fn lemma_asked(j: formal::Json, of: formal::Json, op: Op, value: formal::Json)
    requires
        asks(j, of, op, value),
    ensures
        tested_as(j, base_test(of, op, value), if on_text(op) {
            Some(As::Str)
        } else {
            None
        }, false),
{
    letters!["match" "as" "elements" "negated" "both_missing"];
    let base = base_test(of, op, value);
    lemma_plain_options(base, of, op, super::expression::one_value(value), Truth::False.formal());
}

/// A conversion put in it takes the place of the one before.
proof fn lemma_converts(
    j: formal::Json,
    base: formal::Json,
    before: Option<As>,
    to: As,
    r: formal::Json,
)
    requires
        tested_as(j, base, before, false),
        put_in(j, "as"@, to.formal(), r),
    ensures
        tested_as(r, base, Some(to), false),
{
    letters!["match" "as" "elements" "negated" "both_missing"];
}

/// The same of a negation.
proof fn lemma_negates(j: formal::Json, base: formal::Json, to: Option<As>, r: formal::Json)
    requires
        tested_as(j, base, to, false),
        put_in(j, "negated"@, formal::Json::Bool(true), r),
    ensures
        tested_as(r, base, to, true),
{
    letters!["match" "as" "elements" "negated" "both_missing"];
}

/// Such a test holds when one value of the tested meets the given one, and negated
/// when none does, each decidedly.
proof fn lemma_one_test(
    w: World,
    at: Scope,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    means_op: means::Op,
    case: Case,
    to: Option<As>,
    negated: bool,
    u: Held,
    b: Held,
)
    requires
        tested_as(j, base_test(of.formal(), op, given.formal()), to, negated),
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means_op,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(case),
        worth(w, of, at, u),
        worth(w, given, at, b),
        !(b is List),
        !(b is Missing),
    ensures
        says_when(
            w,
            j,
            at,
            if negated {
                listed(one(u)).len() > 0 && forall|i: int|
                    0 <= i < listed(one(u)).len() ==> compare(
                        w.env,
                        w.module.tokenizers,
                        asking(means_op, case, to),
                        #[trigger] listed(one(u))[i],
                        b,
                    ) is False
            } else {
                exists|i: int|
                    0 <= i < listed(one(u)).len() && compare(
                        w.env,
                        w.module.tokenizers,
                        asking(means_op, case, to),
                        #[trigger] listed(one(u))[i],
                        b,
                    ) is True
            },
        ),
{
    let base = base_test(of.formal(), op, given.formal());
    let values = super::expression::one_value(given.formal());
    let how = plainly(to, negated);
    let holds = one_holds(w.env, w.module.tokenizers, means_op, case, to, negated, u, b);
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, holds) by {
        lemma_test(base, j, of.formal(), op, values, Truth::False.formal(), p);
        Truth::False.lemma_reads();
        if let Some(to) = to {
            to.lemma_reads();
        }
        let t = p->Test_0;
        assert(values->List_0[0] == given.formal());
        assert(t.values.len() == 1 && says_term(given.formal(), t.values[0]));
        assert(made_so(p, of, op, seq![given], how));
        lemma_made_so_tells(w, p, of, op, seq![given], how, at, u, seq![b]);
        lemma_passes_one(w.env, w.module.tokenizers, means_op, case, to, negated, u, b);
    }
}

/// How a test is put together that has a conversion and may be negated.
pub open spec fn plainly(to: Option<As>, negated: bool) -> How {
    How { all: false, every: None, converted: to, negated, missing: Truth::False }
}

/// When such a test holds of one given value.
pub open spec fn one_holds(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    to: Option<As>,
    negated: bool,
    u: Held,
    b: Held,
) -> bool {
    let all = listed(one(u));
    let asked = asking(op, case, to);
    if negated {
        all.len() > 0 && forall|i: int|
            0 <= i < all.len() ==> compare(e, own, asked, #[trigger] all[i], b) is False
    } else {
        exists|i: int| 0 <= i < all.len() && compare(e, own, asked, #[trigger] all[i], b) is True
    }
}

/// What [`passes`] is of one given value.
proof fn lemma_passes_one(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    to: Option<As>,
    negated: bool,
    u: Held,
    b: Held,
)
    requires
        !(b is List),
        !(b is Missing),
    ensures
        passes(e, own, op, case, plainly(to, negated), u, seq![b]) == one_holds(
            e,
            own,
            op,
            case,
            to,
            negated,
            u,
            b,
        ),
{
    let how = plainly(to, negated);
    let all = listed(one(u));
    lemma_compared(seq![b]);
    let given = crate::tested::against(seq![b]);
    assert(given =~= seq![b]);
    assert(seq![b][0] == b);
    let decidedly = !negated;
    assert(passes(e, own, op, case, how, u, seq![b]) == comes_to(
        e,
        own,
        op,
        case,
        how,
        u,
        seq![b],
        decidedly,
    ));
    let asked = asking(op, case, to);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] beside(
        e,
        own,
        op,
        case,
        to,
        all[i],
        seq![b],
        decidedly,
        negated,
    ) == (compare(e, own, asked, all[i], b) == if negated {
        Said::False
    } else {
        Said::True
    }) by {
        let x = all[i];
        assert(decided(e, own, op, case, to, x, seq![b][0], decidedly) == (compare(
            e,
            own,
            asked,
            x,
            b,
        ) == if negated {
            Said::False
        } else {
            Said::True
        }));
    }
}

/// Both of them at once: the test, and it with a `NOT` written in.
proof fn lemma_both(
    w: World,
    at: Scope,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    means_op: means::Op,
    case: Case,
    to: Option<As>,
    u: Held,
    b: Held,
)
    requires
        tested_as(j, base_test(of.formal(), op, given.formal()), to, false),
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means_op,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(case),
        worth(w, of, at, u),
        worth(w, given, at, b),
        !(b is List),
        !(b is Missing),
    ensures
        says_when(
            w,
            j,
            at,
            exists|i: int|
                0 <= i < listed(one(u)).len() && compare(
                    w.env,
                    w.module.tokenizers,
                    asking(means_op, case, to),
                    #[trigger] listed(one(u))[i],
                    b,
                ) is True,
        ),
        forall|not: formal::Json| #[trigger]
            put_in(j, "negated"@, formal::Json::Bool(true), not) ==> says_when(
                w,
                not,
                at,
                listed(one(u)).len() > 0 && forall|i: int|
                    0 <= i < listed(one(u)).len() ==> compare(
                        w.env,
                        w.module.tokenizers,
                        asking(means_op, case, to),
                        #[trigger] listed(one(u))[i],
                        b,
                    ) is False,
            ),
{
    let base = base_test(of.formal(), op, given.formal());
    lemma_one_test(w, at, j, of, given, op, means_op, case, to, false, u, b);
    assert forall|not: formal::Json| #[trigger]
        put_in(j, "negated"@, formal::Json::Bool(true), not) implies says_when(
        w,
        not,
        at,
        listed(one(u)).len() > 0 && forall|i: int|
            0 <= i < listed(one(u)).len() ==> compare(
                w.env,
                w.module.tokenizers,
                asking(means_op, case, to),
                #[trigger] listed(one(u))[i],
                b,
            ) is False,
    ) by {
        lemma_negates(j, base, to, not);
        lemma_one_test(w, at, not, of, given, op, means_op, case, to, true, u, b);
    }
}

/// What an order compares with: the number that the text is, or the text.
pub open spec fn ordered_to(of: Value, t: Text) -> Held {
    match of {
        Value::Number(_) => number_of(opentide_spec::std_specs::trimmed(t))->0,
        _ => Held::Str(t),
    }
}

/// [`in_order`] without its `NOT`, of one value of a field.
proof fn lemma_order_at(
    w: World,
    at: Scope,
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    last: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    to: As,
    value: Value,
    u: Held,
    t: Text,
    q: bool,
)
    requires
        is_order(op),
        first == base_test(of.formal(), op, given.formal()),
        put_in(first, "as"@, to.formal(), second),
        put_in(second, "case"@, Case::Ascii.formal(), third),
        put_in(third, "elements"@, Elements::Single.formal(), last),
        to == if value is Number {
            As::Auto
        } else {
            As::Str
        },
        reads_as(value, t, q),
        worth(w, of, at, u),
        worth(w, given, at, ordered_to(value, t)),
    ensures
        says_when(w, last, at, code_orders(u, value, t, op)),
{
    let b = ordered_to(value, t);
    if value is Number {
        lemma_number_value(opentide_spec::std_specs::trimmed(t));
    }
    lemma_order_test(w, at, first, second, third, last, of, given, op, to, u, b);
    lemma_order_means(w.env, w.module.tokenizers, op, to, value, u, t);
}

/// The test of an order is what [`code_orders`] says.
proof fn lemma_order_means(
    e: Env,
    own: Map<Text, Text>,
    op: Op,
    to: As,
    value: Value,
    u: Held,
    t: Text,
)
    requires
        is_order(op),
        to == if value is Number {
            As::Auto
        } else {
            As::Str
        },
        value is Number ==> ordered_to(value, t) is Int || ordered_to(value, t) is Real,
    ensures
        code_orders(u, value, t, op) == (!(one(u) is List) && compare(
            e,
            own,
            asking(order_means(op), Case::Ascii, Some(to)),
            one(u),
            ordered_to(value, t),
        ) is True),
{
    let all = listed(one(u));
    if !(one(u) is List) {
        lemma_compare_order(e, own, op, to, one(u), ordered_to(value, t));
        assert(all =~= seq![one(u)]);
        assert(all[0] == one(u));
    } else {
        assert(all.len() != 1) by {
            opentide_semantics::value::lemma_one_is_settled(u);
            lemma_list_stays(u);
        }
    }
}

/// A predicate, or that there is no value.
proof fn lemma_or_missing(
    w: World,
    at: Scope,
    j: formal::Json,
    test: formal::Json,
    has: formal::Json,
    of: Term,
    u: Held,
    holds: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(test, ps[0])
                && (ps[1] matches means::Predicate::Not(x) && says(has, *x))),
        forall|p: means::Predicate| #[trigger]
            says(has, p) ==> (p matches means::Predicate::Present(x, c) && c == means::Choice::Set(
                false,
            ) && says_term(of.formal(), x)),
        says_when(w, test, at, holds),
        worth(w, of, at, u),
    ensures
        says_when(w, j, at, holds || !there(u)),
{
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(
        w,
        p,
        at,
        holds || !there(u),
    ) by {
        let ps = p->Any_0;
        let inner = *ps[1]->Not_0;
        assert(says(has, inner));
        let x = inner->Present_0;
        lemma_not_present_tells(w, x, at, u);
        let hold = seq![holds, !there(u)];
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            if i == 0 {
                assert(tells(w, ps[0], at, holds));
            } else {
                assert(tells(w, ps[1], at, !there(u)));
            }
        }
        lemma_any_tells(w, ps, at, hold);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (holds || !there(u))) by {
            assert(hold[0] == holds && hold[1] == !there(u));
        }
    }
}

/// A test of one value holds as the definition says it does.
proof fn lemma_pred_is_test(w: World, t: means::Test, at: Scope, u: Held, b: Held)
    requires
        gives(w, t.test, at, u),
        t.values.len() == 1,
        gives(w, t.values[0], at, b),
    ensures
        tells(
            w,
            means::Predicate::Test(t),
            at,
            test(w.env, w.module.tokenizers, t, u, seq![b]) is True,
        ),
{
    reveal(crate::told::tells);
    reveal(crate::told::gives);
    let p = means::Predicate::Test(t);
    let holds = test(w.env, w.module.tokenizers, t, u, seq![b]) is True;
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(s)
        && (s is True <==> holds)) by {
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(1, f);
        assert(alike(here.part(1).part(0), at));
        assert(f(0) matches Ok(v) && v == b);
        assert forall|i: int| 0 <= i < 1 implies (#[trigger] f(i)) is Ok by {}
        if let Ok(all) = each(1, f) {
            assert(f(0) == Ok::<Held, Stop>(all[0]));
            assert(all =~= seq![b]);
        }
    }
}

/// An order with its options holds when the tested is one value that stands so.
proof fn lemma_order_test(
    w: World,
    at: Scope,
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    last: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    to: As,
    u: Held,
    b: Held,
)
    requires
        is_order(op),
        first == base_test(of.formal(), op, given.formal()),
        put_in(first, "as"@, to.formal(), second),
        put_in(second, "case"@, Case::Ascii.formal(), third),
        put_in(third, "elements"@, Elements::Single.formal(), last),
        worth(w, of, at, u),
        worth(w, given, at, b),
        !(b is List),
        !(b is Missing),
    ensures
        says_when(
            w,
            last,
            at,
            !(one(u) is List) && compare(
                w.env,
                w.module.tokenizers,
                asking(order_means(op), Case::Ascii, Some(to)),
                one(u),
                b,
            ) is True,
        ),
{
    letters!["match" "as" "elements" "negated" "both_missing" "case"];
    let base = base_test(of.formal(), op, given.formal());
    let values = super::expression::one_value(given.formal());
    let asked = asking(order_means(op), Case::Ascii, Some(to));
    let holds = !(one(u) is List) && compare(w.env, w.module.tokenizers, asked, one(u), b) is True;
    lemma_plain_options(base, of.formal(), op, values, Truth::False.formal());
    assert forall|p: means::Predicate| #[trigger] says(last, p) implies tells(w, p, at, holds) by {
        assert forall|k: Seq<char>| !put_later(k) && k != "case"@ implies #[trigger] get(
            last,
            k,
        ) == get(base, k) by {
            assert(k != "as"@ && k != "elements"@);
        }
        assert(get(last, "case"@) == Some(Case::Ascii.formal()));
        lemma_test_cased(base, last, of.formal(), op, values, Truth::False.formal(), Case::Ascii.formal(), p);
        Truth::False.lemma_reads();
        Case::Ascii.lemma_reads();
        Elements::Single.lemma_reads();
        to.lemma_reads();
        let t = p->Test_0;
        assert(get(last, "match"@) is None);
        assert(get(last, "negated"@) is None);
        assert(get(last, "both_missing"@) is None);
        assert(get(last, "as"@) == Some(to.formal()));
        assert(get(last, "elements"@) == Some(Elements::Single.formal()));
        assert(values->List_0[0] == given.formal());
        assert(t.values.len() == 1 && says_term(given.formal(), t.values[0]));
        assert(t.op == order_means(op));
        assert(gives(w, t.test, at, u));
        assert(gives(w, t.values[0], at, b));
        lemma_pred_is_test(w, t, at, u, b);
        lemma_single(w.env, w.module.tokenizers, t, asked, u, b);
    }
}

/// What the definition calls an operator of order.
pub open spec fn order_means(op: Op) -> means::Op {
    match op {
        Op::Lt => means::Op::Lt,
        Op::Le => means::Op::Le,
        Op::Gt => means::Op::Gt,
        _ => means::Op::Ge,
    }
}

/// A test of a list of several under `single` is undecided.
proof fn lemma_single(e: Env, own: Map<Text, Text>, p: means::Test, asked: means::Test, u: Held, b: Held)
    requires
        p.op == asked.op,
        p.case == asked.case,
        p.convert == asked.convert,
        p.elements == means::Choice::Set(Elements::Single),
        p.matches == means::Choice::Set(crate::words::Quantor::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Truth::False),
        !(b is List),
        !(b is Missing),
    ensures
        (test(e, own, p, u, seq![b]) is True) == (!(one(u) is List) && compare(
            e,
            own,
            asked,
            one(u),
            b,
        ) is True),
{
    reveal(test);
    let values = seq![b];
    let against = compared_with(values, Elements::Single);
    opentide_semantics::value::lemma_one_is_settled(b);
    assert(one(b) == b);
    assert(against =~= values);
    let tested = one(u);
    let matching = |t: Held|
        {
            let each = against.map_values(|v: Held| compare(e, own, p, t, v));
            any(each)
        };
    assert forall|t: Held| #[trigger] matching(t) == compare(e, own, asked, t, b) by {
        let each = against.map_values(|v: Held| compare(e, own, p, t, v));
        assert(each =~= seq![compare(e, own, p, t, b)]);
        assert(compare(e, own, p, t, b) == compare(e, own, asked, t, b));
        assert(each.contains(each[0]));
    }
    assert(!(against[0] is Missing));
    let inner = |t: Held|
        {
            let each = against.map_values(|v: Held| compare(e, own, p, t, v));
            if opentide_semantics::env::taken(e, p.matches) is Any {
                any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert(inner =~= matching);
    if tested is List {
        assert(matching(Held::Missing) == compare(e, own, asked, Held::Missing, b));
        assert(compare(e, own, asked, Held::Missing, b) is Unknown);
    }
}

/// What an order says of one value.
proof fn lemma_compare_order(e: Env, own: Map<Text, Text>, op: Op, to: As, x: Held, v: Held)
    requires
        is_order(op),
        to == As::Str && v is Str || to == As::Auto && (v is Int || v is Real),
    ensures
        ({
            let p = asking(order_means(op), Case::Ascii, Some(to));
            (compare(e, own, p, x, v) is True) == if to == As::Auto && number(x) is Some {
                stands_as(op, keys(key(number(x)->0), key(v)))
            } else {
                as_text(x) matches Some(s) && as_text(v) matches Some(m) && stands_as(
                    op,
                    texts(fold(Case::Ascii, s), fold(Case::Ascii, m)),
                )
            }
        }),
{
    lemma_one_text(x);
    opentide_semantics::value::lemma_one_is_settled(x);
    assert(number(one(x)) == number(x));
    assert(one(v) == v);
    assert(to == As::Auto ==> number(v) == Some(v));
    assert(as_text(v) is Some);
    if number(x) is Some {
        let n = number(x)->0;
        assert(n is Int || n is Real);
        assert(one(n) == n);
    }
}

/// An equality that any letter case has is read so.
proof fn lemma_same_op(op: Op)
    requires
        op matches Op::Eq(Some(c)) && c.formal() == Case::Ascii.formal(),
    ensures
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means::Op::Eq,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(Case::Ascii),
{
    Case::Ascii.lemma_reads();
}

/// The same of a pattern whose wildcard is `*`.
proof fn lemma_like_op(op: Op)
    requires
        op matches Op::Glob(c, w) && c.formal() == Case::Ascii.formal() && w == Wildcards::Star,
    ensures
        forall|o: means::Op| #[trigger]
            crate::made::op_says(op, o) ==> o == means::Op::Glob(
                means::Choice::Set(Wildcards::Star),
            ),
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(Case::Ascii),
{
    Case::Ascii.lemma_reads();
    Wildcards::Star.lemma_reads();
}

// ---- What one comparison says
/// A text beside a text.
proof fn lemma_compare_text(e: Env, own: Map<Text, Text>, x: Held, t: Text)
    ensures
        ({
            let p = asking(means::Op::Eq, Case::Ascii, Some(As::Str));
            &&& (compare(e, own, p, x, Held::Str(t)) is True) == text_same(x, t)
            &&& scalar(x) ==> (compare(e, own, p, x, Held::Str(t)) is False) == !text_same(x, t)
        }),
{
    lemma_one_text(x);
}

/// A value beside a number, both as numbers where both read as one.
proof fn lemma_compare_number(e: Env, own: Map<Text, Text>, x: Held, v: Held)
    requires
        v is Int || v is Real,
    ensures
        ({
            let p = asking(means::Op::Eq, Case::Ascii, Some(As::Auto));
            &&& (compare(e, own, p, x, v) is True) == number_same(x, v)
            &&& scalar(x) && (number(x) is Some || as_text(v) is Some) ==> (compare(
                e,
                own,
                p,
                x,
                v,
            ) is False) == !number_same(x, v)
        }),
{
    lemma_one_text(x);
    assert(number(one(x)) == number(x)) by {
        opentide_semantics::value::lemma_one_is_settled(x);
    }
    assert(one(v) == v);
    assert(number(v) == Some(v));
    assert(as_text(v) is Some);
    if number(x) is Some {
        let n = number(x)->0;
        assert(n is Int || n is Real);
        assert(one(n) == n);
    }
}

/// A text beside a pattern of `*`.
proof fn lemma_compare_glob(e: Env, own: Map<Text, Text>, x: Held, g: Text)
    ensures
        ({
            let p = asking(
                means::Op::Glob(means::Choice::Set(Wildcards::Star)),
                Case::Ascii,
                Some(As::Str),
            );
            let b = Held::Str(backslashed(g));
            &&& (compare(e, own, p, x, b) is True) == glob_same(x, g)
            &&& scalar(x) ==> (compare(e, own, p, x, b) is False) == !glob_same(x, g)
        }),
{
    reveal(opentide_semantics::test::on_texts);
    lemma_one_text(x);
    lemma_pieces(g);
}

/// A text of a value is that of the one it holds.
proof fn lemma_one_text(x: Held)
    ensures
        as_text(one(x)) == as_text(x),
        as_text(x) is Some ==> !(one(x) is Missing) && one(x) != Held::List(Seq::empty()),
        scalar(x) ==> one(x) == x && as_text(x) is Some,
{
    opentide_semantics::value::lemma_one_is_settled(x);
}

/// What the module reads of its pattern is the text's parts.
proof fn lemma_pieces(t: Text)
    ensures
        pieces(backslashed(t), Wildcards::Star, Case::Ascii) =~= glob::shape(
            terms::starred(t),
            Case::Ascii,
        ),
    decreases t.len(),
{
    let parts = terms::starred(t);
    if t.len() > 0 {
        lemma_pieces(t.skip(1));
        assert(parts.skip(1) =~= terms::starred(t.skip(1)));
        let all = backslashed(t);
        let rest = backslashed(t.skip(1));
        let c = t[0];
        if c == '\\' {
            assert(all.skip(2) =~= rest);
            assert(all[0] == '\\' && all[1] == '\\');
        } else {
            assert(all.skip(1) =~= rest);
            assert(all[0] == c);
        }
        if c != '*' {
            let letter = seq![c];
            assert(parts[0] == Part::Is(letter));
            assert(letter.skip(1) =~= Seq::<char>::empty());
            assert(glob::letters(letter.skip(1), Case::Ascii) =~= Seq::empty());
        }
    }
}

/// A number that a text is: whole or of a double.
proof fn lemma_number_value(t: Text)
    requires
        number_of(t) is Some,
    ensures
        number_of(t)->0 is Int || number_of(t)->0 is Real,
        is_number(t),
        number_of(t) == read_number(t),
{
}

/// Some value of the tested meets the given one when one of them is taken.
proof fn lemma_exists_one(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    b: Held,
    u: Held,
    taken: spec_fn(Held) -> bool,
)
    requires
        forall|x: Held| ((#[trigger] compare(e, own, p, x, b)) is True) == taken(x),
    ensures
        (exists|i: int|
            0 <= i < listed(one(u)).len() && compare(e, own, p, #[trigger] listed(one(u))[i], b) is True)
            == (exists|i: int|
            0 <= i < listed(one(u)).len() && taken(#[trigger] listed(one(u))[i])),
{
    let all = listed(one(u));
    if exists|i: int| 0 <= i < all.len() && compare(e, own, p, #[trigger] all[i], b) is True {
        let i = choose|i: int| 0 <= i < all.len() && compare(e, own, p, #[trigger] all[i], b) is True;
        assert(taken(all[i]));
    }
    if exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]) {
        let i = choose|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
        assert(compare(e, own, p, all[i], b) is True);
    }
}

/// Every value of the tested is decidedly another exactly when there is one and none is
/// taken. A field that is not there is neither.
proof fn lemma_all_not(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    b: Held,
    u: Held,
    taken: spec_fn(Held) -> bool,
)
    requires
        scalars(u),
        forall|x: Held| ((#[trigger] compare(e, own, p, x, b)) is True) == taken(x),
        forall|x: Held|
            scalar(x) ==> ((#[trigger] compare(e, own, p, x, b)) is False) == !taken(x),
        compare(e, own, p, Held::Missing, b) is Unknown,
    ensures
        (listed(one(u)).len() > 0 && forall|i: int|
            0 <= i < listed(one(u)).len() ==> compare(
                e,
                own,
                p,
                #[trigger] listed(one(u))[i],
                b,
            ) is False) == (there(u) && !exists|i: int|
            0 <= i < listed(one(u)).len() && taken(#[trigger] listed(one(u))[i])),
{
    let all = listed(one(u));
    let none = all.len() > 0 && forall|i: int|
        0 <= i < all.len() ==> compare(e, own, p, #[trigger] all[i], b) is False;
    let some = exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
    if u is Missing {
        assert(all =~= seq![Held::Missing]);
        assert(!(compare(e, own, p, all[0], b) is False));
    } else if u == Held::List(Seq::empty()) {
        assert(all.len() == 0);
    } else {
        assert forall|i: int| 0 <= i < all.len() implies scalar(#[trigger] all[i]) by {}
        if none && some {
            let i = choose|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
            assert(compare(e, own, p, all[i], b) is False);
        }
        if !some {
            assert forall|i: int| 0 <= i < all.len() implies compare(
                e,
                own,
                p,
                #[trigger] all[i],
                b,
            ) is False by {
                assert(scalar(all[i]));
                assert(!taken(all[i]));
            }
        }
    }
}

/// What a test of an equality says, and what its `NOT` does.
pub open spec fn equals_said(
    w: World,
    j: formal::Json,
    at: Scope,
    u: Held,
    of: Value,
    t: Text,
) -> bool {
    &&& says_when(w, j, at, code_equals(u, of, t))
    &&& scalars(u) && written_back(of, t) ==> forall|not: formal::Json| #[trigger]
        put_in(j, "negated"@, formal::Json::Bool(true), not) ==> says_when(
            w,
            not,
            at,
            there(u) && !code_equals(u, of, t),
        )
}

/// [`glob`] of one value of a field.
proof fn lemma_glob_at(
    w: World,
    at: Scope,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    u: Held,
    g: Text,
)
    requires
        asks(j, of.formal(), op, given.formal()),
        op matches Op::Glob(c, wild) && c.formal() == Case::Ascii.formal() && wild == Wildcards::Star,
        worth(w, of, at, u),
        worth(w, given, at, Held::Str(backslashed(g))),
    ensures
        beside_text(w, j, at, u, g),
{
    let b = Held::Str(backslashed(g));
    let like = means::Op::Glob(means::Choice::Set(Wildcards::Star));
    let p = asking(like, Case::Ascii, Some(As::Str));
    let (e, own) = (w.env, w.module.tokenizers);
    let taken = |x: Held| glob_same(x, g);
    lemma_asked(j, of.formal(), op, given.formal());
    lemma_like_op(op);
    lemma_both(w, at, j, of, given, op, like, Case::Ascii, Some(As::Str), u, b);
    assert forall|x: Held| ((#[trigger] compare(e, own, p, x, b)) is True) == taken(x) by {
        lemma_compare_glob(e, own, x, g);
    }
    assert forall|x: Held| scalar(x) implies ((#[trigger] compare(e, own, p, x, b)) is False)
        == !taken(x) by {
        lemma_compare_glob(e, own, x, g);
    }
    lemma_exists_one(e, own, p, b, u, taken);
    let all = listed(one(u));
    let some = exists|i: int| 0 <= i < all.len() && glob_same(#[trigger] all[i], g);
    assert((exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i])) == some) by {
        if some {
            let i = choose|i: int| 0 <= i < all.len() && glob_same(#[trigger] all[i], g);
            assert(taken(all[i]));
        }
        if exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]) {
            let i = choose|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
            assert(glob_same(all[i], g));
        }
    }
    if scalars(u) {
        lemma_compare_glob(e, own, Held::Missing, g);
        assert(compare(e, own, p, Held::Missing, b) is Unknown) by {
            reveal(opentide_semantics::test::on_texts);
        }
        lemma_all_not(e, own, p, b, u, taken);
    }
}

/// The values that [`code_equals`] takes one of, as a function.
proof fn lemma_ones_taken(u: Held, of: Value, t: Text, taken: spec_fn(Held) -> bool)
    requires
        !(of is Glob && t == seq!['*']),
        forall|x: Held| #[trigger] taken(x) == code_one(x, of, t),
    ensures
        code_equals(u, of, t) == exists|i: int|
            0 <= i < listed(one(u)).len() && taken(#[trigger] listed(one(u))[i]),
{
    let all = listed(one(u));
    if exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]) {
        let i = choose|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
        assert(code_one(all[i], of, t));
    }
    if code_equals(u, of, t) {
        let i = choose|i: int| 0 <= i < all.len() && code_one(#[trigger] all[i], of, t);
        assert(taken(all[i]));
    }
}

/// [`equal`] with a number, of one value of a field.
proof fn lemma_number_at(
    w: World,
    at: Scope,
    asked: formal::Json,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    value: Value,
    u: Held,
    t: Text,
    q: bool,
)
    requires
        asks(asked, of.formal(), op, given.formal()),
        put_in(asked, "as"@, As::Auto.formal(), j),
        op matches Op::Eq(Some(c)) && c.formal() == Case::Ascii.formal(),
        value is Number,
        reads_as(value, t, q),
        worth(w, of, at, u),
        worth(w, given, at, number_of(opentide_spec::std_specs::trimmed(t))->0),
    ensures
        equals_said(w, j, at, u, value, t),
{
    let v = number_of(opentide_spec::std_specs::trimmed(t))->0;
    let p = asking(means::Op::Eq, Case::Ascii, Some(As::Auto));
    let (e, own) = (w.env, w.module.tokenizers);
    let taken = |x: Held| code_one(x, value, t);
    lemma_number_value(opentide_spec::std_specs::trimmed(t));
    lemma_asked(asked, of.formal(), op, given.formal());
    lemma_converts(asked, base_test(of.formal(), op, given.formal()), None, As::Auto, j);
    lemma_same_op(op);
    lemma_both(w, at, j, of, given, op, means::Op::Eq, Case::Ascii, Some(As::Auto), u, v);
    assert forall|x: Held| ((#[trigger] compare(e, own, p, x, v)) is True) == taken(x) by {
        lemma_compare_number(e, own, x, v);
    }
    lemma_exists_one(e, own, p, v, u, taken);
    lemma_ones_taken(u, value, t, taken);
    if scalars(u) && written_back(value, t) {
        assert forall|x: Held| scalar(x) implies ((#[trigger] compare(e, own, p, x, v)) is False)
            == !taken(x) by {
            lemma_compare_number(e, own, x, v);
        }
        assert(compare(e, own, p, Held::Missing, v) is Unknown);
        lemma_all_not(e, own, p, v, u, taken);
    }
}

/// [`equal`] with a text, of one value of a field.
proof fn lemma_text_at(
    w: World,
    at: Scope,
    asked: formal::Json,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    value: Value,
    u: Held,
    t: Text,
    q: bool,
)
    requires
        asks(asked, of.formal(), op, given.formal()),
        put_in(asked, "as"@, As::Str.formal(), j),
        op matches Op::Eq(Some(c)) && c.formal() == Case::Ascii.formal(),
        value is Text,
        reads_as(value, t, q),
        worth(w, of, at, u),
        worth(w, given, at, Held::Str(t)),
    ensures
        equals_said(w, j, at, u, value, t),
{
    let v = Held::Str(t);
    let p = asking(means::Op::Eq, Case::Ascii, Some(As::Str));
    let (e, own) = (w.env, w.module.tokenizers);
    let taken = |x: Held| code_one(x, value, t);
    lemma_asked(asked, of.formal(), op, given.formal());
    lemma_converts(asked, base_test(of.formal(), op, given.formal()), None, As::Str, j);
    lemma_same_op(op);
    lemma_both(w, at, j, of, given, op, means::Op::Eq, Case::Ascii, Some(As::Str), u, v);
    assert forall|x: Held| ((#[trigger] compare(e, own, p, x, v)) is True) == taken(x) by {
        lemma_compare_text(e, own, x, t);
    }
    lemma_exists_one(e, own, p, v, u, taken);
    lemma_ones_taken(u, value, t, taken);
    if scalars(u) {
        assert forall|x: Held| scalar(x) implies ((#[trigger] compare(e, own, p, x, v)) is False)
            == !taken(x) by {
            lemma_compare_text(e, own, x, t);
        }
        assert(compare(e, own, p, Held::Missing, v) is Unknown);
        lemma_all_not(e, own, p, v, u, taken);
    }
}

/// [`equal`] with a network, of one value of a field: in it, or the same text.
proof fn lemma_network_at(
    w: World,
    at: Scope,
    first: formal::Json,
    second: formal::Json,
    asked: formal::Json,
    j: formal::Json,
    copied: Term,
    of: Term,
    address: Term,
    text: Term,
    op: Op,
    value: Value,
    u: Held,
    t: Text,
    q: bool,
)
    requires
        asks(first, copied.formal(), Op::Cidr, address.formal()),
        asks(asked, of.formal(), op, text.formal()),
        put_in(asked, "as"@, As::Str.formal(), second),
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(first, ps[0])
                && says(second, ps[1])),
        op matches Op::Eq(Some(c)) && c.formal() == Case::Ascii.formal(),
        value is Network,
        reads_as(value, t, q),
        worth(w, copied, at, u),
        worth(w, of, at, u),
        worth(w, address, at, Held::Str(t)),
        worth(w, text, at, Held::Str(t)),
    ensures
        says_when(w, j, at, code_equals(u, value, t)),
{
    let v = Held::Str(t);
    let (own, e, all) = (w.module.tokenizers, w.env, listed(one(u)));
    let cidr = asking(means::Op::Cidr, Case::Exact, None);
    let eq = asking(means::Op::Eq, Case::Ascii, Some(As::Str));
    let in_network_of = exists|i: int|
        0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], v) is True;
    let same_as = exists|i: int| 0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True;
    let v = Held::Str(t);
    let (own, e, all) = (w.module.tokenizers, w.env, listed(one(u)));
    let cidr = asking(means::Op::Cidr, Case::Exact, None);
    let eq = asking(means::Op::Eq, Case::Ascii, Some(As::Str));
    let in_network_of = exists|i: int|
        0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], v) is True;
    let same_as = exists|i: int| 0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True;
    lemma_asked(first, copied.formal(), Op::Cidr, address.formal());
    lemma_one_test(w, at, first, copied, address, Op::Cidr, means::Op::Cidr, Case::Exact, None, false, u, v);
    lemma_asked(asked, of.formal(), op, text.formal());
    lemma_converts(asked, base_test(of.formal(), op, text.formal()), None, As::Str, second);
    lemma_same_op(op);
    lemma_one_test(w, at, second, of, text, op, means::Op::Eq, Case::Ascii, Some(As::Str), false, u, v);
    lemma_network_equals(e, own, value, u, t);
    lemma_either(w, at, j, first, second, in_network_of, same_as);
}

/// An `any` of two predicates.
proof fn lemma_either(
    w: World,
    at: Scope,
    j: formal::Json,
    first: formal::Json,
    second: formal::Json,
    one_holds: bool,
    other_holds: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(first, ps[0])
                && says(second, ps[1])),
        says_when(w, first, at, one_holds),
        says_when(w, second, at, other_holds),
    ensures
        says_when(w, j, at, one_holds || other_holds),
{
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(
        w,
        p,
        at,
        one_holds || other_holds,
    ) by {
        let ps = p->Any_0;
        let hold = seq![one_holds, other_holds];
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            if i == 0 {
                assert(tells(w, ps[0], at, one_holds));
            } else {
                assert(tells(w, ps[1], at, other_holds));
            }
        }
        lemma_any_tells(w, ps, at, hold);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (one_holds || other_holds)) by {
            assert(hold[0] == one_holds && hold[1] == other_holds);
        }
    }
}

/// A network is equal to what is in it, and to its own text.
proof fn lemma_network_equals(e: Env, own: Map<Text, Text>, value: Value, u: Held, t: Text)
    requires
        value is Network,
    ensures
        code_equals(u, value, t) == ((exists|i: int|
            0 <= i < listed(one(u)).len() && compare(
                e,
                own,
                asking(means::Op::Cidr, Case::Exact, None),
                #[trigger] listed(one(u))[i],
                Held::Str(t),
            ) is True) || (exists|i: int|
            0 <= i < listed(one(u)).len() && compare(
                e,
                own,
                asking(means::Op::Eq, Case::Ascii, Some(As::Str)),
                #[trigger] listed(one(u))[i],
                Held::Str(t),
            ) is True)),
{
    let v = Held::Str(t);
    let all = listed(one(u));
    let cidr = asking(means::Op::Cidr, Case::Exact, None);
    let eq = asking(means::Op::Eq, Case::Ascii, Some(As::Str));
    assert forall|i: int| 0 <= i < all.len() implies code_one(#[trigger] all[i], value, t) == (
    compare(e, own, cidr, all[i], v) is True || compare(e, own, eq, all[i], v) is True) by {
        lemma_compare_cidr(e, own, all[i], v);
        lemma_compare_text(e, own, all[i], t);
    }
    if code_equals(u, value, t) {
        let i = choose|i: int| 0 <= i < all.len() && code_one(#[trigger] all[i], value, t);
        assert(compare(e, own, cidr, all[i], v) is True || compare(e, own, eq, all[i], v) is True);
    }
    if exists|i: int| 0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], v) is True {
        let i = choose|i: int| 0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], v) is True;
        assert(code_one(all[i], value, t));
    }
    if exists|i: int| 0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True {
        let i = choose|i: int| 0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True;
        assert(code_one(all[i], value, t));
    }
}

/// A list that stands for no one value has not one element.
proof fn lemma_list_stays(u: Held)
    requires
        one(u) is List,
    ensures
        listed(one(u)).len() != 1,
    decreases u,
{
    if let Held::List(items) = u {
        if items.len() == 1 {
            lemma_list_stays(items[0]);
        }
    }
}

/// A test of a text that is no `*` alone takes one of the values.
proof fn lemma_ones_are(u: Held, of: Value, t: Text)
    requires
        of is Glob,
        t != seq!['*'],
    ensures
        code_equals(u, of, t) == exists|i: int|
            0 <= i < listed(one(u)).len() && glob_same(#[trigger] listed(one(u))[i], t),
{
    let all = listed(one(u));
    if exists|i: int| 0 <= i < all.len() && glob_same(#[trigger] all[i], t) {
        let i = choose|i: int| 0 <= i < all.len() && glob_same(#[trigger] all[i], t);
        assert(code_one(all[i], of, t));
    }
    if code_equals(u, of, t) {
        let i = choose|i: int| 0 <= i < all.len() && code_one(#[trigger] all[i], of, t);
        assert(glob_same(all[i], t));
    }
}

/// `*` alone takes some value of a field that is there.
proof fn lemma_any_text(u: Held)
    requires
        there(u),
        scalars(u),
    ensures
        exists|i: int|
            0 <= i < listed(one(u)).len() && glob_same(#[trigger] listed(one(u))[i], seq!['*']),
{
    let all = listed(one(u));
    let x = all[0];
    assert(!(x is Missing)) by {
        if x is Missing {
            assert(u is Missing);
        }
    }
    lemma_one_text(x);
    let parts = terms::starred(seq!['*']);
    let shape = glob::shape(parts, Case::Ascii);
    assert(parts.skip(1) =~= Seq::empty());
    assert(glob::shape(parts.skip(1), Case::Ascii) =~= Seq::empty());
    assert(shape =~= seq![opentide_semantics::text::Piece::Run]);
    lemma_run_takes(fold(Case::Ascii, as_text(x)->0), shape);
    assert(glob_same(all[0], seq!['*']));
}

/// A run alone takes every text.
proof fn lemma_run_takes(s: Text, shape: Seq<opentide_semantics::text::Piece>)
    requires
        shape == seq![opentide_semantics::text::Piece::Run],
    ensures
        matched(s, shape),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(shape.skip(1) =~= Seq::empty());
        assert(matched(s, shape.skip(1)));
    } else {
        lemma_run_takes(s.skip(1), shape);
    }
}

/// An address beside a network.
proof fn lemma_compare_cidr(e: Env, own: Map<Text, Text>, x: Held, b: Held)
    requires
        b is Str,
    ensures
        (compare(e, own, asking(means::Op::Cidr, Case::Exact, None), x, b) is True) == (in_network(
            x,
            b,
        ) is True),
{
    opentide_semantics::value::lemma_one_is_settled(x);
    assert(one(b) == b);
    assert(in_network(one(x), b) == in_network(x, b));
}

// ---- Steps of the reading
/// What is read so far and what is to come stay the word.
proof fn lemma_step(before: Text, made: Text, c: char, tail: Text)
    ensures
        before.push(c) + tail =~= before + (seq![c] + tail),
        (made + one_backslashed(c)) + backslashed(tail) =~= made + backslashed(seq![c] + tail),
{
    let all = seq![c] + tail;
    assert(all.skip(1) =~= tail);
    assert(all[0] == c);
}

/// A `*` is among them when it is one of them.
proof fn lemma_has_star(before: Text, c: char)
    ensures
        before.push(c).contains('*') == (before.contains('*') || c == '*'),
{
    let all = before.push(c);
    if before.contains('*') {
        let i = choose|i: int| 0 <= i < before.len() && before[i] == '*';
        assert(all[i] == '*');
    }
    if c == '*' {
        assert(all[before.len() as int] == '*');
    }
    if all.contains('*') && c != '*' {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == '*';
        assert(before[i] == '*');
    }
}

/// A pattern of one `*` is written by a `*` alone.
proof fn lemma_one_star(t: Text)
    ensures
        (backslashed(t) =~= seq!['*']) == (t =~= seq!['*']),
{
    if t.len() > 0 {
        let rest = backslashed(t.skip(1));
        if t.skip(1).len() > 0 {
            assert(rest.len() > 0);
        } else {
            assert(rest =~= Seq::empty());
            assert(t =~= seq![t[0]]);
        }
    }
}


// ---- What this is of the meaning
/// Whether each quote of a word has a backslash, and no backslash ends it.
pub open spec fn bare_free(s: Text) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else if s[0] == '\\' {
        s.len() > 1 && bare_free(s.skip(2))
    } else {
        s[0] != '"' && bare_free(s.skip(1))
    }
}

/// The word that the lowering reads is the one that the meaning says, where no quote
/// stands bare in it and no backslash ends it.
pub proof fn lemma_said(written: Text)
    requires
        bare_free(inside(written)),
    ensures
        code_said(written) == terms::spoken(written),
{
    let within = inside(written);
    lemma_read_word(within);
    if terms::quoted(written) {
        assert(terms::spoken(written) == terms::spoken(written.skip(1)));
        if written.len() > 1 && written.last() == '"' {
            assert(written.skip(1) =~= within.push('"'));
            lemma_closing_quote(within);
        } else {
            assert(written.skip(1) =~= within);
        }
    }
}

proof fn lemma_read_word(s: Text)
    requires
        bare_free(s),
    ensures
        read_word(s) == terms::spoken(s),
    decreases s.len(),
{
    if s.len() > 0 {
        if s[0] == '\\' {
            lemma_read_word(s.skip(2));
            if !(s[1] == '\\' || s[1] == '"') {
                let next = s.skip(1);
                assert(next[0] == s[1]);
                assert(next.skip(1) =~= s.skip(2));
                assert(read_word(next) =~= seq![s[1]] + read_word(s.skip(2)));
            }
        } else {
            lemma_read_word(s.skip(1));
        }
    }
}

proof fn lemma_closing_quote(s: Text)
    requires
        bare_free(s),
    ensures
        terms::spoken(s.push('"')) == terms::spoken(s),
    decreases s.len(),
{
    let all = s.push('"');
    if s.len() == 0 {
        assert(all.skip(1) =~= Seq::<char>::empty());
        assert(terms::spoken(all.skip(1)) =~= Seq::empty());
    } else if s[0] == '\\' {
        assert(all.skip(2) =~= s.skip(2).push('"'));
        lemma_closing_quote(s.skip(2));
    } else {
        assert(all.skip(1) =~= s.skip(1).push('"'));
        lemma_closing_quote(s.skip(1));
    }
}

/// What a field holds is as the definition has it: nothing in a list is a list, a map or
/// nothing, a time stands alone in a column of times and has seconds, and no other column
/// has one. [`held::fits`] does not say all of this.
pub open spec fn settled(on: On, name: Text) -> bool {
    let v = field_of(on, name);
    &&& known_of(on.cols, name).kind is Time ==> v is Missing || (v is Time && scalar(
        seconds_of(v),
    ))
    &&& !(known_of(on.cols, name).kind is Time) ==> forall|i: int|
        0 <= i < listed(one(v)).len() ==> !(#[trigger] listed(one(v))[i] is Time)
    &&& scalars(v)
}

/// What a search compares with is, value by value, what Splunk has.
proof fn lemma_seen(on: On, name: Text)
    requires
        settled(on, name),
    ensures
        there(seen(on, name)) == there(field_of(on, name)),
        scalars(seen(on, name)),
        listed(one(seen(on, name))) =~= listed(one(field_of(on, name))).map_values(
            |x: Held| as_splunk_has(x),
        ),
{
    let v = field_of(on, name);
    let u = seen(on, name);
    let all = listed(one(v));
    if known_of(on.cols, name).kind is Time {
        if v is Missing {
            assert(u is Missing);
            assert(all =~= seq![v]);
            assert(listed(one(u)) =~= seq![u]);
        } else {
            assert(u == seconds_of(v));
            assert(u == as_splunk_has(v));
            assert(all =~= seq![v]);
            assert(listed(one(u)) =~= seq![u]);
        }
    } else {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] as_splunk_has(all[i])
            == all[i] by {}
    }
}

/// Whether a written value is one of the usual: no number among spaces, no text without
/// quotes that is a number past every double, no pattern or network that reads as one.
pub open spec fn reads_plainly(of: Value, t: Text, q: bool) -> bool {
    match of {
        Value::Number(_) => opentide_spec::std_specs::trimmed(t) == t && is_number(t)
            && !terms::is_network(t),
        Value::Text(_) => !q ==> !is_number(t),
        Value::Glob(_, _) => !terms::is_network(t) && !is_number(t),
        Value::Network(_) => !is_number(t),
    }
}

/// Whether a value of a field does not tell the lowering from the meaning. A number's
/// text reads as a number. An address with a length is not the network it names.
pub open spec fn alike_to_both(y: Held, of: Value, t: Text) -> bool {
    match of {
        Value::Number(_) => number(y) is None ==> !(as_text(y) matches Some(s) && (fold(
            Case::Ascii,
            s,
        ) == fold(Case::Ascii, t) || (as_text(number_of(t)->0) matches Some(m) && fold(
            Case::Ascii,
            s,
        ) == fold(Case::Ascii, m)))),
        Value::Network(_) => if terms::is_network(t) {
            text_same(y, t) ==> in_network(y, Held::Str(t)) is True
        } else {
            !(in_network(y, Held::Str(t)) is True)
        },
        _ => true,
    }
}

/// A pattern with no `*` takes the text itself, in either case of A to Z.
proof fn lemma_no_wild(s: Text, t: Text)
    requires
        !t.contains('*'),
    ensures
        matched(s, glob::shape(terms::starred(t), Case::Ascii)) == (s == fold(Case::Ascii, t)),
    decreases t.len(),
{
    let parts = terms::starred(t);
    let shape = glob::shape(parts, Case::Ascii);
    if t.len() == 0 {
        assert(shape =~= Seq::empty());
        assert(fold(Case::Ascii, t) =~= Seq::empty());
        if s.len() == 0 {
            assert(s =~= Seq::empty());
        }
    } else {
        let c = t[0];
        assert(c != '*');
        let rest = t.skip(1);
        assert(!rest.contains('*')) by {
            if rest.contains('*') {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == '*';
                assert(t[i + 1] == '*');
            }
        }
        let letter = fold(Case::Ascii, seq![c]);
        assert(parts.skip(1) =~= terms::starred(rest));
        assert(parts[0] == Part::Is(seq![c]));
        assert(seq![c].skip(1) =~= Seq::<char>::empty());
        assert(glob::letters(seq![c].skip(1), Case::Ascii) =~= Seq::empty());
        assert(glob::letters(seq![c], Case::Ascii) =~= seq![
            opentide_semantics::text::Piece::Is(letter),
        ]);
        assert(shape.skip(1) =~= glob::shape(terms::starred(rest), Case::Ascii));
        assert(letter.len() == 1);
        assert(fold(Case::Ascii, t) =~= letter + fold(Case::Ascii, rest));
        if s.len() > 0 {
            lemma_no_wild(s.skip(1), rest);
            assert(s =~= s.take(1) + s.skip(1));
            if s == fold(Case::Ascii, t) {
                assert(s.take(1) =~= letter);
                assert(s.skip(1) =~= fold(Case::Ascii, rest));
            }
            if s.take(1) == letter && s.skip(1) == fold(Case::Ascii, rest) {
                assert(s =~= fold(Case::Ascii, t));
            }
        }
    }
}

/// One value is taken by the lowering's test exactly when the meaning says it is the
/// written one.
proof fn lemma_one_is(y: Held, x: Held, of: Value, t: Text, q: bool)
    requires
        y == as_splunk_has(x),
        reads_as(of, t, q),
        reads_plainly(of, t, q),
        alike_to_both(y, of, t),
    ensures
        code_one(y, of, t) == terms::one_is(x, t, q),
{
    assert(terms::text_of(x) == as_text(y));
    if let Some(s) = as_text(y) {
        let text = Held::Str(s);
        assert(one(text) == text);
        assert(listed(text) =~= seq![text]);
        assert(listed(text)[0] == text);
        assert(glob::is_like(text, terms::starred(t), Case::Ascii) == glob_same(y, t));
        if !(of is Glob) {
            lemma_no_wild(fold(Case::Ascii, s), t);
        }
    }
}

/// [`equal`] is the meaning's `field=value`, but for a `*` inside a text.
pub proof fn lemma_equals_ones(on: On, name: Text, of: Value, t: Text, q: bool)
    requires
        settled(on, name),
        reads_as(of, t, q),
        t == seq!['*'] || reads_plainly(of, t, q) && forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> alike_to_both(
                as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
                of,
                t,
            ),
    ensures
        there(seen(on, name)) == there(field_of(on, name)),
        scalars(seen(on, name)),
        code_equals(seen(on, name), of, t) == if t == seq!['*'] {
            there(field_of(on, name))
        } else {
            terms::some_value(field_of(on, name), |x: Held| terms::one_is(x, t, q))
        },
{
    lemma_seen(on, name);
    let v = field_of(on, name);
    let u = seen(on, name);
    let all = listed(one(v));
    let has = listed(one(u));
    if t == seq!['*'] {
        assert(t[0] == '*');
        assert(t.contains('*'));
    } else {
        let so = |x: Held| terms::one_is(x, t, q);
        assert forall|i: int| 0 <= i < all.len() implies code_one(#[trigger] has[i], of, t) == so(
            all[i],
        ) by {
            lemma_one_is(has[i], all[i], of, t, q);
        }
        if code_equals(u, of, t) {
            let i = choose|i: int| 0 <= i < has.len() && code_one(#[trigger] has[i], of, t);
            assert(so(all[i]));
        }
        if terms::some_value(v, so) {
            let i = choose|i: int| 0 <= i < all.len() && so(#[trigger] all[i]);
            assert(code_one(has[i], of, t));
        }
    }
}

/// The last step to [`terms::equals`], where no value is one that only Splunk can say.
pub proof fn lemma_not_across(on: On, name: Text, t: Text, q: bool)
    requires
        forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> !terms::across(
                #[trigger] listed(one(field_of(on, name)))[i],
                t,
                q,
            ),
    ensures
        terms::equals(on, name, t, q) == if t == seq!['*'] {
            there(field_of(on, name))
        } else {
            terms::some_value(field_of(on, name), |x: Held| terms::one_is(x, t, q))
        },
{
    let v = field_of(on, name);
    let all = listed(one(v));
    if t != seq!['*'] {
        let so = |x: Held| terms::one_is(x, t, q);
        let said = |x: Held|
            if terms::across(x, t, q) {
                crate::told::says_so(
                    on.env,
                    "search"@,
                    seq![meaning::whole_row(on), Held::Str(name), Held::Str(t), x],
                )
            } else {
                terms::one_is(x, t, q)
            };
        assert forall|i: int| 0 <= i < all.len() implies said(#[trigger] all[i]) == so(all[i]) by {}
        assert(terms::equals(on, name, t, q) == terms::some_value(v, said));
        if terms::some_value(v, said) {
            let i = choose|i: int| 0 <= i < all.len() && said(#[trigger] all[i]);
            assert(so(all[i]));
        }
        if terms::some_value(v, so) {
            let i = choose|i: int| 0 <= i < all.len() && so(#[trigger] all[i]);
            assert(said(all[i]));
        }
    }
}

/// [`equal`] holds exactly when the meaning's `field=value` does, for a field and a
/// value that are of the usual, so that `field!=value` of [`unequal`] is its negation
/// with the field there.
pub proof fn lemma_equals(on: On, name: Text, of: Value, t: Text, q: bool)
    requires
        settled(on, name),
        reads_as(of, t, q),
        t == seq!['*'] || reads_plainly(of, t, q) && forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> alike_to_both(
                as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
                of,
                t,
            ),
        forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> !terms::across(
                #[trigger] listed(one(field_of(on, name)))[i],
                t,
                q,
            ),
    ensures
        code_equals(seen(on, name), of, t) == terms::equals(on, name, t, q),
        there(seen(on, name)) == there(field_of(on, name)),
        scalars(seen(on, name)),
{
    lemma_equals_ones(on, name, of, t, q);
    lemma_not_across(on, name, t, q);
}

/// The sign that an operator of order is written with.
pub(in crate::spl) open spec fn sign_of(op: Op) -> plain::Sign {
    match op {
        Op::Lt => plain::Sign::Lt,
        Op::Le => plain::Sign::Le,
        Op::Gt => plain::Sign::Gt,
        _ => plain::Sign::Ge,
    }
}

/// [`in_order`] is true exactly when the meaning's order is, and under a `NOT` exactly
/// when that is not false. A number has to be written as the module writes it where a
/// value of the field is a text that is none.
pub(in crate::spl) proof fn lemma_ordered(
    on: On,
    name: Text,
    of: Value,
    op: Op,
    t: Text,
    q: bool,
)
    requires
        is_order(op),
        settled(on, name),
        reads_as(of, t, q),
        reads_plainly(of, t, q),
        of is Number ==> forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> {
                let y = as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]);
                number(y) is None && as_text(y) is Some ==> as_text(number_of(t)->0) == Some(t)
            },
    ensures
        code_orders(seen(on, name), of, t, op) == (terms::ordered(on, name, sign_of(op), t, q)
            is True),
        (code_orders(seen(on, name), of, t, op) || !there(seen(on, name))) == !(terms::ordered(
            on,
            name,
            sign_of(op),
            t,
            q,
        ) is False),
{
    lemma_seen(on, name);
    let v = field_of(on, name);
    let u = seen(on, name);
    let all = listed(one(v));
    let has = listed(one(u));
    if !there(v) {
        if v is Missing {
            assert(all =~= seq![v]);
            assert(as_splunk_has(all[0]) == v);
            assert(number(v) is None && as_text(v) is None);
        } else {
            assert(all.len() == 0);
        }
    } else if all.len() == 1 {
        let y = has[0];
        assert(y == as_splunk_has(all[0]));
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::is_network;

    #[test]
    fn a_length_may_have_a_leading_zero() {
        assert!(is_network("10.0.0.0/8"));
        assert!(is_network("10.0.0.0/08"));
        assert!(is_network("fe80::/10"));
        assert!(!is_network("10.0.0.0"));
        assert!(!is_network("10.0.0.0/33"));
        assert!(!is_network("a/8"));
    }
}
