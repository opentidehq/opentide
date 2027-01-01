//! A field of a `search` beside a value that the search writes: `u=alice`, `u!=a*`,
//! `port<1024`.
//!
//! What is proved, of every value of a field: [`value`] reads a written value as
//! [`code_said`] and takes it for what [`reads_as`] says; [`equal`] holds exactly when
//! [`code_equals`] does, and its `NOT` or [`unequal`] exactly when there is a value and
//! it does not; the order [`in_order`] holds exactly when [`code_orders`] does, or,
//! under a `NOT`, when there is no value too. The lemmas at the end say when those are
//! what `meaning::terms` says of the search: [`lemma_said`], [`lemma_equals`] and
//! [`lemma_ordered`], and [`lemma_compared_means`] of a whole comparison.
use opentide_mir::spelled::characters;
use opentide_mir::{Network, network};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::expression::{as_tested, asks, base_test, number_of, on_text};
use super::expression::{constant, is};
#[cfg(verus_keep_ghost)]
use super::held;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, On, field as field_of, known_of, plain as as_splunk_has, seconds_of, terms,
};
#[cfg(verus_keep_ghost)]
use super::plain;
use super::plain::Sign;
use super::table::{Kind, Table};
use crate::cast;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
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
use crate::made::{dressed, lemma_dressed};
#[cfg(verus_keep_ghost)]
use crate::tested::{How, asking, beside, comes_to, decided, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::texts::address::lemma_no_mark;
use crate::texts::number as numbers;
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
use opentide_mir::Value as Read;
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{place, read_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{as_real, doublings, nearest_size, number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, in_network, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    decimal, fold, glob as matched, int_text, is_exponent, is_number, leading, pieces, read_number,
    unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Text, Value as Held, key, keys, listed, one, texts, two_to,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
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
    /// A number without quotes: compared as one with what reads as one. And the text
    /// that is written, where the module writes the number another way: `1.50`.
    Number(Term, Option<String>),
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
    /// The field of a comparison, as a term that a search compares. `None` for a name that
    /// is no field.
    #[verus_spec(r =>
        ensures
            r is None <==> terms::no_field(name@),
            r matches Some(t) ==> forall|on: On, w: World, at: Scope|
                self.fits(*table, on, w, at) ==> #[trigger] worth(w, t, at, seen(on, name@)),
    )]
    pub(super) fn compared_field(&self, name: &str, table: &Table) -> Option<Term> {
        if no_field(name) {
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

/// Whether a name of a search is no field: `savedsearch`, `savedsplunk` and `tag::x` name
/// a saved search or a tag (measured), and a name with a `*` is any field it matches.
#[verus_spec(r =>
    ensures
        r == terms::no_field(name@),
)]
pub(super) fn no_field(name: &str) -> bool {
    let s = characters(name);
    let tag =
        s.len() >= 5 && s[0] == 't' && s[1] == 'a' && s[2] == 'g' && s[3] == ':' && s[4] == ':';
    proof! {
        reveal_strlit("tag::");
        if tag {
            assert(name@.take(5) =~= "tag::"@);
        } else if name@.len() >= 5 && name@.take(5) == "tag::"@ {
            assert(name@.take(5)[0] == 't' && name@.take(5)[1] == 'a' && name@.take(5)[2] == 'g');
            assert(name@.take(5)[3] == ':' && name@.take(5)[4] == ':');
            assert(false);
        }
    }
    name == "savedsearch" || name == "savedsplunk" || tag || place_of(s.as_slice(), '*') < s.len()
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
    // A number with white space around it is a text.
    if bare && plain.as_str().trim() == plain.as_str() {
        let of = constant(plain.as_str());
        if matches!(of.kind, Kind::Num) {
            return Value::Number(of.term, unlike(plain));
        }
    }
    if is_network(plain.as_str()) {
        return Value::Network(plain);
    }
    Value::Text(plain)
}

/// The text of a number where the module writes the number another way: `1.50`, `05`,
/// `1e1`, `5.`.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> t@ == written@,
        r is None ==> (number_of(written@) matches Some(v) && as_text(v) == Some(written@)),
)]
fn unlike(written: String) -> Option<String> {
    let number = match numbers::number(written.as_str()) {
        Some(numbers::Number::Whole(n)) => Read::Int(n),
        Some(numbers::Number::Real(bits)) => Read::Real(bits),
        None => return Some(written),
    };
    match opentide_mir::as_text(&number) {
        Some(back) if back.as_str() == written.as_str() => None,
        _ => Some(written),
    }
}

/// Whether a value without quotes ends in a backslash that pairs with none, an odd
/// number of them, which only Splunk can say: `v=x\` finds neither `x` nor `x\`.
#[verus_spec(r =>
    ensures
        r == terms::loose_backslash(written@),
)]
pub(super) fn loose_backslash(written: &str) -> bool {
    let s = characters(written);
    if s.is_empty() || s[0] == '"' {
        return false;
    }
    let mut at = s.len();
    let mut odd = false;
    proof! {
        assert(s@.take(at as int) =~= s@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            (terms::backslashes_behind(written@) % 2 == 1)
                == (odd != (terms::backslashes_behind(s@.take(at as int)) % 2 == 1)),
        decreases at,
    ))]
    while at > 0 && s[at - 1] == '\\' {
        proof! {
            assert(s@.take(at as int).drop_last() =~= s@.take(at - 1));
        }
        at -= 1;
        odd = !odd;
    }
    odd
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
        exists|op: Op| (op matches Op::Glob(c, k) && c.formal() == Case::Ascii.formal() && k == Wildcards::Star)
            && #[trigger] asks(r.formal(), of.formal(), op, value.formal()),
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
        Value::Number(n, _) => {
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
                    assert(worth(w, *n, at, number_of(t)->0));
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

/// The same order once more.
#[verus_spec(r =>
    requires
        is_order(*op),
    ensures
        r == *op,
)]
fn same_order(op: &Op) -> Op {
    match op {
        Op::Lt => Op::Lt,
        Op::Le => Op::Le,
        Op::Gt => Op::Gt,
        _ => Op::Ge,
    }
}

/// One order of a field and what is written: the field is one value that stands so.
#[verus_spec(r =>
    requires
        is_order(op),
    ensures
        forall|w: World, at: Scope, u: Held, b: Held|
            #![trigger worth(w, *field, at, u), worth(w, given, at, b)]
            worth(w, *field, at, u) && worth(w, given, at, b) && comparable(to, b) ==> true_when(
                w,
                r,
                at,
                ordered_by(u, op, to, b),
            ),
)]
fn one_order(field: &Term, given: Term, op: Op, to: As) -> Predicate {
    proof_decl! { let ghost (asked_op, asked_to, sent) = (op, to, given); }
    let copy = field.again();
    proof_decl! { let ghost copied = copy; }
    let first = is(copy, op, given);
    proof_decl! { let ghost first_said = first.formal(); }
    let second = first.converted(to);
    proof_decl! { let ghost second_said = second.formal(); }
    let third = second.with("case", Case::Ascii);
    proof_decl! { let ghost third_said = third.formal(); }
    let test = third.elements(Elements::Single);
    proof! {
        assert forall|w: World, at: Scope, u: Held, b: Held|
            #![trigger worth(w, *field, at, u), worth(w, sent, at, b)]
            worth(w, *field, at, u) && worth(w, sent, at, b) && comparable(asked_to, b) implies
            true_when(w, test, at, ordered_by(u, asked_op, asked_to, b)) by {
            assert(worth(w, copied, at, u));
            lemma_order_test(w, at, first_said, second_said, third_said, test.formal(), copied, sent, asked_op, asked_to, u, b);
            lemma_order_means(w.env, w.module.tokenizers, asked_op, asked_to, u, b);
        }
    }
    test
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
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
pub(super) fn in_order(field: &Term, value: &Value, op: Op, negated: bool) -> Predicate {
    proof_decl! { let ghost asked_op = op; }
    let test = match value {
        // A number that the module would write another way: where the field's value
        // is no number, the two are texts, and the value is as it is written.
        Value::Number(n, Some(written)) => {
            let number = n.again();
            proof_decl! { let ghost sent_number = number; }
            let numeric = one_order(field, number, same_order(&op), As::Auto);
            let text = Term::text(written);
            proof_decl! { let ghost sent_text = text; }
            let textual = one_order(field, text, op, As::Str);
            let held = field.again();
            proof_decl! { let ghost first_held = held; }
            let read = cast::number(held);
            proof_decl! { let ghost first_read = read; }
            let a_number = Predicate::present(read);
            proof_decl! { let ghost has = a_number; }
            let held = field.again();
            proof_decl! { let ghost second_held = held; }
            let read = cast::number(held);
            proof_decl! { let ghost second_read = read; }
            let present = Predicate::present(read);
            proof_decl! { let ghost has_too = present; }
            let otherwise = Predicate::not(present);
            let as_numbers = vec![a_number, numeric];
            proof_decl! { let ghost numbers = as_numbers@; }
            let as_numbers = Predicate::all(as_numbers);
            let as_texts = vec![otherwise, textual];
            proof_decl! { let ghost texts = as_texts@; }
            let as_texts = Predicate::all(as_texts);
            let both = vec![as_numbers, as_texts];
            proof_decl! { let ghost parts = both@; }
            let r = Predicate::some_of(both);
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, *field, at, u), reads_as(*value, t, q)]
                    worth(w, *field, at, u) && reads_as(*value, t, q) implies
                    true_when(w, r, at, code_orders(u, *value, t, asked_op)) by {
                    let v = number_of(t)->0;
                    lemma_number_value(t);
                    assert(worth(w, *n, at, v));
                    assert(worth(w, sent_number, at, v));
                    lemma_text_worth(w, sent_text, at, t);
                    assert(worth(w, first_held, at, u));
                    assert(worth(w, second_held, at, u));
                    let read_as = as_kind(u, crate::words::Kind::Real, None);
                    assert(worth(w, first_read, at, read_as));
                    assert(worth(w, second_read, at, read_as));
                    let by_number = ordered_by(u, asked_op, As::Auto, v);
                    let by_text = ordered_by(u, asked_op, As::Str, Held::Str(t));
                    let numeric_holds = there(read_as);
                    assert(true_when(w, numeric, at, by_number));
                    assert(true_when(w, textual, at, by_text));
                    lemma_there_is(w, at, has.formal(), first_read, read_as);
                    lemma_there_is(w, at, has_too.formal(), second_read, read_as);
                    lemma_not_there(w, at, otherwise.formal(), has_too.formal(), second_read, read_as);
                    lemma_both_of(w, at, as_numbers.formal(), numbers[0].formal(), numbers[1].formal(), numeric_holds, by_number);
                    lemma_both_of(w, at, as_texts.formal(), texts[0].formal(), texts[1].formal(), !numeric_holds, by_text);
                    lemma_either(w, at, r.formal(), parts[0].formal(), parts[1].formal(), numeric_holds && by_number, !numeric_holds && by_text);
                }
            }
            r
        }
        Value::Number(n, None) => {
            let number = n.again();
            proof_decl! { let ghost sent = number; }
            let r = one_order(field, number, op, As::Auto);
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, *field, at, u), reads_as(*value, t, q)]
                    worth(w, *field, at, u) && reads_as(*value, t, q) implies
                    true_when(w, r, at, code_orders(u, *value, t, asked_op)) by {
                    lemma_number_value(t);
                    assert(worth(w, *n, at, number_of(t)->0));
                    assert(worth(w, sent, at, number_of(t)->0));
                }
            }
            r
        }
        Value::Text(t) | Value::Glob(_, t) | Value::Network(t) => {
            let text = Term::text(t);
            proof_decl! { let ghost sent = text; }
            let r = one_order(field, text, op, As::Str);
            proof! {
                assert forall|w: World, at: Scope, u: Held, s: Text, q: bool|
                    #![trigger worth(w, *field, at, u), reads_as(*value, s, q)]
                    worth(w, *field, at, u) && reads_as(*value, s, q) implies
                    true_when(w, r, at, code_orders(u, *value, s, asked_op)) by {
                    lemma_text_worth(w, sent, at, s);
                }
            }
            r
        }
    };
    proof_decl! { let ghost tested = test; }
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

/// A comparison of a field and a written value, by its sign. What `compared` does
/// once it has the field and the value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Held, t: Text, q: bool|
            #![trigger worth(w, field, at, u), reads_as(*value, t, q)]
            worth(w, field, at, u) && reads_as(*value, t, q) && scalars(u) && written_back(*value, t)
                ==> true_when(w, r, at, code_compares(sign, u, *value, t, negated)),
)]
pub(super) fn signed(field: Term, sign: Sign, value: &Value, negated: bool) -> Predicate {
    proof_decl! { let ghost tested = field; }
    match sign {
        Sign::Eq => {
            let first = equal(field, value);
            proof_decl! { let ghost before = first.formal(); }
            let r = first.written("=");
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                    worth(w, tested, at, u) && reads_as(*value, t, q) implies
                    true_when(w, r, at, code_equals(u, *value, t)) by {
                    assert(says_when(w, before, at, code_equals(u, *value, t)));
                    lemma_still_says(w, at, r.formal(), before, code_equals(u, *value, t));
                }
            }
            r
        }
        Sign::Ne => {
            let first = unequal(field, value);
            proof_decl! { let ghost before = first.formal(); }
            let r = first.written("!=");
            proof! {
                assert forall|w: World, at: Scope, u: Held, t: Text, q: bool|
                    #![trigger worth(w, tested, at, u), reads_as(*value, t, q)]
                    worth(w, tested, at, u) && reads_as(*value, t, q) && scalars(u)
                    && written_back(*value, t) implies
                    true_when(w, r, at, there(u) && !code_equals(u, *value, t)) by {
                    let holds = there(u) && !code_equals(u, *value, t);
                    assert(says_when(w, before, at, holds));
                    lemma_still_says(w, at, r.formal(), before, holds);
                }
            }
            r
        }
        Sign::Lt => in_order(&field, value, Op::Lt, negated),
        Sign::Le => in_order(&field, value, Op::Le, negated),
        Sign::Gt => in_order(&field, value, Op::Gt, negated),
        Sign::Ge => in_order(&field, value, Op::Ge, negated),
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
    let number = number_of(t);
    match of {
        Value::Number(n, written) => !t.contains('*') && !q && opentide_spec::std_specs::trimmed(t)
            == t && number is Some && (forall|w: World, at: Scope| #[trigger]
            worth(w, n, at, number->0)) && match written {
            Some(s) => s@ == t,
            None => as_text(number->0) == Some(t),
        },
        Value::Text(x) => x@ == t && !t.contains('*') && (q || opentide_spec::std_specs::trimmed(t)
            != t || number is None) && !terms::is_network(t),
        Value::Glob(g, p) => t.contains('*') && p@ == t && g@ == backslashed(t),
        Value::Network(x) => x@ == t && !t.contains('*') && (q || opentide_spec::std_specs::trimmed(
            t,
        ) != t || number is None) && t.contains('/'),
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
        Value::Number(_, _) => number_same(x, number_of(t)->0),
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
        exists|i: int|
            0 <= i < listed(one(u)).len() && code_one(#[trigger] listed(one(u))[i], of, t)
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

/// Whether what a test converts to suits what is written.
pub open spec fn comparable(to: As, b: Held) -> bool {
    to == As::Str && b is Str || to == As::Auto && (b is Int || b is Real)
}

/// Whether the value `u` is one value, and it stands so to `b`: as numbers where the
/// test reads both as numbers, and else as texts. Several never do.
pub open spec fn ordered_by(u: Held, op: Op, to: As, b: Held) -> bool {
    let x = listed(one(u))[0];
    &&& listed(one(u)).len() == 1
    &&& if to == As::Auto && number(x) is Some {
        stands_as(op, keys(key(number(x)->0), key(b)))
    } else {
        as_text(x) matches Some(s) && as_text(b) matches Some(m) && stands_as(
            op,
            texts(fold(Case::Ascii, s), fold(Case::Ascii, m)),
        )
    }
}

/// When [`in_order`] holds of the value `u` that is tested. A number that the module
/// writes another way is asked as a number of a value that is one, and as a text of
/// every other.
pub open spec fn code_orders(u: Held, of: Value, t: Text, op: Op) -> bool {
    match of {
        Value::Number(_, written) => {
            let by_number = ordered_by(u, op, As::Auto, number_of(t)->0);
            if written is Some {
                if there(as_kind(u, crate::words::Kind::Real, None)) {
                    by_number
                } else {
                    ordered_by(u, op, As::Str, Held::Str(t))
                }
            } else {
                by_number
            }
        },
        _ => ordered_by(u, op, As::Str, Held::Str(t)),
    }
}

/// Whether [`equal`] writes its test so that a `NOT` can be written in it.
pub open spec fn negatable(of: Value) -> bool {
    match of {
        Value::Network(_) => false,
        Value::Glob(g, _) => g@ != "*"@,
        _ => true,
    }
}

/// Whether the module writes the number as a number. Only a double that is written
/// another way is taken to: the others are proved to ([`lemma_written_back`]).
pub open spec fn written_back(of: Value, t: Text) -> bool {
    of matches Value::Number(_, written) && written is Some && number_of(t)->0 is Real ==> (as_text(
        number_of(t)->0,
    ) matches Some(m) && is_number(m))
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
pub open spec fn tested_as(
    j: formal::Json,
    base: formal::Json,
    to: Option<As>,
    negated: bool,
) -> bool {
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
pub(super) proof fn lemma_asked(j: formal::Json, of: formal::Json, op: Op, value: formal::Json)
    requires
        asks(j, of, op, value),
    ensures
        tested_as(
            j,
            base_test(of, op, value),
            if on_text(op) {
                Some(As::Str)
            } else {
                None
            },
            false,
        ),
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
pub(super) proof fn lemma_one_test(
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
pub(super) proof fn lemma_both(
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

/// The test of an order is what [`ordered_by`] says.
proof fn lemma_order_means(e: Env, own: Map<Text, Text>, op: Op, to: As, u: Held, b: Held)
    requires
        is_order(op),
        comparable(to, b),
    ensures
        ordered_by(u, op, to, b) == (!(one(u) is List) && compare(
            e,
            own,
            asking(order_means(op), Case::Ascii, Some(to)),
            one(u),
            b,
        ) is True),
{
    let all = listed(one(u));
    if !(one(u) is List) {
        lemma_compare_order(e, own, op, to, one(u), b);
        assert(all =~= seq![one(u)]);
        assert(all[0] == one(u));
    } else {
        assert(all.len() != 1) by {
            opentide_semantics::value::lemma_one_is_settled(u);
            lemma_list_stays(u);
        }
    }
}

/// `present` of a term.
proof fn lemma_there_is(w: World, at: Scope, j: formal::Json, of: Term, u: Held)
    requires
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Present(x, c) && c == means::Choice::Set(
                false,
            ) && says_term(of.formal(), x)),
        worth(w, of, at, u),
    ensures
        says_when(w, j, at, there(u)),
{
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, there(u)) by {
        let x = p->Present_0;
        lemma_present_tells(w, x, at, u);
    }
}

/// `not` of `present`.
proof fn lemma_not_there(w: World, at: Scope, j: formal::Json, has: formal::Json, of: Term, u: Held)
    requires
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Not(x) && says(has, *x)),
        forall|p: means::Predicate| #[trigger]
            says(has, p) ==> (p matches means::Predicate::Present(x, c) && c == means::Choice::Set(
                false,
            ) && says_term(of.formal(), x)),
        worth(w, of, at, u),
    ensures
        says_when(w, j, at, !there(u)),
{
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, !there(u)) by {
        let inner = *p->Not_0;
        assert(says(has, inner));
        let x = inner->Present_0;
        lemma_not_present_tells(w, x, at, u);
    }
}

/// An `all` of two predicates.
pub(super) proof fn lemma_both_of(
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
            says(j, p) ==> (p matches means::Predicate::All(ps) && ps.len() == 2 && says(
                first,
                ps[0],
            ) && says(second, ps[1])),
        says_when(w, first, at, one_holds),
        says_when(w, second, at, other_holds),
    ensures
        says_when(w, j, at, one_holds && other_holds),
{
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(
        w,
        p,
        at,
        one_holds && other_holds,
    ) by {
        let ps = p->All_0;
        let hold = seq![one_holds, other_holds];
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            if i == 0 {
                assert(tells(w, ps[0], at, one_holds));
            } else {
                assert(tells(w, ps[1], at, other_holds));
            }
        }
        lemma_all_tells(w, ps, at, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (one_holds && other_holds)) by {
            assert(hold[0] == one_holds && hold[1] == other_holds);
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
            says(j, p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(
                test,
                ps[0],
            ) && (ps[1] matches means::Predicate::Not(x) && says(has, *x))),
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
pub(super) proof fn lemma_pred_is_test(w: World, t: means::Test, at: Scope, u: Held, b: Held)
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
        assert forall|k: Seq<char>| !put_later(k) && k != "case"@ implies #[trigger] get(last, k)
            == get(base, k) by {
            assert(k != "as"@ && k != "elements"@);
        }
        assert(get(last, "case"@) == Some(Case::Ascii.formal()));
        lemma_test_cased(
            base,
            last,
            of.formal(),
            op,
            values,
            Truth::False.formal(),
            Case::Ascii.formal(),
            p,
        );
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

/// A comparison reads only the operator, the case and the conversion of its test.
proof fn lemma_compare_alike(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    of: means::Test,
    t: Held,
    b: Held,
)
    requires
        p.op == of.op,
        p.case == of.case,
        p.convert == of.convert,
        p.elements == means::Choice::Set(Elements::Single),
        p.matches == means::Choice::Set(crate::words::Quantor::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Truth::False),
        !(b is List),
        !(b is Missing),
    ensures
        compare(e, own, p, t, b) == compare(e, own, of, t, b),
{
}

/// A missing value compares with nothing.
proof fn lemma_compare_missing(e: Env, own: Map<Text, Text>, p: means::Test, b: Held)
    requires
        !(b is List),
        !(b is Missing),
    ensures
        compare(e, own, p, Held::Missing, b) is Unknown,
{
}

/// A test of a list of several under `single` is undecided.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_single(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    asked: means::Test,
    u: Held,
    b: Held,
)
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
        lemma_compare_alike(e, own, p, asked, t, b);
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
        lemma_compare_missing(e, own, asked, b);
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
pub(super) proof fn lemma_like_op(op: Op)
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
pub(super) proof fn lemma_one_text(x: Held)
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
pub(super) proof fn lemma_exists_one(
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
            0 <= i < listed(one(u)).len() && compare(
                e,
                own,
                p,
                #[trigger] listed(one(u))[i],
                b,
            ) is True) == (exists|i: int|
            0 <= i < listed(one(u)).len() && taken(#[trigger] listed(one(u))[i])),
{
    let all = listed(one(u));
    if exists|i: int| 0 <= i < all.len() && compare(e, own, p, #[trigger] all[i], b) is True {
        let i = choose|i: int|
            0 <= i < all.len() && compare(e, own, p, #[trigger] all[i], b) is True;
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
        forall|x: Held| scalar(x) ==> ((#[trigger] compare(e, own, p, x, b)) is False) == !taken(x),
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
        op matches Op::Glob(c, wild) && c.formal() == Case::Ascii.formal() && wild
            == Wildcards::Star,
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
        worth(w, given, at, number_of(t)->0),
    ensures
        equals_said(w, j, at, u, value, t),
{
    let v = number_of(t)->0;
    let p = asking(means::Op::Eq, Case::Ascii, Some(As::Auto));
    let (e, own) = (w.env, w.module.tokenizers);
    let taken = |x: Held| code_one(x, value, t);
    lemma_number_value(t);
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
        lemma_written_back(value, t);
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
            says(j, p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(
                first,
                ps[0],
            ) && says(second, ps[1])),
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
    let same_as = exists|i: int|
        0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True;
    let v = Held::Str(t);
    let (own, e, all) = (w.module.tokenizers, w.env, listed(one(u)));
    let cidr = asking(means::Op::Cidr, Case::Exact, None);
    let eq = asking(means::Op::Eq, Case::Ascii, Some(As::Str));
    let in_network_of = exists|i: int|
        0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], v) is True;
    let same_as = exists|i: int|
        0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True;
    lemma_asked(first, copied.formal(), Op::Cidr, address.formal());
    lemma_one_test(
        w,
        at,
        first,
        copied,
        address,
        Op::Cidr,
        means::Op::Cidr,
        Case::Exact,
        None,
        false,
        u,
        v,
    );
    lemma_asked(asked, of.formal(), op, text.formal());
    lemma_converts(asked, base_test(of.formal(), op, text.formal()), None, As::Str, second);
    lemma_same_op(op);
    lemma_one_test(
        w,
        at,
        second,
        of,
        text,
        op,
        means::Op::Eq,
        Case::Ascii,
        Some(As::Str),
        false,
        u,
        v,
    );
    lemma_network_equals(e, own, value, u, t);
    lemma_either(w, at, j, first, second, in_network_of, same_as);
}

/// An `any` of two predicates.
pub(super) proof fn lemma_either(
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
            says(j, p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(
                first,
                ps[0],
            ) && says(second, ps[1])),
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
        let i = choose|i: int|
            0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], v) is True;
        assert(code_one(all[i], value, t));
    }
    if exists|i: int| 0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True {
        let i = choose|i: int|
            0 <= i < all.len() && compare(e, own, eq, #[trigger] all[i], v) is True;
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
pub(super) proof fn lemma_any_text(u: Held)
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
pub(super) proof fn lemma_compare_cidr(e: Env, own: Map<Text, Text>, x: Held, b: Held)
    requires
        scalar(b),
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
/// has one. [`lemma_settled`] has it from [`held::fits`].
pub open spec fn settled(on: On, name: Text) -> bool {
    let v = field_of(on, name);
    &&& known_of(on.cols, name).kind is Time ==> v is Missing || (v is Time && scalar(
        seconds_of(v),
    ))
    &&& !(known_of(on.cols, name).kind is Time) ==> forall|i: int|
        0 <= i < listed(one(v)).len() ==> !(#[trigger] listed(one(v))[i] is Time)
    &&& scalars(v)
}

/// What a row holds where the parts of the proof meet is [`settled`].
pub proof fn lemma_settled(on: On, w: World, at: Scope, name: Text)
    requires
        held::fits(on, w, at),
    ensures
        settled(on, name),
{
    let v = field_of(on, name);
    if on.cols.elements.contains_key(name) {
        let element = on.cols.elements[name];
        let held = on.held[element];
        assert(v == held);
        assert(listed(one(v)) =~= seq![v]);
    } else {
        let at = meaning::place_of(on.cols, name);
        assert(v == meaning::read(on, at));
        opentide_semantics::value::lemma_one_is_settled(
            opentide_semantics::value::column(Held::Map(on.row), at),
        );
        assert(one(v) == v);
        assert(held::is_flat(v));
        if name == "_time"@ && on.cols.clock is Own {
            assert(meaning::is_time(v));
        } else if meaning::is_arrival(on.cols, name) {
            assert(meaning::is_time(v) || v is Missing);
        } else {
            let column = meaning::column_of(name);
            assert(v == meaning::read(on, column));
            let of = known_of(on.cols, name);
            assert(meaning::can_hold(of, v));
            if of.kind is Time {
                if !(v is Missing) {
                    assert(listed(v) =~= seq![v]);
                    assert(meaning::is_of(of.kind, listed(v)[0]));
                }
            } else {
                assert forall|i: int| 0 <= i < listed(v).len() implies !(#[trigger] listed(
                    v,
                )[i] is Time) by {
                    if !(v is Missing) {
                        assert(meaning::is_of(of.kind, listed(v)[i]));
                    }
                }
            }
        }
        if there(v) {
            if let Held::List(items) = v {
                if items.len() == 0 {
                    assert(items =~= Seq::empty());
                }
            }
        }
    }
    if known_of(on.cols, name).kind is Time && !(v is Missing) {
        lemma_has_seconds(v);
    }
}

/// How often a fraction below a power of 2 is halved to have 53 binary digits.
proof fn lemma_doublings(n: nat, d: nat, k: nat)
    requires
        d > 0,
        n < two_to(53 + k) * d,
    ensures
        doublings(n, d) <= k,
        n < two_to(53) * (d * two_to(doublings(n, d))),
    decreases k,
{
    assert(two_to(53) >= 2) by (compute);
    assert(two_to(0) == 1) by (compute);
    if n < two_to(53) * d || n < 2 * d {
        assert(doublings(n, d) == 0);
        assert(n < two_to(53) * d) by (nonlinear_arith)
            requires
                n < two_to(53) * d || n < 2 * d,
                two_to(53) >= 2,
        ;
        assert(d * two_to(0) == d);
    } else {
        assert(k > 0);
        let less = (k - 1) as nat;
        assert(two_to(53 + k) == 2 * two_to(53 + less));
        assert(n < two_to(53 + less) * (2 * d)) by (nonlinear_arith)
            requires
                n < two_to(53 + k) * d,
                two_to(53 + k) == 2 * two_to(53 + less),
        ;
        lemma_doublings(n, 2 * d, less);
        let below = doublings(n, 2 * d);
        assert(doublings(n, d) == 1 + below);
        assert(two_to(1 + below) == 2 * two_to(below));
        assert(d * two_to(1 + below) == (2 * d) * two_to(below)) by (nonlinear_arith)
            requires
                two_to(1 + below) == 2 * two_to(below),
        ;
    }
}

proof fn lemma_two_to(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
        two_to(a) >= 1,
    decreases a,
{
    if a > 0 {
        lemma_two_to((a - 1) as nat, b);
        assert(two_to(a + b) == 2 * two_to((a + b - 1) as nat));
        assert((a - 1) as nat + b == (a + b - 1) as nat);
        assert(two_to(a) * two_to(b) == 2 * (two_to((a - 1) as nat) * two_to(b)))
            by (nonlinear_arith)
            requires
                two_to(a) == 2 * two_to((a - 1) as nat),
        ;
    } else {
        assert(a + b == b);
        assert(two_to(a) == 1);
    }
}

/// A fraction of 64 bits over a whole number has a double nearest to it.
pub proof fn lemma_has_double(t: int, per: nat)
    requires
        -0x8000_0000_0000_0000 <= t <= 0x7fff_ffff_ffff_ffff,
        1 <= per,
    ensures
        opentide_semantics::number::nearest(t, per as int) is Some,
{
    let size = (if t < 0 {
        -t
    } else {
        t
    }) as nat;
    let units = size * two_to(1074);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    lemma_two_to(63, 1074);
    lemma_two_to(1074, 0);
    assert(two_to(1138) == 2 * two_to(1137));
    lemma_two_to(1137, 0);
    assert(units <= two_to(63) * two_to(1074)) by (nonlinear_arith)
        requires
            units == size * two_to(1074),
            size <= two_to(63),
    ;
    assert(units < two_to(53 + 1085) * per) by (nonlinear_arith)
        requires
            units <= two_to(63) * two_to(1074),
            two_to(63) * two_to(1074) == two_to(1137),
            two_to(1138) == 2 * two_to(1137),
            two_to(1137) >= 1,
            two_to(53 + 1085) == two_to(1138),
            per >= 1,
    ;
    lemma_doublings(units, per, 1085);
    let power = doublings(units, per);
    let over = per * two_to(power);
    lemma_two_to(power, 0);
    assert(over > 0) by (nonlinear_arith)
        requires
            over == per * two_to(power),
            two_to(power) >= 1,
            per > 0,
    ;
    let low = opentide_semantics::number::down(units as int, over as int);
    assert(two_to(53) == 2 * two_to(52)) by (compute);
    assert(low < two_to(53)) by (nonlinear_arith)
        requires
            low == units as int / over as int,
            units < two_to(53) * over,
            over > 0,
    ;
    let near = opentide_semantics::number::rounded(
        units as int,
        over as int,
        opentide_semantics::words::Half::Even,
    );
    assert(near <= low + 1);
    let bits = nearest_size(size, per);
    assert(bits == power * two_to(52) + near);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(bits < 2047 * two_to(52)) by (nonlinear_arith)
        requires
            bits == power * two_to(52) + near,
            power <= 1085,
            near <= two_to(53),
            two_to(52) == 0x10_0000_0000_0000,
            two_to(53) == 0x20_0000_0000_0000,
    ;
    assert(opentide_semantics::number::nearest(t, per as int) is Some);
}

/// A time has its seconds.
pub proof fn lemma_has_seconds(time: Held)
    requires
        meaning::is_time(time),
    ensures
        scalar(seconds_of(time)),
        seconds_of(time) is Real,
{
    let t = time->Time_0;
    assert(one(time) == time);
    lemma_has_double(t, 1_000_000_000nat);
}

/// What a search compares with is, value by value, what Splunk has.
pub(super) proof fn lemma_seen(on: On, name: Text)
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

/// Whether a value of a field is read the same by the lowering and the meaning. Only
/// beside a number is anything asked: a value is a text or a number, a text that is a
/// number has no spaces around it, and a whole number has a double.
pub open spec fn alike_to_both(y: Held, of: Value) -> bool {
    of is Number ==> {
        &&& y is Str || y is Int || y is Real || y is Missing
        &&& terms::number_of(y) == number(y)
        &&& number(y) is Some ==> as_real(y) is Some
        &&& (y matches Held::Str(s) && is_number(s)) ==> number(y) is Some
    }
}

/// The characters that a number is written with.
pub open spec fn numeric(c: char) -> bool {
    ('0' <= c && c <= '9') || c == '+' || c == '-' || c == '.' || c == 'e' || c == 'E'
}

proof fn lemma_digit_prefix(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> numeric(#[trigger] s[i]),
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        lemma_digit_prefix(s.skip(1));
        assert forall|i: int| 0 <= i < leading(s) implies numeric(#[trigger] s[i]) by {
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
    }
}

/// A number has no other characters.
proof fn lemma_number_chars(s: Text)
    requires
        is_number(s),
    ensures
        s.len() > 0,
        forall|i: int| 0 <= i < s.len() ==> numeric(#[trigger] s[i]),
{
    let body = unsigned(s);
    let whole = leading(body) as int;
    let rest = body.skip(whole);
    lemma_digit_prefix(body);
    let pointed = rest.len() > 0 && rest[0] == '.';
    let after = rest.skip(1);
    let tail = if pointed {
        after.skip(leading(after) as int)
    } else {
        rest
    };
    if pointed {
        lemma_digit_prefix(after);
    }
    assert(is_exponent(tail));
    assert forall|i: int| 0 <= i < tail.len() implies numeric(#[trigger] tail[i]) by {
        let signed = tail.skip(1);
        let digits = unsigned(signed);
        lemma_digit_prefix(digits);
        if i > 0 {
            assert(signed[i - 1] == tail[i]);
            if digits.len() < signed.len() {
                if i > 1 {
                    assert(digits[i - 2] == tail[i]);
                }
            } else {
                assert(digits[i - 1] == tail[i]);
            }
        }
    }
    assert forall|i: int| 0 <= i < body.len() implies numeric(#[trigger] body[i]) by {
        if i >= whole {
            assert(rest[i - whole] == body[i]);
            if pointed && i > whole {
                assert(after[i - whole - 1] == body[i]);
                if i - whole - 1 >= leading(after) {
                    assert(tail[i - whole - 1 - leading(after)] == body[i]);
                }
            }
        }
    }
    assert forall|i: int| 0 <= i < s.len() implies numeric(#[trigger] s[i]) by {
        if body.len() < s.len() && i > 0 {
            assert(body[i - 1] == s[i]);
        } else if body.len() == s.len() {
            assert(body[i] == s[i]);
        }
    }
}

/// Where a character stands that is not there, and one that is.
pub(super) proof fn lemma_placed(s: Text, c: char)
    ensures
        place(s, c) <= s.len(),
        s.contains(c) ==> place(s, c) < s.len(),
        place(s, c) < s.len() ==> s[place(s, c) as int] == c,
    decreases s.len(),
{
    if s.len() > 0 && s[0] != c {
        let rest = s.skip(1);
        lemma_placed(rest, c);
        if s.contains(c) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == c;
            assert(rest[i - 1] == c);
        }
    }
}

/// A number is no network and no pattern, and has no white space around it.
proof fn lemma_number_text(t: Text)
    requires
        is_number(t),
    ensures
        !t.contains('*'),
        !t.contains('/'),
        !terms::is_network(t),
        opentide_spec::std_specs::trimmed(t) == t,
{
    lemma_number_chars(t);
    lemma_placed(t, '/');
    assert(numeric(t[0]) && numeric(t[t.len() - 1]));
}

/// A pattern is no network.
pub(super) proof fn lemma_pattern_no_network(t: Text)
    requires
        t.contains('*'),
    ensures
        !terms::is_network(t),
{
    let at = place(t, '/') as int;
    lemma_placed(t, '/');
    if terms::is_network(t) {
        let address = t.take(at);
        let length = t.skip(at + 1);
        lemma_no_mark(address, '*');
        lemma_digit_prefix(length);
        let i = choose|i: int| 0 <= i < t.len() && t[i] == '*';
        if i < at {
            assert(address[i] == '*');
        } else if i > at {
            assert(length[i - at - 1] == '*');
            assert(numeric(length[i - at - 1]));
        }
    }
}

/// What has a `/` and is no network is no address either, so nothing is in it.
pub(super) proof fn lemma_no_address(y: Held, t: Text)
    requires
        t.contains('/'),
        !terms::is_network(t),
    ensures
        !(in_network(y, Held::Str(t)) is True),
{
    lemma_placed(t, '/');
    assert(read_network(t) is None);
    assert(one(Held::Str(t)) == Held::Str(t));
}

/// The case of A to Z makes no number and unmakes none.
proof fn lemma_fold_number(s: Text)
    ensures
        is_number(fold(Case::Ascii, s)) == is_number(s),
{
    let f = fold(Case::Ascii, s);
    let body = unsigned(s);
    assert(unsigned(f) =~= fold(Case::Ascii, body));
    lemma_fold_leading(body);
    lemma_digit_prefix(body);
    let rest = body.skip(leading(body) as int);
    let low = unsigned(f).skip(leading(unsigned(f)) as int);
    assert(low =~= fold(Case::Ascii, rest));
    if rest.len() > 0 && rest[0] == '.' {
        let after = rest.skip(1);
        assert(low.skip(1) =~= fold(Case::Ascii, after));
        lemma_fold_leading(after);
        lemma_digit_prefix(after);
        assert(low.skip(1).skip(leading(low.skip(1)) as int) =~= fold(
            Case::Ascii,
            after.skip(leading(after) as int),
        ));
        lemma_fold_exponent(after.skip(leading(after) as int));
    } else {
        lemma_fold_exponent(rest);
    }
}

proof fn lemma_fold_leading(s: Text)
    ensures
        leading(fold(Case::Ascii, s)) == leading(s),
    decreases s.len(),
{
    let f = fold(Case::Ascii, s);
    if s.len() > 0 {
        assert(f.skip(1) =~= fold(Case::Ascii, s.skip(1)));
        lemma_fold_leading(s.skip(1));
    }
}

proof fn lemma_fold_exponent(s: Text)
    ensures
        is_exponent(fold(Case::Ascii, s)) == is_exponent(s),
{
    let f = fold(Case::Ascii, s);
    if s.len() > 0 {
        let after = s.skip(1);
        assert(f.skip(1) =~= fold(Case::Ascii, after));
        let digits = unsigned(after);
        assert(unsigned(f.skip(1)) =~= fold(Case::Ascii, digits));
        lemma_fold_leading(digits);
    }
}

/// The module writes a whole number as a number, and a double that is written as the
/// module writes it is one.
pub proof fn lemma_written_back(of: Value, t: Text)
    requires
        of is Number,
        number_of(t) is Some,
        of matches Value::Number(_, None) ==> as_text(number_of(t)->0) == Some(t),
        written_back(of, t),
    ensures
        as_text(number_of(t)->0) matches Some(m) && is_number(m),
{
    lemma_number_value(t);
    let v = number_of(t)->0;
    assert(one(v) == v);
    if let Held::Int(n) = v {
        let size = if n < 0 {
            (-n) as nat
        } else {
            n as nat
        };
        let digits = decimal(size);
        lemma_decimal(size);
        lemma_all_digits(digits);
        let text = int_text(n);
        assert(unsigned(text) =~= digits) by {
            assert('0' <= digits[0] && digits[0] <= '9');
        }
        assert(digits.skip(digits.len() as int) =~= Seq::<char>::empty());
    }
}

proof fn lemma_all_digits(s: Text)
    requires
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] && s[i] <= '9',
    ensures
        leading(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.skip(1).len() implies '0' <= #[trigger] s.skip(1)[i]
            && s.skip(1)[i] <= '9' by {
            assert(s.skip(1)[i] == s[i + 1]);
        }
        lemma_all_digits(s.skip(1));
    }
}

/// A pattern with no `*` takes the text itself, in either case of A to Z.
pub(super) proof fn lemma_no_wild(s: Text, t: Text)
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
        alike_to_both(y, of),
        written_back(of, t),
    ensures
        code_one(y, of, t) == terms::one_is(x, t, q),
{
    assert(terms::text_of(x) == as_text(y));
    assert(terms::written_number(t) == number_of(t));
    if terms::written_number(t) is Some {
        lemma_number_value(t);
        lemma_number_text(t);
    }
    if of is Glob {
        lemma_pattern_no_network(t);
    }
    if of is Network && !terms::is_network(t) {
        lemma_no_address(y, t);
    }
    if of is Number {
        lemma_written_back(of, t);
        let m = as_text(number_of(t)->0)->0;
        if number(y) is None && y is Str {
            let s = y->Str_0;
            assert(one(y) == y);
            lemma_fold_number(s);
            lemma_fold_number(t);
            lemma_fold_number(m);
            assert(!is_number(s));
        }
    }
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

/// [`equal`] holds exactly when the meaning's `field=value` does, so that
/// `field!=value` of [`unequal`] is its negation with the field there.
pub proof fn lemma_equals(on: On, name: Text, of: Value, t: Text, q: bool)
    requires
        settled(on, name),
        reads_as(of, t, q),
        t == seq!['*'] || written_back(of, t) && forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> alike_to_both(
                as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
                of,
            ),
    ensures
        code_equals(seen(on, name), of, t) == terms::equals(on, name, t, q),
        there(seen(on, name)) == there(field_of(on, name)),
        scalars(seen(on, name)),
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
/// when that is not false.
pub(in crate::spl) proof fn lemma_ordered(on: On, name: Text, of: Value, op: Op, t: Text, q: bool)
    requires
        is_order(op),
        settled(on, name),
        reads_as(of, t, q),
        forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> alike_to_both(
                as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
                of,
            ),
    ensures
        code_orders(seen(on, name), of, t, op) == (terms::ordered(
            on,
            name,
            sign_of(op),
            t,
            q,
        ) is True),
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
    assert(terms::written_number(t) == number_of(t));
    if number_of(t) is Some {
        lemma_number_value(t);
        lemma_number_text(t);
    }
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
        assert(one(u) == y) by {
            opentide_semantics::value::lemma_one_is_settled(u);
            if one(u) is List {
                lemma_list_stays(u);
            } else {
                assert(has =~= seq![one(u)]);
            }
        }
        assert(one(y) == y) by {
            opentide_semantics::value::lemma_one_is_settled(u);
        }
    }
}

/// What [`signed`] writes holds of the value `u` that is tested.
pub(in crate::spl) open spec fn code_compares(
    sign: plain::Sign,
    u: Held,
    of: Value,
    t: Text,
    negated: bool,
) -> bool {
    match sign {
        plain::Sign::Eq => code_equals(u, of, t),
        plain::Sign::Ne => there(u) && !code_equals(u, of, t),
        _ => code_orders(u, of, t, op_of(sign)) || (negated && !there(u)),
    }
}

/// The operator that a sign of order is written with.
pub(in crate::spl) open spec fn op_of(sign: plain::Sign) -> Op {
    match sign {
        plain::Sign::Lt => Op::Lt,
        plain::Sign::Le => Op::Le,
        plain::Sign::Gt => Op::Gt,
        _ => Op::Ge,
    }
}

/// A draft with how it is written added says what it said.
proof fn lemma_still_says(w: World, at: Scope, j: formal::Json, of: formal::Json, holds: bool)
    requires
        dressed(j, of),
        says_when(w, of, at, holds),
    ensures
        says_when(w, j, at, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, holds) by {
        lemma_dressed(j, of, p);
    }
}

/// [`signed`] is the meaning's comparison: true exactly when it is, and, under a `NOT`,
/// whenever it is not false.
pub(in crate::spl) proof fn lemma_compared_means(
    on: On,
    name: Text,
    sign: plain::Sign,
    of: Value,
    written: Text,
    negated: bool,
)
    requires
        settled(on, name),
        reads_as(of, terms::spoken(written), terms::quoted(written)),
        written_back(of, terms::spoken(written)),
        terms::spoken(written) == seq!['*'] || forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> alike_to_both(
                as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
                of,
            ),
        !(sign is Eq || sign is Ne) ==> forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> alike_to_both(
                as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
                of,
            ),
    ensures
        code_compares(sign, seen(on, name), of, terms::spoken(written), negated) == if negated && !(
        sign is Eq || sign is Ne) {
            !(terms::compared(on, name, sign, written) is False)
        } else {
            terms::compared(on, name, sign, written) is True
        },
        scalars(seen(on, name)),
{
    let (t, q) = (terms::spoken(written), terms::quoted(written));
    lemma_seen(on, name);
    if sign is Eq || sign is Ne {
        lemma_equals(on, name, of, t, q);
    } else {
        assert(sign_of(op_of(sign)) == sign);
        lemma_ordered(on, name, of, op_of(sign), t, q);
    }
}

/// What `Lowering::compared` has to show, in one step: a test that is what the lowering
/// makes of the word it reads is what the meaning says of the word that is written. No
/// quote may stand bare inside the word: the parser ends it there.
pub(in crate::spl) proof fn lemma_compared_holds(
    w: World,
    at: Scope,
    on: On,
    name: Text,
    sign: plain::Sign,
    of: Value,
    written: Text,
    negated: bool,
    r: Predicate,
)
    requires
        held::fits(on, w, at),
        bare_free(inside(written)),
        reads_as(of, code_said(written), terms::quoted(written)),
        written_back(of, code_said(written)),
        forall|i: int|
            0 <= i < listed(one(field_of(on, name))).len() ==> alike_to_both(
                as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
                of,
            ),
        true_when(w, r, at, code_compares(sign, seen(on, name), of, code_said(written), negated)),
    ensures
        true_when(
            w,
            r,
            at,
            if negated && !(sign is Eq || sign is Ne) {
                !(terms::compared(on, name, sign, written) is False)
            } else {
                terms::compared(on, name, sign, written) is True
            },
        ),
{
    lemma_settled(on, w, at, name);
    lemma_said(written);
    lemma_compared_means(on, name, sign, of, written, negated);
}

// ---- A test with several values, one of which is enough
/// Whether one of the values of a field and one of those given compare as true.
pub open spec fn some_meet(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    u: Held,
    bs: Seq<Held>,
) -> bool {
    exists|i: int, k: int|
        0 <= i < listed(one(u)).len() && 0 <= k < bs.len() && #[trigger] compare(
            e,
            own,
            p,
            listed(one(u))[i],
            bs[k],
        ) is True
}

/// [`lemma_one_test`] with a list of values.
proof fn lemma_some_test(
    w: World,
    at: Scope,
    j: formal::Json,
    first: formal::Json,
    of: Term,
    given: Seq<Term>,
    op: Op,
    means_op: means::Op,
    case: Case,
    to: As,
    u: Held,
    bs: Seq<Held>,
)
    requires
        crate::made::compares(
            first,
            of.formal(),
            op,
            crate::made::each(given),
            Truth::False.formal(),
        ),
        put_in(first, "as"@, to.formal(), j),
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means_op,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(case),
        worth(w, of, at, u),
        given.len() == bs.len(),
        bs.len() > 0,
        forall|k: int|
            0 <= k < bs.len() ==> worth(w, #[trigger] given[k], at, bs[k]) && !(bs[k] is List) && !(
            bs[k] is Missing),
    ensures
        says_when(
            w,
            j,
            at,
            some_meet(w.env, w.module.tokenizers, asking(means_op, case, Some(to)), u, bs),
        ),
{
    letters!["match" "as" "elements" "negated" "both_missing"];
    lemma_plain_options(first, of.formal(), op, crate::made::each(given), Truth::False.formal());
    lemma_converts(first, first, None, to, j);
    let how = plainly(Some(to), false);
    let (e, own) = (w.env, w.module.tokenizers);
    let asked = asking(means_op, case, Some(to));
    let holds = some_meet(e, own, asked, u, bs);
    assert forall|k: int| 0 <= k < bs.len() implies !(#[trigger] bs[k] is List) && !(
    bs[k] is Missing) by {
        assert(worth(w, given[k], at, bs[k]));
    }
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, holds) by {
        lemma_test(first, j, of.formal(), op, crate::made::each(given), Truth::False.formal(), p);
        Truth::False.lemma_reads();
        to.lemma_reads();
        let t = p->Test_0;
        let all = crate::made::each(given)->List_0;
        assert(all.len() == given.len() && t.values.len() == given.len());
        assert forall|k: int| 0 <= k < given.len() implies says_term(
            (#[trigger] given[k]).formal(),
            t.values[k],
        ) by {
            assert(all[k] == given[k].formal());
        }
        assert(made_so(p, of, op, given, how));
        lemma_made_so_tells(w, p, of, op, given, how, at, u, bs);
        lemma_some_passes(e, own, means_op, case, to, u, bs);
    }
}

proof fn lemma_some_passes(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    to: As,
    u: Held,
    bs: Seq<Held>,
)
    requires
        bs.len() > 0,
        forall|k: int| 0 <= k < bs.len() ==> !(#[trigger] bs[k] is List) && !(bs[k] is Missing),
    ensures
        passes(e, own, op, case, plainly(Some(to), false), u, bs) == some_meet(
            e,
            own,
            asking(op, case, Some(to)),
            u,
            bs,
        ),
{
    let how = plainly(Some(to), false);
    let all = listed(one(u));
    lemma_compared(bs);
    assert(crate::tested::against(bs) =~= bs);
    assert(!exists|k: int| 0 <= k < bs.len() && (#[trigger] bs[k]) is Missing);
    assert(passes(e, own, op, case, how, u, bs) == comes_to(e, own, op, case, how, u, bs, true));
    let asked = asking(op, case, Some(to));
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] beside(
        e,
        own,
        op,
        case,
        Some(to),
        all[i],
        bs,
        true,
        false,
    ) == exists|k: int|
        0 <= k < bs.len() && compare(e, own, asked, all[i], #[trigger] bs[k]) is True by {
        if beside(e, own, op, case, Some(to), all[i], bs, true, false) {
            let k = choose|k: int|
                0 <= k < bs.len() && decided(
                    e,
                    own,
                    op,
                    case,
                    Some(to),
                    all[i],
                    #[trigger] bs[k],
                    true,
                );
            assert(compare(e, own, asked, all[i], bs[k]) is True);
        }
        if exists|k: int|
            0 <= k < bs.len() && compare(e, own, asked, all[i], #[trigger] bs[k]) is True {
            let k = choose|k: int|
                0 <= k < bs.len() && compare(e, own, asked, all[i], #[trigger] bs[k]) is True;
            assert(decided(e, own, op, case, Some(to), all[i], bs[k], true));
        }
    }
    if some_meet(e, own, asked, u, bs) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < bs.len() && #[trigger] compare(
                e,
                own,
                asked,
                all[i],
                bs[k],
            ) is True;
        assert(beside(e, own, op, case, Some(to), all[i], bs, true, false));
    }
}

/// Whether a value of a field is one of these texts.
pub open spec fn any_text(u: Held, ts: Seq<Text>) -> bool {
    exists|i: int, k: int|
        0 <= i < listed(one(u)).len() && 0 <= k < ts.len() && #[trigger] text_same(
            listed(one(u))[i],
            ts[k],
        )
}

/// Whether a value of a field is one of these numbers.
pub open spec fn any_number(u: Held, ns: Seq<Held>) -> bool {
    exists|i: int, k: int|
        0 <= i < listed(one(u)).len() && 0 <= k < ns.len() && #[trigger] number_same(
            listed(one(u))[i],
            ns[k],
        )
}

/// Whether a value of a field is like one of these patterns of `*`.
pub open spec fn any_glob(u: Held, gs: Seq<Text>) -> bool {
    exists|i: int, k: int|
        0 <= i < listed(one(u)).len() && 0 <= k < gs.len() && #[trigger] glob_same(
            listed(one(u))[i],
            gs[k],
        )
}

/// The test of the texts of an `IN`.
pub(super) proof fn lemma_texts(
    w: World,
    at: Scope,
    j: formal::Json,
    first: formal::Json,
    of: Term,
    given: Seq<Term>,
    op: Op,
    u: Held,
    ts: Seq<Text>,
)
    requires
        crate::made::compares(
            first,
            of.formal(),
            op,
            crate::made::each(given),
            Truth::False.formal(),
        ),
        put_in(first, "as"@, As::Str.formal(), j),
        op matches Op::Eq(Some(c)) && c.formal() == Case::Ascii.formal(),
        worth(w, of, at, u),
        given.len() == ts.len(),
        ts.len() > 0,
        forall|k: int| 0 <= k < ts.len() ==> worth(w, #[trigger] given[k], at, Held::Str(ts[k])),
    ensures
        says_when(w, j, at, any_text(u, ts)),
{
    hide(compare);
    hide(compared_with);
    let bs = Seq::new(ts.len(), |k: int| Held::Str(ts[k]));
    let p = asking(means::Op::Eq, Case::Ascii, Some(As::Str));
    let (e, own) = (w.env, w.module.tokenizers);
    let all = listed(one(u));
    lemma_same_op(op);
    assert forall|k: int| 0 <= k < bs.len() implies worth(w, #[trigger] given[k], at, bs[k]) && !(
    bs[k] is List) && !(bs[k] is Missing) by {
        assert(worth(w, given[k], at, Held::Str(ts[k])));
    }
    lemma_some_test(w, at, j, first, of, given, op, means::Op::Eq, Case::Ascii, As::Str, u, bs);
    assert(some_meet(e, own, p, u, bs) == any_text(u, ts)) by {
        if some_meet(e, own, p, u, bs) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < bs.len() && #[trigger] compare(
                    e,
                    own,
                    p,
                    all[i],
                    bs[k],
                ) is True;
            lemma_compare_text(e, own, all[i], ts[k]);
            assert(text_same(all[i], ts[k]));
        }
        if any_text(u, ts) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < ts.len() && #[trigger] text_same(all[i], ts[k]);
            lemma_compare_text(e, own, all[i], ts[k]);
            assert(compare(e, own, p, all[i], bs[k]) is True);
        }
    }
}

/// The test of the numbers of an `IN`.
pub(super) proof fn lemma_numbers(
    w: World,
    at: Scope,
    j: formal::Json,
    first: formal::Json,
    of: Term,
    given: Seq<Term>,
    op: Op,
    u: Held,
    ns: Seq<Held>,
)
    requires
        crate::made::compares(
            first,
            of.formal(),
            op,
            crate::made::each(given),
            Truth::False.formal(),
        ),
        put_in(first, "as"@, As::Auto.formal(), j),
        op matches Op::Eq(Some(c)) && c.formal() == Case::Ascii.formal(),
        worth(w, of, at, u),
        given.len() == ns.len(),
        ns.len() > 0,
        forall|k: int|
            0 <= k < ns.len() ==> worth(w, #[trigger] given[k], at, ns[k]) && (ns[k] is Int
                || ns[k] is Real),
    ensures
        says_when(w, j, at, any_number(u, ns)),
{
    hide(compare);
    hide(compared_with);
    let p = asking(means::Op::Eq, Case::Ascii, Some(As::Auto));
    let (e, own) = (w.env, w.module.tokenizers);
    let all = listed(one(u));
    lemma_same_op(op);
    lemma_some_test(w, at, j, first, of, given, op, means::Op::Eq, Case::Ascii, As::Auto, u, ns);
    assert(some_meet(e, own, p, u, ns) == any_number(u, ns)) by {
        if some_meet(e, own, p, u, ns) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < ns.len() && #[trigger] compare(
                    e,
                    own,
                    p,
                    all[i],
                    ns[k],
                ) is True;
            assert(worth(w, given[k], at, ns[k]));
            lemma_compare_number(e, own, all[i], ns[k]);
            assert(number_same(all[i], ns[k]));
        }
        if any_number(u, ns) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < ns.len() && #[trigger] number_same(all[i], ns[k]);
            assert(worth(w, given[k], at, ns[k]));
            lemma_compare_number(e, own, all[i], ns[k]);
            assert(compare(e, own, p, all[i], ns[k]) is True);
        }
    }
}

/// The test of the patterns of an `IN`.
pub(super) proof fn lemma_globs(
    w: World,
    at: Scope,
    j: formal::Json,
    first: formal::Json,
    of: Term,
    given: Seq<Term>,
    op: Op,
    u: Held,
    gs: Seq<Text>,
)
    requires
        crate::made::compares(
            first,
            of.formal(),
            op,
            crate::made::each(given),
            Truth::False.formal(),
        ),
        put_in(first, "as"@, As::Str.formal(), j),
        op matches Op::Glob(c, wild) && c.formal() == Case::Ascii.formal() && wild
            == Wildcards::Star,
        worth(w, of, at, u),
        given.len() == gs.len(),
        gs.len() > 0,
        forall|k: int|
            0 <= k < gs.len() ==> worth(w, #[trigger] given[k], at, Held::Str(backslashed(gs[k]))),
    ensures
        says_when(w, j, at, any_glob(u, gs)),
{
    hide(compare);
    hide(compared_with);
    let bs = Seq::new(gs.len(), |k: int| Held::Str(backslashed(gs[k])));
    let like = means::Op::Glob(means::Choice::Set(Wildcards::Star));
    let p = asking(like, Case::Ascii, Some(As::Str));
    let (e, own) = (w.env, w.module.tokenizers);
    let all = listed(one(u));
    lemma_like_op(op);
    assert forall|k: int| 0 <= k < bs.len() implies worth(w, #[trigger] given[k], at, bs[k]) && !(
    bs[k] is List) && !(bs[k] is Missing) by {
        assert(worth(w, given[k], at, Held::Str(backslashed(gs[k]))));
    }
    lemma_some_test(w, at, j, first, of, given, op, like, Case::Ascii, As::Str, u, bs);
    assert(some_meet(e, own, p, u, bs) == any_glob(u, gs)) by {
        if some_meet(e, own, p, u, bs) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < bs.len() && #[trigger] compare(
                    e,
                    own,
                    p,
                    all[i],
                    bs[k],
                ) is True;
            lemma_compare_glob(e, own, all[i], gs[k]);
            assert(glob_same(all[i], gs[k]));
        }
        if any_glob(u, gs) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < gs.len() && #[trigger] glob_same(all[i], gs[k]);
            lemma_compare_glob(e, own, all[i], gs[k]);
            assert(compare(e, own, p, all[i], bs[k]) is True);
        }
    }
}

/// What a value of an `IN` that is compared as a number, a text or a pattern is in the
/// meaning.
pub(super) proof fn lemma_listed_value(
    on: On,
    w: World,
    at: Scope,
    name: Text,
    of: Value,
    written: Text,
)
    requires
        held::fits(on, w, at),
        heard_value(on, name, written),
        reads_as(of, code_said(written), terms::quoted(written)),
    ensures
        terms::equals(on, name, terms::spoken(written), terms::quoted(written)) == code_equals(
            seen(on, name),
            of,
            code_said(written),
        ),
{
    let t = code_said(written);
    let all = listed(one(field_of(on, name)));
    lemma_settled(on, w, at, name);
    lemma_said(written);
    assert(written_back(of, t));
    assert forall|i: int| 0 <= i < all.len() implies alike_to_both(
        as_splunk_has(#[trigger] all[i]),
        of,
    ) by {
        if of is Number {
            assert(alike_number(as_splunk_has(all[i])));
        }
    }
    lemma_equals(on, name, of, t, terms::quoted(written));
}

/// Which group a value of an `IN` is compared in.
pub(super) proof fn lemma_grouped(u: Held, of: Value, t: Text)
    requires
        reads_as(of, t, false) || reads_as(of, t, true),
    ensures
        of matches Value::Number(_, _) ==> code_equals(u, of, t) == any_number(
            u,
            seq![number_of(t)->0],
        ) && (number_of(t)->0 is Int || number_of(t)->0 is Real),
        of matches Value::Text(x) ==> x@ == t && code_equals(u, of, t) == any_text(u, seq![t]),
        of matches Value::Glob(g, _) ==> (g@ != "*"@ ==> g@ == backslashed(t) && code_equals(
            u,
            of,
            t,
        ) == any_glob(u, seq![t])),
{
    let all = listed(one(u));
    letters!["*"];
    lemma_one_star(t);
    assert("*"@ =~= seq!['*']);
    if of is Number {
        lemma_number_value(t);
        let n = number_of(t)->0;
        if code_equals(u, of, t) {
            let i = choose|i: int| 0 <= i < all.len() && code_one(#[trigger] all[i], of, t);
            assert(number_same(all[i], seq![n][0]));
        }
        if any_number(u, seq![n]) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < seq![n].len() && #[trigger] number_same(
                    all[i],
                    seq![n][k],
                );
            assert(code_one(all[i], of, t));
        }
    }
    if of is Text {
        if code_equals(u, of, t) {
            let i = choose|i: int| 0 <= i < all.len() && code_one(#[trigger] all[i], of, t);
            assert(text_same(all[i], seq![t][0]));
        }
        if any_text(u, seq![t]) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < seq![t].len() && #[trigger] text_same(
                    all[i],
                    seq![t][k],
                );
            assert(code_one(all[i], of, t));
        }
    }
    if of matches Value::Glob(g, _) && g@ != "*"@ {
        assert(t != seq!['*']);
        if code_equals(u, of, t) {
            let i = choose|i: int| 0 <= i < all.len() && code_one(#[trigger] all[i], of, t);
            assert(glob_same(all[i], seq![t][0]));
        }
        if any_glob(u, seq![t]) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < all.len() && 0 <= k < seq![t].len() && #[trigger] glob_same(
                    all[i],
                    seq![t][k],
                );
            assert(code_one(all[i], of, t));
        }
    }
}

/// One more value in a group is that value or one of the others.
pub(super) proof fn lemma_one_more(u: Held, ts: Seq<Text>, ns: Seq<Held>, t: Text, n: Held)
    ensures
        any_text(u, ts.push(t)) == (any_text(u, ts) || any_text(u, seq![t])),
        any_number(u, ns.push(n)) == (any_number(u, ns) || any_number(u, seq![n])),
        any_glob(u, ts.push(t)) == (any_glob(u, ts) || any_glob(u, seq![t])),
{
    let all = listed(one(u));
    let (tt, nn) = (ts.push(t), ns.push(n));
    if any_text(u, tt) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < tt.len() && #[trigger] text_same(all[i], tt[k]);
        if k < ts.len() {
            assert(text_same(all[i], ts[k]));
        } else {
            assert(text_same(all[i], seq![t][0]));
        }
    }
    if any_text(u, ts) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < ts.len() && #[trigger] text_same(all[i], ts[k]);
        assert(text_same(all[i], tt[k]));
    }
    if any_text(u, seq![t]) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < seq![t].len() && #[trigger] text_same(
                all[i],
                seq![t][k],
            );
        assert(text_same(all[i], tt[ts.len() as int]));
    }
    if any_number(u, nn) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < nn.len() && #[trigger] number_same(all[i], nn[k]);
        if k < ns.len() {
            assert(number_same(all[i], ns[k]));
        } else {
            assert(number_same(all[i], seq![n][0]));
        }
    }
    if any_number(u, ns) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < ns.len() && #[trigger] number_same(all[i], ns[k]);
        assert(number_same(all[i], nn[k]));
    }
    if any_number(u, seq![n]) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < seq![n].len() && #[trigger] number_same(
                all[i],
                seq![n][k],
            );
        assert(number_same(all[i], nn[ns.len() as int]));
    }
    if any_glob(u, tt) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < tt.len() && #[trigger] glob_same(all[i], tt[k]);
        if k < ts.len() {
            assert(glob_same(all[i], ts[k]));
        } else {
            assert(glob_same(all[i], seq![t][0]));
        }
    }
    if any_glob(u, ts) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < ts.len() && #[trigger] glob_same(all[i], ts[k]);
        assert(glob_same(all[i], tt[k]));
    }
    if any_glob(u, seq![t]) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < seq![t].len() && #[trigger] glob_same(
                all[i],
                seq![t][k],
            );
        assert(glob_same(all[i], tt[ts.len() as int]));
    }
}

// ---- What `Lowering::compared` takes for granted and holds for
/// A value of a field that the lowering and the meaning read as the same number or none.
pub open spec fn alike_number(y: Held) -> bool {
    &&& y is Str || y is Int || y is Real || y is Missing
    &&& terms::number_of(y) == number(y)
    &&& number(y) is Some ==> as_real(y) is Some
    &&& (y matches Held::Str(s) && is_number(s)) ==> number(y) is Some
}

/// What is taken for granted of a written value and of what its field holds.
pub open spec fn heard_value(on: On, name: Text, written: Text) -> bool {
    let t = code_said(written);
    let all = listed(one(field_of(on, name)));
    // No quote stands bare inside: the reader takes such a word to be unread.
    &&& bare_free(
        inside(written),
    )
    // The module writes a double as a number.
    &&& (number_of(t) matches Some(v) && v is Real) ==> (as_text(number_of(t)->0) matches Some(m)
        && is_number(
        m,
    ))
    // Beside a number, the field holds texts, numbers or nothing.
    &&& number_of(t) is Some && !terms::quoted(written) ==> forall|i: int|
        0 <= i < all.len() ==> alike_number(as_splunk_has(#[trigger] all[i]))
}

/// What is taken for granted of a comparison.
pub(in crate::spl) open spec fn heard_compare(on: On, of: plain::Compare) -> bool {
    of.field matches Some(name) ==> {
        // The reader marks every word of the window.
        &&& terms::window_word(name@) ==> of.is_time
        &&& of.value matches Some(plain::Given::Written(w)) ==> heard_value(on, name@, w@)
    }
}

/// Whether a comparison is true: under a `NOT`, whenever it is not false.
pub(in crate::spl) open spec fn compare_holds(on: On, of: plain::Compare, negated: bool) -> bool {
    if negated {
        !(terms::comparison(on, of) is False)
    } else {
        terms::comparison(on, of) is True
    }
}

/// What [`Lowering::compared`] ensures of its predicate.
pub(in crate::spl) open spec fn compare_said(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: plain::Compare,
) -> bool {
    forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_compare(on, of) ==> #[trigger] true_when(
            w,
            r,
            at,
            compare_holds(on, of, me.negated),
        )
}

/// The comparisons that are Splunk's to say by how they are written.
pub(in crate::spl) open spec fn by_shape(of: plain::Compare) -> bool {
    ||| of.field is None
    ||| of.sign is None
    ||| of.value is None
    ||| of.is_time
    ||| of.field matches Some(name) && terms::no_field(name@)
    ||| of.value matches Some(v) && match v {
        plain::Given::Written(w) => terms::loose_backslash(w@),
        _ => true,
    }
}

/// The meaning says the box of those.
proof fn lemma_by_shape(on: On, of: plain::Compare)
    requires
        by_shape(of),
    ensures
        terms::comparison(on, of) == terms::said(terms::splunk_says(on, "search"@, of.text@)),
{
    hide(terms::splunk_says);
    hide(terms::window_word);
    hide(terms::loose_backslash);
    hide(terms::compared);
}

/// A comparison that is Splunk's to say, as the box of its text.
pub(in crate::spl) proof fn lemma_refused(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: plain::Compare,
)
    requires
        forall|on: On, w: World, at: Scope|
            admits(w.module, w.env) && held::fits(on, w, at) ==> #[trigger] true_when(
                w,
                r,
                at,
                terms::splunk_says(on, "search"@, of.text@),
            ),
        by_shape(of),
    ensures
        compare_said(me, table, r, of),
{
    hide(terms::splunk_says);
    hide(terms::comparison);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_compare(on, of) implies #[trigger] true_when(
        w,
        r,
        at,
        compare_holds(on, of, me.negated),
    ) by {
        assert(true_when(w, r, at, terms::splunk_says(on, "search"@, of.text@)));
        lemma_by_shape(on, of);
        assert(compare_holds(on, of, me.negated) == terms::splunk_says(on, "search"@, of.text@));
    }
}

/// A comparison of a field with a written value, as [`signed`] writes it.
pub(in crate::spl) proof fn lemma_signed_said(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: plain::Compare,
    name: Text,
    sign: plain::Sign,
    written: Text,
    field: Term,
    taken: Value,
)
    requires
        of.field matches Some(n) && n@ == name,
        !terms::no_field(name),
        of.sign == Some(sign),
        of.value matches Some(plain::Given::Written(w)) && w@ == written,
        !of.is_time,
        !terms::loose_backslash(written),
        reads_as(taken, code_said(written), terms::quoted(written)),
        forall|on: On, w: World, at: Scope|
            me.fits(table, on, w, at) ==> #[trigger] worth(w, field, at, seen(on, name)),
        forall|w: World, at: Scope, u: Held, t: Text, q: bool|
            #![trigger worth(w, field, at, u), reads_as(taken, t, q)]
            worth(w, field, at, u) && reads_as(taken, t, q) && scalars(u) && written_back(taken, t)
                ==> true_when(w, r, at, code_compares(sign, u, taken, t, me.negated)),
    ensures
        compare_said(me, table, r, of),
{
    let t = code_said(written);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_compare(on, of) implies #[trigger] true_when(
        w,
        r,
        at,
        compare_holds(on, of, me.negated),
    ) by {
        lemma_settled(on, w, at, name);
        lemma_said(written);
        assert(heard_value(on, name, written));
        assert(written_back(taken, t));
        assert forall|i: int| 0 <= i < listed(one(field_of(on, name))).len() implies alike_to_both(
            as_splunk_has(#[trigger] listed(one(field_of(on, name)))[i]),
            taken,
        ) by {
            if taken is Number {
                assert(alike_number(as_splunk_has(listed(one(field_of(on, name)))[i])));
            }
        }
        lemma_compared_means(on, name, sign, taken, written, me.negated);
        assert(worth(w, field, at, seen(on, name)));
        assert(true_when(w, r, at, code_compares(sign, seen(on, name), taken, t, me.negated)));
        lemma_compared_holds(w, at, on, name, sign, taken, written, me.negated, r);
        assert(!terms::window_word(name));
        assert(!terms::no_field(name));
        assert(terms::comparison(on, of) == terms::compared(on, name, sign, written));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{is_network, loose_backslash, unlike};

    #[test]
    fn a_backslash_is_loose_where_it_pairs_with_none() {
        assert!(loose_backslash("x\\"));
        assert!(!loose_backslash("x\\\\"));
        assert!(loose_backslash("x\\\\\\"));
        assert!(!loose_backslash(""));
        assert!(!loose_backslash("\"x\\"));
        assert!(!loose_backslash("x"));
    }

    #[test]
    fn a_number_keeps_its_text_where_the_module_writes_another() {
        for same in ["5", "-3", "1.5"] {
            assert_eq!(unlike(same.to_string()), None);
        }
        for other in ["1.50", "05", "1e1", "5.", "+5", "5.0"] {
            assert_eq!(unlike(other.to_string()), Some(other.to_string()));
        }
    }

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
