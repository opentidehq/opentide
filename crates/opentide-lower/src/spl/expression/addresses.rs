//! `cidrmatch("10.0.0.0/8", ip)`: whether an address is in a network that is written.
#[cfg(verus_keep_ghost)]
use super::called_said::{
    calls_it, lemma_argument_taken, lemma_call_is, lemma_condition_call, lemma_condition_type,
};
use super::is;
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_part, lemma_reach_text, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::lemma_truth_is;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, as_tested, asked, base_test, made_said, one_value, told_covered, told_made,
    told_truth, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_find;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, lemma_test, put_in, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::compared::{
    lemma_asked, lemma_compare_cidr, lemma_pred_is_test, lemma_single, tested_as,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{address, in_net, octet};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::text_given;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::plain as as_splunk_has;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::holds;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, call_made, settled};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::Table;
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_text_worth, tells, true_when, worth};
use crate::words::Elements;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{colons, dotted, gap, groups, place, read_address, read_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, find, leading, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// Whether a text has a character, as the slash that a network is written with.
#[verus_spec(r => ensures r == of@.contains(sign))]
pub(super) fn has_sign(of: &str, sign: char) -> bool {
    let mut found = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            found == exists|i: int| 0 <= i < iter.index() && of@[i] == sign,
    ))]
    for c in of.chars() {
        if c == sign {
            found = true;
        }
    }
    found
}

/// Whether a value is one address of a network.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, of, at, u)
            ==> true_when(w, r, at, is_in(u, network@)),
)]
pub(super) fn within(of: Term, network: &str) -> Predicate {
    let written = Term::text(network);
    proof_decl! { let ghost (own, given) = (of, written); }
    let first = is(of, Op::Cidr, written);
    proof_decl! { let ghost before = first.formal(); }
    let r = first.elements(Elements::Single);
    proof! {
        lemma_asked(before, own.formal(), Op::Cidr, given.formal());
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, own, at, u)
            implies true_when(w, r, at, is_in(u, network@)) by {
            lemma_text_worth(w, given, at, network@);
            lemma_one_address(w, at, before, r, own, given, u, network@);
        }
    }
    r
}

verus! {

/// Whether a value is one address of a network.
pub(super) open spec fn is_in(u: Value, network: Text) -> bool {
    !(one(u) is List) && in_network(one(u), Value::Str(network)) is True
}

/// A test under `single` that asks for it.
#[verifier::spinoff_prover]
proof fn lemma_one_address(
    w: World,
    at: Scope,
    before: opentide_semantics::json::Json,
    r: Predicate,
    of: Term,
    given: Term,
    u: Value,
    network: Text,
)
    requires
        tested_as(before, base_test(of.formal(), Op::Cidr, given.formal()), None, false),
        put_in(before, "elements"@, Elements::Single.formal(), r.formal()),
        worth(w, of, at, u),
        worth(w, given, at, Value::Str(network)),
    ensures
        true_when(w, r, at, is_in(u, network)),
{
    letters!["match" "as" "elements" "negated" "both_missing"];
    let last = r.formal();
    let base = base_test(of.formal(), Op::Cidr, given.formal());
    let values = one_value(given.formal());
    let test = asking(means::Op::Cidr, Case::Exact, None);
    let b = Value::Str(network);
    let holds = is_in(u, network);
    assert forall|p: means::Predicate| #[trigger] says(last, p) implies tells(w, p, at, holds) by {
        lemma_test(base, last, of.formal(), Op::Cidr, values, Truth::False.formal(), p);
        Truth::False.lemma_reads();
        Elements::Single.lemma_reads();
        let t = p->Test_0;
        assert(get(last, "match"@) is None);
        assert(get(last, "as"@) is None);
        assert(get(last, "negated"@) is None);
        assert(get(last, "both_missing"@) is None);
        assert(values->List_0[0] == given.formal());
        assert(t.values.len() == 1 && says_term(given.formal(), t.values[0]));
        assert(gives(w, t.test, at, u));
        assert(gives(w, t.values[0], at, b));
        lemma_pred_is_test(w, t, at, u, b);
        lemma_single(w.env, w.module.tokenizers, t, test, u, b);
        lemma_compare_cidr(w.env, w.module.tokenizers, one(u), b);
        opentide_semantics::value::lemma_one_is_settled(u);
    }
}

// ---- Addresses as Splunk reads them and as a module does
/// Whether a part of an address has no zero in front.
pub(in crate::spl) open spec fn unpadded(s: Text) -> bool {
    s.len() == 1 || s.len() > 0 && s[0] != '0'
}

/// Whether what a value writes as an address, a module reads too. A module has no
/// `010.1.2.3`, which Splunk takes for 10.1.2.3, no IPv6 address with an end that only
/// Splunk reads, and a computed number is no address.
pub(in crate::spl) open spec fn writes_plainly(a: Meant) -> bool {
    text_given(a) matches Some(s) ==> if as_splunk_has(one(a.v)) is Str {
        address(s) is Some && (!s.contains(':') ==> forall|i: int|
            0 <= i < split(s, "."@).len() ==> unpadded(#[trigger] split(s, "."@)[i]))
    } else {
        !(as_splunk_has(one(a.v)) is Ip) && address(s) == Some(None::<(bool, nat)>)
    }
}

/// The digits at the start of a text are digits, and what is behind them is none.
proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> '0' <= #[trigger] s[i] <= '9',
        leading(s) < s.len() ==> !('0' <= s[leading(s) as int] <= '9'),
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        let rest = s.skip(1);
        lemma_leading(rest);
        assert forall|i: int| 0 <= i < leading(s) implies '0' <= #[trigger] s[i] <= '9' by {
            if i > 0 {
                assert(rest[i - 1] == s[i]);
            }
        }
        if leading(s) < s.len() {
            assert(rest[leading(rest) as int] == s[leading(s) as int]);
        }
    }
}

/// So a text that is cut at a point starts with as many.
pub(in crate::spl) proof fn lemma_leading_cut(s: Text, at: int)
    requires
        0 <= at < s.len(),
        s[at] == '.',
        forall|i: int| 0 <= i < at ==> s[i] != '.',
    ensures
        leading(s) == leading(s.take(at)),
        leading(s) <= at,
    decreases s.len(),
{
    let head = s.take(at);
    if at > 0 {
        assert(head[0] == s[0]);
        if '0' <= s[0] && s[0] <= '9' {
            let rest = s.skip(1);
            assert(rest[at - 1] == s[at]);
            assert forall|i: int| 0 <= i < at - 1 implies rest[i] != '.' by {
                assert(rest[i] == s[i + 1]);
            }
            lemma_leading_cut(rest, at - 1);
            assert(rest.take(at - 1) =~= head.skip(1));
        }
    }
}

/// The number that parts of an address give, after those that `before` holds.
spec fn weighed(parts: Seq<Text>, before: nat) -> nat
    decreases parts.len(),
{
    if parts.len() == 0 {
        before
    } else {
        weighed(parts.skip(1), before * 256 + digits_value(parts[0]))
    }
}

/// Whether each part is one of an address.
spec fn all_octets(parts: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> octet(#[trigger] parts[i])
}

/// Whether none has a zero in front.
spec fn all_unpadded(parts: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> unpadded(#[trigger] parts[i])
}

/// An address of numbers with a point between them, as its parts.
#[verifier::spinoff_prover]
proof fn lemma_dotted_parts(s: Text, many: nat, before: nat)
    requires
        many > 0,
    ensures
        dotted(s, many, before) is Some ==> split(s, "."@).len() == many && all_octets(
            split(s, "."@),
        ),
        split(s, "."@).len() == many && all_octets(split(s, "."@)) && all_unpadded(split(s, "."@))
            ==> dotted(s, many, before) == Some(weighed(split(s, "."@), before)),
    decreases many,
{
    reveal_strlit(".");
    assert("."@ =~= seq!['.']);
    let parts = split(s, "."@);
    lemma_find(s, '.', 0);
    lemma_leading(s);
    let long = leading(s);
    match find(s, "."@, 0) {
        Some(at) => {
            let (head, rest) = (s.take(at as int), s.skip(at as int + 1));
            let tail = split(rest, "."@);
            assert(parts == seq![head] + tail);
            assert(parts.skip(1) =~= tail);
            assert(parts[0] == head);
            lemma_leading_cut(s, at as int);
            assert(tail.len() > 0);
            assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] == parts[i
                + 1] by {}
            if at > 0 {
                assert(head[0] == s[0]);
            }
            if long == at {
                assert(s.take(long as int) == head);
            } else {
                assert(s[long as int] != '.');
            }
            if many > 1 {
                let n = before * 256 + digits_value(head);
                lemma_dotted_parts(rest, (many - 1) as nat, n);
                if all_octets(parts) {
                    assert(octet(parts[0]));
                    assert(all_octets(tail)) by {
                        assert forall|i: int| 0 <= i < tail.len() implies octet(
                            #[trigger] tail[i],
                        ) by {
                            assert(octet(parts[i + 1]));
                        }
                    }
                }
                if all_unpadded(parts) {
                    assert(unpadded(parts[0]));
                    assert(all_unpadded(tail)) by {
                        assert forall|i: int| 0 <= i < tail.len() implies unpadded(
                            #[trigger] tail[i],
                        ) by {
                            assert(unpadded(parts[i + 1]));
                        }
                    }
                }
                if dotted(s, many, before) is Some {
                    assert forall|i: int| 0 <= i < parts.len() implies octet(
                        #[trigger] parts[i],
                    ) by {
                        if i > 0 {
                            assert(octet(tail[i - 1]));
                        }
                    }
                }
            }
        },
        None => {
            assert(parts == seq![s]);
            assert(parts.skip(1) =~= Seq::empty());
            assert(s.take(s.len() as int) =~= s);
            if all_octets(parts) {
                assert(octet(parts[0]));
            }
            if all_unpadded(parts) {
                assert(unpadded(parts[0]));
            }
            if many == 1 {
                assert(weighed(parts, before) == weighed(
                    parts.skip(1),
                    before * 256 + digits_value(s),
                ));
            }
        },
    }
}

/// Where a character is not in a text its place is the end.
proof fn lemma_no_place(s: Text, c: char)
    requires
        !s.contains(c),
    ensures
        place(s, c) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s[0] != c);
        assert(!s.skip(1).contains(c)) by {
            if s.skip(1).contains(c) {
                let i = choose|i: int| 0 <= i < s.skip(1).len() && s.skip(1)[i] == c;
                assert(s[i + 1] == c);
            }
        }
        lemma_no_place(s.skip(1), c);
    }
}

/// Without a colon there is no gap.
proof fn lemma_no_gap(s: Text, at: nat)
    requires
        !s.contains(':'),
        at <= s.len(),
    ensures
        gap(s, at) == s.len(),
    decreases s.len() - at,
{
    if at + 1 < s.len() {
        assert(s[at as int] != ':');
        lemma_no_gap(s, at + 1);
    }
}

/// Nor an address of IPv6.
proof fn lemma_no_colons(s: Text)
    requires
        !s.contains(':'),
    ensures
        colons(s) is None,
{
    lemma_no_gap(s, 0);
    let long = opentide_semantics::address::hex_leading(s);
    if long < s.len() {
        assert(s[long as int] != ':');
    }
}

/// An address of digits and points has no slash.
proof fn lemma_no_slash(s: Text, many: nat, before: nat)
    requires
        dotted(s, many, before) is Some,
    ensures
        !s.contains('/'),
    decreases many,
{
    lemma_leading(s);
    let long = leading(s) as int;
    if many > 1 {
        let n = before * 256 + digits_value(s.take(long));
        let rest = s.skip(long + 1);
        lemma_no_slash(rest, (many - 1) as nat, n);
        assert forall|i: int| 0 <= i < s.len() implies s[i] != '/' by {
            if i > long {
                assert(rest[i - long - 1] == s[i]);
            }
        }
    }
}

/// A text is the address that Splunk reads in it, and in a network where the meaning says so.
#[verifier::spinoff_prover]
proof fn lemma_address(s: Text, network: Text)
    requires
        address(s) is Some,
        !s.contains(':') ==> all_unpadded(split(s, "."@)),
    ensures
        in_network(Value::Str(s), Value::Str(network)) is True == (address(s)->0 matches Some(
            (six, n),
        ) && in_network(Value::Ip(six, n), Value::Str(network)) is True),
{
    hide(colons);
    hide(dotted);
    hide(digits_value);
    if !s.contains(':') {
        lemma_no_colons(s);
        lemma_dotted_parts(s, 4, 0);
        let p = split(s, "."@);
        if dotted(s, 4, 0) is Some {
            lemma_no_slash(s, 4, 0);
            lemma_no_place(s, '/');
            assert(octet(p[0]) && octet(p[1]) && octet(p[2]) && octet(p[3]));
        }
        if p.len() == 4 && octet(p[0]) && octet(p[1]) && octet(p[2]) && octet(p[3]) {
            assert(all_octets(p));
            lemma_four(p);
        }
    }
}

/// The number that four parts give.
proof fn lemma_four(p: Seq<Text>)
    requires
        p.len() == 4,
    ensures
        weighed(p, 0) == digits_value(p[0]) * 0x100_0000 + digits_value(p[1]) * 0x1_0000
            + digits_value(p[2]) * 0x100 + digits_value(p[3]),
{
    hide(digits_value);
    reveal_with_fuel(weighed, 5);
    let (a, b, c) = (p.skip(1), p.skip(1).skip(1), p.skip(1).skip(1).skip(1));
    assert(a[0] == p[1] && b[0] == p[2] && c[0] == p[3]);
    assert(c.skip(1).len() == 0);
}

/// What the module's test finds of a value is what the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_cidr_holds(of: Val, w: World, at: Scope, a: Meant, network: Text)
    requires
        told_val(of, w, at, a),
        network.contains('/') ==> read_network(network) is Some,
        writes_plainly(a),
    ensures
        in_net(network, a) is Some,
        network.contains('/') ==> holds(in_net(network, a)->0) == is_in(side(a), network),
        !network.contains('/') ==> !holds(in_net(network, a)->0),
{
    hide(in_network);
    hide(address);
    lemma_side(of, w, at, a);
    if let Some(s) = text_given(a) {
        if as_splunk_has(one(a.v)) is Str {
            lemma_address(s, network);
        } else {
            lemma_no_address(one(side(a)), network);
        }
    } else {
        lemma_no_address(Value::Missing, network);
    }
}

/// What is neither a text nor an address is in no network.
proof fn lemma_no_address(x: Value, network: Text)
    requires
        !(one(x) is Str) && !(one(x) is Ip),
    ensures
        !(in_network(x, Value::Str(network)) is True),
{
}

/// The calls of `cidrmatch` that are proved: with a network that is written and that a
/// module reads, or with a text that has no slash.
pub(in crate::spl) open spec fn is_cidr(name: Text, args: Seq<Expr>) -> bool {
    &&& name == "cidrmatch"@
    &&& args.len() == 2
    &&& args[0].says matches Says::Text(n) && (n@.contains('/') ==> read_network(n@) is Some)
}

/// What the meaning says of a call of it.
#[verifier::spinoff_prover]
proof fn lemma_cidr_made(on: On, of: Expr, x: Expr, y: Expr, network: Text)
    requires
        calls_it(of, "cidrmatch"@, seq![x, y]),
        x.says matches Says::Text(q) && q@ == network,
        in_net(network, told_made(on, y)) is Some,
    ensures
        told_made(on, of) == in_net(network, told_made(on, y))->0,
        told_made(on, of).ty is Bool,
{
    hide(settled);
    letters!["match" "cidrmatch" "mvfilter" "mvmap"];
    let args = seq![x, y];
    let values = args.map_values(|e: Expr| told_made(on, e));
    lemma_call_is(on, of, "cidrmatch"@, args);
    assert(values[1] == told_made(on, y));
    lemma_condition_call(on, of, "cidrmatch"@, values, args);
}

/// `cidrmatch("10.0.0.0/8", y)`, by a test that asks whether `y` is in the network.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cidr_said(
    me: Lowering,
    table: Table,
    of: Expr,
    x: Expr,
    y: Expr,
    network: Text,
    tested: Val,
    own: Term,
    r: Predicate,
)
    requires
        calls_it(of, "cidrmatch"@, seq![x, y]),
        is_cidr("cidrmatch"@, seq![x, y]),
        x.says matches Says::Text(q) && q@ == network,
        network.contains('/'),
        value_said(me, table, y, tested),
        forall|v: Value, w: World, at: Scope| #[trigger]
            worth(w, tested.term, at, v) ==> worth(w, own, at, as_tested(tested.kind, v)),
        forall|w: World, at: Scope, u: Value| #[trigger]
            worth(w, own, at, u) ==> true_when(w, r, at, is_in(u, network)),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(in_net);
    hide(is_in);
    let cols = table.layout(me.elements());
    let args = seq![x, y];
    lemma_condition_type(of, "cidrmatch"@, args);
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "cidrmatch"@, args, 1);
        assert(args[0] == x && args[1] == y);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            let a = told_made(on, y);
            lemma_reach_part(on, of, 1);
            lemma_reach_text(on, of);
            assert(told_val(tested, w, at, a));
            lemma_cidr_holds(tested, w, at, a, network);
            lemma_side(tested, w, at, a);
            assert(worth(w, tested.term, at, a.v));
            assert(worth(w, own, at, side(a)));
            lemma_cidr_made(on, of, x, y, network);
            lemma_truth_is(on, of);
        }
    }
}

/// No address is in what is no network.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_no_network_said(
    me: Lowering,
    table: Table,
    of: Expr,
    x: Expr,
    y: Expr,
    network: Text,
    r: Predicate,
)
    requires
        calls_it(of, "cidrmatch"@, seq![x, y]),
        x.says matches Says::Text(q) && q@ == network,
        !network.contains('/'),
        forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(address);
    let args = seq![x, y];
    lemma_condition_type(of, "cidrmatch"@, args);
    if told_covered(table.layout(me.elements()), of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            assert(in_net(network, told_made(on, y)) is Some);
            assert(!holds(in_net(network, told_made(on, y))->0));
            lemma_cidr_made(on, of, x, y, network);
            lemma_truth_is(on, of);
        }
    }
}

} // verus!
